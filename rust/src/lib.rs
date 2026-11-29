//! Runs MicroSimulator models.
//!
//! A [`Session`] is one model being run. It is made from a `Model` or `Run`
//! document of the specification in `spec/`, advanced by steps, read as
//! frames a viewer shows, and saved as a checkpoint. A session states no model
//! of its own: the document is the model.
//!
//! ```no_run
//! use microsimulator::{FrameOptions, Session, SessionOptions};
//!
//! # fn main() -> Result<(), Box<dyn std::error::Error>> {
//! let document = std::fs::read_to_string("trap.run.json")?;
//! let mut session = Session::create(&document, &SessionOptions::default())?;
//! session.step(10)?;
//! let frame = session.frame(FrameOptions::default())?;
//! println!("{} cells, {} bytes of header", session.state().cell_count, frame.header.len());
//! session.save("trap.json", false)?;
//! # Ok(())
//! # }
//! ```

mod ffi;

use std::ffi::{CStr, CString, c_char};
use std::fmt;
use std::path::Path;
use std::ptr::{self, NonNull};

/// A compute backend and the device it runs on.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Backend {
    Cpu,
    Metal { device: u32 },
    Cuda { device: u32 },
}

impl Backend {
    fn raw(self) -> (ffi::ms_backend, u32) {
        match self {
            Backend::Cpu => (ffi::MS_BACKEND_CPU, 0),
            Backend::Metal { device } => (ffi::MS_BACKEND_METAL, device),
            Backend::Cuda { device } => (ffi::MS_BACKEND_CUDA, device),
        }
    }

    /// Whether this backend's device is on this machine.
    pub fn is_available(self) -> bool {
        let (kind, device) = self.raw();
        // SAFETY: the function takes plain values and reads no memory of ours.
        unsafe { ffi::ms_backend_available(kind, device) }
    }

    /// How many devices this kind of backend has on this machine.
    pub fn device_count(self) -> usize {
        // SAFETY: as above.
        unsafe { ffi::ms_backend_device_count(self.raw().0) }
    }
}

/// How a session is made. The default takes everything from the run.
#[derive(Clone, Copy, Debug, Default, PartialEq)]
pub struct SessionOptions {
    /// The backend to run on. `None` is the one the run names. A session
    /// never runs on another backend in place of the one asked for.
    pub backend: Option<Backend>,
    /// The time step of every step. `None` is the run's, and the model's
    /// when the run states none.
    pub time_step: Option<f32>,
}

impl SessionOptions {
    fn raw(&self) -> ffi::ms_session_options {
        let (backend, device_index) = self
            .backend
            .map_or((ffi::MS_BACKEND_FROM_RUN, 0), Backend::raw);
        ffi::ms_session_options {
            backend,
            device_index,
            time_step: self.time_step.unwrap_or(0.0),
        }
    }
}

/// Where a session's model stands.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct State {
    pub completed_steps: u64,
    /// Changes whenever the model does: once for a batch of steps, and once
    /// for a reset.
    pub revision: u64,
    pub cell_count: u64,
    /// The model time reached.
    pub time: f64,
    pub time_step: f32,
    /// Whether the run's stop rule holds. Stepping does not enforce it.
    pub stop_reached: bool,
}

/// What a frame says beside the model's state.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct FrameOptions {
    pub playing: bool,
    pub checkpoint_enabled: bool,
    /// Also give the staggered velocity field, when the model has one.
    pub velocity: bool,
}

/// A model's state at one instant: a header and the bytes it announces.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Frame {
    /// The frame header, as JSON: a scene document without its signal grid,
    /// and beside it a description of the grid.
    pub header: String,
    /// What the header's `signal_grid` announces: the grid's levels as
    /// little-endian binary32, followed by the velocity faces when they were
    /// asked for and exist. `None` for a model with no grid.
    pub levels: Option<Vec<u8>>,
}

/// Why a call failed.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ErrorKind {
    /// A value outside its range, or text that cannot cross to the engine.
    InvalidArgument,
    /// Text that is not a document of the specification.
    InvalidDocument,
    /// A document that is read and cannot be built or stepped.
    Model,
    /// The backend or device asked for is not on this machine.
    BackendUnavailable,
    /// A file that cannot be read or written, or a checkpoint that holds no
    /// model.
    Io,
    Internal,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Error {
    kind: ErrorKind,
    message: String,
}

impl Error {
    pub fn kind(&self) -> ErrorKind {
        self.kind
    }

    pub fn message(&self) -> &str {
        &self.message
    }

    fn invalid_argument(message: &str) -> Self {
        Self {
            kind: ErrorKind::InvalidArgument,
            message: message.into(),
        }
    }
}

impl fmt::Display for Error {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter.write_str(&self.message)
    }
}

impl std::error::Error for Error {}

pub type Result<T> = std::result::Result<T, Error>;

/// Bytes the engine handed out, released when dropped.
struct Bytes(ffi::ms_bytes);

impl Bytes {
    fn new() -> Self {
        Self(ffi::ms_bytes {
            data: ptr::null_mut(),
            size: 0,
        })
    }

    fn as_slice(&self) -> &[u8] {
        if self.0.data.is_null() {
            return &[];
        }
        // SAFETY: the engine gave `size` bytes at `data`, which live until
        // this value is dropped.
        unsafe { std::slice::from_raw_parts(self.0.data, self.0.size) }
    }

    fn is_empty(&self) -> bool {
        self.0.data.is_null()
    }

    fn text(&self) -> String {
        String::from_utf8_lossy(self.as_slice()).into_owned()
    }
}

impl Drop for Bytes {
    fn drop(&mut self) {
        // SAFETY: the value is one the engine filled or one that holds nothing.
        unsafe { ffi::ms_bytes_free(&mut self.0) }
    }
}

fn check(status: ffi::ms_status, error: &Bytes) -> Result<()> {
    let kind = match status {
        ffi::MS_OK => return Ok(()),
        ffi::MS_INVALID_ARGUMENT => ErrorKind::InvalidArgument,
        ffi::MS_INVALID_DOCUMENT => ErrorKind::InvalidDocument,
        ffi::MS_MODEL_ERROR => ErrorKind::Model,
        ffi::MS_BACKEND_UNAVAILABLE => ErrorKind::BackendUnavailable,
        ffi::MS_IO_ERROR => ErrorKind::Io,
        _ => ErrorKind::Internal,
    };
    Err(Error {
        kind,
        message: error.text(),
    })
}

fn path_text(path: &Path) -> Result<CString> {
    let text = path
        .to_str()
        .ok_or_else(|| Error::invalid_argument("a path must be Unicode"))?;
    CString::new(text).map_err(|_| Error::invalid_argument("a path must hold no zero byte"))
}

/// The engine's version, such as `0.1.0`.
pub fn version() -> &'static str {
    // SAFETY: the engine returns a string that lives as long as the program.
    unsafe { CStr::from_ptr(ffi::ms_version()) }
        .to_str()
        .unwrap_or("")
}

/// Checks a `Model`, a `Run`, or a `List` by reading it and building each
/// model it holds on the CPU. Returns a JSON array of `{"path", "message"}`
/// objects, which is `[]` for a document that can be run.
///
/// Text that is not JSON is an [`ErrorKind::InvalidDocument`] error.
pub fn validate(document: &str) -> Result<String> {
    let mut issues = Bytes::new();
    let mut error = Bytes::new();
    // SAFETY: the text is valid for its length, and both outputs are ours.
    let status = unsafe {
        ffi::ms_validate_document(
            document.as_ptr().cast::<c_char>(),
            document.len(),
            &mut issues.0,
            &mut error.0,
        )
    };
    check(status, &error)?;
    Ok(issues.text())
}

/// One model being run.
///
/// A session is used from one thread at a time. It may be moved to another
/// thread, and different sessions may be used from different threads at once.
pub struct Session {
    raw: NonNull<ffi::ms_session>,
}

// SAFETY: a session owns everything it points to and holds nothing tied to
// the thread that made it.
unsafe impl Send for Session {}

impl Session {
    fn adopt(status: ffi::ms_status, raw: *mut ffi::ms_session, error: &Bytes) -> Result<Self> {
        check(status, error)?;
        NonNull::new(raw).map(|raw| Self { raw }).ok_or(Error {
            kind: ErrorKind::Internal,
            message: "the engine returned no session".into(),
        })
    }

    /// Makes a session of the one run a `Model`, a `Run`, or a `List`
    /// describes, at step zero.
    pub fn create(document: &str, options: &SessionOptions) -> Result<Self> {
        let mut raw = ptr::null_mut();
        let mut error = Bytes::new();
        // SAFETY: the text is valid for its length, and the outputs are ours.
        let status = unsafe {
            ffi::ms_session_create(
                document.as_ptr().cast::<c_char>(),
                document.len(),
                &options.raw(),
                &mut raw,
                &mut error.0,
            )
        };
        Self::adopt(status, raw, &error)
    }

    /// Makes a session that continues the model a checkpoint file holds.
    pub fn load(checkpoint: impl AsRef<Path>, options: &SessionOptions) -> Result<Self> {
        let path = path_text(checkpoint.as_ref())?;
        let mut raw = ptr::null_mut();
        let mut error = Bytes::new();
        // SAFETY: the path is a C string, and the outputs are ours.
        let status =
            unsafe { ffi::ms_session_load(path.as_ptr(), &options.raw(), &mut raw, &mut error.0) };
        Self::adopt(status, raw, &error)
    }

    /// Advances the model by `steps` steps of the session's time step. When
    /// a step fails, the steps before it stay taken.
    pub fn step(&mut self, steps: u64) -> Result<()> {
        let mut error = Bytes::new();
        // SAFETY: the session is live and exclusively borrowed.
        let status = unsafe { ffi::ms_session_step(self.raw.as_ptr(), steps, &mut error.0) };
        check(status, &error)
    }

    /// Returns the model to where the session started: step zero of its run,
    /// or the checkpoint it was loaded from.
    pub fn reset(&mut self) -> Result<()> {
        let mut error = Bytes::new();
        // SAFETY: the session is live and exclusively borrowed.
        let status = unsafe { ffi::ms_session_reset(self.raw.as_ptr(), &mut error.0) };
        check(status, &error)
    }

    pub fn state(&self) -> State {
        let mut state = ffi::ms_session_state::default();
        // SAFETY: the session is live, and the output is ours. The call
        // fails only for a null argument.
        unsafe { ffi::ms_session_get_state(self.raw.as_ptr(), &mut state) };
        State {
            completed_steps: state.completed_steps,
            revision: state.revision,
            cell_count: state.cell_count,
            time: state.time,
            time_step: state.time_step,
            stop_reached: state.stop_reached,
        }
    }

    /// The model's present state, as a viewer reads it.
    pub fn frame(&self, options: FrameOptions) -> Result<Frame> {
        let options = ffi::ms_frame_options {
            playing: options.playing,
            checkpoint_enabled: options.checkpoint_enabled,
            velocity: options.velocity,
        };
        let mut header = Bytes::new();
        let mut levels = Bytes::new();
        let mut error = Bytes::new();
        // SAFETY: the session is live, and the outputs are ours.
        let status = unsafe {
            ffi::ms_session_frame(
                self.raw.as_ptr(),
                &options,
                &mut header.0,
                &mut levels.0,
                &mut error.0,
            )
        };
        check(status, &error)?;
        Ok(Frame {
            header: header.text(),
            levels: if levels.is_empty() {
                None
            } else {
                Some(levels.as_slice().to_vec())
            },
        })
    }

    /// Writes the model to a checkpoint file, from which [`Session::load`]
    /// continues it. An existing file is an [`ErrorKind::Io`] error unless
    /// `overwrite` is true.
    pub fn save(&self, path: impl AsRef<Path>, overwrite: bool) -> Result<()> {
        let path = path_text(path.as_ref())?;
        let mut error = Bytes::new();
        // SAFETY: the session is live, and the path is a C string.
        let status = unsafe {
            ffi::ms_session_save(self.raw.as_ptr(), path.as_ptr(), overwrite, &mut error.0)
        };
        check(status, &error)
    }

    /// The session's run as a `Run` document with its model inline, the
    /// backend the session uses, and its time step.
    pub fn run_document(&self) -> Result<String> {
        let mut json = Bytes::new();
        let mut error = Bytes::new();
        // SAFETY: the session is live, and the outputs are ours.
        let status =
            unsafe { ffi::ms_session_run_document(self.raw.as_ptr(), &mut json.0, &mut error.0) };
        check(status, &error)?;
        Ok(json.text())
    }
}

impl Drop for Session {
    fn drop(&mut self) {
        // SAFETY: the session is live and is not used again.
        unsafe { ffi::ms_session_destroy(self.raw.as_ptr()) }
    }
}

impl fmt::Debug for Session {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter
            .debug_struct("Session")
            .field("state", &self.state())
            .finish()
    }
}
