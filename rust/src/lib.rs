//! States and runs MicroSimulator models.
//!
//! The crate has three parts.
//!
//! - [`model`] states a model with builders: strains, an environment, and
//!   mechanics, and runs it.
//! - [`documents`] holds the `Model` and `Run` documents of the specification
//!   in `spec/` as types read and written with `serde`.
//! - [`Session`] is one model being run. It is made from a document, advanced
//!   by steps or run to its end, read as frames a viewer shows, and saved as
//!   a checkpoint.
//!
//! ```no_run
//! use microsimulator::model::*;
//!
//! # fn main() -> Result<(), microsimulator::Error> {
//! let cell = strain("cell").grows(0.5).divides_at(uniform(3.2, 3.8), Jitter::Xy);
//! let report = model("colony")
//!     .inoculate(&cell, [Founder::default().length(2.0)])
//!     .run(&RunOptions::default().time_step(0.05).steps(400).output("colony.json"))?;
//! println!("{} cells at time {}", report.cell_count, report.time);
//! # Ok(())
//! # }
//! ```
//!
//! A session runs a document from anywhere:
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

pub mod documents;
mod ffi;
pub mod model;

use std::cell::Cell;
use std::ffi::{CStr, CString, c_char};
use std::fmt;
use std::marker::PhantomData;
use std::path::{Path, PathBuf};
use std::ptr::{self, NonNull};
use std::sync::Arc;

use serde::Deserialize;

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

/// Why a run ended.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum StopReason {
    /// The run took the steps its `stop.steps` states.
    StepLimit,
    /// The model holds the cells its `stop.cellCount` states.
    CellCount,
    /// An [`Interrupter`] ended the run.
    Interrupted,
}

/// Where a run arrived.
#[derive(Clone, Debug, PartialEq, Deserialize)]
pub struct RunReport {
    /// The steps the run took.
    pub completed_steps: u64,
    pub stop_reason: StopReason,
    /// The model time reached.
    pub time: f64,
    pub cell_count: u64,
    /// The last checkpoint's path. `None` for a run that states no output.
    pub output: Option<PathBuf>,
    /// The paths of the checkpoints written along the way, in order.
    pub periodic_checkpoints: Vec<PathBuf>,
}

/// Why a call failed.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ErrorKind {
    /// A value outside its range, or text that cannot cross to the engine.
    InvalidArgument,
    /// Text that is not a document of the specification, or a run that does
    /// not state what the call needs of it.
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

/// A `Model`, a `Run`, or a `List` with every default written out and
/// nothing else changed, as canonical JSON: members in a fixed order, no
/// white space, and each number in its shortest form. Two documents that
/// state the same thing normalize to the same text.
pub fn normalize(document: &str) -> Result<String> {
    let mut normalized = Bytes::new();
    let mut error = Bytes::new();
    // SAFETY: the text is valid for its length, and both outputs are ours.
    let status = unsafe {
        ffi::ms_normalize_document(
            document.as_ptr().cast::<c_char>(),
            document.len(),
            &mut normalized.0,
            &mut error.0,
        )
    };
    check(status, &error)?;
    Ok(normalized.text())
}

/// The engine's session, ended when the last holder of it is dropped.
struct Raw(NonNull<ffi::ms_session>);

impl Raw {
    fn as_ptr(&self) -> *mut ffi::ms_session {
        self.0.as_ptr()
    }
}

// SAFETY: the engine's session owns everything it points to and holds
// nothing tied to the thread that made it. The one call made through a
// shared reference from another thread is the interrupt, which the engine
// allows while a session is in use.
unsafe impl Send for Raw {}
unsafe impl Sync for Raw {}

impl Drop for Raw {
    fn drop(&mut self) {
        // SAFETY: the session is live and is not used again.
        unsafe { ffi::ms_session_destroy(self.0.as_ptr()) }
    }
}

/// One model being run.
///
/// A session is used from one thread at a time. It may be moved to another
/// thread, and different sessions may be used from different threads at once.
/// An [`Interrupter`] ends its run from any thread.
pub struct Session {
    raw: Arc<Raw>,
    /// Keeps a session from being shared between threads.
    single_thread: PhantomData<Cell<()>>,
}

/// Ends the run or the batch of steps a session is taking, from any thread.
///
/// It is made by [`Session::interrupter`], and may outlive its session.
#[derive(Clone)]
pub struct Interrupter {
    raw: Arc<Raw>,
}

impl Interrupter {
    /// Ends the run or the batch of steps in progress after the step it is
    /// taking, or the next one before its first step when none is.
    pub fn interrupt(&self) {
        // SAFETY: the session is live for as long as this value holds it,
        // and the engine allows this call while another thread uses it.
        unsafe { ffi::ms_session_interrupt(self.raw.as_ptr()) }
    }
}

impl fmt::Debug for Interrupter {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter
            .debug_struct("Interrupter")
            .finish_non_exhaustive()
    }
}

impl Session {
    fn adopt(status: ffi::ms_status, raw: *mut ffi::ms_session, error: &Bytes) -> Result<Self> {
        check(status, error)?;
        NonNull::new(raw)
            .map(|raw| Self {
                raw: Arc::new(Raw(raw)),
                single_thread: PhantomData,
            })
            .ok_or(Error {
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

    /// Runs the model to the end of the session's run: until it has
    /// completed the run's `stop.steps` steps or holds its `stop.cellCount`
    /// cells, or an [`Interrupter`] ends it. A session that has stepped takes
    /// the steps that remain.
    ///
    /// The run writes a checkpoint every `checkpoint.every` steps and one at
    /// the end, an interrupted run too, at the run's `output.path` as
    /// written, and none when the run states no output. A checkpoint that
    /// exists is an [`ErrorKind::Io`] error unless `overwrite` is true, and a
    /// run with no `stop.steps` is an [`ErrorKind::InvalidDocument`] error.
    pub fn run(&mut self, overwrite: bool) -> Result<RunReport> {
        let mut report = Bytes::new();
        let mut error = Bytes::new();
        // SAFETY: the session is live and exclusively borrowed, and the
        // outputs are ours.
        let status = unsafe {
            ffi::ms_session_run(self.raw.as_ptr(), overwrite, &mut report.0, &mut error.0)
        };
        check(status, &error)?;
        serde_json::from_slice(report.as_slice()).map_err(|failure| Error {
            kind: ErrorKind::Internal,
            message: format!("the engine's report could not be read: {failure}"),
        })
    }

    /// A handle that ends this session's run or batch of steps from any
    /// thread.
    pub fn interrupter(&self) -> Interrupter {
        Interrupter {
            raw: Arc::clone(&self.raw),
        }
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
        self.read_frame(options, false)
    }

    /// Include the final contact substep's load and growth rate per cell when available.
    pub fn frame_with_growth(&self, options: FrameOptions) -> Result<Frame> {
        self.read_frame(options, true)
    }

    fn read_frame(&self, options: FrameOptions, growth: bool) -> Result<Frame> {
        let read = if growth {
            ffi::ms_session_frame_with_growth
        } else {
            ffi::ms_session_frame
        };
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
            read(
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

impl fmt::Debug for Session {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter
            .debug_struct("Session")
            .field("state", &self.state())
            .finish()
    }
}
