//! The one session the app runs, and what the window may ask of it.
//!
//! Everything here is plain Rust over the `microsimulator` crate, so that it
//! is tested without a window. `commands` exposes it to the window.

use std::sync::Mutex;

use microsimulator::{Backend, ErrorKind, FrameOptions, Session, SessionOptions, State};
use serde::{Deserialize, Serialize};

/// A failure, as the window receives it.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
#[serde(rename_all = "camelCase")]
pub struct EngineError {
    /// One of `invalidArgument`, `invalidDocument`, `model`,
    /// `backendUnavailable`, `io`, `internal`, and `noSession`.
    pub kind: &'static str,
    pub message: String,
}

impl EngineError {
    fn no_session() -> Self {
        Self {
            kind: "noSession",
            message: "no run is open".into(),
        }
    }

    pub fn io(message: impl Into<String>) -> Self {
        Self {
            kind: "io",
            message: message.into(),
        }
    }
}

impl From<microsimulator::Error> for EngineError {
    fn from(error: microsimulator::Error) -> Self {
        let kind = match error.kind() {
            ErrorKind::InvalidArgument => "invalidArgument",
            ErrorKind::InvalidDocument => "invalidDocument",
            ErrorKind::Model => "model",
            ErrorKind::BackendUnavailable => "backendUnavailable",
            ErrorKind::Io => "io",
            ErrorKind::Internal => "internal",
        };
        Self {
            kind,
            message: error.message().to_owned(),
        }
    }
}

pub type Result<T> = std::result::Result<T, EngineError>;

/// A backend as the window names it.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub enum BackendKind {
    #[serde(rename = "CPU")]
    Cpu,
    Metal,
    #[serde(rename = "CUDA")]
    Cuda,
}

impl BackendKind {
    fn on(self, device: u32) -> Backend {
        match self {
            BackendKind::Cpu => Backend::Cpu,
            BackendKind::Metal => Backend::Metal { device },
            BackendKind::Cuda => Backend::Cuda { device },
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
#[serde(rename_all = "camelCase")]
pub struct BackendInfo {
    pub kind: BackendKind,
    pub available: bool,
    pub device_count: usize,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
#[serde(rename_all = "camelCase")]
pub struct EngineInfo {
    pub version: String,
    pub backends: Vec<BackendInfo>,
}

/// How the window asks for a session. What it leaves out is the run's.
#[derive(Clone, Copy, Debug, Default, PartialEq, Deserialize)]
#[serde(rename_all = "camelCase")]
pub struct SessionRequest {
    pub backend: Option<BackendKind>,
    #[serde(default)]
    pub device_index: u32,
    pub time_step: Option<f32>,
}

impl SessionRequest {
    fn options(self) -> SessionOptions {
        SessionOptions {
            backend: self.backend.map(|kind| kind.on(self.device_index)),
            time_step: self.time_step,
        }
    }
}

/// Where the session's model stands.
#[derive(Clone, Copy, Debug, PartialEq, Serialize)]
#[serde(rename_all = "camelCase")]
pub struct SessionState {
    pub completed_steps: u64,
    pub revision: u64,
    pub cell_count: u64,
    pub time: f64,
    pub time_step: f32,
    pub stop_reached: bool,
}

impl From<State> for SessionState {
    fn from(state: State) -> Self {
        Self {
            completed_steps: state.completed_steps,
            revision: state.revision,
            cell_count: state.cell_count,
            time: state.time,
            time_step: state.time_step,
            stop_reached: state.stop_reached,
        }
    }
}

/// A session that was just made, and the run it is.
#[derive(Clone, Debug, PartialEq, Serialize)]
#[serde(rename_all = "camelCase")]
pub struct Opened {
    pub state: SessionState,
    /// The session's run as a `Run` document, with the backend and time step
    /// it uses.
    pub run_document: String,
}

/// What a frame says of the app beside the model's state.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Deserialize)]
#[serde(rename_all = "camelCase")]
pub struct FrameRequest {
    #[serde(default)]
    pub playing: bool,
    #[serde(default)]
    pub velocity: bool,
}

/// The engine as the app holds it: at most one session.
#[derive(Default)]
pub struct Engine {
    session: Mutex<Option<Session>>,
}

impl Engine {
    pub fn info() -> EngineInfo {
        let backends = [BackendKind::Cpu, BackendKind::Metal, BackendKind::Cuda]
            .into_iter()
            .map(|kind| BackendInfo {
                kind,
                available: kind.on(0).is_available(),
                device_count: kind.on(0).device_count(),
            })
            .collect();
        EngineInfo {
            version: microsimulator::version().to_owned(),
            backends,
        }
    }

    /// What stops a document from being run, as a JSON array of
    /// `{"path", "message"}`.
    pub fn validate(document: &str) -> Result<String> {
        Ok(microsimulator::validate(document)?)
    }

    fn adopt(&self, session: Session) -> Result<Opened> {
        let opened = Opened {
            state: session.state().into(),
            run_document: session.run_document()?,
        };
        *self.lock() = Some(session);
        Ok(opened)
    }

    /// Runs a document, in place of whatever was running.
    pub fn open(&self, document: &str, request: SessionRequest) -> Result<Opened> {
        self.adopt(Session::create(document, &request.options())?)
    }

    /// Continues a checkpoint, in place of whatever was running.
    pub fn load(&self, path: &str, request: SessionRequest) -> Result<Opened> {
        self.adopt(Session::load(path, &request.options())?)
    }

    pub fn close(&self) {
        *self.lock() = None;
    }

    pub fn step(&self, steps: u64) -> Result<SessionState> {
        self.with(|session| {
            // The steps before a failed one stay taken, and the state says so.
            session.step(steps)?;
            Ok(session.state().into())
        })
    }

    pub fn reset(&self) -> Result<SessionState> {
        self.with(|session| {
            session.reset()?;
            Ok(session.state().into())
        })
    }

    pub fn state(&self) -> Result<SessionState> {
        self.with(|session| Ok(session.state().into()))
    }

    /// A frame as one message: the header's length as a little-endian
    /// unsigned 32-bit integer, the header, and the levels it announces.
    pub fn frame(&self, request: FrameRequest) -> Result<Vec<u8>> {
        self.with(|session| {
            let frame = session.frame_with_growth(FrameOptions {
                playing: request.playing,
                checkpoint_enabled: true,
                velocity: request.velocity,
            })?;
            let header = frame.header.as_bytes();
            let length = u32::try_from(header.len()).map_err(|_| EngineError {
                kind: "internal",
                message: "a frame header is too large".into(),
            })?;
            let levels = frame.levels.unwrap_or_default();
            let mut message = Vec::with_capacity(4 + header.len() + levels.len());
            message.extend_from_slice(&length.to_le_bytes());
            message.extend_from_slice(header);
            message.extend_from_slice(&levels);
            Ok(message)
        })
    }

    pub fn save(&self, path: &str, overwrite: bool) -> Result<()> {
        self.with(|session| Ok(session.save(path, overwrite)?))
    }

    fn lock(&self) -> std::sync::MutexGuard<'_, Option<Session>> {
        // A panic while the lock was held leaves a session that is still
        // whole: every call either finished or left it as it was.
        self.session
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner)
    }

    fn with<T>(&self, body: impl FnOnce(&mut Session) -> Result<T>) -> Result<T> {
        body(self.lock().as_mut().ok_or_else(EngineError::no_session)?)
    }
}
