//! The commands the window invokes. Each runs off the main thread, since a
//! step or a frame can take long.

use tauri::State;
use tauri::ipc::Response;

use crate::engine::{
    Engine, EngineError, EngineInfo, FrameRequest, Opened, Result, SessionRequest, SessionState,
};

#[tauri::command]
pub fn engine_info() -> EngineInfo {
    Engine::info()
}

#[tauri::command(async)]
pub fn validate_document(document: String) -> Result<String> {
    Engine::validate(&document)
}

#[tauri::command(async)]
pub fn open_session(
    engine: State<'_, Engine>,
    document: String,
    request: SessionRequest,
) -> Result<Opened> {
    engine.open(&document, request)
}

#[tauri::command(async)]
pub fn load_session(
    engine: State<'_, Engine>,
    path: String,
    request: SessionRequest,
) -> Result<Opened> {
    engine.load(&path, request)
}

#[tauri::command(async)]
pub fn close_session(engine: State<'_, Engine>) {
    engine.close();
}

#[tauri::command(async)]
pub fn step_session(engine: State<'_, Engine>, steps: u64) -> Result<SessionState> {
    engine.step(steps)
}

#[tauri::command(async)]
pub fn reset_session(engine: State<'_, Engine>) -> Result<SessionState> {
    engine.reset()
}

#[tauri::command(async)]
pub fn session_state(engine: State<'_, Engine>) -> Result<SessionState> {
    engine.state()
}

#[tauri::command(async)]
pub fn session_frame(engine: State<'_, Engine>, request: FrameRequest) -> Result<Response> {
    engine.frame(request).map(Response::new)
}

#[tauri::command(async)]
pub fn save_session(engine: State<'_, Engine>, path: String, overwrite: bool) -> Result<()> {
    engine.save(&path, overwrite)
}

/// Reads a file the person chose in a dialog.
#[tauri::command(async)]
pub fn read_text_file(path: String) -> Result<String> {
    std::fs::read_to_string(&path).map_err(|error| EngineError::io(format!("{path}: {error}")))
}

/// Writes a file the person chose in a dialog.
#[tauri::command(async)]
pub fn write_text_file(path: String, text: String) -> Result<()> {
    std::fs::write(&path, text).map_err(|error| EngineError::io(format!("{path}: {error}")))
}
