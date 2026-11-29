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

/// Writes what stopped the window from starting, or what it could not
/// handle, to the standard error stream.
#[tauri::command]
pub fn report_problem(message: String) {
    eprintln!("window: {message}");
}

/// Reads a file the person chose in a dialog.
#[tauri::command(async)]
pub fn read_text_file(path: String) -> Result<String> {
    std::fs::read_to_string(&path).map_err(|error| EngineError::io(format!("{path}: {error}")))
}

/// A file of a folder the person chose: where it is from the folder, with
/// forward slashes, and how many bytes it holds.
#[derive(serde::Serialize)]
#[serde(rename_all = "camelCase")]
pub struct ListedFile {
    relative_path: String,
    size: u64,
}

/// The files of a folder the person chose in a dialog, and of the folders
/// in it, to a depth that a recording does not exceed.
#[tauri::command(async)]
pub fn list_directory(path: String) -> Result<Vec<ListedFile>> {
    fn visit(
        root: &std::path::Path,
        directory: &std::path::Path,
        depth: usize,
        found: &mut Vec<ListedFile>,
    ) -> std::io::Result<()> {
        for entry in std::fs::read_dir(directory)? {
            let entry = entry?;
            let kind = entry.file_type()?;
            if kind.is_dir() && depth < 3 {
                visit(root, &entry.path(), depth + 1, found)?;
            } else if kind.is_file() {
                let relative = entry
                    .path()
                    .strip_prefix(root)
                    .unwrap_or(&entry.path())
                    .to_owned();
                found.push(ListedFile {
                    relative_path: relative
                        .components()
                        .map(|part| part.as_os_str().to_string_lossy())
                        .collect::<Vec<_>>()
                        .join("/"),
                    size: entry.metadata()?.len(),
                });
            }
        }
        Ok(())
    }
    let root = std::path::PathBuf::from(&path);
    let mut found = Vec::new();
    visit(&root, &root, 0, &mut found)
        .map_err(|error| EngineError::io(format!("{path}: {error}")))?;
    Ok(found)
}

/// Reads the bytes of a file the person chose in a dialog.
#[tauri::command(async)]
pub fn read_file(path: String) -> Result<Response> {
    std::fs::read(&path)
        .map(Response::new)
        .map_err(|error| EngineError::io(format!("{path}: {error}")))
}

/// Writes a file the person chose in a dialog.
#[tauri::command(async)]
pub fn write_text_file(path: String, text: String) -> Result<()> {
    std::fs::write(&path, text).map_err(|error| EngineError::io(format!("{path}: {error}")))
}
