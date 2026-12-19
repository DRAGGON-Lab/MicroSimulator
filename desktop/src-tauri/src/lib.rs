//! The MicroSimulator desktop app: a window that composes, runs, and watches
//! models, over the engine linked into this program.

mod commands;
pub mod engine;

pub fn run() {
    tauri::Builder::default()
        .plugin(tauri_plugin_dialog::init())
        .manage(engine::Engine::default())
        .invoke_handler(tauri::generate_handler![
            commands::engine_info,
            commands::validate_document,
            commands::open_session,
            commands::load_session,
            commands::close_session,
            commands::step_session,
            commands::reset_session,
            commands::session_state,
            commands::session_frame,
            commands::save_session,
            commands::report_problem,
            commands::read_text_file,
            commands::list_directory,
            commands::read_file,
            commands::write_text_file,
        ])
        .run(tauri::generate_context!())
        .expect("the app could not start");
}
