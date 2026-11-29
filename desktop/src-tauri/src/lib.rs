//! The MicroSimulator desktop app: a window that composes, runs, and watches
//! models, over the engine linked into this program.

mod commands;
pub mod engine;

pub fn run() {
    tauri::Builder::default()
        .plugin(tauri_plugin_dialog::init())
        .setup(|app| {
            use tauri::Manager;
            let window = app.get_webview_window("main").expect("main window");
            std::thread::spawn(move || {
                std::thread::sleep(std::time::Duration::from_secs(4));
                eprintln!("probe url before: {:?}", window.url().map(|u| u.to_string()));
                let _ = window.eval(
                    "try { location.hash = encodeURIComponent(JSON.stringify({ kids: document.getElementById('root') ? document.getElementById('root').childElementCount : -1, ready: document.readyState, scripts: document.scripts.length, tauri: !!window.__TAURI_INTERNALS__, text: document.body.innerText.slice(0, 300), sheets: document.styleSheets.length, h: document.documentElement.clientHeight, rootH: document.getElementById('root') ? document.getElementById('root').getBoundingClientRect().height : -1 })); } catch (e) { location.hash = 'ERR' + encodeURIComponent(String(e)); }",
                );
                std::thread::sleep(std::time::Duration::from_secs(1));
                eprintln!("probe url after: {:?}", window.url().map(|u| u.to_string()));
            });
            Ok(())
        })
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
