//! The engine as the window uses it, without a window.

use std::fs;
use std::path::PathBuf;

use microsimulator_desktop::engine::{BackendKind, Engine, FrameRequest, SessionRequest};
use serde_json::Value;

fn fixture(name: &str) -> String {
    let path = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("../../spec/v1alpha1/examples")
        .join(name);
    fs::read_to_string(&path).unwrap_or_else(|error| panic!("{}: {error}", path.display()))
}

fn on_cpu(time_step: Option<f32>) -> SessionRequest {
    SessionRequest {
        backend: Some(BackendKind::Cpu),
        device_index: 0,
        time_step,
    }
}

#[test]
fn the_engine_lists_its_backends() {
    let info = serde_json::to_value(Engine::info()).unwrap();
    assert!(!info["version"].as_str().unwrap().is_empty());
    assert_eq!(
        info["backends"][0],
        serde_json::json!({ "kind": "CPU", "available": true, "deviceCount": 1 })
    );
    assert_eq!(info["backends"][2]["kind"], "CUDA");
}

#[test]
fn a_run_is_opened_stepped_reset_and_closed() {
    let engine = Engine::default();
    assert_eq!(engine.step(1).unwrap_err().kind, "noSession");

    let opened = engine
        .open(&fixture("colony.run.json"), on_cpu(None))
        .unwrap();
    assert_eq!(opened.state.completed_steps, 0);
    let run: Value = serde_json::from_str(&opened.run_document).unwrap();
    assert_eq!(run["spec"]["backend"]["type"], "CPU");

    let state = serde_json::to_value(engine.step(40).unwrap()).unwrap();
    assert_eq!(state["completedSteps"], 40);
    assert!(state["cellCount"].as_u64().unwrap() >= 1);
    assert_eq!(state["stopReached"], false);
    assert_eq!(engine.state().unwrap().revision, 1);

    assert_eq!(engine.reset().unwrap().completed_steps, 0);
    engine.close();
    assert_eq!(engine.state().unwrap_err().kind, "noSession");
}

#[test]
fn a_frame_is_a_length_a_header_and_its_levels() {
    let engine = Engine::default();
    engine
        .open(
            &fixture("example-named-channels.model.json"),
            on_cpu(Some(0.1)),
        )
        .unwrap();
    let message = engine
        .frame(FrameRequest {
            playing: true,
            velocity: false,
        })
        .unwrap();

    let length = u32::from_le_bytes(message[..4].try_into().unwrap()) as usize;
    let header: Value = serde_json::from_slice(&message[4..4 + length]).unwrap();
    assert_eq!(header["type"], "frame");
    assert_eq!(header["playing"], true);
    assert_eq!(header["checkpoint_enabled"], true);
    // Two signals on 4 by 4 by 1 sites, as binary32.
    assert_eq!(header["signal_grid"]["levels"]["byte_length"], 128);
    assert_eq!(message.len(), 4 + length + 128);

    // A trap with a solved flow: the velocity faces follow the levels when
    // they are asked for.
    engine
        .open(
            &fixture("example-microfluidic-trap.model.json"),
            on_cpu(Some(0.02)),
        )
        .unwrap();
    let plain = engine.frame(FrameRequest::default()).unwrap();
    let flowing = engine
        .frame(FrameRequest {
            playing: false,
            velocity: true,
        })
        .unwrap();
    let length = u32::from_le_bytes(flowing[..4].try_into().unwrap()) as usize;
    let header: Value = serde_json::from_slice(&flowing[4..4 + length]).unwrap();
    assert!(
        header["signal_grid"]["velocity_faces"]["byte_length"]
            .as_u64()
            .unwrap()
            > 0
    );
    assert!(flowing.len() > plain.len());

    engine
        .open(&fixture("colony.model.json"), on_cpu(None))
        .unwrap();
    let message = engine.frame(FrameRequest::default()).unwrap();
    let length = u32::from_le_bytes(message[..4].try_into().unwrap()) as usize;
    assert_eq!(message.len(), 4 + length);
}

#[test]
fn a_checkpoint_is_saved_and_continued() {
    let path = PathBuf::from(env!("CARGO_TARGET_TMPDIR")).join("desktop-engine.json");
    let _ = fs::remove_file(&path);
    let path = path.to_str().unwrap();

    let engine = Engine::default();
    engine
        .open(&fixture("colony.run.json"), on_cpu(None))
        .unwrap();
    engine.step(25).unwrap();
    engine.save(path, false).unwrap();
    assert_eq!(engine.save(path, false).unwrap_err().kind, "io");

    let opened = engine.load(path, on_cpu(None)).unwrap();
    assert_eq!(opened.state.completed_steps, 25);
}

#[test]
fn a_failure_reaches_the_window_with_its_kind() {
    let engine = Engine::default();
    let error = engine.open("{", on_cpu(None)).unwrap_err();
    assert_eq!(
        serde_json::to_value(&error).unwrap()["kind"],
        "invalidDocument"
    );
    // The model states no time step, and neither does the request.
    assert_eq!(
        engine
            .open(&fixture("example-named-channels.model.json"), on_cpu(None))
            .unwrap_err()
            .kind,
        "invalidDocument"
    );
    assert_eq!(Engine::validate(&fixture("colony.run.json")).unwrap(), "[]");

    let request: SessionRequest =
        serde_json::from_str(r#"{"backend":"Metal","timeStep":0.5}"#).unwrap();
    assert_eq!(
        request,
        SessionRequest {
            backend: Some(BackendKind::Metal),
            device_index: 0,
            time_step: Some(0.5)
        }
    );
    assert_eq!(
        serde_json::from_str::<SessionRequest>("{}").unwrap(),
        SessionRequest::default()
    );
}
