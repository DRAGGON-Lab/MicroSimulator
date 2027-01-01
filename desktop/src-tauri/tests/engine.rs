//! The engine as the window uses it, without a window.

use std::fs;
use std::path::PathBuf;

use microsimulator_desktop::engine::Engine;
use serde_json::{Value, json};

fn fixture(name: &str) -> String {
    let path = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("../../spec/v1alpha1/examples")
        .join(name);
    fs::read_to_string(&path).unwrap_or_else(|error| panic!("{}: {error}", path.display()))
}

// A fixture as a run on the CPU, with a time step when one is given.
fn on_cpu(name: &str, time_step: Option<f64>) -> String {
    let document: Value = serde_json::from_str(&fixture(name)).unwrap();
    let mut run = if document["kind"] == "Run" {
        document
    } else {
        json!({
            "apiVersion": document["apiVersion"],
            "kind": "Run",
            "metadata": { "name": "run" },
            "spec": { "model": { "metadata": document["metadata"], "spec": document["spec"] } },
        })
    };
    run["spec"]["backend"] = json!({ "type": "CPU" });
    if let Some(time_step) = time_step {
        run["spec"]["timeStep"] = json!(time_step);
    }
    run.to_string()
}

#[test]
fn the_engine_lists_its_backends() {
    let info = serde_json::to_value(Engine::info()).unwrap();
    assert!(!info["version"].as_str().unwrap().is_empty());
    assert_eq!(
        info["backends"][0],
        json!({ "kind": "CPU", "available": true, "deviceCount": 1 })
    );
    assert_eq!(info["backends"][2]["kind"], "CUDA");
}

#[test]
fn a_run_is_opened_stepped_reset_and_closed() {
    let engine = Engine::default();
    assert_eq!(engine.step(1).unwrap_err().kind, "noSession");

    let opened = engine.open(&on_cpu("colony.run.json", None)).unwrap();
    assert_eq!(opened.state.completed_steps, 0);
    let run: Value = serde_json::from_str(&opened.run_document).unwrap();
    assert_eq!(run["spec"]["backend"]["type"], "CPU");

    let state = serde_json::to_value(engine.step(40).unwrap()).unwrap();
    assert_eq!(state["completedSteps"], 40);
    assert!(state["cellCount"].as_u64().unwrap() >= 1);
    assert_eq!(state["stopReached"], false);
    assert_eq!(state["revision"], 1);

    assert_eq!(engine.reset().unwrap().completed_steps, 0);
    engine.close();
    assert_eq!(engine.reset().unwrap_err().kind, "noSession");
}

#[test]
fn a_frame_is_a_length_a_header_and_its_levels() {
    let engine = Engine::default();
    engine
        .open(&on_cpu("example-named-channels.model.json", Some(0.1)))
        .unwrap();
    let message = engine.frame(false).unwrap();

    let length = u32::from_le_bytes(message[..4].try_into().unwrap()) as usize;
    let header: Value = serde_json::from_slice(&message[4..4 + length]).unwrap();
    assert_eq!(header["completed_steps"], 0);
    // Two signals on 4 by 4 by 1 sites, as binary32.
    assert_eq!(message.len(), 4 + length + 128);

    // A trap with a solved flow: the velocity faces follow the levels when
    // they are asked for.
    engine
        .open(&on_cpu("example-microfluidic-trap.model.json", Some(0.02)))
        .unwrap();
    let plain = engine.frame(false).unwrap();
    let flowing = engine.frame(true).unwrap();
    let length = u32::from_le_bytes(flowing[..4].try_into().unwrap()) as usize;
    let header: Value = serde_json::from_slice(&flowing[4..4 + length]).unwrap();
    assert_eq!(header["velocity"], true);
    assert!(flowing.len() > plain.len());

    engine.open(&on_cpu("colony.model.json", None)).unwrap();
    let message = engine.frame(false).unwrap();
    let length = u32::from_le_bytes(message[..4].try_into().unwrap()) as usize;
    assert_eq!(message.len(), 4 + length);
}

#[test]
fn a_checkpoint_is_saved_and_continued() {
    let path = PathBuf::from(env!("CARGO_TARGET_TMPDIR")).join("desktop-engine.json");
    let _ = fs::remove_file(&path);
    let path = path.to_str().unwrap();

    let engine = Engine::default();
    engine.open(&on_cpu("colony.run.json", None)).unwrap();
    engine.step(25).unwrap();
    engine.save(path, false).unwrap();
    assert_eq!(engine.save(path, false).unwrap_err().kind, "io");

    let opened = engine.load(path).unwrap();
    assert_eq!(opened.state.completed_steps, 25);
}

#[test]
fn a_failure_reaches_the_window_with_its_kind() {
    let engine = Engine::default();
    let error = engine.open("{").unwrap_err();
    assert_eq!(
        serde_json::to_value(&error).unwrap()["kind"],
        "invalidDocument"
    );
    // Neither the model nor the run states a time step.
    assert_eq!(
        engine
            .open(&on_cpu("example-named-channels.model.json", None))
            .unwrap_err()
            .kind,
        "invalidDocument"
    );
    assert_eq!(Engine::validate(&fixture("colony.run.json")).unwrap(), "[]");
}

#[test]
fn adhesion_requires_explicit_cpu_session_opt_in() {
    let mut model: Value = serde_json::from_str(include_str!(
        "../../../tests/well_posedness/cell-adhesion.model.json"
    ))
    .unwrap();
    model["spec"]["numerics"] = json!({"timeStep": 0.01});
    let document = model.to_string();
    let engine = Engine::default();
    let strict = microsimulator::validate(&document).unwrap();
    assert!(strict.contains("outside the current proof"));
    if std::env::var("MICROSIMULATOR_EXPERIMENTAL_CELL_ADHESION").as_deref() == Ok("1") {
        assert_eq!(Engine::validate(&document).unwrap(), "[]");
        engine.open(&document).unwrap();
        engine.step(2).unwrap();
        model["spec"]["strains"][0]["expression"][0]["value"] = json!(-1);
        let invalid = model.to_string();
        assert_ne!(Engine::validate(&invalid).unwrap(), "[]");
        assert!(engine.open(&invalid).is_err());
    } else {
        assert_eq!(Engine::validate(&document).unwrap(), strict);
        assert!(engine.open(&document).is_err());
    }
}

#[test]
fn eps_requires_its_own_cpu_session_opt_in() {
    let mut model: Value = serde_json::from_str(&fixture("chamber.model.json")).unwrap();
    model["spec"]["numerics"] = json!({"timeStep": 0.01});
    model["spec"]["environment"]["media"][0]["coating"] = json!({
        "density": 1, "halfDensity": 0.05,
        "adsorption": { "bindingRate": 0.1, "releaseRate": 0.5, "saturationDensity": 0.5 }
    });
    let document = model.to_string();
    let engine = Engine::default();
    let strict = microsimulator::validate(&document).unwrap();
    assert!(strict.contains("EPS is outside the current proof"));
    if std::env::var("MICROSIMULATOR_EXPERIMENTAL_EPS").as_deref() == Ok("1") {
        assert_eq!(Engine::validate(&document).unwrap(), "[]");
        let opened = engine.open(&document).unwrap();
        assert!(opened.run_document.contains("coating"));
        engine.step(2).unwrap();
        let message = engine.frame(false).unwrap();
        let length = u32::from_le_bytes(message[..4].try_into().unwrap()) as usize;
        let header: Value = serde_json::from_slice(&message[4..4 + length]).unwrap();
        assert_eq!(header["scene"]["matrix"][0]["signal"], 0);
        assert!(header["scene"]["matrix"][0]["mobile_amount"].is_number());
        model["spec"]["environment"]["media"][0]["coating"]["density"] = json!(0);
        let invalid = model.to_string();
        assert_ne!(Engine::validate(&invalid).unwrap(), "[]");
        assert!(engine.open(&invalid).is_err());
    } else {
        assert_eq!(Engine::validate(&document).unwrap(), strict);
        assert!(engine.open(&document).is_err());
    }
}
