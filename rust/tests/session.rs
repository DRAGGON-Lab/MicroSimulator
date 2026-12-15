//! Sessions made from the fixtures of the specification.

use std::fs;
use std::path::PathBuf;

use microsimulator::{
    Backend, ErrorKind, FrameOptions, Session, SessionOptions, StopReason, normalize, validate,
    version,
};
use serde_json::Value;

fn fixture(directory: &str, name: &str) -> String {
    let path = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("../spec/v1alpha1")
        .join(directory)
        .join(name);
    fs::read_to_string(&path).unwrap_or_else(|error| panic!("{}: {error}", path.display()))
}

fn scratch(name: &str) -> PathBuf {
    let path = PathBuf::from(env!("CARGO_TARGET_TMPDIR")).join(name);
    let _ = fs::remove_file(&path);
    path
}

fn on_cpu() -> SessionOptions {
    SessionOptions {
        backend: Some(Backend::Cpu),
        time_step: None,
    }
}

/// The scene of a frame, which says nothing of the session's revision.
fn scene(session: &Session) -> Value {
    let frame = session.frame(FrameOptions::default()).expect("a frame");
    let header: Value = serde_json::from_str(&frame.header).expect("a header that is JSON");
    header["scene"].clone()
}

#[test]
fn the_engine_states_its_version_and_backends() {
    assert!(!version().is_empty());
    assert!(Backend::Cpu.is_available());
    assert!(Backend::Cpu.device_count() >= 1);
}

#[test]
fn a_growth_frame_adds_one_pair_of_measurements_per_cell() {
    let mut session = Session::create(&fixture("examples", "colony.run.json"), &on_cpu()).unwrap();
    session.step(40).unwrap();
    let frame = session.frame_with_growth(FrameOptions::default()).unwrap();
    let header: Value = serde_json::from_str(&frame.header).unwrap();
    let count = session.state().cell_count as usize;
    for key in ["loaded_rates", "axial_loads"] {
        assert_eq!(header["growth"][key].as_array().unwrap().len(), count);
    }
    assert_eq!(header["scene"], scene(&session));
}

#[test]
fn a_run_steps_and_reports_where_it_stands() {
    // The run names a time step of 0.025 and stops at 400 steps or 64 cells.
    let mut session =
        Session::create(&fixture("examples", "colony.run.json"), &on_cpu()).expect("a session");
    let state = session.state();
    assert_eq!(
        (state.completed_steps, state.revision, state.cell_count),
        (0, 0, 1)
    );
    assert_eq!(state.time_step, 0.025);
    assert!(!state.stop_reached);

    session.step(40).expect("forty steps");
    let state = session.state();
    assert_eq!((state.completed_steps, state.revision), (40, 1));
    assert!((state.time - 1.0).abs() < 1.0e-5);

    session.step(360).expect("the rest of the run");
    assert!(session.state().stop_reached);
    assert!(session.state().cell_count > 1);

    session.reset().expect("a reset");
    let state = session.state();
    assert_eq!(
        (state.completed_steps, state.revision, state.cell_count),
        (0, 3, 1)
    );
}

#[test]
fn a_frame_is_a_header_and_the_levels_it_announces() {
    let options = SessionOptions {
        backend: Some(Backend::Cpu),
        time_step: Some(0.1),
    };
    let mut session = Session::create(
        &fixture("examples", "example-named-channels.model.json"),
        &options,
    )
    .expect("a session");
    session.step(2).expect("two steps");

    let frame = session
        .frame(FrameOptions {
            playing: true,
            checkpoint_enabled: true,
            velocity: false,
        })
        .unwrap();
    let header: Value = serde_json::from_str(&frame.header).unwrap();
    assert_eq!(header["type"], "frame");
    assert_eq!(header["completed_steps"], 2);
    assert_eq!(header["playing"], true);
    assert_eq!(header["checkpoint_enabled"], true);
    assert_eq!(header["scene"]["format"], "microsimulator-scene");
    assert_eq!(header["scene"]["frame"]["signal_grid"], Value::Null);
    assert_eq!(header["signal_grid"]["shape"], serde_json::json!([4, 4, 1]));
    assert_eq!(
        header["signal_grid"]["labels"],
        serde_json::json!(["Nutrient", "Extracellular cue"])
    );

    // Two signals on 4 by 4 by 1 sites, as binary32.
    let levels = frame.levels.expect("levels");
    assert_eq!(levels.len(), 2 * 4 * 4 * 4);
    assert_eq!(header["signal_grid"]["levels"]["byte_length"], 128);
    assert_eq!(f32::from_le_bytes(levels[..4].try_into().unwrap()), 0.25);

    let colony = Session::create(&fixture("examples", "colony.model.json"), &on_cpu()).unwrap();
    let frame = colony.frame(FrameOptions::default()).unwrap();
    assert!(frame.levels.is_none());
    assert!(frame.header.ends_with("\"signal_grid\":null}"));
}

#[test]
fn a_saved_session_continues_to_where_an_unbroken_one_arrives() {
    let document = fixture("examples", "colony.run.json");
    let path = scratch("continued.json");
    let mut unbroken = Session::create(&document, &on_cpu()).unwrap();
    unbroken.step(40).unwrap();
    unbroken.save(&path, false).expect("a checkpoint");
    assert_eq!(
        unbroken.save(&path, false).unwrap_err().kind(),
        ErrorKind::Io
    );
    unbroken
        .save(&path, true)
        .expect("a checkpoint written over the first");

    let mut continued = Session::load(&path, &on_cpu()).expect("the checkpoint, loaded");
    assert_eq!(continued.state().completed_steps, 40);
    assert_eq!(continued.state().time_step, 0.025);
    unbroken.step(80).unwrap();
    continued.step(80).unwrap();
    assert!(unbroken.state().cell_count > 1);
    assert_eq!(scene(&unbroken), scene(&continued));

    // A reset of a loaded session returns to the checkpoint it was loaded from.
    continued.reset().unwrap();
    assert_eq!(continued.state().completed_steps, 40);
    let reloaded = Session::load(&path, &on_cpu()).unwrap();
    assert_eq!(scene(&continued), scene(&reloaded));
}

#[test]
fn a_session_states_the_run_it_is() {
    let options = SessionOptions {
        backend: Some(Backend::Cpu),
        time_step: Some(0.5),
    };
    let session = Session::create(&fixture("examples", "colony.model.json"), &options).unwrap();
    let run: Value = serde_json::from_str(&session.run_document().unwrap()).unwrap();
    assert_eq!(run["kind"], "Run");
    assert_eq!(run["metadata"]["name"], "colony");
    assert_eq!(run["spec"]["backend"]["type"], "CPU");
    assert_eq!(run["spec"]["timeStep"], 0.5);
    assert_eq!(run["spec"]["model"]["spec"]["strains"][0]["name"], "cell");

    // The run it states is one a session can be made of.
    let again =
        Session::create(&session.run_document().unwrap(), &SessionOptions::default()).unwrap();
    assert_eq!(again.state().time_step, 0.5);
}

#[test]
fn a_document_is_checked_without_a_session() {
    assert_eq!(
        validate(&fixture("examples", "colony.run.json")).unwrap(),
        "[]"
    );
    let issues: Value = serde_json::from_str(
        &validate(&fixture("invalid", "strain-inoculated-twice.json")).unwrap(),
    )
    .expect("issues that are JSON");
    assert_eq!(issues[0]["path"], "$.spec.strains[1].name");
    assert!(issues[0]["message"].as_str().unwrap().contains("cell"));
    assert_eq!(
        validate("not json").unwrap_err().kind(),
        ErrorKind::InvalidDocument
    );
}

#[test]
fn a_failure_says_what_kind_it_is() {
    let colony = fixture("examples", "colony.run.json");
    let kind = |result: microsimulator::Result<Session>| result.err().map(|error| error.kind());
    let stepped = SessionOptions {
        backend: Some(Backend::Cpu),
        time_step: Some(0.1),
    };

    assert_eq!(
        kind(Session::create("{", &on_cpu())),
        Some(ErrorKind::InvalidDocument)
    );
    assert_eq!(
        kind(Session::create(
            &fixture("invalid", "unknown-device.json"),
            &on_cpu()
        )),
        Some(ErrorKind::InvalidDocument)
    );
    assert_eq!(
        kind(Session::create(
            &fixture("invalid", "rule-reads-uncarried-signal.json"),
            &stepped
        )),
        Some(ErrorKind::Model)
    );
    // The model states no time step, and neither does the caller.
    assert_eq!(
        kind(Session::create(
            &fixture("examples", "example-named-channels.model.json"),
            &on_cpu()
        )),
        Some(ErrorKind::InvalidDocument)
    );
    let negative = SessionOptions {
        backend: Some(Backend::Cpu),
        time_step: Some(-1.0),
    };
    assert_eq!(
        kind(Session::create(&colony, &negative)),
        Some(ErrorKind::InvalidArgument)
    );
    assert_eq!(
        kind(Session::load(scratch("none.json"), &on_cpu())),
        Some(ErrorKind::Io)
    );

    // A session never runs on another backend in place of the one asked for.
    for backend in [
        Backend::Metal { device: 0 },
        Backend::Cuda { device: 0 },
        Backend::Metal { device: 4096 },
    ] {
        let options = SessionOptions {
            backend: Some(backend),
            time_step: None,
        };
        let made = Session::create(&colony, &options);
        if backend.is_available() {
            assert!(made.is_ok());
        } else {
            let error = made.unwrap_err();
            assert_eq!(error.kind(), ErrorKind::BackendUnavailable);
            assert!(error.message().contains("not available"));
        }
    }

    let error = Session::create(
        &fixture("invalid", "rule-reads-uncarried-signal.json"),
        &stepped,
    )
    .unwrap_err();
    assert!(error.to_string().contains(".strains[0].growth"), "{error}");
}

#[test]
fn a_session_moves_between_threads() {
    let mut session = Session::create(&fixture("examples", "colony.run.json"), &on_cpu()).unwrap();
    let state = std::thread::spawn(move || {
        session.step(5).unwrap();
        session.state()
    })
    .join()
    .unwrap();
    assert_eq!(state.completed_steps, 5);
}

#[test]
fn a_run_is_run_to_its_end() {
    // The run stops at 400 steps or 64 cells, and states an output that a
    // session on its own steps past.
    let mut document: Value =
        serde_json::from_str(&fixture("examples", "colony.run.json")).unwrap();
    document["spec"].as_object_mut().unwrap().remove("output");
    document["spec"]["checkpoint"]["every"] = 0.into();
    let mut session = Session::create(&document.to_string(), &on_cpu()).unwrap();
    session.step(100).unwrap();

    // A session that has stepped takes the steps that remain.
    let report = session.run(false).expect("a run");
    assert_eq!(report.completed_steps, 300);
    assert_eq!(report.stop_reason, StopReason::StepLimit);
    assert_eq!(report.cell_count, session.state().cell_count);
    assert_eq!(report.output, None);
    assert!(session.state().stop_reached);
    assert_eq!(session.run(false).unwrap().completed_steps, 0);

    // A model on its own states no step count to be run to.
    let mut open = Session::create(&fixture("examples", "colony.model.json"), &on_cpu()).unwrap();
    assert_eq!(
        open.run(false).unwrap_err().kind(),
        ErrorKind::InvalidDocument
    );
}

#[test]
fn a_normalized_document_has_every_default_written_out() {
    let stated = normalize(&fixture("examples", "defaults.run.json")).unwrap();
    let whole = normalize(&fixture("examples", "defaults.run.normalized.json")).unwrap();
    assert_eq!(stated, whole);
    assert!(stated.contains(r#""seed":"0""#) && !stated.contains(' '));
    assert_eq!(
        normalize("{").unwrap_err().kind(),
        ErrorKind::InvalidDocument
    );
}
