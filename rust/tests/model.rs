//! The builders against the fixtures of the specification, and against the
//! engine that runs what they state.

use std::fs;
use std::path::PathBuf;
use std::thread;
use std::time::Duration;

use microsimulator::documents::{Model, Run};
use microsimulator::model::*;
use microsimulator::{ErrorKind, StopReason, normalize, validate};

fn examples() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../spec/v1alpha1/examples")
}

fn scratch(name: &str) -> PathBuf {
    let path = PathBuf::from(env!("CARGO_TARGET_TMPDIR")).join(name);
    let _ = fs::remove_dir_all(&path);
    path
}

fn text(document: &impl serde::Serialize) -> String {
    serde_json::to_string(document).expect("a document written as JSON")
}

#[test]
fn every_fixture_is_read_and_written_as_the_document_it_is() {
    let mut read = 0;
    for entry in fs::read_dir(examples()).unwrap() {
        let path = entry.unwrap().path();
        let name = path.file_name().unwrap().to_str().unwrap().to_owned();
        let original = fs::read_to_string(&path).unwrap();
        let written = if name.contains(".model.") {
            text(
                &serde_json::from_str::<Model>(&original)
                    .unwrap_or_else(|error| panic!("{name}: {error}")),
            )
        } else if name.contains(".run.") {
            text(
                &serde_json::from_str::<Run>(&original)
                    .unwrap_or_else(|error| panic!("{name}: {error}")),
            )
        } else {
            continue;
        };
        assert_eq!(
            normalize(&written).unwrap(),
            normalize(&original).unwrap(),
            "{name}"
        );
        read += 1;
    }
    assert!(read > 30);

    // A member the specification does not hold is refused.
    assert!(serde_json::from_str::<Model>(
        r#"{"apiVersion":"microsimulator.org/v1alpha1","kind":"Model","metadata":{"name":"m"},"spec":{"strain":[]}}"#
    )
    .is_err());
    assert!(
        serde_json::from_str::<Model>(
            r#"{"apiVersion":"microsimulator.org/v1alpha1","kind":"Run","metadata":{"name":"m"}}"#
        )
        .is_err()
    );
}

#[test]
fn expressions_are_written_with_operators_and_methods() {
    let repressor = species("repressor");
    let rate = 4.0 / (4.0 + &repressor * &repressor);
    assert_eq!(
        text(rate.document()),
        r#"{"op":"Divide","args":[4.0,{"op":"Add","args":[4.0,{"op":"Multiply","args":[{"species":"repressor"},{"species":"repressor"}]}]}]}"#
    );
    let nutrient = signal("nutrient");
    assert_eq!(
        text((-&nutrient - 1).document()),
        r#"{"op":"Subtract","args":[{"op":"Negate","args":[{"signal":"nutrient"}]},1.0]}"#
    );
    assert_eq!(
        text(
            cell::length()
                .at_most(3.0)
                .and(property("n").not())
                .document()
        ),
        concat!(
            r#"{"op":"Select","args":[{"op":"LessEqual","args":[{"cell":"Length"},3.0]},"#,
            r#"{"op":"Select","args":[{"op":"Select","args":[{"property":"n"},0.0,1.0]},1.0,0.0]},0.0]}"#
        )
    );
    assert_eq!(abs(cell::y()), max(cell::y(), -cell::y()));
    assert_eq!(nutrient.name(), "nutrient");
}

#[test]
fn a_run_document_holds_the_model_inline() {
    let cell = strain("cell").grows(0.5);
    let builder = model("My Colony!")
        .inoculate(&cell, [Founder::default()])
        .stepping_by(0.05);
    assert_eq!(
        builder.document().metadata.name.as_deref(),
        Some("my-colony")
    );

    let options = RunOptions::default()
        .name("colony-seed-7")
        .seed(u64::MAX)
        .steps(10)
        .cell_count(64)
        .backend(microsimulator::Backend::Cpu)
        .checkpoint_every(5)
        .reserved_capacity(128);
    let run = builder.run_document(&options);
    assert_eq!(run.metadata.name.as_deref(), Some("colony-seed-7"));
    assert_eq!(run.spec.seed.as_deref(), Some("18446744073709551615"));
    let inline = &run.spec.model;
    assert_eq!(
        inline.metadata.as_ref().unwrap().name.as_deref(),
        Some("my-colony")
    );
    assert_eq!(inline.spec, builder.document().spec);
    assert_eq!(validate(&text(&run)).unwrap(), "[]");
    assert_eq!(
        builder
            .run_document(&RunOptions::default())
            .metadata
            .name
            .as_deref(),
        Some("my-colony")
    );
    assert_eq!(
        model("???").document().metadata.name.as_deref(),
        Some("model")
    );
    assert_eq!(resource_name_from("  E. coli -- K12 "), "e-coli-k12");
    // A part of a resource name has at most 63 characters.
    assert_eq!(
        resource_name_from(&format!("{} colony", "a".repeat(62))),
        "a".repeat(62)
    );
}

#[test]
fn the_engine_says_what_a_builder_cannot_run() {
    // The builders check nothing: a strain with no name is stated, and found.
    let nameless = model("m").inoculate(&strain(""), []);
    let issues = validate(&text(&nameless.document())).unwrap();
    assert!(issues.contains("$.spec.strains[0].name"), "{issues}");
    let error = nameless
        .run(&RunOptions::default().time_step(0.1).steps(1))
        .unwrap_err();
    assert_ne!(error.kind(), ErrorKind::Internal);

    // A model with no time step, in a run that states none, is not run.
    let cell = strain("cell").grows(0.5);
    let colony = model("colony").inoculate(&cell, [Founder::default()]);
    assert_eq!(
        colony
            .run(&RunOptions::default().steps(1))
            .unwrap_err()
            .kind(),
        ErrorKind::InvalidDocument
    );
    // Nor is a run with no step count.
    assert_eq!(
        colony
            .run(&RunOptions::default().time_step(0.1))
            .unwrap_err()
            .kind(),
        ErrorKind::InvalidDocument
    );
}

#[test]
fn a_model_is_run_to_its_end() {
    let directory = scratch("model-run");
    let output = directory.join("colony.json");
    let options = RunOptions::default()
        .seed(42)
        .time_step(0.02)
        .steps(100)
        .checkpoint_every(50)
        .backend(microsimulator::Backend::Cpu)
        .output(output.to_str().unwrap());
    let cell = strain("cell").grows(0.5).divides_at(uniform(3.2, 3.8));
    let colony = model("colony").inoculate(&cell, [Founder::default().length(3.0)]);
    let report = colony.run(&options).expect("a run");
    assert_eq!(report.completed_steps, 100);
    assert_eq!(report.stop_reason, StopReason::StepLimit);
    assert!((report.time - 2.0).abs() < 1.0e-4);
    assert!(report.cell_count > 1);
    assert_eq!(report.output.as_deref(), Some(output.as_path()));
    assert_eq!(
        report.periodic_checkpoints,
        [
            directory.join("colony.step-00000050.json"),
            directory.join("colony.step-00000100.json")
        ]
    );
    assert!(output.is_file());

    // Its checkpoints are not replaced unless that is asked for.
    assert_eq!(colony.run(&options).unwrap_err().kind(), ErrorKind::Io);
    let again = colony
        .run(&options.clone().overwrite(true))
        .expect("a run written over the first");
    assert_eq!(again, report);

    // A run with no output writes nothing, and its cell count ends it.
    let counted = colony
        .run(
            &RunOptions::default()
                .time_step(0.02)
                .steps(10_000)
                .cell_count(4),
        )
        .unwrap();
    assert_eq!(counted.stop_reason, StopReason::CellCount);
    assert!(counted.cell_count >= 4 && counted.completed_steps < 10_000);
    assert_eq!(counted.output, None);
    assert!(counted.periodic_checkpoints.is_empty());
}

#[test]
fn an_interrupter_ends_a_run_from_another_thread() {
    let cell = strain("cell").grows(0.5).divides_at(uniform(3.2, 3.8));
    let colony = model("colony")
        .inoculate(&cell, [Founder::default()])
        .without_mechanics();
    let options = RunOptions::default()
        .time_step(0.001)
        .steps(1 << 40)
        .cell_count(1 << 40);
    let mut session = colony.session(&options).expect("a session");

    // With no run in progress, an interrupt ends the next one.
    let interrupter = session.interrupter();
    interrupter.interrupt();
    let ended = session.run(false).unwrap();
    assert_eq!(
        (ended.completed_steps, ended.stop_reason),
        (0, StopReason::Interrupted)
    );

    let stop = thread::spawn(move || {
        thread::sleep(Duration::from_millis(20));
        interrupter.interrupt();
        interrupter
    });
    let report = session.run(false).unwrap();
    assert_eq!(report.stop_reason, StopReason::Interrupted);
    assert_eq!(session.state().completed_steps, report.completed_steps);

    // An interrupter may outlive its session.
    let interrupter = stop.join().unwrap();
    drop(session);
    interrupter.interrupt();
}
