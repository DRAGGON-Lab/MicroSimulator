//! The programs of `tests/source`, which the model API for TypeScript writes
//! from models. Each Rust program is compiled into this test and run, and the
//! model it states is held to the model it was written from.

use std::fs;
use std::path::PathBuf;

use microsimulator::model::ModelBuilder;
use microsimulator::normalize;
use serde_json::Value;

// The programs are held as they were written, so that they stay the text the
// models give.
#[rustfmt::skip]
#[path = "../../tests/source/biopixel.rs"]
mod biopixel;

#[rustfmt::skip]
#[path = "../../tests/source/cell_adhesion.rs"]
mod cell_adhesion;
#[rustfmt::skip]
#[path = "../../tests/source/chamber.rs"]
mod chamber;
#[rustfmt::skip]
#[path = "../../tests/source/colony.rs"]
mod colony;
#[rustfmt::skip]
#[path = "../../tests/source/everything.rs"]
mod everything;
#[rustfmt::skip]
#[path = "../../tests/source/example_microfluidic_trap.rs"]
mod example_microfluidic_trap;
#[rustfmt::skip]
#[path = "../../tests/source/layout.rs"]
mod layout;
#[rustfmt::skip]
#[path = "../../tests/source/tutorial_conjugation.rs"]
mod tutorial_conjugation;
#[rustfmt::skip]
#[path = "../../tests/source/tutorial_danino_clock.rs"]
mod tutorial_danino_clock;
#[rustfmt::skip]
#[path = "../../tests/source/tutorial_pillar_channel.rs"]
mod tutorial_pillar_channel;
#[rustfmt::skip]
#[path = "../../tests/source/tutorial_plasmid_segregation.rs"]
mod tutorial_plasmid_segregation;
#[rustfmt::skip]
#[path = "../../tests/source/tutorial_signaling.rs"]
mod tutorial_signaling;

/// A program's name and the function it states.
type Program = (&'static str, fn() -> ModelBuilder);

/// A document's numbers as the single-precision values the engine holds.
fn single(value: &mut Value) {
    match value {
        Value::Number(number) => {
            let held = number.as_f64().expect("a number") as f32;
            *value = Value::from(f64::from(held));
        }
        Value::Array(items) => items.iter_mut().for_each(single),
        Value::Object(members) => members.values_mut().for_each(single),
        _ => {}
    }
}

/// What a builder states of a model: its normalized spec, without its
/// extensions.
fn stated(document: &str) -> Value {
    let mut whole: Value = serde_json::from_str(&normalize(document).expect("a document")).unwrap();
    let mut spec = whole["spec"].take();
    let members = spec.as_object_mut().expect("a spec");
    members.remove("extensions");
    members.remove("extensionsRequired");
    single(&mut spec);
    spec
}

fn expected(name: &str) -> String {
    let root = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("..");
    let own = root.join(format!("tests/source/{name}.model.json"));
    let path = if own.exists() {
        own
    } else {
        root.join(format!(
            "spec/v1alpha1/examples/{}.model.json",
            name.replace('_', "-")
        ))
    };
    fs::read_to_string(&path).unwrap_or_else(|error| panic!("{}: {error}", path.display()))
}

#[test]
fn a_program_states_the_model_it_was_written_from() {
    let programs: [Program; 12] = [
        ("biopixel", biopixel::build),
        ("cell_adhesion", cell_adhesion::build),
        ("chamber", chamber::build),
        ("colony", colony::build),
        ("everything", everything::build),
        (
            "example_microfluidic_trap",
            example_microfluidic_trap::build,
        ),
        ("layout", layout::build),
        ("tutorial_conjugation", tutorial_conjugation::build),
        ("tutorial_danino_clock", tutorial_danino_clock::build),
        ("tutorial_pillar_channel", tutorial_pillar_channel::build),
        (
            "tutorial_plasmid_segregation",
            tutorial_plasmid_segregation::build,
        ),
        ("tutorial_signaling", tutorial_signaling::build),
    ];
    for (name, build) in programs {
        let document = serde_json::to_string(&build().document()).unwrap();
        assert_eq!(stated(&document), stated(&expected(name)), "{name}");
    }
}
