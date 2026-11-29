//! Runs a document for a number of steps and saves a checkpoint.
//!
//! ```console
//! cargo run --release --example run -- trap.run.json 200 trap.json
//! ```

use std::process::ExitCode;

use microsimulator::{Session, SessionOptions};

fn run(document: &str, steps: u64, output: &str) -> Result<(), Box<dyn std::error::Error>> {
    let text = std::fs::read_to_string(document)?;
    let mut session = Session::create(&text, &SessionOptions::default())?;
    session.step(steps)?;
    session.save(output, false)?;
    let state = session.state();
    println!(
        "wrote {output} steps={} time={} cells={}",
        state.completed_steps, state.time, state.cell_count
    );
    Ok(())
}

fn main() -> ExitCode {
    let arguments: Vec<String> = std::env::args().skip(1).collect();
    let [document, steps, output] = arguments.as_slice() else {
        eprintln!("usage: run DOCUMENT STEPS OUTPUT");
        return ExitCode::from(2);
    };
    let Ok(steps) = steps.parse() else {
        eprintln!("STEPS must be a count");
        return ExitCode::from(2);
    };
    match run(document, steps, output) {
        Ok(()) => ExitCode::SUCCESS,
        Err(error) => {
            eprintln!("{error}");
            ExitCode::FAILURE
        }
    }
}
