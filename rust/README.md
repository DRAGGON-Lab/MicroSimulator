# MicroSimulator for Rust

The `microsimulator` crate states and runs MicroSimulator models from Rust. It has three parts:

- **`microsimulator::model`** states a model with builders, in the verbs of the Python and C++ model API, and runs it.
- **`microsimulator::documents`** holds the `Model` and `Run` documents of the [specification](../spec/README.md) as types read and written with `serde`.
- **`Session`** is one model being run: made from a document, advanced by steps or run to its end, read as frames a viewer shows, and saved as a checkpoint.

The crate wraps the engine's [C session interface](../docs/reference/session-c-api.md) and links the engine into the program, so nothing else has to be installed or started.

## State a model and run it

```rust
use microsimulator::model::*;

let nutrient = signal("nutrient");

let ecoli = strain("E. coli")
    .grows(monod(&nutrient, 1.0, 5.0))
    .consumes(&nutrient, growth_yield(0.5))
    .divides_at(uniform(3.2, 3.8));

// A channel along y, and a trap off its side halfway along.
let device = LayoutDevice::default()
    .boxes([
        LayoutDeviceBox::default().low([0.0, 0.0, 0.0]).high([20.0, 120.0, 1.5]),
        LayoutDeviceBox::default().low([20.0, 50.0, 0.0]).high([60.0, 70.0, 1.5]),
    ])
    .size([60.0, 120.0])
    .ports([
        Port::default().side(Face::YLower).speed(20.0),
        Port::default().side(Face::YUpper),
    ]);
let chip = layout(device)
    .carrying(&nutrient, Medium::default().diffusion(40.0).inlet(10.0).initial(10.0))
    .removing_cells_where(abs(cell::y() - 60.0).greater_than(50.0));

let trap = model("trap")
    .inside(chip)
    .inoculate(&ecoli, [Founder::default().position([55.0, 60.0, 0.75]).length(3.5)])
    .mechanics(Mechanics::default().load(linear_load(200.0)));

let run = RunOptions::default().seed(42).time_step(0.02).steps(1000).output("trap.json");
let report = trap.run(&run)?;
println!("{} cells at time {}", report.cell_count, report.time);
```

`cargo run --release --example trap` runs this program.

| Call | What it gives |
| --- | --- |
| `trap.document()` | The `Model` document of what was stated. |
| `trap.run_document(&run)` | A `Run` document that holds the model inline. |
| `trap.run(&run)` | Runs the model to the end the options state, and reports where it arrived. |
| `trap.session(&run)` | A `Session` of the run at step zero, to step, show, or interrupt. |

A document holds only the members that were stated. `serde_json::to_string(&trap.run_document(&run))` is a file that `microsimulator run --definition` runs.

### Material identity and validation

A model document stores an EPS coating only on the medium carrying that signal. A strain can refer to it by name. An explicit coating on a strain's exchange or degradation rule must agree with the medium. Replacing a medium's transport settings by name keeps its coating.

Use `try_document()` or `try_run_document(&run)` when assembling models from user input. They return an error if the declarations cannot fit in one document. The original `document()` and `run_document(&run)` methods panic on conflicting coatings. `session` and `run` propagate the error.

The linked engine checks whether a document can run. `validate` lists each fault at its place in the document, and a session of a document that cannot be run is an error.

```rust
let issues = microsimulator::validate(&serde_json::to_string(&trap.document())?)?;
assert_eq!(issues, "[]");
```

### Expressions

A rule is an `Expr` over signals, species, properties, and what a cell knows about itself. Arithmetic is written with operators, and a number stands for itself on either side. Comparisons and logic are methods, because Rust's comparison operators give a `bool`.

| To write | Use |
| --- | --- |
| `a + b`, `a - b`, `a * b`, `a / b`, `-a` | the operators, on values or references |
| `a ** b` | `a.to_the(b)` or `pow(a, b)` |
| `a < b`, `a <= b`, `a > b`, `a >= b` | `a.less_than(b)`, `a.at_most(b)`, `a.greater_than(b)`, `a.at_least(b)` |
| `a == b`, `a != b` | `a.equals(b)`, `a.not_equals(b)` |
| and, or, not | `a.and(b)`, `a.or(b)`, `a.not()` |
| functions | `max`, `min`, `pow`, `exp`, `log`, `abs`, `select` |
| responses | `monod(&signal, rate, half)`, `growth_yield(volume_per_unit)` |
| what a cell knows | `cell::x()`, `cell::y()`, `cell::z()`, `cell::length()`, `cell::radius()`, `cell::growth_rate()`, `cell::kind()`, `cell::volume()`, `cell::surface_area()`, `cell::volume_change_rate()` |

```rust
let repressor = species("repressor");
let rate = 4.0 / (4.0 + &repressor * &repressor);
```

An operator takes its operands by value, so a name used twice is borrowed with `&`.

### The builders beside Python's

Each verb has the name it has in Python.

| Python | Rust |
| --- | --- |
| `ms.Signal("s")`, `ms.Species("p")`, `ms.Property("n")` | `signal("s")`, `species("p")`, `property("n")` |
| `ms.Strain("cell").grows(...)` | `strain("cell").grows(...)` |
| `ms.uniform`, `ms.normal`, `ms.noisy`, `.at_least`, `.at_most` | the same |
| `ms.Jitter.XY` | `Jitter::Xy` |
| `ms.on_contact_with`, `ms.when` | `on_contact_with`, `when` |
| `ms.Layout(boxes=..., size=...)` | `layout(LayoutDevice::default().boxes(...).size(...))` |
| `ms.Substrate()` | `substrate(SubstrateDevice::default())`, the default floor at z = 0 |
| `ms.Dish`, `ms.Chamber` | `dish`, `chamber`, each with its device |
| `ms.Medium(diffusion=1)`, `ms.pulse` | `Medium::default().diffusion(1.0)`, `pulse` |
| `ms.Founder(length=3)` | `Founder::default().length(3.0)` |
| `ms.Mechanics()`, `ms.linear_load`, `ms.exponential_load` | `Mechanics::default()`, `linear_load`, `exponential_load` |
| `ms.Model.builder("name")` | `model("name")` |
| `.build()` | `.document()` and `.run_document(&options)` |
| `model.run(steps=..., dt=..., output=...)` | `model.run(&RunOptions::default().steps(...).time_step(...).output(...))` |

Three things differ from Python:

- A daughter's turn is its own verb: `divides_at(length).with_jitter(Jitter::None)`, where Python passes it to the division verb.
- The limits of the contact solve and of the flow solve are their own verbs, `contact(...)` and `solving_flow_to(tolerance, max_iterations)`, where Python holds them in `Mechanics` and `FlowFeedback`.
- The seed, the backend, and the reserved capacity belong to the run, as they do in a `Run` document: `RunOptions::default().seed(42)`.

The tests build the programs the source generator writes for the specification's fixtures and hold each to the model it was written from.

## Documents

`microsimulator::documents` has a type for the `Model` and `Run` documents and everything inside them. The types are written from the specification's JSON Schemas when the crate is built, so they hold exactly the members the schemas do.

```rust
use microsimulator::documents::{Model, Run};

let model: Model = serde_json::from_str(&std::fs::read_to_string("trap.model.json")?)?;
let run: Run = serde_json::from_str(&std::fs::read_to_string("trap.run.json")?)?;
```

- A member that may be left out is an `Option`, and is left out of the JSON when it is `None`.
- Each type has a method for every member, which states it: `Founder::default().length(3.5)`.
- A union that a `type` member tells apart is an enum, such as `Device` and `Distribution`.
- A member the specification does not hold is an error when a document is read.

A type checks the shape of a document and not its values. `validate` finds a rate that is not finite or a name that nothing declares, and `normalize` gives a document with every default written out, as canonical JSON, so two documents that state the same thing normalize to the same text.

## Run a document

```rust
use microsimulator::{Session, SessionOptions};

let document = std::fs::read_to_string("trap.run.json")?;
let mut session = Session::create(&document, &SessionOptions::default())?;

session.step(10)?;
let state = session.state();
println!("step {} time {} cells {}", state.completed_steps, state.time, state.cell_count);

let frame = session.frame(false)?;
session.save("trap.json", false)?;
```

| Call | What it does |
| --- | --- |
| `Session::create(document, &options)` | Makes a session of the run a `Model` or a `Run` describes, at step zero. |
| `Session::load(path, &options)` | Continues the model a checkpoint file holds. |
| `session.step(steps)` | Advances the model. When a step fails, the steps before it stay taken. |
| `session.run(overwrite)` | Runs the model to the end of its run, writes the checkpoints the run states, and reports where it arrived. |
| `session.interrupter()` | A handle that ends the session's run or batch of steps from any thread. |
| `session.reset()` | Returns the model to where the session started: step zero of its run, or the checkpoint it was loaded from. |
| `session.state()` | Completed steps, model time, cell count, time step, and whether the run's stop rule holds. |
| `session.frame(velocity)` | The model's present state, as a viewer reads it. |
| `session.save(path, overwrite)` | Writes a checkpoint. |
| `session.run_document()` | The session's run as a `Run` document, with the backend and time step it uses. |
| `validate(document)` | What stops a document from being run, as a JSON array of `{"path", "message"}`. |
| `normalize(document)` | The document with every default written out, as canonical JSON. |

### Backend and time step

`SessionOptions::default()` takes the backend and the time step from the run. Either can be named instead:

```rust
use microsimulator::{Backend, SessionOptions};

let options = SessionOptions { backend: Some(Backend::Cpu), time_step: Some(0.02) };
```

A session never runs on another backend in place of the one asked for. When the backend is not on the machine, `create` fails with `ErrorKind::BackendUnavailable`; `Backend::is_available` asks first.

A model that states no time step, in a run that states none, needs one from the options.

### Frames

A frame is a [session frame](../docs/reference/frames.md#session-frames): `frame.header` is the JSON header, holding the scene, and `frame.levels` is the bytes that follow it, the signal grid's levels as little-endian binary32. The [desktop app](../desktop/README.md) reads them with `parseFrame(header, levels)`, so a program passes a frame to it unchanged.

`frame(true)` asks for the velocity field too, whose faces follow the levels when the model has a flow.

### Stopping

`state().stop_reached` says whether the run's `stop` rule holds. `step` does not enforce it: the program that drives the session decides when to stop.

`run` enforces it. It steps until the session has completed the run's `stop.steps` steps or holds its `stop.cellCount` cells, and a run with no `stop.steps` is an `InvalidDocument` error. It writes a checkpoint every `checkpoint.every` steps and one at the end, at the run's `output.path` as written, and none when the run states no output. A checkpoint that exists is an `Io` error unless `overwrite` is true.

The report holds the steps the call took, the model time and cell count reached, the paths written, and a `StopReason`: `StepLimit`, `CellCount`, or `Interrupted`.

### Threads

A session is used from one thread at a time and may be moved between threads. It is `Send` and not `Sync`. Different sessions run on different threads at once.

An `Interrupter` is the exception. It is `Send` and `Sync`, and ends the run or the batch of steps its session is taking after the step in progress. An interrupted run still writes its last checkpoint.

```rust
let mut session = trap.session(&run)?;
let interrupter = session.interrupter();
std::thread::spawn(move || {
    std::thread::sleep(std::time::Duration::from_secs(10));
    interrupter.interrupt();
});
let report = session.run(false)?;
```

### Errors

Every failure is an `Error` with a `kind()` and a message.

| Kind | Meaning |
| --- | --- |
| `InvalidDocument` | Text that is not a document of the specification, a run with no time step, or a run with no `stop.steps` given to `run`. |
| `Model` | A document that is read and cannot be built or stepped. |
| `BackendUnavailable` | The backend or device asked for is not on this machine. |
| `Io` | A file that cannot be read or written, an output that already exists, or a checkpoint that holds no model. |
| `InvalidArgument` | A value outside its range, such as a negative time step. |
| `Internal` | Anything else. |

`validate` reports each fault at its place in the document, which a failed `create` does not.

## Build

The crate's build script builds the engine in [`cpp/`](../cpp) with CMake and links it statically, and writes the document types from the schemas in [`spec/`](../spec). It needs what the engine needs: CMake 3.25 or newer and a C++23 compiler. The first build compiles the engine, which takes from seconds to a few minutes with the machine.

- The engine is built optimized whatever the profile of the crate. Set `MICROSIMULATOR_CMAKE_BUILD_TYPE=Debug` to build it for debugging.
- The Apple Metal backend is built for an Apple target.
- The NVIDIA CUDA backend is built with the `cuda` feature, which needs the CUDA Toolkit.

## Develop

```console
cargo fmt --check
cargo clippy --all-targets -- -D warnings
cargo test
```

Run these in `rust/`. The tests make sessions from the fixtures of `spec/v1alpha1`, and hold the builders and the document types to them.

`examples/trap.rs` states a model and runs it. `examples/run.rs` runs a document for a number of steps and saves a checkpoint:

```console
cargo run --example run -- trap.run.json 200 trap.json
```
