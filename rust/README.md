# MicroSimulator sessions for Rust

The `microsimulator` crate runs MicroSimulator models from Rust. A session is one model being run: it is made from a `Model` or `Run` document of the [specification](../spec/README.md), advanced by steps, read as frames a viewer shows, and saved as a checkpoint.

The crate states no model. A document is the model, written by the [TypeScript model API](../typescript/README.md), by `microsimulator export-definition`, or by hand.

It wraps the engine's [C session interface](../docs/formats/session-c-api.md) and links the engine into the program, so nothing else has to be installed or started.

## Run a document

```rust
use microsimulator::{FrameOptions, Session, SessionOptions};

let document = std::fs::read_to_string("trap.run.json")?;
let mut session = Session::create(&document, &SessionOptions::default())?;

session.step(10)?;
let state = session.state();
println!("step {} time {} cells {}", state.completed_steps, state.time, state.cell_count);

let frame = session.frame(FrameOptions::default())?;
session.save("trap.json", false)?;
```

| Call | What it does |
| --- | --- |
| `Session::create(document, &options)` | Makes a session of the one run a `Model`, a `Run`, or a `List` describes, at step zero. |
| `Session::load(path, &options)` | Continues the model a checkpoint file holds. |
| `session.step(steps)` | Advances the model. When a step fails, the steps before it stay taken. |
| `session.reset()` | Returns the model to where the session started: step zero of its run, or the checkpoint it was loaded from. |
| `session.state()` | Completed steps, model time, cell count, time step, and whether the run's stop rule holds. |
| `session.frame(options)` | The model's present state, as a viewer reads it. |
| `session.save(path, overwrite)` | Writes a checkpoint. |
| `session.run_document()` | The session's run as a `Run` document, with the backend and time step it uses. |
| `validate(document)` | What stops a document from being run, as a JSON array of `{"path", "message"}`. |

### Backend and time step

`SessionOptions::default()` takes the backend and the time step from the run. Either can be named instead:

```rust
use microsimulator::{Backend, SessionOptions};

let options = SessionOptions { backend: Some(Backend::Cpu), time_step: Some(0.02) };
```

A session never runs on another backend in place of the one asked for. When the backend is not on the machine, `create` fails with `ErrorKind::BackendUnavailable`; `Backend::is_available` asks first.

A model that states no time step, in a run that states none, needs one from the options.

### Frames

A frame is the two messages of [live viewer protocol v2](../docs/protocols/live-viewer-v2.md): `frame.header` is the JSON header, holding a scene document, and `frame.levels` is the bytes that follow it, the signal grid's levels as little-endian binary32. The viewer in [`viewer/`](../viewer) reads them with `parseLiveMessage(header, levels)`, so a program passes a frame to it unchanged.

`FrameOptions` sets the header's `playing` and `checkpoint_enabled`, which say what the program is doing and not what the model is, and asks for the velocity field.

### Stopping

`state().stop_reached` says whether the run's `stop` rule holds. `step` does not enforce it: the program that drives the session decides when to stop.

### Threads

A session is used from one thread at a time and may be moved between threads. It is `Send` and not `Sync`. Different sessions run on different threads at once.

### Errors

Every failure is an `Error` with a `kind()` and a message.

| Kind | Meaning |
| --- | --- |
| `InvalidDocument` | Text that is not a document of the specification, or a run with no time step. |
| `Model` | A document that is read and cannot be built or stepped. |
| `BackendUnavailable` | The backend or device asked for is not on this machine. |
| `Io` | A file that cannot be read or written, an output that already exists, or a checkpoint that holds no model. |
| `InvalidArgument` | A value outside its range, such as a negative time step. |
| `Internal` | Anything else. |

`validate` reports each fault at its place in the document, which a failed `create` does not.

## Build

The crate's build script builds the engine in [`cpp/`](../cpp) with CMake and links it statically. It needs what the engine needs: CMake 3.25 or newer and a C++23 compiler. The first build compiles the engine, which takes from seconds to a few minutes with the machine.

- The engine is built optimized whatever the profile of the crate. Set `MICROSIMULATOR_CMAKE_BUILD_TYPE=Debug` to build it for debugging.
- The Apple Metal backend is built for an Apple target.
- The NVIDIA CUDA backend is built with the `cuda` feature, which needs the CUDA Toolkit.

## Develop

```console
cargo fmt --check
cargo clippy --all-targets -- -D warnings
cargo test
```

Run these in `rust/`. The tests make sessions from the fixtures of `spec/v1alpha1`.

`examples/run.rs` runs a document for a number of steps and saves a checkpoint:

```console
cargo run --example run -- trap.run.json 200 trap.json
```
