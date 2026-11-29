# MicroSimulator desktop app

The app opens a `Model` or `Run` document, runs it on the engine linked into the app, and shows the colony as it grows. It needs no Python and no server.

It has two places, named for the two kinds of document in [`spec/`](../spec/README.md):

- **Model** shows what the open model states.
- **Run** plays a run of it on the stage. A panel beside the stage holds the run's settings (time step, stop rule, seed, backend), what the stage shows, and the values of the cell a person clicks. Space plays and pauses.

## Run it

The app needs Node.js 24, [pnpm](https://pnpm.io/), Rust, CMake 3.25 or newer, and a C++23 compiler. On Linux, a Tauri window also needs WebKitGTK; see Tauri's [prerequisites](https://tauri.app/start/prerequisites/).

```console
pnpm install
pnpm desktop:dev
```

The first start builds the engine and the app's Rust side, which takes a few minutes.

To build the app as a bundle to install:

```console
pnpm desktop:build
```

## How it is built

| Part             | Where               | What it does                                                                                                       |
| ---------------- | ------------------- | ------------------------------------------------------------------------------------------------------------------ |
| Window           | `src/`              | React and Tailwind. Holds the open document and draws the two places.                                              |
| Design kit       | `src/ui/`           | Every control, token and theme the window is drawn with. See its [README](src/ui/README.md).                       |
| Stage            | `src/run/Stage.tsx` | Mounts the renderer of [`viewer/`](../viewer), which draws the cells, the device's walls, and a slice of a signal. |
| Engine interface | `src/engine/`       | What the window asks of an engine: validate, open, load, step, frame, reset, save.                                 |
| Shell            | `src-tauri/`        | Tauri. Holds one session of the [`microsimulator` crate](../rust/README.md) and answers the window's commands.     |

Documents are read, normalized, and checked in the window by the [TypeScript model API](../typescript/README.md).

While a run plays, the window asks for a batch of steps and then a frame, again and again. A slow model therefore slows the frames and never queues work. A frame crosses from the shell as one binary message: the header's length, the header, and the signal levels it announces, which the viewer's `parseLiveMessage` reads.

### Without an engine

`pnpm --filter @microsimulator/desktop dev` serves the window alone, for a browser. No engine is linked there, so a stand-in draws a colony by a fixed rule and the window says so. The stand-in shows the interface at work and computes no model. The tests use it too.

## Develop

```console
pnpm --filter @microsimulator/desktop format:check
pnpm --filter @microsimulator/desktop check
pnpm --filter @microsimulator/desktop test
cargo clippy --package microsimulator-desktop --all-targets -- -D warnings
cargo test --package microsimulator-desktop
```
