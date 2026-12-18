# MicroSimulator desktop app

The app opens a `Model` or `Run` document, runs it on the engine linked into the app, and shows the colony as it grows. It needs no Python and no server.

![The app's welcome screen: how to begin on the left, and the library of models on the right](../docs/assets/desktop-app.png)

It has two places, named for the two kinds of document in [`spec/`](../spec/README.md):

- **Model** is the composer. An outline on the left lists the model's parts: what it says about itself, each strain, the environment, the mechanics, and the numerics. The part that is open is a form beside it.
- **Run** plays a run of the model on the stage. A panel beside the stage holds the run's settings (time step, stop rule, seed, backend), what the stage shows, and the values of the cell a person clicks. Space plays and pauses.

The stage draws cells colored by strain, growth rate, the level of one species, or several species blended; a slice of one signal or of several; the flow over the slice as its disturbance since the run began, streamlines, or a vector field; and the device's walls. A color range follows the values on show or is fixed so that colors mean the same from frame to frame. The stage takes the window's theme: a cell's color is the same in the light theme and the dark, and the ground, the device and the flow's inks change to suit it.

The app also opens what a run saved, with no model open: a scene file, or the folder of a recording that `microsimulator export-replay` wrote, to move through frame by frame.

The welcome screen holds a library of models to begin from. They are the fixtures of the [specification](../spec/README.md#fixtures) that hold the models of the programs under [`examples`](../examples), in each of the scenarios a program has.

## Composing a model

A field shows what the document states. Where the document states nothing, the field is empty and its placeholder is the value the specification gives the member, so a document stays as short as its author made it. Clearing a field states nothing again.

A strain, signal, species, or property is renamed everywhere at once: where it is declared, in every formula that reads it, and in every reference to it. A strain is renamed on its own page, and the rest under Names.

Every edit can be undone, and what stops a model from running is shown at the field at fault, or at the top of the page when no one field is at fault. A run on the stage keeps showing the model as it was when the run began, and says so, until it is started again.

### Formulas

A rule, such as a strain's growth, is written as a formula and kept in the document as an expression tree.

```text
nutrient / (5 + nutrient)
25 * (0.02 + 8 * max(AHL, 0) ^ 3) - 30 * LuxI
cell.length >= 4 and not species("Green reporter") > 2
```

| Written                                                                                                                                                | Meaning                                                                                                                                                 |
| ------------------------------------------------------------------------------------------------------------------------------------------------------ | ------------------------------------------------------------------------------------------------------------------------------------------------------- |
| `2`, `0.5`, `1e-3`                                                                                                                                     | A number.                                                                                                                                               |
| `nutrient`, `"Green reporter"`                                                                                                                         | The signal, species, or property of that name. A name with a space, or one that is also a word of the formula language, is written in quotes.           |
| `signal(x)`, `species(x)`, `property(x)`                                                                                                               | The same, saying which. This is how a species or property the model does not yet hold is first written, and how a name two of them share is told apart. |
| `cell.x`, `cell.y`, `cell.z`, `cell.length`, `cell.radius`, `cell.growthRate`, `cell.type`, `cell.volume`, `cell.surfaceArea`, `cell.volumeChangeRate` | What a cell knows about itself.                                                                                                                         |
| `+`, `-`, `*`, `/`, `^`                                                                                                                                | Arithmetic. `^` binds tightest and groups from the right; a leading `-` binds next.                                                                     |
| `<`, `<=`, `>`, `>=`, `==`, `!=`                                                                                                                       | A comparison, which is 1 where it holds and 0 elsewhere.                                                                                                |
| `and`, `or`, `not`                                                                                                                                     | Logic over values that hold where they are not zero.                                                                                                    |
| `max(a, b)`, `min(a, b)`, `pow(a, b)`, `exp(a)`, `log(a)`, `abs(a)`, `select(c, a, b)`                                                                 | Functions. `select` is `a` where `c` is not zero and `b` elsewhere.                                                                                     |

A formula is read into exactly the tree the Python and C++ builders make for the same expression, and every tree is written back as a formula that reads as the same tree. The grammar is in [`src/formula/formula.ts`](src/formula/formula.ts). It belongs to the app: the specification states expressions as trees only.

## The model as code

The **Code** tab shows the open model as the program that states it, in Python, C++, Rust, or TypeScript. The program is a function `build` of builder calls, the same in each language but for how the language writes them. In Python it is a model file that `microsimulator run --model` runs.

The code is the model, so it follows every edit made in the forms, and editing it edits the model:

- What is typed is read as it is typed. While it reads as a model, <kbd>⌘</kbd><kbd>↵</kbd> or leaving the text makes it the model, as one edit that can be undone. <kbd>Esc</kbd> or **Revert** puts the model's own text back.
- Text that does not read as a model is kept and changes nothing. The line under the code says what is wrong and where, the text at fault is underlined, and clicking the message selects it.
- Another language is shown once the text reads as a model or is reverted.

What is read is the builder calls: bindings, verbs, records such as a founder or a medium, and expressions. A loop, a function of the program's own, or another library is an error at the place it stands. The names a program binds are its own, so they may be changed freely.

A model may hold what no builder verb states, such as an extension. The tab then says so, leaves that part out of the code, and keeps it in the model when the code is edited.

The [TypeScript model API](../typescript/README.md#a-model-as-source-text) writes and reads the code, and its tests run what it writes in each language.

## Run it

The app needs Node.js 24, [pnpm](https://pnpm.io/), Rust, CMake 3.25 or newer, and a C++23 compiler. On Linux, a Tauri window also needs WebKitGTK; see Tauri's [prerequisites](https://tauri.app/start/prerequisites/).

```console
pnpm install
pnpm tauri dev
```

The first start builds the engine and the app's Rust side, which takes a few minutes.

To build the app as a bundle to install:

```console
pnpm desktop:build
```

## How it is built

| Part             | Where               | What it does                                                                                                         |
| ---------------- | ------------------- | -------------------------------------------------------------------------------------------------------------------- |
| Window           | `src/`              | React and Tailwind. Holds the open document and draws the two places.                                                |
| Design kit       | [`../ui/`](../ui)   | Every control, token and theme the window is drawn with, shared with the website. See its [README](../ui/README.md). |
| Stage            | `src/run/Stage.tsx` | Mounts the renderer in `src/viewer/`, which draws the cells, the device's walls, and a slice of a signal.            |
| Engine interface | `src/engine/`       | What the window asks of an engine: validate, open, load, step, frame, reset, save.                                   |
| Shell            | `src-tauri/`        | Tauri. Holds one session of the [`microsimulator` crate](../rust/README.md) and answers the window's commands.       |

Documents are read, normalized, and checked in the window by the [TypeScript model API](../typescript/README.md).

While a run plays, the window asks for a batch of steps and then a frame, again and again. A slow model therefore slows the frames and never queues work. A frame crosses from the shell as one binary message: the header's length, the header, and the signal levels it announces, which `parseFrame` in `src/viewer/frame.ts` reads. [Session frames](../docs/reference/frames.md#session-frames) describes it.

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
