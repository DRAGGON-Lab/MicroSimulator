# The desktop app

The desktop app composes a model, runs it, and shows the colony as it grows. The engine is linked into the app, so it needs no Python and no server. It reads and writes the same [Model and Run documents](reference/model-documents.md) and [checkpoints](reference/checkpoints.md) as the command line, and a run started in one can be continued in the other.

For experimental CPU runs, the [EPS trap walkthrough](engine/eps-validation.md) shows how to inspect dissolved polymer, coatings, wall film and fragments.

## Start it

The app is built from the repository. It needs Node.js 24, [pnpm](https://pnpm.io/), Rust, CMake, and a C++23 compiler.

```console
pnpm install
pnpm tauri dev
```

The first start builds the engine, which takes a few minutes. `pnpm desktop:build` builds an installable bundle instead.

## The welcome screen

![The welcome screen: ways to begin on the left, and the library of models on the right](assets/desktop-app.png)

The welcome screen offers three ways in. The library holds ready-made models, including the examples these pages use, and opening one is the fastest way to see something run. **Open a document** opens a Model or Run document of your own, which `microsimulator export-definition` writes from a Python model file. **Continue a checkpoint** opens a checkpoint and carries on from its state.

The app also opens what a run saved for viewing alone: a scene file, or the folder of a [replay](reference/frames.md#replay-bundles), to move through frame by frame.

## Running a model

New models start on a **Substrate**, a floor at z = 0 with open space above. To allow motion in every direction, choose **Chamber** in the environment editor and leave the walls empty.

![The microfluidic trap playing: the model's outline on the left, the stage in the middle, and the display settings on the right](assets/desktop-app-run.png)

The stage in the middle draws the model, and the bar beneath it controls the run. From left to right, its buttons return to step zero, take one step, play or pause, fill the window with the stage, and save a checkpoint. Space also plays and pauses. Pausing keeps the run where it is, and returning to step zero rebuilds the model as it began. The counters at the top left show the step, the model time, and the number of cells.

The panel on the right has two tabs. **Engine** holds the settings of the run: the seed, the time step, the backend, and the rule for stopping. **Display** decides what the stage shows:

- **Cells** can show strain, species levels or **Nominal growth rate**. After a live mechanical step, **Axial load (pN)** and **Growth under load** show the force and the resulting rate of growth in resting length during the last solver substep. The selected cell shows all three values. The two rates agree when the model specifies no load response.
- **Signal** shows a slice of a signal's concentration, across any axis and at any position.
- **Fluid flow** draws the flow over that slice as streamlines, as a vector field, or as its change since the run began, which shows where the colony has diverted the medium.
- **Device** shows or hides the walls.

**Biomass (µm³)** sums $\pi r^2 (R + 2r)$ over the cells in the displayed frame, where $r$ is the radius and $R$ is the visible cylindrical length plus elastic compression. Growth increases biomass. Compression, rebound and division alone leave it unchanged. Watch it alongside **Cells** and **Step**. If all cells reach their division threshold on the same step, the count can stay fixed during elongation and then double in one step. A coarser time step also groups nearby division times together.

A color range follows the values on show unless it is set to a fixed range. Fix it before comparing colors between two moments or two runs. Clicking a cell shows its stable ID, its parent, its geometry, its strain, its growth rate, and the species it holds.

## Composing a model

The outline on the left lists the parts of the model: what it says about itself, each strain, the names of its signals and species, the environment, the mechanics, and the numerics. Selecting a part opens it as a form.

A field shows what the document states. Where the document states nothing, the field is empty and its placeholder shows the default, so a document stays as short as its author made it. Renaming a strain, signal, species, or property renames it everywhere it is used. Every edit can be undone, and whatever stops a model from running is reported at the field at fault.

Edits do not disturb a run in progress. The stage keeps showing the model as it was when the run began, and says so, until the run is started again.

### Formulas

A rule such as a strain's growth rate is written as a formula:

```text
nutrient / (5 + nutrient)
25 * (0.02 + 8 * max(AHL, 0) ^ 3) - 30 * LuxI
cell.length >= 4 and not species("Green reporter") > 2
```

A formula names signals, species, and properties directly, with quotes around a name that contains a space. It reads a cell's own values as `cell.length`, `cell.volume`, `cell.growthRate`, and so on. Arithmetic, comparisons, `and`, `or`, `not`, and the functions `max`, `min`, `pow`, `exp`, `log`, `abs`, and `select` are available. These are the same expressions that [Write a model](writing-models.md#expressions) builds in Python, and the app stores them in the document in the same form.

The app's [README](../desktop/README.md) has the full formula grammar and describes how the app is built.
