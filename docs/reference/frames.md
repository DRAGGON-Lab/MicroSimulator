# Scenes, session frames, and replays

The engine runs headless. Anything that draws a model receives its state as data, in one of three forms: a scene document, which is one instant as a JSON file; a session frame, which is a scene plus the signal grid as raw bytes, taken from a running model; and a replay bundle, which is a folder of scenes in order. This page defines all three for anyone writing a viewer or reading what the [desktop app](../desktop-app.md) reads.

All three are presentation data. They hold what can be seen and inspected, and no equations, solver settings, or model definition, so none of them can resume a run. That is what a [checkpoint](checkpoints.md) is for. Because the boundary is data, one viewer serves the CPU, Metal, and CUDA backends alike, and drawing takes no part in numerical conformance.

## Scene documents

A scene is UTF-8 JSON with five root members:

```json
{
  "format": "microsimulator-scene",
  "version": 3,
  "producer": { "name": "microsimulator", "version": "0.1.0" },
  "integrity": { "algorithm": "sha256", "frame": "..." },
  "frame": {}
}
```

`integrity.frame` is the SHA-256 of the frame in RFC 8785 canonical JSON, which C++ and browser readers compute alike. The digest detects corruption and does not identify a publisher. The desktop app rejects a document over 1 GiB, of another format or version, or whose digest does not match, and takes the frame of any other as the engine wrote it.

The frame holds the state itself:

| Member | Contents |
| --- | --- |
| `time` | Non-negative simulation time. |
| `backend` | The backend that produced the state: `kind`, `name`, `device`, `device_index`, and `native`. |
| `species_count` | The number of species values each cell carries. |
| `cells` | The rods, in compact slot order. |
| `constraints` | The device geometry, as four arrays. |
| `signal_grid` | The signal grid, or `null`. |
| `matrix` | Optional sparse EPS layers, one per coated signal. Omitted for ordinary models. |
| `channel_metadata` | Display names: `species` and `signals` arrays. |

Each cell records its stable `id`, its lineage `parent_id` when it has one, its `slot`, position, unit direction, cylindrical length, radius, growth rate, cell type, whether it is fixed, and its species values in channel order. Identifiers are decimal strings, because the engine's unsigned 64-bit range exceeds what a JavaScript number holds exactly. Slots and other bounded integers are JSON numbers.

`constraints` has the arrays `planes`, `spheres`, `boxes`, and `cylinders`, any of which may be empty. Every constraint carries an `id`. A plane has a `point` and a unit `inward_normal`. A sphere has a `center` and `radius`, an axis-aligned box a `center` and `half_extents`, and a z-aligned cylinder a `center`, `radius`, and `half_height`. The last three state an `allowed_region` of `"outside"` or `"inside"`. A viewer draws walls, pillars, and chambers from these and attaches no mechanics to them.

### Extracellular matrix

An experimental CPU scene can include a `matrix` array. Each entry identifies a zero-based `signal` in the existing grid. Its `mobile_amount` integrates that channel over the geometric voxel volumes. The dissolved field stays in `signal_grid`, including when levels travel separately in a live frame.

| Array | Members | Interpretation |
| --- | --- | --- |
| `coatings` | `slot`, `amount`, `thickness` | Join to the cell in this frame. Add thickness in µm to its radius, preserving cylindrical length. |
| `film` | `face`, `amount` | Only occupied wall faces, ordered by key. Divide by the product of the two tangential spacings for areal density. |
| `fragments` | `id`, `position`, `radius`, `amount`, `wall_links`, `wall_tension` | A distinct sphere with a stable decimal string ID, geometry in µm and tension in pN. A positive link count means wall attachment. |

For a site with coordinates $(x,y,z)$ the face key is $6((xY+y)Z+z)+s$. Sides 0 through 5 are lower and upper x, lower and upper y, lower and upper z. The patch centre is half a grid spacing from the site's centre along that axis, towards the wall. Include the grid origin and any halo sites when decoding the key.

Sum `mobile_amount` and the three arrays' amounts once each. Wall-bound fragments retain their own mass and never enter the film sum merely by attaching. Older scenes without this optional member still display their original signal fields. See the [five-state example](../engine/eps-validation.md).

### The signal grid

A grid records `signal_count`, a three-dimensional `shape`, `origin`, `spacing`, six boundaries, and flattened `levels`. A fixed boundary carries one value per signal, and a no-flux boundary carries none. Levels are channel-major, and within a channel `z` varies fastest, then `y`, then `x`. For shape $(X, Y, Z)$ the offset of a level is

$$
\text{signal} \cdot XYZ + x \cdot YZ + y \cdot Z + z .
$$

Every channel is present. Which channel and slice to show is the viewer's own state.

### Channel names and the channel budget

`channel_metadata.species` has exactly `species_count` entries and `channel_metadata.signals` has exactly `signal_grid.signal_count`, or none when the grid is null. An entry is a string or `null`, where null means the model gave the channel no name. Duplicate, empty, and whitespace-only names are valid and kept as written. A channel is identified by its index, never by its name, and a viewer renders names as text.

A scene presents at most 4096 species and 4096 signals, counted separately (`max_scene_channels` in C++, `MAX_SCENE_CHANNELS` in Python). Writers refuse a larger scene. The budget applies to scenes only. Simulations and checkpoints are not limited by it.

Python writes a model's scene with `dumps_scene` and `save_scene`, and C++ with `microsimulator/scene.hpp`. The desktop app reads scenes, of version 3 only. A program that reads one parses its JSON.

## Session frames

A session frame is the state of a running model, in the form a program draws from many times a second. `ms_session_frame` of the [C interface](session-c-api.md) and `Session::frame` of the [Rust crate](../../rust/README.md) produce one, and the desktop app reads it with `parseFrame` in `desktop/src/viewer/frame.ts`.

A frame has two parts: a header, which is JSON text, and the bytes that follow it.

```json
{
  "revision": 4,
  "completed_steps": 12,
  "biomass": 312.5,
  "growth": null,
  "scene": {
    "time": 0.24,
    "signal_grid": {
      "signal_count": 2,
      "shape": [64, 48, 3],
      "origin": [0.0, 0.0, 0.0],
      "spacing": [1.0, 1.0, 1.0],
      "boundaries": {}
    }
  },
  "velocity": true
}
```

| Member | Meaning |
| --- | --- |
| `revision` | A count that changes each time the session steps or is reset. |
| `completed_steps` | The steps the run has taken. |
| `biomass` | Total biomass volume (µm³), computed from the cells' lengths at rest. |
| `growth` | `axial_loads` (pN) and `loaded_rates` (per model time unit), two arrays with one finite number per cell in slot order, from the last accepted contact substep. Null until a mechanical step has completed. |
| `scene` | The `frame` of a scene document, whole except that its `signal_grid` leaves out `levels`. The example shows two of its members. |
| `velocity` | Whether the velocity field follows the levels. |

The levels are the bytes that follow the header: one little-endian IEEE 754 binary32 per signal and site of the scene's grid, in a scene file's order. They are the engine's own values, so a level reads the same as in a scene file. A reader checks their count against the grid. A frame whose `signal_grid` is null has no bytes.

Levels travel as bytes because they are most of a frame. A grid of a quarter of a million sites and four signals is 3 MB as binary32 and about 13 MB as decimal text. A frame carries no digest, since it passes between parts of one program and is not kept.

A program may also ask for the velocity field. When the model has a flow, `velocity` is then true, and the x, y, and z face arrays follow the levels in turn, of shapes $(X{+}1, Y, Z)$, $(X, Y{+}1, Z)$, and $(X, Y, Z{+}1)$, each with `z` varying fastest. Cells, levels, and velocities come from one capture of the model.

The desktop app's shell passes a frame to its window as one message: the header's length as a little-endian unsigned 32-bit integer, the header, and then the bytes.

## Replay bundles

A replay bundle is a recording: a directory holding `manifest.json` and one scene file per frame. `microsimulator export-replay CHECKPOINT... --output DIRECTORY` writes one from checkpoints in the order given. The exporter reads the checkpoints on the CPU, runs no model file, takes no steps, and does not need the GPU the run used. The desktop app opens the folder and moves through it frame by frame.

The manifest has exactly the members `format` (`microsimulator-replay`), `version` (`1`), `integrity`, and `recording`. `integrity.recording` is the SHA-256 of the recording in RFC 8785 canonical JSON. The recording holds `export_backend`, the identity of the CPU that read the checkpoints, and `frames`, a nonempty array with one entry per frame:

| Member | Meaning |
| --- | --- |
| `ordinal` | The entry's zero-based index in the array. |
| `time` | The recorded simulation time, finite and non-negative. |
| `file` | A relative path to a `.scene.json` document. |
| `bytes` | The exact byte length of that file. |
| `sha256` | The SHA-256 of the file's exact bytes. |
| `checkpoint_sha256` | The SHA-256 of the checkpoint the frame came from. |
| `source_backend` | The backend recorded by that checkpoint's producer. |

The order of entries is the order of the recording. The exporter never sorts, interpolates, merges, or drops frames. Times do not decrease, and two frames may share a time. Cell identifiers are only comparable across frames when the checkpoints come from one run, which the exporter cannot verify.

A `file` path uses ASCII letters, digits, underscores, hyphens, and dots, in nonempty segments that do not start with a dot. Absolute paths, dot segments, backslashes, URI schemes, and percent escapes are rejected, and no two entries name the same file. A reader resolves paths inside the bundle folder only.

Readers verify the recording digest, the schema, the ordinals, the times, and the paths before opening any frame. When a frame is opened, they check its size and digest, read it as a scene, and require its time and backend to match the entry. Each scene's `backend` describes the run that produced it, so a viewer shows the simulation's device and not the exporter's CPU.

A manifest is limited to 16 MiB and 100,000 entries, and each scene to the scene format's 1 GiB. The exporter requires a destination that does not exist. It builds the bundle in a temporary sibling and publishes it only after every frame validates. A failure names the frame's ordinal and its checkpoint, removes the partial export, and leaves the checkpoints untouched. The exporter is `microsimulator::export_replay` in `microsimulator/replay.hpp`, which Python exposes as `microsimulator.replay.export_replay`.

The desktop app plays every recorded frame, at up to 120 frames per second, and slows down when frames load slowly. It never skips or interpolates. A cell selected in one frame stays selected by its stable identifier in the next.
