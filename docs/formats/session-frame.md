# Session frames

A frame is a model's state at one instant, in the form a program draws it from. A session gives one through `ms_session_frame` of the [C interface](session-c-api.md) and `Session::frame` of the [Rust crate](../../rust/README.md), and the [desktop app](../../desktop/README.md) reads it with `parseFrame` in `desktop/src/viewer/frame.ts`.

A frame has two parts: a header, which is JSON text, and the bytes the header announces.

## The header

```json
{
  "type": "frame",
  "revision": 4,
  "completed_steps": 12,
  "playing": false,
  "checkpoint_enabled": true,
  "scene": {},
  "signal_grid": {
    "signal_count": 2,
    "shape": [64, 48, 3],
    "origin": [0.0, 0.0, 0.0],
    "spacing": [1.0, 1.0, 1.0],
    "boundaries": {},
    "labels": ["Nutrient", null],
    "levels": { "encoding": "float32-le", "byte_length": 73728, "sha256": "…" }
  }
}
```

| Member | Meaning |
| --- | --- |
| `type` | Always `"frame"`. |
| `revision` | A count that changes each time the session steps or is reset. |
| `completed_steps` | The steps the run has taken. |
| `playing`, `checkpoint_enabled` | What the calling program says it is doing. The session writes them as given. |
| `scene` | A complete [scene document](scene-v3.md), with its RFC 8785 SHA-256 integrity value, whose own `signal_grid` is null and whose signal labels are empty. |
| `signal_grid` | A description of the model's signal grid, or null when the model has none. |

A reader rejects a header with any other member, and verifies the scene as it would a scene file.

## The signal grid and its bytes

`signal_count`, `shape`, `origin`, `spacing` and `boundaries` are as a scene states them, and `labels` holds one string or null per signal. The grid's levels are not in the header. They are the bytes that follow it: `levels.byte_length` bytes of little-endian IEEE 754 binary32, one value per signal and site in the scene's order, channel-major with `z` varying fastest, then `y`, then `x`. These are the engine's own values, so a level reads the same as in a scene file. `levels.sha256` is the lowercase hexadecimal SHA-256 of those bytes. A reader checks the length against the grid and the digest against the bytes, and rejects values that are not finite, before it shows the frame. A frame whose `signal_grid` is null has no bytes.

A program may also ask for the velocity field. When the model has a flow, the header's `signal_grid` then holds `velocity_faces`, with the same `encoding`, `byte_length` and `sha256` members as `levels`, and its bytes follow the levels. The block holds the x, y and z face arrays, each with `z` varying fastest, of shapes (X+1, Y, Z), (X, Y+1, Z) and (X, Y, Z+1). Each block has its own digest. Cells, levels and velocities come from one capture.

Levels travel as bytes because they are most of a frame: a grid of a quarter of a million sites and four signals is 3 MB of binary32 and about 13 MB as decimal text, which a reader would parse, canonicalize and hash for every frame.

## In the desktop app

The app's shell answers a request for a frame with one message: the header's length as a little-endian unsigned 32-bit integer, the header, and then the bytes.

## Tests

`tests/cpp/session_frame_test.cpp` checks frames against the models they show and keeps current the frame in `desktop/tests/fixtures/session-frame.txt`, which `desktop/tests/viewer/session-frame.test.ts` reads with the app's parser. `desktop/tests/viewer/frame.test.ts` covers what the parser rejects.
