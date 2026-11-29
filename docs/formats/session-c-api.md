# The session interface in C

[`microsimulator/session.h`](../../cpp/include/microsimulator/session.h) is the engine's interface for programs that run models and are not written in C++ or Python. It is C, so any language with a C foreign-function interface can call it. The [Rust crate](../../rust/README.md) is built on it.

A session is one model being run. It is made from a `Model` or `Run` [document](model-v1alpha1.md), advanced by steps, read as frames, and saved as a checkpoint. The interface has no call that states a model: the document is the model.

The interface is a wrapper over the C++ class `microsimulator::Session` in [`microsimulator/session.hpp`](../../cpp/include/microsimulator/session.hpp), which C++ programs use directly and which Python binds as `microsimulator.Session`. The class also takes provenance when it saves, and has `interrupt`, which ends a batch of steps from another thread.

The functions are part of the `microsimulator_core` library.

## Conventions

- **Status.** A function that can fail returns an `ms_status`, and `MS_OK` is zero. No function throws or aborts on bad input.
- **Errors.** A fallible function takes an `ms_bytes* error`, which may be null. For any status but `MS_OK` it receives a message.
- **Bytes.** An `ms_bytes` that a function fills belongs to the caller, who releases it with `ms_bytes_free`. Text is UTF-8 and is followed by a zero byte that `size` does not count. A function clears its outputs before it does anything else, so a zeroed or unset `ms_bytes` may always be passed to `ms_bytes_free`.
- **Options.** An options argument may be null, and a zeroed options value means the same.
- **Threads.** A session is used from one thread at a time. Different sessions may be used from different threads at once.

| Status | Meaning |
| --- | --- |
| `MS_OK` | |
| `MS_INVALID_ARGUMENT` | A null pointer where one is required, or a value outside its range. |
| `MS_INVALID_DOCUMENT` | Text that is not a document of the specification, or a run with no time step. |
| `MS_MODEL_ERROR` | A document that is read and cannot be built or stepped. |
| `MS_BACKEND_UNAVAILABLE` | The backend or device asked for is not on this machine. |
| `MS_IO_ERROR` | A file that cannot be read or written, an output that already exists, or a checkpoint that holds no model. |
| `MS_INTERNAL_ERROR` | Anything else. |

## Functions

| Function | What it does |
| --- | --- |
| `ms_version` | The library's version. |
| `ms_backend_available`, `ms_backend_device_count` | Whether a backend's device is on this machine, and how many there are. |
| `ms_validate_document` | Checks a `Model`, a `Run`, or a `List` by building each model it holds on the CPU, and gives a JSON array of `{"path", "message"}`. |
| `ms_session_create` | Makes a session of the one run a document describes, at step zero. |
| `ms_session_load` | Makes a session that continues the model a checkpoint file holds. |
| `ms_session_destroy` | Ends a session. |
| `ms_session_step` | Advances the model by a number of steps. When a step fails, the steps before it stay taken. |
| `ms_session_reset` | Returns the model to where the session started: step zero of its run, or the checkpoint it was loaded from. |
| `ms_session_get_state` | Completed steps, revision, cell count, model time, time step, and whether the run's stop rule holds. |
| `ms_session_frame` | The model's present state as a frame. |
| `ms_session_save` | Writes a checkpoint, refusing an existing file unless told to replace it. |
| `ms_session_run_document` | The session's run as a `Run` document. |

## What a session runs on

`ms_session_options` names a backend and a time step. A zeroed value takes both from the run.

A session runs on the backend its run names, or on the one its options name, and never on another in its place: an absent backend is `MS_BACKEND_UNAVAILABLE`.

The time step is the options' when positive, otherwise the run's `timeStep`, otherwise the model's `numerics.timeStep`. With none of the three, `ms_session_create` returns `MS_INVALID_DOCUMENT`. The run a session then states, in `ms_session_run_document` and in the checkpoints it saves, holds the backend and time step it uses.

`ms_session_state.stop_reached` says whether the run's `stop` rule holds. `ms_session_step` does not enforce it.

## Frames

`ms_session_frame` gives the two messages of [live viewer protocol v2](../protocols/live-viewer-v2.md), which the browser viewer reads:

- `header_json` is the frame header: `type`, `revision`, `completed_steps`, `playing`, `checkpoint_enabled`, a `scene` document whose own signal grid is null, and `signal_grid`, which describes the grid or is null when the model has none.
- `levels` is the bytes the header's `signal_grid` announces: the grid's levels as little-endian binary32, followed by the velocity faces when `ms_frame_options.velocity` asked for them and the model has a flow. It holds nothing when the model has no grid.

`ms_frame_options.playing` and `checkpoint_enabled` are written into the header as given. They say what the calling program is doing.

`revision` changes once for a batch of steps and once for a reset, so a caller can tell whether a frame it holds is still current from `ms_session_get_state` alone.

## Example

```c
#include <stdio.h>
#include <string.h>

#include "microsimulator/session.h"

int run(const char* document) {
  ms_session* session = NULL;
  ms_bytes error = {0};
  if (ms_session_create(document, strlen(document), NULL, &session, &error) != MS_OK) {
    fprintf(stderr, "%s\n", (const char*)error.data);
    ms_bytes_free(&error);
    return 1;
  }
  ms_session_step(session, 200, NULL);

  ms_bytes header = {0};
  ms_bytes levels = {0};
  ms_session_frame(session, NULL, &header, &levels, NULL);
  printf("%zu bytes of header, %zu of levels\n", header.size, levels.size);
  ms_bytes_free(&header);
  ms_bytes_free(&levels);

  ms_session_save(session, "trap.json", true, NULL);
  ms_session_destroy(session);
  return 0;
}
```

## Tests

`tests/c/session_test.c` is compiled as C and uses every function. `tests/cpp/session_test.cpp` covers the C++ class beneath it. `tests/cpp/session_frame_test.cpp` checks frames against the models they show, and keeps current a frame under `viewer/tests/fixtures` that the viewer's tests read with its live parser.
