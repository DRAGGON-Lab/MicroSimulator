# The session interface in C

A session is one model being run. It is made from a [Model or Run document](model-documents.md), advanced by steps, read as [frames](frames.md#session-frames), and saved as a [checkpoint](checkpoints.md). [`microsimulator/session.h`](../../cpp/include/microsimulator/session.h) exposes sessions in C, so any language with a C foreign-function interface can run models. Use this page when you are embedding the engine in a program that is not written in C++ or Python.

The interface has no call that states a model, because the document is the model. Its functions are part of the `microsimulator_core` library and wrap the C++ class `microsimulator::Session` in [`microsimulator/session.hpp`](../../cpp/include/microsimulator/session.hpp). C++ programs use that class directly, Python binds it as `microsimulator.Session`, and the [Rust crate](../../rust/README.md) is built on the C functions.

## Conventions

Every function that can fail returns an `ms_status`, and `MS_OK` is zero. No function throws or aborts on bad input.

| Status | Meaning |
| --- | --- |
| `MS_OK` | The call succeeded. |
| `MS_INVALID_ARGUMENT` | A null pointer where one is required, or a value outside its range. |
| `MS_INVALID_DOCUMENT` | Text that is not a document of the specification, or a run with no time step. |
| `MS_MODEL_ERROR` | A document that is read and cannot be built or stepped. |
| `MS_BACKEND_UNAVAILABLE` | The backend or device asked for is not on this machine. |
| `MS_IO_ERROR` | A file that cannot be read or written, an output that already exists, or a checkpoint that holds no model. |
| `MS_INTERNAL_ERROR` | Anything else. |

A fallible function takes an `ms_bytes* error`, which may be null, and fills it with a message for any status but `MS_OK`. An `ms_bytes` that a function fills belongs to the caller, who releases it with `ms_bytes_free`. Text is UTF-8 and is followed by a zero byte that `size` does not count. A function clears its outputs before doing anything else, so a zeroed or unset `ms_bytes` is always safe to pass to `ms_bytes_free`.

An options argument may be null, and a zeroed options value means the same. A session is used from one thread at a time, and different sessions may be used from different threads at once.

## Functions

| Function | What it does |
| --- | --- |
| `ms_version` | Gives the library's version. |
| `ms_backend_available`, `ms_backend_device_count` | Say whether a backend's device is on this machine, and how many there are. |
| `ms_validate_document` | Checks a `Model`, a `Run`, or a `List` by building each model it holds on the CPU, and gives a JSON array of `{"path", "message"}`. |
| `ms_session_create` | Makes a session of the one run a document describes, at step zero. |
| `ms_session_load` | Makes a session that continues the model a checkpoint file holds. |
| `ms_session_destroy` | Ends a session. |
| `ms_session_step` | Advances the model by a number of steps. When a step fails, the steps before it stay taken. |
| `ms_session_reset` | Returns the model to where the session started: step zero of its run, or the checkpoint it was loaded from. |
| `ms_session_get_state` | Gives the completed steps, revision, cell count, model time, time step, and whether the run's stop rule holds. |
| `ms_session_frame` | Gives the model's present state as a session frame. |
| `ms_session_save` | Writes a checkpoint, refusing an existing file unless told to replace it. |
| `ms_session_run_document` | Gives the session's run as a `Run` document. |

## Backend and time step

`ms_session_options` names a backend and a time step, and a zeroed value takes both from the run. A session runs on the backend its options name, or else the one its run names, and never on another in its place. A backend that is absent is `MS_BACKEND_UNAVAILABLE`.

The time step is the options' when positive, otherwise the run's `timeStep`, otherwise the model's `numerics.timeStep`. With none of the three, `ms_session_create` returns `MS_INVALID_DOCUMENT`. The Run document a session reports, and the one in the checkpoints it saves, state the backend and time step the session actually uses.

`ms_session_state.stop_reached` says whether the run's `stop` rule holds. `ms_session_step` does not enforce the rule, so the caller decides when to stop.

## Frames

`ms_session_frame` fills two outputs. `header_json` is the frame header, and `levels` is the bytes the header announces: the signal grid's levels as little-endian binary32, followed by the velocity faces when `ms_frame_options.velocity` asks for them and the model has a flow. `levels` is empty when the model has no grid. `ms_frame_options.playing` and `checkpoint_enabled` are written into the header as given.

The header's `revision` changes once for a batch of steps and once for a reset. A caller can therefore tell from `ms_session_get_state` alone whether a frame it holds is still current.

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
