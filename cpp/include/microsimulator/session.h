/* The session interface of MicroSimulator, in C.
 *
 * A session is one model being run. It is made from a Model or Run document of
 * spec/, advanced by steps, read as frames a viewer shows, and saved as a
 * checkpoint. A session states no model of its own: the document is the model.
 *
 * No function throws or aborts on bad input. One that can fail returns a
 * status and, for anything but MS_OK, writes a message to its `error`
 * argument when that is not null.
 *
 * A session is used from one thread at a time, except ms_session_interrupt,
 * which any thread may call. Different sessions may be used from different
 * threads at once.
 */
#ifndef MICROSIMULATOR_SESSION_H
#define MICROSIMULATOR_SESSION_H

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

#ifdef __cplusplus
extern "C" {
#endif

typedef struct ms_session ms_session;

/* Bytes a function hands to its caller, who releases them with ms_bytes_free.
 * Text is UTF-8 and is followed by a zero byte that `size` does not count.
 * A zeroed value holds nothing and needs no release. */
typedef struct ms_bytes {
  uint8_t* data;
  size_t size;
} ms_bytes;

typedef enum ms_status {
  MS_OK = 0,
  /* A null pointer where one is required, or a value outside its range. */
  MS_INVALID_ARGUMENT = 1,
  /* Text that is not a document of the specification, or a run that does not
   * state what the call needs of it. */
  MS_INVALID_DOCUMENT = 2,
  /* A document that is read and cannot be built or stepped. */
  MS_MODEL_ERROR = 3,
  /* The backend or device asked for is not on this machine. */
  MS_BACKEND_UNAVAILABLE = 4,
  /* A file that cannot be read or written, or a checkpoint that holds no model. */
  MS_IO_ERROR = 5,
  MS_INTERNAL_ERROR = 6
} ms_status;

typedef enum ms_backend {
  /* The backend and device the run names. */
  MS_BACKEND_FROM_RUN = 0,
  MS_BACKEND_CPU = 1,
  MS_BACKEND_METAL = 2,
  MS_BACKEND_CUDA = 3
} ms_backend;

/* How a session is made. A zeroed value takes everything from the run. */
typedef struct ms_session_options {
  ms_backend backend;
  /* The device of `backend`. Not read for MS_BACKEND_FROM_RUN. */
  uint32_t device_index;
  /* The time step of every step, when positive. Zero takes the run's, and
   * the model's when the run states none. */
  float time_step;
} ms_session_options;

typedef struct ms_session_state {
  uint64_t completed_steps;
  /* Changes whenever the model does: once for a batch of steps, and once
   * for a reset. */
  uint64_t revision;
  uint64_t cell_count;
  /* The model time reached. */
  double time;
  float time_step;
  /* Whether the run's stop rule holds. Stepping does not enforce it. */
  bool stop_reached;
} ms_session_state;

/* What a frame says beside the model's state. A zeroed value is a paused
 * frame with no checkpoint command and no velocity field. */
typedef struct ms_frame_options {
  bool playing;
  bool checkpoint_enabled;
  /* Also give the staggered velocity field, when the model has one. */
  bool velocity;
} ms_frame_options;

/* The library's version, such as "0.1.0". */
const char* ms_version(void);

/* Whether a backend's device is on this machine. False for
 * MS_BACKEND_FROM_RUN. */
bool ms_backend_available(ms_backend backend, uint32_t device_index);
size_t ms_backend_device_count(ms_backend backend);

/* Releases what a function handed out and zeroes the value. */
void ms_bytes_free(ms_bytes* bytes);

/* Checks a Model, a Run, or a List by reading it and building each model it
 * holds on the CPU. `issues_json` receives a JSON array of
 * {"path", "message"} objects, empty for a document that can be run. Text
 * that is not JSON is MS_INVALID_DOCUMENT. */
ms_status ms_validate_document(const char* json, size_t size, ms_bytes* issues_json,
                               ms_bytes* error);

/* A Model, a Run, or a List with every default written out and nothing else
 * changed, as canonical JSON: members in a fixed order, no white space, and
 * each number in its shortest form. A reference to a model stays one. Text
 * that is not a document is MS_INVALID_DOCUMENT. */
ms_status ms_normalize_document(const char* json, size_t size, ms_bytes* normalized_json,
                                ms_bytes* error);
/* Makes a session of the one run a Model, a Run, or a List describes, at
 * step zero. `options` may be null. */
ms_status ms_session_create(const char* json, size_t size, const ms_session_options* options,
                            ms_session** session, ms_bytes* error);

/* Makes a session that continues the model a checkpoint file holds.
 * `checkpoint_path` is UTF-8. `options` may be null. */
ms_status ms_session_load(const char* checkpoint_path, const ms_session_options* options,
                          ms_session** session, ms_bytes* error);

/* Null is allowed. */
void ms_session_destroy(ms_session* session);

/* Advances the model by `steps` steps of the session's time step. When a step
 * fails, the steps before it stay taken. */
ms_status ms_session_step(ms_session* session, uint64_t steps, ms_bytes* error);

/* Runs the model to the end of the session's run: until its stop rule holds,
 * or ms_session_interrupt ends it. Writes the checkpoints the run states, the
 * last one for an interrupted run too, at the run's output path as written,
 * and none when the run states no output. A checkpoint that exists is
 * MS_IO_ERROR unless `overwrite` is true, and a run with no `stop.steps` is
 * MS_INVALID_DOCUMENT. `report_json` receives a JSON object:
 *   "completed_steps"       the steps this call took
 *   "stop_reason"           "step_limit", "cell_count", or "interrupted"
 *   "time"                  the model time reached
 *   "cell_count"            the cells the model holds
 *   "output"                the last checkpoint's path, or null for none
 *   "periodic_checkpoints"  the paths of the others, in the order written */
ms_status ms_session_run(ms_session* session, bool overwrite, ms_bytes* report_json,
                         ms_bytes* error);
/* Ends the batch of steps or the run in progress, or the next one when none
 * is, after the step it is taking. Any thread may call it while another uses
 * the session. Null is allowed. */
void ms_session_interrupt(ms_session* session);
/* Returns the model to where the session started: step zero of its run, or
 * the checkpoint it was loaded from. */
ms_status ms_session_reset(ms_session* session, ms_bytes* error);

ms_status ms_session_get_state(const ms_session* session, ms_session_state* state);

/* The model's present state as a frame: a header and the bytes it announces.
 * `header_json` receives the frame header: a scene document without its
 * signal grid, and beside it a description of the grid, or null when the
 * model has none. `levels` receives what the header's `signal_grid`
 * announces: the grid's levels as little-endian binary32, followed by the
 * velocity faces when they were asked for and exist. It holds nothing when
 * the model has no grid. `options` may be null. */
ms_status ms_session_frame(const ms_session* session, const ms_frame_options* options,
                           ms_bytes* header_json, ms_bytes* levels, ms_bytes* error);

/* Like ms_session_frame, requesting the optional per-cell growth and load
 * arrays in the header when a mechanical step has completed. */
ms_status ms_session_frame_with_growth(const ms_session* session, const ms_frame_options* options,
                                       ms_bytes* header_json, ms_bytes* levels, ms_bytes* error);

/* Writes the model to a checkpoint file, from which ms_session_load continues
 * it, creating the folders above it. An existing file is MS_IO_ERROR unless
 * `overwrite` is true. */
ms_status ms_session_save(const ms_session* session, const char* path, bool overwrite,
                          ms_bytes* error);

/* The session's run as a Run document with its model inline, the backend the
 * session uses, and its time step. */
ms_status ms_session_run_document(const ms_session* session, ms_bytes* json, ms_bytes* error);

#ifdef __cplusplus
}
#endif

#endif
