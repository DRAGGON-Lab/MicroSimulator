/* The session interface, used from C: a document becomes a session that
 * steps, gives frames, and is saved and continued, and every failure is a
 * status and a message. Takes the directory of a specification version and a
 * directory to write into. */

#include <assert.h>
#include <math.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#include "microsimulator/session.h"

static char* read_text(const char* directory, const char* name, size_t* size) {
  char path[4096];
  snprintf(path, sizeof path, "%s/%s", directory, name);
  FILE* file = fopen(path, "rb");
  if (file == NULL) {
    fprintf(stderr, "cannot open %s\n", path);
    abort();
  }
  fseek(file, 0, SEEK_END);
  const long length = ftell(file);
  fseek(file, 0, SEEK_SET);
  char* text = malloc((size_t)length + 1);
  assert(text != NULL);
  const size_t read = fread(text, 1, (size_t)length, file);
  assert(read == (size_t)length);
  text[length] = '\0';
  fclose(file);
  *size = (size_t)length;
  return text;
}

static bool holds(const ms_bytes* bytes, const char* text) {
  return bytes->data != NULL && strstr((const char*)bytes->data, text) != NULL;
}

static void expect_ok(ms_status status, ms_bytes* error) {
  if (status != MS_OK) {
    fprintf(stderr, "status %d: %s\n", (int)status,
            error->data == NULL ? "" : (const char*)error->data);
    abort();
  }
  assert(error->data == NULL && error->size == 0);
}

static void expect_failure(ms_status status, ms_status expected, ms_bytes* error) {
  if (status != expected) {
    fprintf(stderr, "status %d where %d was expected\n", (int)status, (int)expected);
    abort();
  }
  assert(error->data != NULL && error->size > 0 && error->size == strlen((const char*)error->data));
  ms_bytes_free(error);
  assert(error->data == NULL && error->size == 0);
}

static ms_session_state state_of(const ms_session* session) {
  ms_session_state state;
  assert(ms_session_get_state(session, &state) == MS_OK);
  return state;
}

/* The scene of a frame header, which says nothing of the session's revision. */
static const char* scene_of(const ms_bytes* header) {
  const char* scene = strstr((const char*)header->data, "\"scene\":");
  assert(scene != NULL);
  return scene;
}

static void test_library(void) {
  assert(strlen(ms_version()) > 0);
  assert(ms_backend_available(MS_BACKEND_CPU, 0));
  assert(ms_backend_device_count(MS_BACKEND_CPU) >= 1);
  assert(!ms_backend_available(MS_BACKEND_FROM_RUN, 0));
  assert(ms_backend_device_count(MS_BACKEND_FROM_RUN) == 0);
  ms_bytes nothing = {NULL, 0};
  ms_bytes_free(&nothing);
  ms_bytes_free(NULL);
  ms_session_destroy(NULL);
}

static void test_validation(const char* specification) {
  char examples[4096];
  char invalid[4096];
  snprintf(examples, sizeof examples, "%s/examples", specification);
  snprintf(invalid, sizeof invalid, "%s/invalid", specification);
  ms_bytes issues = {NULL, 0};
  ms_bytes error = {NULL, 0};
  size_t size = 0;

  char* valid = read_text(examples, "colony.run.json", &size);
  expect_ok(ms_validate_document(valid, size, &issues, &error), &error);
  assert(strcmp((const char*)issues.data, "[]") == 0 && issues.size == 2);
  ms_bytes_free(&issues);
  free(valid);

  char* twice = read_text(invalid, "strain-inoculated-twice.json", &size);
  expect_ok(ms_validate_document(twice, size, &issues, &error), &error);
  assert(holds(&issues, "\"path\":\"$.spec.strains[1].name\""));
  ms_bytes_free(&issues);
  free(twice);

  char* text = read_text(invalid, "not-a-number.json", &size);
  expect_failure(ms_validate_document(text, size, &issues, &error), MS_INVALID_DOCUMENT, &error);
  assert(issues.data == NULL);
  free(text);

  /* A normalized document is the one the specification holds beside it. */
  ms_bytes normalized = {NULL, 0};
  ms_bytes again = {NULL, 0};
  char* stated = read_text(examples, "defaults.run.json", &size);
  expect_ok(ms_normalize_document(stated, size, &normalized, &error), &error);
  free(stated);
  char* whole = read_text(examples, "defaults.run.normalized.json", &size);
  expect_ok(ms_normalize_document(whole, size, &again, &error), &error);
  free(whole);
  assert(normalized.size == again.size &&
         strcmp((const char*)normalized.data, (const char*)again.data) == 0);
  assert(holds(&normalized, "\"seed\":\"0\"") && !holds(&normalized, " "));
  ms_bytes_free(&normalized);
  ms_bytes_free(&again);
  expect_failure(ms_normalize_document("{", 1, &normalized, &error), MS_INVALID_DOCUMENT, &error);
  assert(ms_normalize_document("{}", 2, NULL, NULL) == MS_INVALID_ARGUMENT);

  expect_failure(ms_validate_document(NULL, 0, &issues, &error), MS_INVALID_ARGUMENT, &error);
  assert(ms_validate_document("{}", 2, NULL, NULL) == MS_INVALID_ARGUMENT);
}

static void test_session(const char* specification, const char* scratch) {
  char examples[4096];
  snprintf(examples, sizeof examples, "%s/examples", specification);
  ms_bytes error = {NULL, 0};
  size_t size = 0;
  char* document = read_text(examples, "colony.run.json", &size);

  /* The run names the Metal backend and a time step of 0.025. */
  ms_session* session = NULL;
  const ms_status named = ms_session_create(document, size, NULL, &session, &error);
  if (ms_backend_available(MS_BACKEND_METAL, 0)) {
    expect_ok(named, &error);
    ms_session_destroy(session);
  } else {
    expect_failure(named, MS_BACKEND_UNAVAILABLE, &error);
    assert(session == NULL);
  }

  const ms_session_options on_cpu = {.backend = MS_BACKEND_CPU};
  expect_ok(ms_session_create(document, size, &on_cpu, &session, &error), &error);
  ms_session_state state = state_of(session);
  assert(state.completed_steps == 0 && state.revision == 0 && state.cell_count == 1);
  assert(state.time == 0.0 && fabsf(state.time_step - 0.025F) < 1.0e-9F && !state.stop_reached);

  expect_ok(ms_session_step(session, 0, &error), &error);
  assert(state_of(session).revision == 0);
  expect_ok(ms_session_step(session, 40, &error), &error);
  state = state_of(session);
  assert(state.completed_steps == 40 && state.revision == 1);
  assert(fabs(state.time - 1.0) < 1.0e-5);

  ms_bytes header = {NULL, 0};
  ms_bytes levels = {NULL, 0};
  const ms_frame_options playing = {.playing = true, .checkpoint_enabled = true};
  expect_ok(ms_session_frame(session, &playing, &header, &levels, &error), &error);
  assert(strncmp((const char*)header.data,
                 "{\"type\":\"frame\",\"revision\":1,\"completed_steps\":40,\"playing\":true,"
                 "\"checkpoint_enabled\":true,\"scene\":{",
                 99) == 0);
  assert(holds(&header, "\"signal_grid\":null}"));
  assert(header.size == strlen((const char*)header.data));
  assert(levels.data == NULL && levels.size == 0);
  ms_bytes_free(&header);

  ms_bytes run = {NULL, 0};
  expect_ok(ms_session_run_document(session, &run, &error), &error);
  assert(holds(&run, "\"kind\": \"Run\"") && holds(&run, "\"type\": \"CPU\""));
  assert(holds(&run, "\"seed\": \"18446744073709551615\""));
  ms_bytes_free(&run);

  /* A saved session is continued to where an unbroken one arrives. */
  char path[4096];
  snprintf(path, sizeof path, "%s/session-test.json", scratch);
  expect_ok(ms_session_save(session, path, true, &error), &error);
  expect_failure(ms_session_save(session, path, false, &error), MS_IO_ERROR, &error);
  ms_session* continued = NULL;
  expect_ok(ms_session_load(path, &on_cpu, &continued, &error), &error);
  assert(state_of(continued).completed_steps == 40 && state_of(continued).revision == 0);
  expect_ok(ms_session_step(session, 60, &error), &error);
  expect_ok(ms_session_step(continued, 60, &error), &error);
  assert(state_of(session).cell_count > 1);
  ms_bytes other = {NULL, 0};
  expect_ok(ms_session_frame(session, NULL, &header, &levels, &error), &error);
  expect_ok(ms_session_frame(continued, NULL, &other, &levels, &error), &error);
  assert(holds(&header, "\"playing\":false,\"checkpoint_enabled\":false"));
  assert(strcmp(scene_of(&header), scene_of(&other)) == 0);
  ms_bytes_free(&header);
  ms_bytes_free(&other);
  ms_session_destroy(continued);

  /* The run stops at 400 steps or 64 cells, and a session only reports it. */
  assert(!state_of(session).stop_reached);
  expect_ok(ms_session_step(session, 300, &error), &error);
  assert(state_of(session).stop_reached);

  expect_ok(ms_session_reset(session, &error), &error);
  state = state_of(session);
  assert(state.completed_steps == 0 && state.cell_count == 1 && state.revision == 4);

  /* A run is run to its end, writing the checkpoints it states under the
   * working directory, and reports where it arrived. */
  ms_bytes report = {NULL, 0};
  expect_ok(ms_session_run(session, true, &report, &error), &error);
  assert(holds(&report, "\"completed_steps\":400") &&
         holds(&report, "\"stop_reason\":\"step_limit\""));
  assert(holds(&report, "\"output\":\"results/colony-seed-42.json\""));
  /* The output path comes from the document. The engine joins the periodic
   * checkpoint name with the native separator, which JSON escapes on Windows. */
#if defined(_WIN32)
  assert(
      holds(&report, "\"periodic_checkpoints\":[\"results\\\\colony-seed-42.step-00000100.json\""));
#else
  assert(holds(&report, "\"periodic_checkpoints\":[\"results/colony-seed-42.step-00000100.json\""));
#endif
  assert(report.size == strlen((const char*)report.data));
  ms_bytes_free(&report);
  state = state_of(session);
  assert(state.stop_reached && state.completed_steps == 400 && state.revision == 5);
  expect_ok(
      ms_session_load("results/colony-seed-42.step-00000100.json", &on_cpu, &continued, &error),
      &error);
  assert(state_of(continued).completed_steps == 100);
  ms_session_destroy(continued);
  continued = NULL;
  expect_ok(ms_session_load("results/colony-seed-42.json", &on_cpu, &continued, &error), &error);
  assert(state_of(continued).completed_steps == state.completed_steps);
  ms_session_destroy(continued);
  continued = NULL;

  /* Its checkpoints are not replaced unless that is asked for. */
  expect_ok(ms_session_reset(session, &error), &error);
  expect_failure(ms_session_run(session, false, &report, &error), MS_IO_ERROR, &error);
  assert(report.data == NULL && state_of(session).completed_steps == 0);

  /* An interrupt ends the next run before its first step. */
  ms_session_interrupt(session);
  ms_session_interrupt(NULL);
  expect_ok(ms_session_run(session, true, &report, &error), &error);
  assert(holds(&report, "\"completed_steps\":0") &&
         holds(&report, "\"stop_reason\":\"interrupted\""));
  ms_bytes_free(&report);
  expect_failure(ms_session_run(NULL, true, &report, &error), MS_INVALID_ARGUMENT, &error);
  assert(ms_session_run(session, true, NULL, NULL) == MS_INVALID_ARGUMENT);

  expect_failure(ms_session_load("no-such-directory/none.json", NULL, &continued, &error),
                 MS_IO_ERROR, &error);
  assert(continued == NULL);
  expect_failure(ms_session_step(NULL, 1, &error), MS_INVALID_ARGUMENT, &error);
  assert(ms_session_get_state(NULL, &state) == MS_INVALID_ARGUMENT);
  assert(ms_session_frame(session, NULL, NULL, &levels, NULL) == MS_INVALID_ARGUMENT);
  ms_session_destroy(session);
  free(document);
}

static void test_signals(const char* specification) {
  char examples[4096];
  snprintf(examples, sizeof examples, "%s/examples", specification);
  ms_bytes error = {NULL, 0};
  size_t size = 0;
  /* Two signals on a lattice of 4 by 4 by 1 sites, and no time step. */
  char* document = read_text(examples, "example-named-channels.model.json", &size);
  ms_session* session = NULL;
  expect_failure(ms_session_create(document, size, NULL, &session, &error), MS_INVALID_DOCUMENT,
                 &error);
  const ms_session_options stepped = {.time_step = 0.1F};
  expect_ok(ms_session_create(document, size, &stepped, &session, &error), &error);
  expect_ok(ms_session_step(session, 2, &error), &error);

  ms_bytes header = {NULL, 0};
  ms_bytes levels = {NULL, 0};
  expect_ok(ms_session_frame(session, NULL, &header, &levels, &error), &error);
  assert(levels.size == 2 * 4 * 4 * 1 * sizeof(float));
  assert(holds(&header, "\"byte_length\":128"));
  assert(holds(&header, "\"labels\":[\"Nutrient\",\"Extracellular cue\"]"));
  assert(holds(&header, "\"shape\":[4,4,1]"));
  float first = 0.0F;
  memcpy(&first, levels.data, sizeof first);
  assert(fabsf(first - 0.25F) < 1.0e-6F);
  ms_bytes_free(&header);
  ms_bytes_free(&levels);

  const ms_session_options negative = {.time_step = -1.0F};
  ms_session* none = NULL;
  expect_failure(ms_session_create(document, size, &negative, &none, &error), MS_INVALID_ARGUMENT,
                 &error);
  expect_failure(ms_session_create("{", 1, &stepped, &none, &error), MS_INVALID_DOCUMENT, &error);
  ms_session_destroy(session);
  free(document);
}

int main(int argument_count, char** arguments) {
  if (argument_count != 3) {
    fprintf(stderr, "usage: %s SPECIFICATION SCRATCH\n", arguments[0]);
    return 2;
  }
  test_library();
  test_validation(arguments[1]);
  test_session(arguments[1], arguments[2]);
  test_signals(arguments[1]);
  return 0;
}
