// The Node.js addon: runs of the session interface in C, started from
// JavaScript and taken on a worker thread.
//
// The addon exports three functions.
//   version()                     the library's version
//   validate(document)            what stops a document from being run, as JSON
//                                 text
//   startRun(document, overwrite) starts the run a document describes and
//                                 returns { promise, interrupt }. The promise
//                                 gives the run's report as JSON text, or an
//                                 Error whose `code` names the status.
//                                 `interrupt()` ends the run after the step
//                                 it is taking.

#include <node_api.h>

#include <cstddef>
#include <exception>
#include <memory>
#include <mutex>
#include <string>

#include "microsimulator/session.h"

namespace {

// One run, shared by the work that takes it and the function that ends it.
struct Run {
  std::string document;
  bool overwrite{false};

  // Guards the session while another thread may interrupt it.
  std::mutex mutex;
  ms_session* session{nullptr};
  bool interrupted{false};

  ms_status status{MS_OK};
  std::string report;
  std::string error;

  napi_deferred deferred{nullptr};
  napi_async_work work{nullptr};
};

using RunHandle = std::shared_ptr<Run>;

[[nodiscard]] const char* status_name(ms_status status) noexcept {
  switch (status) {
    case MS_OK:
      return "MS_OK";
    case MS_INVALID_ARGUMENT:
      return "MS_INVALID_ARGUMENT";
    case MS_INVALID_DOCUMENT:
      return "MS_INVALID_DOCUMENT";
    case MS_MODEL_ERROR:
      return "MS_MODEL_ERROR";
    case MS_BACKEND_UNAVAILABLE:
      return "MS_BACKEND_UNAVAILABLE";
    case MS_IO_ERROR:
      return "MS_IO_ERROR";
    case MS_INTERNAL_ERROR:
      break;
  }
  return "MS_INTERNAL_ERROR";
}

// Takes what a function handed out as text and releases it.
[[nodiscard]] std::string take(ms_bytes* bytes) {
  std::string text;
  if (bytes->data != nullptr) {
    text.assign(reinterpret_cast<const char*>(bytes->data), bytes->size);
  }
  ms_bytes_free(bytes);
  return text;
}

[[nodiscard]] napi_value text_value(napi_env env, const std::string& text) {
  napi_value value = nullptr;
  napi_create_string_utf8(env, text.data(), text.size(), &value);
  return value;
}

[[nodiscard]] napi_value error_value(napi_env env, ms_status status, const std::string& message) {
  napi_value error = nullptr;
  napi_create_error(env, text_value(env, status_name(status)), text_value(env, message), &error);
  return error;
}

napi_value fail(napi_env env, const char* message) {
  napi_throw_type_error(env, nullptr, message);
  return nullptr;
}

// Runs on a worker thread: makes the session, runs it to its end, and ends it.
void take_run(Run& run) {
  ms_bytes error = {nullptr, 0};
  ms_session* session = nullptr;
  run.status =
      ms_session_create(run.document.data(), run.document.size(), nullptr, &session, &error);
  if (run.status == MS_OK) {
    {
      const std::scoped_lock lock(run.mutex);
      run.session = session;
      if (run.interrupted) {
        ms_session_interrupt(session);
      }
    }
    ms_bytes report = {nullptr, 0};
    run.status = ms_session_run(session, run.overwrite, &report, &error);
    run.report = take(&report);
    {
      const std::scoped_lock lock(run.mutex);
      run.session = nullptr;
    }
    ms_session_destroy(session);
  }
  run.error = take(&error);
}

void execute(napi_env /*env*/, void* data) {
  auto& run = **static_cast<RunHandle*>(data);
  try {
    take_run(run);
  } catch (const std::exception& failure) {
    run.status = MS_INTERNAL_ERROR;
    run.error = failure.what();
  } catch (...) {
    run.status = MS_INTERNAL_ERROR;
    run.error = "an unknown failure";
  }
}

// Runs on the JavaScript thread once the work is done.
void complete(napi_env env, napi_status status, void* data) {
  const std::unique_ptr<RunHandle> handle(static_cast<RunHandle*>(data));
  auto& run = **handle;
  // A status other than ok means the environment is closing, and nothing
  // waits for the promise.
  if (status == napi_ok) {
    if (run.status == MS_OK) {
      napi_resolve_deferred(env, run.deferred, text_value(env, run.report));
    } else {
      napi_reject_deferred(env, run.deferred, error_value(env, run.status, run.error));
    }
  }
  napi_delete_async_work(env, run.work);
}

napi_value interrupt(napi_env env, napi_callback_info info) {
  void* data = nullptr;
  napi_get_cb_info(env, info, nullptr, nullptr, nullptr, &data);
  auto& run = **static_cast<RunHandle*>(data);
  const std::scoped_lock lock(run.mutex);
  run.interrupted = true;
  ms_session_interrupt(run.session);
  return nullptr;
}

void release(napi_env /*env*/, void* data, void* /*hint*/) {
  delete static_cast<RunHandle*>(data);
}

napi_value start_run(napi_env env, napi_callback_info info) {
  std::size_t count = 2;
  napi_value arguments[2] = {nullptr, nullptr};
  napi_get_cb_info(env, info, &count, arguments, nullptr, nullptr);
  std::size_t size = 0;
  if (count < 2 || napi_get_value_string_utf8(env, arguments[0], nullptr, 0, &size) != napi_ok) {
    return fail(env, "startRun takes a document as text and whether to overwrite");
  }
  auto run = std::make_shared<Run>();
  run->document.resize(size);
  napi_get_value_string_utf8(env, arguments[0], run->document.data(), size + 1, &size);
  if (napi_get_value_bool(env, arguments[1], &run->overwrite) != napi_ok) {
    return fail(env, "startRun takes a document as text and whether to overwrite");
  }

  napi_value promise = nullptr;
  napi_value stop = nullptr;
  napi_value result = nullptr;
  if (napi_create_promise(env, &run->deferred, &promise) != napi_ok ||
      napi_create_object(env, &result) != napi_ok) {
    return fail(env, "could not start a run");
  }
  // The function holds the run for as long as JavaScript holds the function.
  auto* held = new RunHandle(run);
  if (napi_create_function(env, "interrupt", NAPI_AUTO_LENGTH, interrupt, held, &stop) != napi_ok ||
      napi_add_finalizer(env, stop, held, release, nullptr, nullptr) != napi_ok) {
    delete held;
    return fail(env, "could not start a run");
  }
  napi_set_named_property(env, result, "promise", promise);
  napi_set_named_property(env, result, "interrupt", stop);

  auto* queued = new RunHandle(run);
  if (napi_create_async_work(env, nullptr, text_value(env, "microsimulator:run"), execute, complete,
                             queued, &run->work) != napi_ok ||
      napi_queue_async_work(env, run->work) != napi_ok) {
    delete queued;
    return fail(env, "could not start a run");
  }
  return result;
}

napi_value validate(napi_env env, napi_callback_info info) {
  std::size_t count = 1;
  napi_value argument = nullptr;
  napi_get_cb_info(env, info, &count, &argument, nullptr, nullptr);
  std::size_t size = 0;
  if (count < 1 || napi_get_value_string_utf8(env, argument, nullptr, 0, &size) != napi_ok) {
    return fail(env, "validate takes a document as text");
  }
  std::string document(size, '\0');
  napi_get_value_string_utf8(env, argument, document.data(), size + 1, &size);
  ms_bytes issues = {nullptr, 0};
  ms_bytes error = {nullptr, 0};
  const auto status = ms_validate_document(document.data(), document.size(), &issues, &error);
  const auto found = take(&issues);
  const auto message = take(&error);
  if (status != MS_OK) {
    napi_throw(env, error_value(env, status, message));
    return nullptr;
  }
  return text_value(env, found);
}

napi_value version(napi_env env, napi_callback_info /*info*/) {
  return text_value(env, ms_version());
}

}  // namespace

NAPI_MODULE_INIT() {
  napi_value function = nullptr;
  napi_create_function(env, "version", NAPI_AUTO_LENGTH, version, nullptr, &function);
  napi_set_named_property(env, exports, "version", function);
  napi_create_function(env, "validate", NAPI_AUTO_LENGTH, validate, nullptr, &function);
  napi_set_named_property(env, exports, "validate", function);
  napi_create_function(env, "startRun", NAPI_AUTO_LENGTH, start_run, nullptr, &function);
  napi_set_named_property(env, exports, "startRun", function);
  return exports;
}
