//! The declarations of `cpp/include/microsimulator/session.h`.

#![allow(non_camel_case_types)]

use std::ffi::{c_char, c_uint};

#[repr(C)]
pub struct ms_session {
    _opaque: [u8; 0],
}

#[repr(C)]
pub struct ms_bytes {
    pub data: *mut u8,
    pub size: usize,
}

pub type ms_status = c_uint;
pub const MS_OK: ms_status = 0;
pub const MS_INVALID_ARGUMENT: ms_status = 1;
pub const MS_INVALID_DOCUMENT: ms_status = 2;
pub const MS_MODEL_ERROR: ms_status = 3;
pub const MS_BACKEND_UNAVAILABLE: ms_status = 4;
pub const MS_IO_ERROR: ms_status = 5;

pub type ms_backend = c_uint;
pub const MS_BACKEND_FROM_RUN: ms_backend = 0;
pub const MS_BACKEND_CPU: ms_backend = 1;
pub const MS_BACKEND_METAL: ms_backend = 2;
pub const MS_BACKEND_CUDA: ms_backend = 3;

#[repr(C)]
pub struct ms_session_options {
    pub backend: ms_backend,
    pub device_index: u32,
    pub time_step: f32,
}

#[repr(C)]
#[derive(Default)]
pub struct ms_session_state {
    pub completed_steps: u64,
    pub revision: u64,
    pub cell_count: u64,
    pub time: f64,
    pub time_step: f32,
    pub stop_reached: bool,
}

#[repr(C)]
pub struct ms_frame_options {
    pub playing: bool,
    pub checkpoint_enabled: bool,
    pub velocity: bool,
}

unsafe extern "C" {
    pub fn ms_version() -> *const c_char;
    pub fn ms_backend_available(backend: ms_backend, device_index: u32) -> bool;
    pub fn ms_backend_device_count(backend: ms_backend) -> usize;
    pub fn ms_bytes_free(bytes: *mut ms_bytes);
    pub fn ms_validate_document(
        json: *const c_char,
        size: usize,
        issues_json: *mut ms_bytes,
        error: *mut ms_bytes,
    ) -> ms_status;
    pub fn ms_normalize_document(
        json: *const c_char,
        size: usize,
        normalized_json: *mut ms_bytes,
        error: *mut ms_bytes,
    ) -> ms_status;
    pub fn ms_session_create(
        json: *const c_char,
        size: usize,
        options: *const ms_session_options,
        session: *mut *mut ms_session,
        error: *mut ms_bytes,
    ) -> ms_status;
    pub fn ms_session_load(
        checkpoint_path: *const c_char,
        options: *const ms_session_options,
        session: *mut *mut ms_session,
        error: *mut ms_bytes,
    ) -> ms_status;
    pub fn ms_session_destroy(session: *mut ms_session);
    pub fn ms_session_step(session: *mut ms_session, steps: u64, error: *mut ms_bytes)
    -> ms_status;
    pub fn ms_session_run(
        session: *mut ms_session,
        overwrite: bool,
        report_json: *mut ms_bytes,
        error: *mut ms_bytes,
    ) -> ms_status;
    pub fn ms_session_interrupt(session: *mut ms_session);
    pub fn ms_session_reset(session: *mut ms_session, error: *mut ms_bytes) -> ms_status;
    pub fn ms_session_get_state(
        session: *const ms_session,
        state: *mut ms_session_state,
    ) -> ms_status;
    pub fn ms_session_frame(
        session: *const ms_session,
        options: *const ms_frame_options,
        header_json: *mut ms_bytes,
        levels: *mut ms_bytes,
        error: *mut ms_bytes,
    ) -> ms_status;
    pub fn ms_session_frame_with_growth(
        session: *const ms_session,
        options: *const ms_frame_options,
        header_json: *mut ms_bytes,
        levels: *mut ms_bytes,
        error: *mut ms_bytes,
    ) -> ms_status;
    pub fn ms_session_save(
        session: *const ms_session,
        path: *const c_char,
        overwrite: bool,
        error: *mut ms_bytes,
    ) -> ms_status;
    pub fn ms_session_run_document(
        session: *const ms_session,
        json: *mut ms_bytes,
        error: *mut ms_bytes,
    ) -> ms_status;
}
