// The engine linked into the app, reached through the window's commands.

import type { DocumentIssue } from "@microsimulator/model";
import { parseLiveMessage } from "@microsimulator/viewer/live";
import { invoke } from "@tauri-apps/api/core";
import { open, save } from "@tauri-apps/plugin-dialog";

import {
  EngineError,
  type Engine,
  type EngineErrorKind,
  type EngineInfo,
  type FileKind,
  type Files,
  type Frame,
  type Opened,
  type SessionRequest,
  type SessionState,
} from "./engine.ts";

function failure(thrown: unknown): EngineError {
  if (typeof thrown === "object" && thrown !== null && "kind" in thrown) {
    const { kind, message } = thrown as { kind: string; message?: string };
    return new EngineError(kind as EngineErrorKind, message ?? kind);
  }
  return new EngineError("internal", String(thrown));
}

async function call<T>(
  command: string,
  parameters?: Record<string, unknown>,
): Promise<T> {
  try {
    return await invoke<T>(command, parameters);
  } catch (thrown) {
    throw failure(thrown);
  }
}

/**
 * The frame a message holds: the header's length as a little-endian unsigned
 * 32-bit integer, the header, and the levels the header announces.
 */
export async function decodeFrame(message: ArrayBuffer): Promise<Frame> {
  const length = new DataView(message).getUint32(0, true);
  const header = new TextDecoder().decode(new Uint8Array(message, 4, length));
  const levels = message.slice(4 + length);
  const parsed = await parseLiveMessage(
    header,
    levels.byteLength === 0 ? undefined : levels,
  );
  if (parsed.type !== "frame") {
    throw new EngineError("internal", "the engine sent no frame");
  }
  return {
    revision: parsed.revision,
    completedSteps: parsed.completedSteps,
    scene: parsed.frame,
  };
}

export const tauriEngine: Engine = {
  async info() {
    const info = await call<Omit<EngineInfo, "simulates">>("engine_info");
    return { ...info, simulates: true };
  },
  async validate(document) {
    const issues = await call<string>("validate_document", { document });
    return JSON.parse(issues) as DocumentIssue[];
  },
  open: (document: string, request: SessionRequest) =>
    call<Opened>("open_session", { document, request }),
  load: (path: string, request: SessionRequest) =>
    call<Opened>("load_session", { path, request }),
  close: () => call<void>("close_session"),
  step: (steps: number) => call<SessionState>("step_session", { steps }),
  reset: () => call<SessionState>("reset_session"),
  async frame({ playing, velocity }) {
    const message = await call<ArrayBuffer>("session_frame", {
      request: { playing, velocity },
    });
    return decodeFrame(message);
  },
  save: (path: string, overwrite: boolean) =>
    call<void>("save_session", { path, overwrite }),
};

const filters: Record<FileKind, { name: string; extensions: string[] }[]> = {
  document: [{ name: "Model or Run document", extensions: ["json"] }],
  checkpoint: [{ name: "Checkpoint", extensions: ["json"] }],
  scene: [{ name: "Scene", extensions: ["json"] }],
};

export const tauriFiles: Files = {
  async chooseToOpen(kind) {
    return open({ multiple: false, directory: false, filters: filters[kind] });
  },
  chooseToSave: (kind, suggested) =>
    save({ defaultPath: suggested, filters: filters[kind] }),
  chooseFolder: () => open({ multiple: false, directory: true }),
  list: (folder) =>
    call<Array<{ relativePath: string; size: number }>>("list_directory", {
      path: folder,
    }),
  readText: (path) => call<string>("read_text_file", { path }),
  readBytes: (path) => call<ArrayBuffer>("read_file", { path }),
  writeText: (path, text) => call<void>("write_text_file", { path, text }),
};
