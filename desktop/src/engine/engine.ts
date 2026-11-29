// The engine as the app sees it: something that runs a document and gives
// frames. The window's Rust side implements it over the linked engine, and a
// stand-in implements it where there is no engine.

import type { DocumentIssue } from "@microsimulator/model";
import type { SceneFrame } from "@microsimulator/viewer/scene";

export type BackendKind = "CPU" | "Metal" | "CUDA";

export interface BackendInfo {
  kind: BackendKind;
  available: boolean;
  deviceCount: number;
}

export interface EngineInfo {
  version: string;
  backends: BackendInfo[];
  // Whether runs are computed by the MicroSimulator engine. False for the
  // stand-in, whose frames show the interface and are not a simulation.
  simulates: boolean;
}

// How a run is started. What is left out is the run's own.
export interface SessionRequest {
  backend?: BackendKind;
  deviceIndex?: number;
  timeStep?: number;
}

// Where a run stands.
export interface SessionState {
  completedSteps: number;
  // Changes whenever the model does: once for a batch of steps, once for a
  // reset.
  revision: number;
  cellCount: number;
  time: number;
  timeStep: number;
  stopReached: boolean;
}

export interface Opened {
  state: SessionState;
  // The run as a Run document, with the backend and time step it uses.
  runDocument: string;
}

export interface Frame {
  revision: number;
  completedSteps: number;
  scene: SceneFrame;
}

export type EngineErrorKind =
  | "invalidArgument"
  | "invalidDocument"
  | "model"
  | "backendUnavailable"
  | "io"
  | "internal"
  | "noSession";

export class EngineError extends Error {
  readonly kind: EngineErrorKind;

  constructor(kind: EngineErrorKind, message: string) {
    super(message);
    this.name = "EngineError";
    this.kind = kind;
  }
}

export interface Engine {
  info(): Promise<EngineInfo>;
  // What stops a document from being run, as the engine finds by building it.
  validate(document: string): Promise<DocumentIssue[]>;
  // Runs a document, in place of whatever was running.
  open(document: string, request: SessionRequest): Promise<Opened>;
  // Continues a checkpoint file, in place of whatever was running.
  load(path: string, request: SessionRequest): Promise<Opened>;
  close(): Promise<void>;
  step(steps: number): Promise<SessionState>;
  reset(): Promise<SessionState>;
  // The model's present state. `velocity` asks for the flow field too.
  frame(options: { playing: boolean; velocity: boolean }): Promise<Frame>;
  save(path: string, overwrite: boolean): Promise<void>;
}

// The files a person opens and saves through the system's dialogs.
export interface Files {
  // The path a person picked, or null when they picked none.
  chooseToOpen(kind: FileKind): Promise<string | null>;
  chooseToSave(kind: FileKind, suggested: string): Promise<string | null>;
  // The folder a person picked, or null when they picked none.
  chooseFolder(): Promise<string | null>;
  // The files of a folder and of the folders in it, each by where it is from
  // the folder, with forward slashes.
  list(folder: string): Promise<Array<{ relativePath: string; size: number }>>;
  readText(path: string): Promise<string>;
  readBytes(path: string): Promise<ArrayBuffer>;
  writeText(path: string, text: string): Promise<void>;
}

export type FileKind = "document" | "checkpoint" | "scene";

export interface Platform {
  engine: Engine;
  files: Files;
  // Whether the window is the app's own, whose title bar it draws into.
  native: boolean;
}
