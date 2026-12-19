// Runs MicroSimulator models under Node.js, through the native addon built
// from the session interface in C.

import { createRequire } from "node:module";

// Where a run arrived.
export interface RunReport {
  // The steps the run took.
  completedSteps: number;
  stopReason: "stepLimit" | "cellCount" | "interrupted";
  // The model time reached.
  time: number;
  cellCount: number;
  // The last checkpoint's path, or null when the run states no output.
  output: string | null;
  // The paths of the checkpoints written along the way, in order.
  periodicCheckpoints: string[];
}

// How a run is carried out, beside what its document states.
export interface RunSettings {
  // Replaces checkpoints that exist. Without it, they fail the run.
  overwrite?: boolean;
  // Ends the run after the step it is taking. The run still writes its last
  // checkpoint and reports `stopReason: "interrupted"`.
  signal?: AbortSignal;
}

export type EngineErrorCode =
  | "MS_INVALID_ARGUMENT"
  | "MS_INVALID_DOCUMENT"
  | "MS_MODEL_ERROR"
  | "MS_BACKEND_UNAVAILABLE"
  | "MS_IO_ERROR"
  | "MS_INTERNAL_ERROR";

// A run the engine refused or could not finish. `code` is the status of the
// session interface in C.
export class EngineError extends Error {
  readonly code: EngineErrorCode;

  constructor(code: EngineErrorCode, message: string) {
    super(message);
    this.name = "EngineError";
    this.code = code;
  }
}

// A failure of the addon as an EngineError.
function engineError(failure: unknown): EngineError {
  const { code, message } = failure as { code: EngineErrorCode } & Error;
  return new EngineError(code, message);
}

interface Addon {
  version(): string;
  validate(document: string): string;
  startRun(
    document: string,
    overwrite: boolean,
  ): { promise: Promise<string>; interrupt(): void };
}

let loaded: Addon | undefined;

function addon(): Addon {
  if (loaded === undefined) {
    const require = createRequire(import.meta.url);
    try {
      loaded = require("../build/microsimulator.node") as Addon;
    } catch (cause) {
      throw new Error(
        "the engine addon is not built; run `pnpm --filter @microsimulator/engine build`",
        { cause },
      );
    }
  }
  return loaded;
}

const stopReasons = {
  step_limit: "stepLimit",
  cell_count: "cellCount",
  interrupted: "interrupted",
} as const;

interface NativeReport {
  completed_steps: number;
  stop_reason: keyof typeof stopReasons;
  time: number;
  cell_count: number;
  output: string | null;
  periodic_checkpoints: string[];
}

// The version of the engine the addon holds.
export function version(): string {
  return addon().version();
}

const textOf = (document: object | string): string =>
  typeof document === "string" ? document : JSON.stringify(document);

// What stops a document from being run.
export interface DocumentIssue {
  // The JSONPath of the member at fault, such as `$.spec.strains[1].name`.
  path: string;
  message: string;
}

/**
 * Checks a Model or a Run document, as an object or JSON text, by building
 * its model. An empty list means the document can be run. Text that is not
 * JSON throws an EngineError.
 */
export function validateDocument(document: object | string): DocumentIssue[] {
  try {
    return JSON.parse(addon().validate(textOf(document))) as DocumentIssue[];
  } catch (failure) {
    throw engineError(failure);
  }
}

/**
 * Runs the run a Model or a Run document describes, to the end
 * its `stop.steps` and `stop.cellCount` state, and writes the checkpoints it
 * states. The document is an object or JSON text. A relative output path is
 * relative to the working directory. The run is taken off the JavaScript
 * thread, and the promise settles when it ends.
 */
export async function run(
  document: object | string,
  settings: RunSettings = {},
): Promise<RunReport> {
  const { signal } = settings;
  const started = addon().startRun(
    textOf(document),
    settings.overwrite ?? false,
  );
  const interrupt = (): void => started.interrupt();
  if (signal?.aborted) {
    interrupt();
  }
  signal?.addEventListener("abort", interrupt, { once: true });
  try {
    const report = JSON.parse(await started.promise) as NativeReport;
    return {
      completedSteps: report.completed_steps,
      stopReason: stopReasons[report.stop_reason],
      time: report.time,
      cellCount: report.cell_count,
      output: report.output,
      periodicCheckpoints: report.periodic_checkpoints,
    };
  } catch (failure) {
    throw engineError(failure);
  } finally {
    signal?.removeEventListener("abort", interrupt);
  }
}
