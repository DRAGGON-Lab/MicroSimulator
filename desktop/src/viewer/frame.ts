import {
  parseSceneFrame,
  parseSignalGridLayout,
  signalGridLevelCount,
  type SceneFrame,
  type SceneSignalGrid,
} from "./scene.ts";

/** One frame of a session: where the run stands, and the scene to draw. */
export interface SessionFrame {
  readonly revision: number;
  readonly completedSteps: number;
  readonly frame: SceneFrame;
}

export class FrameError extends Error {
  public constructor(message: string) {
    super(message);
    this.name = "FrameError";
  }
}

function fail(path: string, message: string): never {
  throw new FrameError(`${path}: ${message}`);
}

function record(value: unknown, path: string): Record<string, unknown> {
  if (typeof value !== "object" || value === null || Array.isArray(value)) {
    return fail(path, "expected an object");
  }
  return value as Record<string, unknown>;
}

function exactKeys(
  value: Record<string, unknown>,
  path: string,
  expected: readonly string[],
): void {
  const allowed = new Set(expected);
  const missing = expected.filter((key) => !(key in value));
  const unknown = Object.keys(value).filter((key) => !allowed.has(key));
  if (missing.length > 0) {
    fail(path, `missing keys ${JSON.stringify(missing.toSorted())}`);
  }
  if (unknown.length > 0) {
    fail(path, `unknown keys ${JSON.stringify(unknown.toSorted())}`);
  }
}

function nonnegativeInteger(value: unknown, path: string): number {
  if (typeof value !== "number" || !Number.isSafeInteger(value) || value < 0) {
    return fail(path, "expected a non-negative safe integer");
  }
  return value;
}

function cellValues(value: unknown, size: number, path: string): number[] {
  if (
    !Array.isArray(value) ||
    value.length !== size ||
    !value.every(Number.isFinite)
  ) {
    return fail(path, "expected one finite value per cell");
  }
  return value as number[];
}

function growthOf(
  value: unknown,
  cells: number,
): NonNullable<SceneFrame["growth"]> {
  const growth = record(value, "$.growth");
  exactKeys(growth, "$.growth", ["axial_loads", "loaded_rates"]);
  return {
    axialLoads: cellValues(growth.axial_loads, cells, "$.growth.axial_loads"),
    loadedRates: cellValues(
      growth.loaded_rates,
      cells,
      "$.growth.loaded_rates",
    ),
  };
}

function boolean(value: unknown, path: string): boolean {
  if (typeof value !== "boolean") {
    return fail(path, "expected a Boolean");
  }
  return value;
}

/** Little-endian float32 bytes as numbers, on a host of either byte order. */
function float32LittleEndian(bytes: ArrayBuffer): Float32Array {
  const hostIsLittleEndian =
    new Uint8Array(new Uint16Array([1]).buffer)[0] === 1;
  if (hostIsLittleEndian) {
    return new Float32Array(bytes);
  }
  const view = new DataView(bytes);
  const values = new Float32Array(bytes.byteLength / 4);
  for (let index = 0; index < values.length; index += 1) {
    values[index] = view.getFloat32(index * 4, true);
  }
  return values;
}

/**
 * The signal grid a header describes, holding the levels, and the velocity
 * faces when the header says they follow, that came as bytes.
 */
function signalGrid(
  value: unknown,
  path: string,
  bytes: ArrayBuffer | undefined,
  velocity: boolean,
): SceneSignalGrid | null {
  if (value === null) {
    return bytes === undefined
      ? null
      : fail(path, "levels arrived for a frame without a grid");
  }
  const described = record(value, path);
  exactKeys(described, path, [
    "signal_count",
    "shape",
    "origin",
    "spacing",
    "boundaries",
  ]);
  const layout = parseSignalGridLayout(described, path);
  const nLevels = signalGridLevelCount(layout);
  const [nx, ny, nz] = layout.shape;
  const nX = (nx + 1) * ny * nz;
  const nY = nx * (ny + 1) * nz;
  const nFaces = velocity ? nX + nY + nx * ny * (nz + 1) : 0;
  if (bytes === undefined)
    return fail(path, "the frame's levels did not arrive");
  const byteLength = 4 * (nLevels + nFaces);
  if (bytes.byteLength !== byteLength)
    return fail(path, `expected ${byteLength} bytes, got ${bytes.byteLength}`);
  const values = float32LittleEndian(bytes);
  if (!values.every(Number.isFinite))
    return fail(path, "expected finite values");
  const faces = values.subarray(nLevels);
  return {
    ...layout,
    levels: values.subarray(0, nLevels),
    ...(velocity
      ? {
          velocityFaces: [
            faces.subarray(0, nX),
            faces.subarray(nX, nX + nY),
            faces.subarray(nX + nY),
          ] as const,
        }
      : {}),
  };
}

/**
 * Reads one frame of a session. `header` is the frame's JSON text, and
 * `levels` the bytes that follow it when its scene has a signal grid.
 */
export function parseFrame(header: string, levels?: ArrayBuffer): SessionFrame {
  let value: unknown;
  try {
    value = JSON.parse(header) as unknown;
  } catch {
    return fail("$", "the header is not valid JSON");
  }
  const message = record(value, "$");
  exactKeys(message, "$", [
    "revision",
    "completed_steps",
    "biomass",
    "growth",
    "scene",
    "velocity",
  ]);
  const velocity = boolean(message.velocity, "$.velocity");
  const scene = parseSceneFrame(message.scene, "$.scene", (grid, path) =>
    signalGrid(grid, path, levels, velocity),
  );
  const { biomass } = message;
  if (typeof biomass !== "number" || !Number.isFinite(biomass) || biomass < 0) {
    return fail("$.biomass", "expected a finite non-negative volume");
  }
  return {
    revision: nonnegativeInteger(message.revision, "$.revision"),
    completedSteps: nonnegativeInteger(
      message.completed_steps,
      "$.completed_steps",
    ),
    frame: {
      ...scene,
      biomass,
      ...(message.growth === null
        ? {}
        : { growth: growthOf(message.growth, scene.cells.length) }),
    },
  };
}
