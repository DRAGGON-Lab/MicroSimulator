import {
  parseChannelLabels,
  parseScene,
  parseSignalGridLayout,
  signalGridLevelCount,
  type SceneFrame,
} from "./scene.ts";

/** One frame of a session: where the run stands, and the scene to draw. */
export interface SessionFrame {
  readonly revision: number;
  readonly completedSteps: number;
  readonly playing: boolean;
  readonly checkpointEnabled: boolean;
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

function boolean(value: unknown, path: string): boolean {
  if (typeof value !== "boolean") {
    return fail(path, "expected a Boolean");
  }
  return value;
}

function string(value: unknown, path: string): string {
  if (typeof value !== "string" || value.length === 0) {
    return fail(path, "expected a non-empty string");
  }
  return value;
}

function hex(bytes: ArrayBuffer): string {
  return [...new Uint8Array(bytes)]
    .map((byte) => byte.toString(16).padStart(2, "0"))
    .join("");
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

/** Each block in the single grid payload has its own shape-derived length and digest. */
function blockDigest(
  description: unknown,
  path: string,
  byteLength: number,
): string {
  const stated = record(description, path);
  exactKeys(stated, path, ["encoding", "byte_length", "sha256"]);
  if (stated.encoding !== "float32-le")
    return fail(path, "unsupported float encoding");
  if (nonnegativeInteger(stated.byte_length, path) !== byteLength)
    return fail(path, `expected ${byteLength} bytes for the grid`);
  return string(stated.sha256, `${path}.sha256`);
}

async function verifiedFloats(
  bytes: ArrayBuffer,
  digest: string,
  path: string,
): Promise<Float32Array> {
  if (hex(await crypto.subtle.digest("SHA-256", bytes)) !== digest)
    return fail(
      path,
      `${path.endsWith("levels") ? "level" : "velocity"} digest does not match`,
    );
  const values = float32LittleEndian(bytes);
  if (!values.every(Number.isFinite))
    return fail(path, "expected finite values");
  return values;
}

/**
 * The frame a header and its levels describe: the header's scene, with the
 * signal grid the header describes holding the levels that came as bytes.
 */
async function sessionFrame(
  message: Record<string, unknown>,
  levels: ArrayBuffer | undefined,
): Promise<SceneFrame> {
  const scene = await parseScene(JSON.stringify(message.scene));
  if (message.signal_grid === null) {
    if (levels !== undefined) {
      return fail("$.signal_grid", "levels arrived for a frame without a grid");
    }
    return scene;
  }
  const path = "$.signal_grid";
  const described = record(message.signal_grid, path);
  exactKeys(described, path, [
    "signal_count",
    "shape",
    "origin",
    "spacing",
    "boundaries",
    "labels",
    "levels",
    ...("velocity_faces" in described ? ["velocity_faces"] : []),
  ]);
  if (scene.signalGrid !== null) {
    return fail(path, "the frame's scene already holds a signal grid");
  }
  const layout = parseSignalGridLayout(described, path);
  const labels = parseChannelLabels(
    described.labels,
    `${path}.labels`,
    layout.signalCount,
  );
  const nLevels = signalGridLevelCount(layout);
  const levelDigest = blockDigest(
    described.levels,
    `${path}.levels`,
    nLevels * 4,
  );
  const [nx, ny, nz] = layout.shape;
  const nX = (nx + 1) * ny * nz;
  const nY = nx * (ny + 1) * nz;
  const nFaces = nX + nY + nx * ny * (nz + 1);
  const velocityDigest =
    "velocity_faces" in described
      ? blockDigest(
          described.velocity_faces,
          `${path}.velocity_faces`,
          nFaces * 4,
        )
      : null;
  const byteLength = 4 * (nLevels + (velocityDigest === null ? 0 : nFaces));
  if (levels === undefined)
    return fail(`${path}.levels`, "the frame's levels did not arrive");
  if (levels.byteLength !== byteLength)
    return fail(path, `expected ${byteLength} bytes, got ${levels.byteLength}`);
  const values = await verifiedFloats(
    velocityDigest === null ? levels : levels.slice(0, nLevels * 4),
    levelDigest,
    `${path}.levels`,
  );
  let velocityFaces:
    readonly [Float32Array, Float32Array, Float32Array] | undefined;
  if (velocityDigest !== null) {
    const faces = await verifiedFloats(
      levels.slice(nLevels * 4),
      velocityDigest,
      `${path}.velocity_faces`,
    );
    velocityFaces = [
      faces.subarray(0, nX),
      faces.subarray(nX, nX + nY),
      faces.subarray(nX + nY),
    ];
  }
  return {
    ...scene,
    channelMetadata: {
      species: scene.channelMetadata.species,
      signals: labels,
    },
    signalGrid: {
      ...layout,
      levels: values,
      ...(velocityFaces ? { velocityFaces } : {}),
    },
  };
}

/**
 * Reads one frame of a session. `header` is the frame's JSON text, and
 * `levels` the bytes that follow it when its signal grid is not null.
 */
export async function parseFrame(
  header: string,
  levels?: ArrayBuffer,
): Promise<SessionFrame> {
  let value: unknown;
  try {
    value = JSON.parse(header) as unknown;
  } catch {
    return fail("$", "the header is not valid JSON");
  }
  const message = record(value, "$");
  exactKeys(message, "$", [
    "type",
    "revision",
    "completed_steps",
    "playing",
    "checkpoint_enabled",
    ...("biomass" in message ? ["biomass"] : []),
    ...("growth" in message ? ["growth"] : []),
    "scene",
    "signal_grid",
  ]);
  if (message.type !== "frame") {
    return fail("$.type", "expected a frame");
  }
  let frame = await sessionFrame(message, levels);
  if ("biomass" in message) {
    const { biomass } = message;
    if (
      typeof biomass !== "number" ||
      !Number.isFinite(biomass) ||
      biomass < 0
    ) {
      return fail("$.biomass", "expected a finite non-negative volume");
    }
    frame = { ...frame, biomass };
  }
  if ("growth" in message) {
    const growth = record(message.growth, "$.growth");
    exactKeys(growth, "$.growth", ["axial_loads", "loaded_rates"]);
    const n = frame.cells.length;
    frame = {
      ...frame,
      growth: {
        axialLoads: cellValues(growth.axial_loads, n, "$.growth.axial_loads"),
        loadedRates: cellValues(
          growth.loaded_rates,
          n,
          "$.growth.loaded_rates",
        ),
      },
    };
  }
  return {
    revision: nonnegativeInteger(message.revision, "$.revision"),
    completedSteps: nonnegativeInteger(
      message.completed_steps,
      "$.completed_steps",
    ),
    playing: boolean(message.playing, "$.playing"),
    checkpointEnabled: boolean(
      message.checkpoint_enabled,
      "$.checkpoint_enabled",
    ),
    frame,
  };
}
