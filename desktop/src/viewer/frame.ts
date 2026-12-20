import { fromEngine, type SceneFrame, type SceneSignalGrid } from "./scene.ts";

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

// A frame's header, as the engine's session interface writes it.
interface Header {
  readonly revision: number;
  readonly completedSteps: number;
  readonly biomass: number;
  readonly growth: NonNullable<SceneFrame["growth"]> | null;
  readonly scene: Omit<SceneFrame, "signalGrid"> & {
    readonly signalGrid: Omit<SceneSignalGrid, "levels"> | null;
  };
  // Whether the velocity faces follow the levels.
  readonly velocity: boolean;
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
  grid: Omit<SceneSignalGrid, "levels">,
  bytes: ArrayBuffer,
  velocity: boolean,
): SceneSignalGrid {
  const [nx, ny, nz] = grid.shape;
  const nLevels = grid.signalCount * nx * ny * nz;
  const nX = (nx + 1) * ny * nz;
  const nY = nx * (ny + 1) * nz;
  const nFaces = velocity ? nX + nY + nx * ny * (nz + 1) : 0;
  const byteLength = 4 * (nLevels + nFaces);
  if (bytes.byteLength !== byteLength) {
    throw new FrameError(
      `expected ${byteLength} bytes, got ${bytes.byteLength}`,
    );
  }
  const values = float32LittleEndian(bytes);
  const faces = values.subarray(nLevels);
  return {
    ...grid,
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
export function parseFrame(
  header: string,
  levels: ArrayBuffer = new ArrayBuffer(0),
): SessionFrame {
  const { revision, completedSteps, biomass, growth, scene, velocity } =
    fromEngine(JSON.parse(header)) as Header;
  return {
    revision,
    completedSteps,
    frame: {
      ...scene,
      signalGrid:
        scene.signalGrid === null
          ? null
          : signalGrid(scene.signalGrid, levels, velocity),
      biomass,
      ...(growth === null ? {} : { growth }),
    },
  };
}
