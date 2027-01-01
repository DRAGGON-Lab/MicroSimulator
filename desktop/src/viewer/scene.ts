import canonicalize from "canonicalize";

const SCENE_FORMAT = "microsimulator-scene";
const SCENE_VERSION = 3;
export const MAX_SCENE_BYTES = 1 << 30;

export type BackendKind = "cpu" | "metal" | "cuda";
export type BoundaryKind = "no_flux" | "fixed";
export type RegionKind = "outside" | "inside";
export type Vector3 = readonly [number, number, number];

export interface SceneBackend {
  readonly kind: BackendKind;
  readonly name: string;
  readonly device: string;
  readonly deviceIndex: number;
  readonly native: boolean;
}

export interface SceneCell {
  readonly id: string;
  readonly parentId: string | null;
  readonly slot: number;
  readonly position: Vector3;
  readonly direction: Vector3;
  readonly length: number;
  readonly radius: number;
  readonly growthRate: number;
  readonly cellType: number;
  readonly fixed: boolean;
  readonly species: readonly number[];
}

export interface ScenePlaneConstraint {
  readonly id: string;
  readonly point: Vector3;
  readonly inwardNormal: Vector3;
}

export interface SceneSphereConstraint {
  readonly id: string;
  readonly center: Vector3;
  readonly radius: number;
  readonly allowedRegion: RegionKind;
}

export interface SceneBoxConstraint {
  readonly id: string;
  readonly center: Vector3;
  readonly halfExtents: Vector3;
  readonly allowedRegion: RegionKind;
}

export interface SceneCylinderConstraint {
  readonly id: string;
  readonly center: Vector3;
  readonly radius: number;
  readonly halfHeight: number;
  readonly allowedRegion: RegionKind;
}

export interface SceneConstraints {
  readonly planes: readonly ScenePlaneConstraint[];
  readonly spheres: readonly SceneSphereConstraint[];
  readonly boxes: readonly SceneBoxConstraint[];
  readonly cylinders: readonly SceneCylinderConstraint[];
}

export interface SceneGridBoundary {
  readonly kind: BoundaryKind;
  readonly values: readonly number[];
}

export interface SceneSignalGrid {
  readonly signalCount: number;
  readonly shape: readonly [number, number, number];
  readonly origin: Vector3;
  readonly spacing: Vector3;
  readonly boundaries: Readonly<{
    xLower: SceneGridBoundary;
    xUpper: SceneGridBoundary;
    yLower: SceneGridBoundary;
    yUpper: SceneGridBoundary;
    zLower: SceneGridBoundary;
    zUpper: SceneGridBoundary;
  }>;
  /** One level per signal and site; a typed array when read from a session's frame. */
  readonly levels: ArrayLike<number>;
  /** MAC face velocities in x, y, z order when the simulation declares a field. */
  readonly velocityFaces?: readonly [Float32Array, Float32Array, Float32Array];
}

export type ChannelKind = "species" | "signals";
export interface ChannelMetadata {
  readonly species: readonly (string | null)[];
  readonly signals: readonly (string | null)[];
}

// Metadata arrays are readonly. Weak keys retain no discarded frame/history;
// resolving once also avoids rebuilding a whole group for every selector row.
const displayChannelLabels = new WeakMap<
  readonly (string | null)[],
  readonly string[]
>();

/** Presentation only. Numerical indices, never labels, identify channels. */
export function channelLabel(
  frame: SceneFrame,
  kind: ChannelKind,
  index: number,
): string {
  const labels = frame.channelMetadata[kind];
  if (!Number.isInteger(index) || index < 0 || index >= labels.length) {
    throw new RangeError(`${kind} channel ${index} is out of range`);
  }
  let resolved = displayChannelLabels.get(labels);
  if (resolved === undefined) {
    const names = labels.map((label, slot) =>
      label === null || label.trim() === ""
        ? `Channel ${slot}`
        : label.replace(/[\t\n\f\r ]+/g, " ").replace(/^ | $/g, ""),
    );
    const counts = new Map<string, number>();
    for (const name of names) counts.set(name, (counts.get(name) ?? 0) + 1);
    resolved = names.map((name, slot) =>
      counts.get(name)! > 1 ? `${name} [${slot}]` : name,
    );
    // A supplied name can imitate an automatically indexed duplicate, e.g.
    // ["GFP", "GFP", "GFP [0]"]. In that case index the entire group: the
    // distinct final indices guarantee uniqueness even for nested suffixes.
    if (new Set(resolved).size !== resolved.length) {
      resolved = names.map((name, slot) => `${name} [${slot}]`);
    }
    displayChannelLabels.set(labels, resolved);
  }
  return resolved[index]!;
}

export interface SceneMatrix {
  readonly signal: number;
  readonly mobileAmount: number;
  readonly coatings: readonly {
    slot: number;
    amount: number;
    thickness: number;
  }[];
  readonly film: readonly { face: number; amount: number }[];
  readonly fragments: readonly {
    id: string;
    position: Vector3;
    radius: number;
    amount: number;
    wallLinks: number;
    wallTension: number;
  }[];
}

export interface SceneFrame {
  readonly matrix?: readonly SceneMatrix[];
  readonly time: number;
  readonly backend: SceneBackend;
  readonly speciesCount: number;
  readonly channelMetadata: ChannelMetadata;
  readonly cells: readonly SceneCell[];
  // Live biomass in µm³ includes the length stored in elastic compression.
  readonly biomass?: number;
  // Available in live frames after a mechanical step, indexed by cell slot.
  readonly growth?: {
    readonly axialLoads: readonly number[];
    readonly loadedRates: readonly number[];
  };
  readonly constraints: SceneConstraints;
  readonly signalGrid: SceneSignalGrid | null;
}

export class SceneFormatError extends Error {
  public constructor(message: string) {
    super(message);
    this.name = "SceneFormatError";
  }
}

// Each key the engine writes, in this app's spelling. A frame repeats a few
// keys for every cell.
const spellings = new Map<string, string>();

function spelling(key: string): string {
  let held = spellings.get(key);
  if (held === undefined) {
    held = key.replace(/_([a-z])/g, (_, letter: string) =>
      letter.toUpperCase(),
    );
    spellings.set(key, held);
  }
  return held;
}

/**
 * A value the engine wrote, with every key in this app's spelling: the
 * engine's `parent_id` is `parentId` here. The two forms differ in nothing
 * else.
 */
export function fromEngine(value: unknown): unknown {
  if (typeof value !== "object" || value === null) {
    return value;
  }
  if (Array.isArray(value)) {
    // A list of numbers or text holds no key, and can be very long.
    return typeof value[0] === "object" ? value.map(fromEngine) : value;
  }
  const held: Record<string, unknown> = {};
  for (const key in value) {
    const member = (value as Record<string, unknown>)[key];
    held[spelling(key)] =
      typeof member === "object" ? fromEngine(member) : member;
  }
  return held;
}

async function sha256(value: string): Promise<string> {
  if (globalThis.crypto?.subtle === undefined) {
    throw new SceneFormatError(
      "SHA-256 verification requires the Web Crypto API",
    );
  }
  const digest = await globalThis.crypto.subtle.digest(
    "SHA-256",
    new TextEncoder().encode(value),
  );
  return [...new Uint8Array(digest)]
    .map((byte) => byte.toString(16).padStart(2, "0"))
    .join("");
}

/**
 * Reads a scene file. A frame whose digest matches is one the engine wrote,
 * so what it holds is taken as it is.
 */
export async function parseScene(source: string): Promise<SceneFrame> {
  if (new TextEncoder().encode(source).byteLength > MAX_SCENE_BYTES) {
    throw new SceneFormatError(
      `scene exceeds the ${MAX_SCENE_BYTES}-byte limit`,
    );
  }
  let root: {
    format?: unknown;
    version?: unknown;
    integrity?: { algorithm?: unknown; frame?: unknown };
    frame?: unknown;
  } | null;
  let canonical: string | undefined;
  try {
    root = JSON.parse(source);
    canonical = canonicalize(root?.frame);
  } catch (error) {
    const detail = error instanceof Error ? error.message : String(error);
    throw new SceneFormatError(`scene is not valid JSON: ${detail}`);
  }
  if (root?.format !== SCENE_FORMAT) {
    throw new SceneFormatError("not a MicroSimulator scene");
  }
  if (root.version !== SCENE_VERSION) {
    throw new SceneFormatError(
      `unsupported scene version ${String(root.version)}`,
    );
  }
  if (
    canonical === undefined ||
    root.integrity?.algorithm !== "sha256" ||
    (await sha256(canonical)) !== root.integrity.frame
  ) {
    throw new SceneFormatError("frame digest does not match");
  }
  return fromEngine(root.frame) as SceneFrame;
}
