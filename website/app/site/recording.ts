// A recorded run of the engine, as `scripts/record_trap.py` writes it: every
// cell of every frame, and the flow through the device's mid-plane. The home
// page plays it back, so what it shows is what the engine computed.

// What the file says of itself. Places are in the view's own axes: along
// the channel, then across it.
export interface RecordingHeader {
  source: string;
  backend: string;
  device: string;
  timeStep: number;
  cellInterval: number;
  flowInterval: number;
  positionScale: number;
  lengthScale: number;
  growthMin: number;
  growthMax: number;
  speedScale: number;
  radius: number;
  // A box as its center along and across, and its half extents.
  fluid: Box;
  walls: Box[];
  flow: {
    across: number;
    along: number;
    origin: [number, number];
    spacing: [number, number];
    count: number;
  };
  frames: { time: number; cells: number }[];
}

export type Box = [
  along: number,
  across: number,
  halfAlong: number,
  halfAcross: number,
];

export interface Cell {
  x: number;
  y: number;
  angle: number;
  length: number;
  // From 0, the least growth rate in the run, to 1, the greatest.
  growth: number;
}

const cellBytes = 10;

export class Recording {
  readonly header: RecordingHeader;
  // 1 where the flow runs along the view's axis, and -1 where it runs
  // against it and the view is mirrored so that it reads left to right.
  readonly sense: 1 | -1;
  // The fastest flow in the slice when the run began.
  readonly referencePeak: number;
  private readonly view: DataView;
  private readonly offsets: number[] = [];
  private readonly flows: Int8Array;
  private readonly sites: number;

  constructor(buffer: ArrayBuffer) {
    const view = new DataView(buffer);
    const length = view.getUint32(0, true);
    this.header = JSON.parse(
      new TextDecoder().decode(new Uint8Array(buffer, 4, length)),
    ) as RecordingHeader;
    this.view = view;
    let offset = 4 + length;
    for (const frame of this.header.frames) {
      this.offsets.push(offset);
      offset += frame.cells * cellBytes;
    }
    this.sites = this.header.flow.across * this.header.flow.along;
    this.flows = new Int8Array(buffer, offset);

    let along = 0;
    let peak = 0;
    for (let site = 0; site < this.sites; site += 1) {
      const u = this.flows[site * 2] ?? 0;
      const v = this.flows[site * 2 + 1] ?? 0;
      along += u;
      peak = Math.max(peak, Math.hypot(u, v));
    }
    this.sense = along >= 0 ? 1 : -1;
    this.referencePeak = (peak / 127) * this.header.speedScale;
  }

  get frameCount(): number {
    return this.header.frames.length;
  }

  private read(frame: number, index: number, into: Cell): number {
    const at = (this.offsets[frame] ?? 0) + index * cellBytes;
    const { positionScale, lengthScale } = this.header;
    const angle = (this.view.getInt16(at + 4, true) / 32767) * Math.PI;
    into.x = (this.sense * this.view.getInt16(at, true)) / positionScale;
    into.y = this.view.getInt16(at + 2, true) / positionScale;
    into.angle = this.sense === 1 ? angle : Math.PI - angle;
    into.length = (this.view.getUint8(at + 8) / 255) * lengthScale;
    into.growth = this.view.getUint8(at + 9) / 255;
    return this.view.getUint16(at + 6, true);
  }

  /**
   * The cells at a moment between two frames. A cell that is in both is
   * drawn part of the way from one to the other. A cell that divides or
   * leaves before the next frame stays as it is until then, and a daughter
   * is there from the frame it was born in, as the engine made it.
   */
  cells(position: number, each: (cell: Cell) => void): number {
    const frame = Math.min(this.frameCount - 1, Math.floor(position));
    const next = Math.min(this.frameCount - 1, frame + 1);
    const part = position - frame;
    const count = this.header.frames[frame]?.cells ?? 0;
    const later = new Map<number, number>();
    const cell: Cell = { x: 0, y: 0, angle: 0, length: 0, growth: 0 };
    const then: Cell = { x: 0, y: 0, angle: 0, length: 0, growth: 0 };
    if (next !== frame && part > 0) {
      const ahead = this.header.frames[next]?.cells ?? 0;
      for (let index = 0; index < ahead; index += 1) {
        later.set(this.read(next, index, then), index);
      }
    }
    for (let index = 0; index < count; index += 1) {
      const id = this.read(frame, index, cell);
      const match = later.get(id);
      if (match !== undefined) {
        this.read(next, match, then);
        const same =
          then.length > 0.8 * cell.length &&
          Math.hypot(then.x - cell.x, then.y - cell.y) < 4;
        if (same) {
          // A rod has no head, so its angle is taken the short way round.
          let turn = (then.angle - cell.angle) % Math.PI;
          if (turn > Math.PI / 2) {
            turn -= Math.PI;
          } else if (turn < -Math.PI / 2) {
            turn += Math.PI;
          }
          cell.x += (then.x - cell.x) * part;
          cell.y += (then.y - cell.y) * part;
          cell.angle += turn * part;
          cell.length += (then.length - cell.length) * part;
          cell.growth += (then.growth - cell.growth) * part;
        }
      }
      each(cell);
    }
    return count;
  }

  time(position: number): number {
    const frame = Math.min(this.frameCount - 1, Math.floor(position));
    const next = Math.min(this.frameCount - 1, frame + 1);
    const a = this.header.frames[frame]?.time ?? 0;
    const b = this.header.frames[next]?.time ?? a;
    return a + (b - a) * (position - frame);
  }

  /**
   * The flow at a moment, between the two captures around it, written into
   * `into` as pairs: along the view, then across it. Returns the greatest
   * change from the flow when the run began, having written each site's
   * change into `change`.
   */
  flow(position: number, into: Float32Array, change: Float32Array): number {
    const { flowInterval, cellInterval, speedScale, flow } = this.header;
    const at = Math.min(
      flow.count - 1,
      (position * cellInterval) / flowInterval,
    );
    const first = Math.floor(at);
    const second = Math.min(flow.count - 1, first + 1);
    const part = at - first;
    // The flow when the run began is stored ahead of the captures.
    const a = (first + 1) * this.sites * 2;
    const b = (second + 1) * this.sites * 2;
    const unit = speedScale / 127;
    let peak = 0;
    for (let site = 0; site < this.sites; site += 1) {
      const u0 = this.flows[site * 2] ?? 0;
      const v0 = this.flows[site * 2 + 1] ?? 0;
      const ua = this.flows[a + site * 2] ?? 0;
      const va = this.flows[a + site * 2 + 1] ?? 0;
      const u = ua + ((this.flows[b + site * 2] ?? 0) - ua) * part;
      const v = va + ((this.flows[b + site * 2 + 1] ?? 0) - va) * part;
      into[site * 2] = this.sense * u * unit;
      into[site * 2 + 1] = v * unit;
      const changed = Math.hypot(u - u0, v - v0) * unit;
      change[site] = changed;
      peak = Math.max(peak, changed);
    }
    return peak;
  }

  // Where a site of the flow's slice is in the view.
  site(x: number, y: number): readonly [column: number, row: number] {
    const { origin, spacing } = this.header.flow;
    return [
      (this.sense * x - origin[0]) / spacing[0],
      (y - origin[1]) / spacing[1],
    ];
  }
}

type Stops = ReadonlyArray<readonly [number, number, number, number]>;

// The colors of the kit's scalar ramp, low to high.
const levelRamp: Stops = [
  [68, 1, 84, 255],
  [59, 82, 139, 255],
  [33, 145, 140, 255],
  [94, 201, 98, 255],
  [253, 231, 37, 255],
];

/** The ground a run is drawn on, which the page's theme decides. */
export type Ground = "dark" | "light";

// The colors of the kit's ramps for a flow's change, none to most. No change
// is clear, and more of it stands further from the ground: brighter on the
// dark one, darker on the light one.
const changeRamps: Record<Ground, Stops> = {
  dark: [
    [112, 40, 115, 0],
    [206, 63, 111, 152],
    [255, 116, 74, 202],
    [255, 171, 92, 209],
    [255, 219, 152, 220],
  ],
  light: [
    [255, 179, 138, 0],
    [255, 179, 138, 152],
    [255, 116, 74, 202],
    [206, 63, 111, 216],
    [112, 40, 115, 230],
  ],
};

function along(stops: Stops, value: number): [number, number, number, number] {
  const at = Math.min(1, Math.max(0, value)) * (stops.length - 1);
  const index = Math.min(stops.length - 2, Math.floor(at));
  const low = stops[index] ?? [0, 0, 0, 0];
  const high = stops[index + 1] ?? low;
  const mix = at - index;
  return [0, 1, 2, 3].map((i) =>
    Math.round((low[i] ?? 0) + ((high[i] ?? 0) - (low[i] ?? 0)) * mix),
  ) as [number, number, number, number];
}

export function levelColor(value: number): string {
  const [r, g, b] = along(levelRamp, value);
  return `rgb(${r} ${g} ${b})`;
}

export function changeColor(
  value: number,
  ground: Ground,
): [number, number, number, number] {
  return along(changeRamps[ground], value);
}
