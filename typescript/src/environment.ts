// Environments: a device, the media it carries, and how its signals are
// discretized.

import {
  abs,
  cell,
  Expr,
  ModelError,
  type ExprLike,
  type Signal,
} from "./expr.ts";
import type * as documents from "./generated/documents.ts";

// The concentration entering with a medium, as a function of model time.
export type InletSchedule = NonNullable<documents.Medium["inlet"]>;

// What a medium carries of one signal. A number for `inlet` is a
// concentration that does not change.
export interface Medium {
  diffusion?: number;
  inlet?: InletSchedule | number;
  outlet?: number;
  initial?: number;
}

type Signals = NonNullable<documents.Numerics["signals"]>;
export type SignalIntegration = NonNullable<Signals["integration"]>;
export type SignalAdvection = NonNullable<Signals["advection"]>;
export type SignalSolver = NonNullable<Signals["solver"]>;
/** A well-mixed volume of liquid behind ports of a layout. */
export type Reservoir = NonNullable<
  documents.Environment["reservoirs"]
>[number];
/** The liquid a device carries: `viscosity` in Pa·s and `density` in kg/m³. */
export type Fluid = NonNullable<documents.Environment["fluid"]>;
/**
 * What a device's walls are to a cell they press on: `friction`, a force per
 * unit speed, per unit of the cell's length, and per unit of the force a wall
 * presses with.
 */
export type Surface = NonNullable<documents.Environment["surface"]>;
export type Face = NonNullable<documents.Port["side"]>;

// An opening in one side of a layout. `media` gives the concentration of each
// named signal just outside the port.
export interface LayoutPort extends Omit<documents.Port, "media"> {
  media?: Readonly<Record<string, number>>;
}

export interface LayoutOptions extends Omit<
  documents.LayoutDevice,
  "type" | "ports"
> {
  ports?: readonly LayoutPort[];
  // The tolerance of the flow through the ports.
  flowTolerance?: number;
}

/**
 * A baseline concentration that steps to `pulse` at `start` and back to the
 * baseline at `end`.
 */
export function pulse(
  baseline: number,
  pulse: number,
  start: number,
  end: number,
): InletSchedule {
  return { initial: baseline, times: [start, end], values: [pulse, baseline] };
}

/**
 * Where the cells live: a device, the media that flow through it, and the
 * lattice its signals are solved on. Each verb returns the environment, so
 * that they chain.
 */
export class Environment {
  readonly #device: documents.Device | undefined;
  readonly #media: documents.Medium[] = [];
  readonly #portTolerance: number | undefined;
  #flowSpeed: number | undefined;
  #fluid: Fluid | undefined;
  #surface: Surface | undefined;
  readonly #reservoirs: Reservoir[] = [];
  #removal: Expr | undefined;
  #spacing: documents.Vec3 | undefined;
  #integration: SignalIntegration | undefined;
  #advection: SignalAdvection | undefined;
  #solver: SignalSolver | undefined;

  constructor(device?: documents.Device, portTolerance?: number) {
    this.#device = device;
    this.#portTolerance = portTolerance;
  }

  // Media moves through the device at this mean speed.
  flowing(meanSpeed: number): this {
    if (!Number.isFinite(meanSpeed)) {
      throw new ModelError("a device's flow speed must be finite");
    }
    this.#flowSpeed = meanSpeed;
    return this;
  }

  // The media carry a signal. Carrying a signal again replaces its medium.
  carrying(signal: Signal, medium: Medium = {}): this {
    const { inlet, ...rest } = medium;
    const held: documents.Medium = { signal: signal.name, ...rest };
    if (inlet !== undefined) {
      held.inlet = typeof inlet === "number" ? { initial: inlet } : inlet;
    }
    const at = this.#media.findIndex((entry) => entry.signal === signal.name);
    if (at === -1) {
      this.#media.push(held);
    } else {
      this.#media[at] = held;
    }
    return this;
  }

  // Cells for which the condition is not zero leave the model. A second
  // condition adds to the first.
  removingCellsWhere(condition: ExprLike): this {
    this.#removal =
      this.#removal === undefined
        ? Expr.of(condition)
        : this.#removal.or(condition);
    return this;
  }

  // Cells farther than this along y from the device's center leave the model.
  washingOutBeyond(distance: number): this {
    if (!(Number.isFinite(distance) && distance > 0)) {
      throw new ModelError("a washout distance must be positive and finite");
    }
    return this.removingCellsWhere(abs(cell.y).greaterThan(distance));
  }

  // The spacing of the signal lattice along x, y, and z.
  resolvedAt(spacing: documents.Vec3): this {
    if (!spacing.every((value) => Number.isFinite(value) && value > 0)) {
      throw new ModelError("lattice spacing must be positive and finite");
    }
    this.#spacing = spacing;
    return this;
  }

  // How signals are advanced in time.
  integrating(kind: SignalIntegration): this {
    this.#integration = kind;
    return this;
  }

  // How a face's advective flux takes its concentration.
  advecting(scheme: SignalAdvection): this {
    this.#advection = scheme;
    return this;
  }

  // The limits of the signal solve.
  solving(solver: SignalSolver): this {
    this.#solver = solver;
    return this;
  }

  // The liquid the device carries.
  withFluid(fluid: Fluid): this {
    const { viscosity, density } = fluid;
    if (
      viscosity !== undefined &&
      !(Number.isFinite(viscosity) && viscosity > 0)
    ) {
      throw new ModelError("a fluid needs a finite, positive viscosity");
    }
    if (density !== undefined && !(Number.isFinite(density) && density >= 0)) {
      throw new ModelError("a fluid needs a finite, non-negative density");
    }
    this.#fluid = fluid;
    return this;
  }

  // What the device's walls are to a cell they press on.
  withSurface(surface: Surface): this {
    const { friction } = surface;
    if (
      friction !== undefined &&
      !(Number.isFinite(friction) && friction >= 0)
    ) {
      throw new ModelError("a surface needs a finite, non-negative friction");
    }
    this.#surface = surface;
    return this;
  }

  // A reservoir that ports of the device may open onto. A reservoir of a name
  // already held replaces it.
  withReservoir(reservoir: Reservoir): this {
    if (!(reservoir.volume > 0)) {
      throw new ModelError(
        `reservoir '${reservoir.name}' needs a positive volume`,
      );
    }
    const at = this.#reservoirs.findIndex(
      (held) => held.name === reservoir.name,
    );
    if (at === -1) {
      this.#reservoirs.push(reservoir);
    } else {
      this.#reservoirs[at] = reservoir;
    }
    return this;
  }

  // The environment as a document holds it.
  toJSON(): documents.Environment {
    const held: documents.Environment = {};
    if (this.#device !== undefined) {
      held.device = this.#device;
    }
    if (this.#reservoirs.length > 0) {
      held.reservoirs = this.#reservoirs;
    }
    if (this.#fluid !== undefined) {
      held.fluid = this.#fluid;
    }
    if (this.#surface !== undefined) {
      held.surface = this.#surface;
    }
    if (this.#flowSpeed !== undefined) {
      held.flowSpeed = this.#flowSpeed;
    }
    if (this.#media.length > 0) {
      held.media = this.#media;
    }
    if (this.#removal !== undefined) {
      held.removal = this.#removal.toJSON();
    }
    return structuredClone(held);
  }

  // The numerical settings the environment states, as a document's numerics
  // hold them.
  numerics(): documents.Numerics {
    const held: documents.Numerics = {};
    if (this.#spacing !== undefined) {
      held.lattice = { spacing: this.#spacing };
    }
    const signals: Signals = {};
    if (this.#integration !== undefined) {
      signals.integration = this.#integration;
    }
    if (this.#advection !== undefined) {
      signals.advection = this.#advection;
    }
    if (this.#solver !== undefined) {
      signals.solver = this.#solver;
    }
    if (Object.keys(signals).length > 0) {
      held.signals = signals;
    }
    if (this.#portTolerance !== undefined) {
      held.flow = { portTolerance: this.#portTolerance };
    }
    return structuredClone(held);
  }
}

/**
 * An open-sided cell trap beside a straight flow channel. The trap is
 * `trap[0]` deep, `trap[1]` wide, and `trap[2]` high, with its open face at
 * x = 0, and media flows along +y.
 */
export function trapChannel(
  options: Omit<documents.TrapChannelDevice, "type"> = {},
): Environment {
  return new Environment({ type: "TrapChannel", ...options });
}

// A shallow monolayer cavity beside a tall channel.
export function biopixelTrap(
  options: Omit<documents.BiopixelTrapDevice, "type"> = {},
): Environment {
  return new Environment({ type: "BiopixelTrap", ...options });
}

/**
 * Fluid drawn as boxes standing on a common floor at z = 0, such as a window
 * of a chip design, spanning 0 to `size[0]` in x and 0 to `size[1]` in y.
 */
export function layout(options: LayoutOptions): Environment {
  const { ports, flowTolerance, ...rest } = options;
  const device: documents.LayoutDevice = { type: "Layout", ...rest };
  if (ports !== undefined) {
    device.ports = ports.map(({ media, ...port }) =>
      media === undefined
        ? port
        : {
            ...port,
            media: Object.entries(media).map(([name, value]) => ({
              name,
              value,
            })),
          },
    );
  }
  return new Environment(device, flowTolerance);
}

// A cylinder about the z axis that holds the cells inside it.
export function dish(
  options: Omit<documents.DishDevice, "type"> = {},
): Environment {
  return new Environment({ type: "Dish", ...options });
}

// A floor at z = 0 with open space above it.
export function substrate(
  options: Omit<documents.SubstrateDevice, "type"> = {},
): Environment {
  return new Environment({ type: "Substrate", ...options });
}

// Walls stated one by one, around an optional lattice for signals.
export function chamber(
  options: Omit<documents.ChamberDevice, "type"> = {},
): Environment {
  return new Environment({ type: "Chamber", ...options });
}
