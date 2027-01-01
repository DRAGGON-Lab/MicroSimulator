// Strains: what a kind of cell does, stated with one verb for each rule.

import {
  Expr,
  ModelError,
  type ExprLike,
  type Property,
  type Signal,
  type Species,
} from "./expr.ts";
import type * as documents from "./generated/documents.ts";
import { coatingKey } from "./normalize.ts";

export type Jitter = NonNullable<documents.Strain["jitter"]>;
export type DivisionAxis = NonNullable<documents.Strain["divisionAxis"]>;

// A random quantity drawn afresh wherever it is used.
export class Distribution {
  readonly #held: documents.Distribution;

  private constructor(held: documents.Distribution) {
    this.#held = held;
  }

  // The distribution a number or a distribution stands for: a number is
  // drawn as itself.
  static of(value: Distribution | number): Distribution {
    return value instanceof Distribution ? value : constant(value);
  }

  static from(held: documents.Distribution): Distribution {
    const { minimum, maximum } = held;
    for (const value of Object.values(held)) {
      if (typeof value === "number" && !Number.isFinite(value)) {
        throw new ModelError("a distribution's parameters must be finite");
      }
    }
    if (held.type === "Uniform" && held.upper < held.lower) {
      throw new ModelError(
        "a uniform distribution's upper bound must not be below its lower bound",
      );
    }
    if (held.type === "Normal" && held.deviation < 0) {
      throw new ModelError(
        "a normal distribution's deviation must not be negative",
      );
    }
    if (minimum !== undefined && maximum !== undefined && maximum < minimum) {
      throw new ModelError("a distribution's bounds must be ordered");
    }
    return new Distribution(held);
  }

  // A draw below the bound takes the bound.
  atLeast(bound: number): Distribution {
    return Distribution.from({ ...this.#held, minimum: bound });
  }

  // A draw above the bound takes the bound.
  atMost(bound: number): Distribution {
    return Distribution.from({ ...this.#held, maximum: bound });
  }

  toJSON(): documents.Distribution {
    return this.#held;
  }
}

export function constant(value: number): Distribution {
  return Distribution.from({ type: "Constant", value });
}

// Evenly between the bounds.
export function uniform(lower: number, upper: number): Distribution {
  return Distribution.from({ type: "Uniform", lower, upper });
}

// Normally about the mean, with a standard deviation.
export function normal(mean: number, deviation: number): Distribution {
  return Distribution.from({ type: "Normal", mean, deviation });
}

// The factor each daughter takes of what its parent held: evenly between the
// bounds.
export function noisy(lower: number, upper: number): Distribution {
  return uniform(lower, upper);
}

// How far apart two cells can be and still act on each other by contact, where
// a model does not say.
const contactReach = 0.1;

// What makes a cell of one strain become a cell of another.
export interface Trigger {
  readonly neighbors: readonly string[];
  readonly rate: number;
  readonly reach: number;
  readonly condition?: Expr;
}

// At `rate`, per unit time, for each neighbor the cell touches whose strain is
// listed. The rate falls in proportion to the gap between two cells, to nothing
// at `reach`.
export function onContactWith(
  neighbors: ReadonlyArray<Strain | string>,
  rate: number,
  reach = contactReach,
): Trigger {
  if (!(rate >= 0 && Number.isFinite(rate))) {
    throw new ModelError("a contact rate must be finite and non-negative");
  }
  if (!(reach > 0 && Number.isFinite(reach))) {
    throw new ModelError("the reach of a contact must be finite and positive");
  }
  if (neighbors.length === 0) {
    throw new ModelError(
      "a contact trigger needs at least one neighboring strain",
    );
  }
  return {
    neighbors: neighbors.map((neighbor) =>
      typeof neighbor === "string" ? neighbor : neighbor.name,
    ),
    rate,
    reach,
  };
}

// When the condition is not zero.
export function when(condition: ExprLike): Trigger {
  return {
    neighbors: [],
    rate: 0,
    reach: contactReach,
    condition: Expr.of(condition),
  };
}

type Named<Value> = Array<{ name: string; value: Value }>;

// Sets the value an entry of a named list has, in place when the name is
// already there and at the end when it is new.
function put<Value>(entries: Named<Value>, name: string, value: Value): void {
  const found = entries.find((entry) => entry.name === name);
  if (found === undefined) {
    entries.push({ name, value });
  } else {
    found.value = value;
  }
}

/**
 * A kind of cell and what it does. Each verb states one rule and returns the
 * strain, so that rules chain.
 */
export class Strain {
  readonly name: string;
  readonly #rules: documents.Strain;
  readonly #coatings = new Map<string, string>();

  constructor(name: string) {
    if (name === "") {
      throw new ModelError("a strain needs a name");
    }
    this.name = name;
    this.#rules = { name };
  }

  // Grows at this rate, per unit time, as a fraction of its biomass.
  grows(rate: ExprLike): this {
    this.#rules.growth = Expr.of(rate).toJSON();
    return this;
  }

  // Makes a species at this rate. Growth dilutes it besides.
  expresses(species: Species, rate: ExprLike): this {
    put((this.#rules.expression ??= []), species.name, Expr.of(rate).toJSON());
    if (species.cellAdhesion) {
      put(
        (this.#rules.cellAdhesion ??= []),
        species.name,
        species.cellAdhesion,
      );
    } else if (this.#rules.cellAdhesion) {
      this.#rules.cellAdhesion = this.#rules.cellAdhesion.filter(
        (entry) => entry.name !== species.name,
      );
      if (!this.#rules.cellAdhesion.length) delete this.#rules.cellAdhesion;
    }
    return this;
  }

  // Strain documents only retain the name. Keep explicit material claims
  // until the complete model's media are available.
  #rememberCoating(signal: Signal): void {
    if (!signal.coating) return;
    const key = coatingKey(signal.coating);
    const previous = this.#coatings.get(signal.name);
    if (previous !== undefined && previous !== key)
      throw new ModelError(
        `conflicting coating definitions for '${signal.name}'`,
      );
    this.#coatings.set(signal.name, key);
  }

  checkCoatings(media: readonly documents.Medium[]): void {
    for (const [name, key] of this.#coatings) {
      const coating = media.find((entry) => entry.signal === name)?.coating;
      if (!coating || coatingKey(coating) !== key)
        throw new ModelError(`conflicting coating definitions for '${name}'`);
    }
  }

  // Adds this amount of a signal to the medium, per cell and unit time.
  secretes(signal: Signal, rate: ExprLike): this {
    const value = Expr.of(rate).toJSON();
    this.#rememberCoating(signal);
    put((this.#rules.exchange ??= []), signal.name, value);
    return this;
  }

  // Takes this amount of a signal from the medium, per cell and unit time.
  consumes(signal: Signal, rate: ExprLike): this {
    return this.secretes(signal, Expr.of(rate).negated());
  }

  // Removes a signal from the medium the cell's biomass sits in, at this
  // rate per unit time and per unit of the signal.
  degrades(signal: Signal, rate: ExprLike): this {
    const value = Expr.of(rate).toJSON();
    this.#rememberCoating(signal);
    put((this.#rules.degradation ??= []), signal.name, value);
    return this;
  }

  // Holds a species at this value after every step, in place of a rate.
  reports(species: Species, value: ExprLike): this {
    put((this.#rules.assignment ??= []), species.name, Expr.of(value).toJSON());
    return this;
  }

  #divides(
    length: Distribution | number | undefined,
    addsLength: boolean,
    condition: ExprLike | undefined,
    jitter: Jitter,
  ): this {
    const rules = this.#rules;
    delete rules.divisionLength;
    delete rules.divisionCondition;
    if (length !== undefined) {
      rules.divisionLength = Distribution.of(length).toJSON();
    }
    if (condition !== undefined) {
      rules.divisionCondition = Expr.of(condition).toJSON();
    }
    rules.addsLength = addsLength;
    rules.jitter = jitter;
    return this;
  }

  // Divides in two on reaching a length drawn afresh for every cell. The
  // daughters are equal unless `splittingAt` says otherwise. `jitter` is the
  // small random turn a daughter's axis takes.
  dividesAt(length: Distribution | number, jitter: Jitter = "XY"): this {
    return this.#divides(length, false, undefined, jitter);
  }

  // Divides after growing by a length drawn afresh for every cell.
  dividesAfterAdding(
    length: Distribution | number,
    jitter: Jitter = "XY",
  ): this {
    return this.#divides(length, true, undefined, jitter);
  }

  // Divides when the condition is not zero.
  dividesWhen(condition: ExprLike, jitter: Jitter = "XY"): this {
    return this.#divides(undefined, false, condition, jitter);
  }

  // Divides unevenly: the daughter at the parent's lower end takes a share,
  // drawn afresh at every division, of the centerline the division leaves.
  // Every draw has to lie strictly between zero and one.
  splittingAt(fraction: Distribution | number): this {
    this.#rules.divisionFraction = Distribution.of(fraction).toJSON();
    return this;
  }

  // Gives each daughter a new axis, as a coccus divides in a new plane.
  reorienting(axis: DivisionAxis): this {
    this.#rules.divisionAxis = axis;
    return this;
  }

  // Each daughter takes the parent's level of these species times a draw.
  inheriting(species: readonly Species[], factor: Distribution | number): this {
    for (const entry of species) {
      put(
        (this.#rules.inheritance ??= []),
        entry.name,
        Distribution.of(factor).toJSON(),
      );
    }
    return this;
  }

  // These properties are whole counts of things a cell copies before it
  // divides: each is doubled and the copies are dealt at random.
  partitioning(counts: readonly Property[]): this {
    if (counts.length === 0) {
      throw new ModelError("a partition needs at least one property");
    }
    (this.#rules.partitions ??= []).push(counts.map((count) => count.name));
    return this;
  }

  // Shares these counts out: each molecule goes to one daughter or the other
  // at random, with the probability of that daughter's share of the biomass.
  sharing(counts: readonly Property[]): this {
    const shares = (this.#rules.shares ??= []);
    for (const { name } of counts) {
      if (!shares.includes(name)) {
        shares.push(name);
      }
    }
    return this;
  }

  // A reaction among molecules that a cell holds in whole numbers: what one
  // occurrence adds to each property that counts a kind, by name, and its
  // propensity, the probability per unit time that it happens next. One that
  // would take a count below zero does not happen. Two molecules of one kind
  // meet in n (n - 1) / 2 ways.
  reacts(
    changes: Readonly<Record<string, number>>,
    propensity: ExprLike,
  ): this {
    const stated = Object.entries(changes).map(([name, value]) => ({
      name,
      value,
    }));
    if (
      stated.length === 0 ||
      !stated.every((c) => Number.isInteger(c.value))
    ) {
      throw new ModelError("a reaction changes counts by whole numbers");
    }
    (this.#rules.reactions ??= []).push({
      changes: stated,
      propensity: Expr.of(propensity).toJSON(),
    });
    return this;
  }

  // A fixed founder is attached at one place along its length, drawn evenly.
  // When a fixed cell divides, the daughter on that place's side of the split
  // stays fixed and the other is released.
  anchoring(): this {
    this.#rules.anchors = true;
    return this;
  }

  // Swims along its axis at this speed, in length per unit time, through fluid
  // that nothing else disturbs. Friction and neighbors slow it, and a wall can
  // stop it.
  swims(speed: ExprLike): this {
    this.#rules.swimming = Expr.of(speed).toJSON();
    return this;
  }

  // Turns at once to a direction drawn from all directions alike, at this rate
  // per unit time. A negative rate is none.
  tumbles(rate: ExprLike): this {
    this.#rules.tumbling = Expr.of(rate).toJSON();
    delete this.#rules.tumblesInPlane;
    return this;
  }

  // Tumbles to a direction drawn in the x/y plane.
  tumblesInPlane(rate: ExprLike): this {
    this.#rules.tumbling = Expr.of(rate).toJSON();
    this.#rules.tumblesInPlane = true;
    return this;
  }

  // Holds on to the cells of a strain that it touches, as through the polymers
  // on their surfaces: it takes a pull of more than `force`, in pN, to part
  // two of them. A strain may hold on to its own kind. Either strain of a pair
  // states the force for both.
  sticksTo(other: Strain | string, force: number): this {
    if (!Number.isFinite(force) || force <= 0) {
      throw new ModelError(
        "the force that holds two cells together must be positive and finite",
      );
    }
    put(
      (this.#rules.cohesion ??= []),
      typeof other === "string" ? other : other.name,
      force,
    );
    return this;
  }

  // Grows as a chain: the daughters of a division stay joined end to end,
  // until something pulls them apart with `strength`, in pN. A chain bends at
  // its joints, where the caps of its cells press on each other.
  chains(strength: number): this {
    if (!Number.isFinite(strength) || strength <= 0) {
      throw new ModelError(
        "the strength of a chain's joints must be positive and finite",
      );
    }
    this.#rules.jointStrength = strength;
    return this;
  }

  // Slows the diffusion of every signal where the cells are, as the signal has
  // to go around them or through them. Inside a cell it diffuses at the share
  // `inside` of its diffusivity in the medium, above zero and at
  // most one.
  slowsDiffusion(inside: number): this {
    if (!(inside > 0 && inside <= 1)) {
      throw new ModelError(
        "the diffusivity inside a cell must be a share, above zero and at most one",
      );
    }
    this.#rules.diffusionInside = inside;
    return this;
  }

  // Sheds matrix, as a biofilm's cells shed the polymers they live in: round
  // particles that are cells of the strain `matrix` and start where they touch
  // the cell, anywhere on its surface. The rate is the biomass of matrix per
  // unit time as a fraction of the cell's own. It takes nothing from the cell.
  sheds(matrix: Strain | string, rate: ExprLike): this {
    const name = typeof matrix === "string" ? matrix : matrix.name;
    if (name === this.name) {
      throw new ModelError("a strain cannot shed cells of its own kind");
    }
    put((this.#rules.shedding ??= []), name, Expr.of(rate).toJSON());
    return this;
  }

  // Leaves the model when the condition is not zero.
  diesWhen(condition: ExprLike): this {
    this.#rules.death = Expr.of(condition).toJSON();
    return this;
  }

  // Becomes a cell of another strain on a trigger.
  becomes(other: Strain | string, trigger: Trigger): this {
    const transition: documents.Transition = {
      target: typeof other === "string" ? other : other.name,
    };
    if (trigger.condition === undefined) {
      transition.neighbors = [...trigger.neighbors];
      transition.rate = trigger.rate;
      if (trigger.reach !== contactReach) {
        transition.reach = trigger.reach;
      }
    } else {
      transition.condition = trigger.condition.toJSON();
    }
    (this.#rules.transitions ??= []).push(transition);
    return this;
  }

  // The radius of a founder that states none.
  withRadius(radius: number): this {
    if (!(Number.isFinite(radius) && radius > 0)) {
      throw new ModelError("a strain's radius must be positive and finite");
    }
    this.#rules.radius = radius;
    return this;
  }

  // The level of a species, or the value of a property, in a founder that
  // states none.
  startingWith(symbol: Species | Property, value: Distribution | number): this {
    const member =
      symbol.kind === "Species" ? "initialSpecies" : "initialProperties";
    put(
      (this.#rules[member] ??= []),
      symbol.name,
      Distribution.of(value).toJSON(),
    );
    return this;
  }

  // The strain as a document holds it, with the rules stated so far.
  toJSON(): documents.Strain {
    return structuredClone(this.#rules);
  }
}

export function strain(name: string): Strain {
  return new Strain(name);
}
