// Expressions: arithmetic over signals, species, properties, and what a cell
// knows about itself, written with methods and the functions beside them.

import type {
  Adsorption,
  Coating,
  EnvironmentSurfaceAdhesion as Adhesion,
  Expression,
  Strain,
} from "./generated/documents.ts";

// A model that a builder cannot state.
export class ModelError extends Error {
  constructor(message: string) {
    super(message);
    this.name = "ModelError";
  }
}

export type ExprLike = Expr | number;

type Unary = Extract<Expression, { args: [Expression] }>["op"];
type Binary = Extract<Expression, { args: [Expression, Expression] }>["op"];
type CellTerminal = Extract<Expression, { cell: string }>["cell"];

const largestSingle = 3.4028234663852886e38;

function tree(value: ExprLike): Expression {
  if (value instanceof Expr) {
    return value.toJSON();
  }
  if (!Number.isFinite(value) || Math.abs(value) > largestSingle) {
    throw new ModelError(
      "an expression constant must be finite and within single precision",
    );
  }
  return value;
}

function unary(op: Unary, operand: ExprLike): Expr {
  return Expr.from({ op, args: [tree(operand)] });
}

function binary(op: Binary, first: ExprLike, second: ExprLike): Expr {
  return Expr.from({ op, args: [tree(first), tree(second)] });
}

/**
 * An expression. A comparison is 1 where it holds and 0 elsewhere, and a
 * condition holds where it is not zero.
 */
export class Expr {
  readonly #tree: Expression;

  protected constructor(expression: Expression) {
    this.#tree = expression;
  }

  // The expression a number or an expression stands for.
  static of(value: ExprLike): Expr {
    return value instanceof Expr ? value : new Expr(tree(value));
  }

  // The expression a document holds.
  static from(expression: Expression): Expr {
    return new Expr(expression);
  }

  // The expression as a document holds it.
  toJSON(): Expression {
    return this.#tree;
  }

  plus(other: ExprLike): Expr {
    return binary("Add", this, other);
  }

  minus(other: ExprLike): Expr {
    return binary("Subtract", this, other);
  }

  times(other: ExprLike): Expr {
    return binary("Multiply", this, other);
  }

  over(other: ExprLike): Expr {
    return binary("Divide", this, other);
  }

  toThe(exponent: ExprLike): Expr {
    return binary("Power", this, exponent);
  }

  negated(): Expr {
    return unary("Negate", this);
  }

  lessThan(other: ExprLike): Expr {
    return binary("Less", this, other);
  }

  atMost(other: ExprLike): Expr {
    return binary("LessEqual", this, other);
  }

  greaterThan(other: ExprLike): Expr {
    return binary("Greater", this, other);
  }

  atLeast(other: ExprLike): Expr {
    return binary("GreaterEqual", this, other);
  }

  equals(other: ExprLike): Expr {
    return binary("Equal", this, other);
  }

  // One where the operands differ, and zero where they are equal.
  notEquals(other: ExprLike): Expr {
    return select(this.equals(other), 0, 1);
  }

  // One where both are not zero. Both are always evaluated.
  and(other: ExprLike): Expr {
    return select(this, select(other, 1, 0), 0);
  }

  // One where either is not zero. Both are always evaluated.
  or(other: ExprLike): Expr {
    return select(this, 1, select(other, 1, 0));
  }

  // One where this is zero, and zero elsewhere.
  not(): Expr {
    return select(this, 0, 1);
  }
}

function named(name: string, what: string): string {
  if (name === "") {
    throw new ModelError(`a ${what} needs a name`);
  }
  return name;
}

// A diffusing quantity the environment's media carry, read where a cell is.
export class Signal extends Expr {
  readonly kind = "Signal";
  readonly coating?: Coating;

  withCoating(
    density: number,
    halfDensity: number,
    decayRate: number,
    adsorption: Adsorption,
  ): Signal {
    return Object.assign(new Signal(this.name), {
      coating: {
        ...this.coating,
        density,
        halfDensity,
        decayRate,
        adsorption: { ...adsorption },
      },
    });
  }

  #withMaterial(change: Partial<Coating>): Signal {
    if (!this.coating)
      throw new ModelError("define a coating before its interactions");
    return Object.assign(new Signal(this.name), {
      coating: { ...this.coating, ...change },
    });
  }

  withCoatingReach(): Signal {
    return this.#withMaterial({ coatingReach: true });
  }

  withAggregation(
    sheddingThickness: number,
    sheddingFraction: number,
    adsorption?: Adsorption,
  ): Signal {
    const result = this.#withMaterial({ sheddingThickness, sheddingFraction });
    if (adsorption && result.coating)
      result.coating.aggregateAdsorption = { ...adsorption };
    else delete result.coating?.aggregateAdsorption;
    return result;
  }

  withViscosity(coefficient: number): Signal {
    const result = this.#withMaterial({ viscosityCoefficient: coefficient });
    delete result.coating?.relativeViscosity;
    return result;
  }

  withRelativeViscosity(ratio: ExprLike): Signal {
    const result = this.#withMaterial({ relativeViscosity: tree(ratio) });
    delete result.coating?.viscosityCoefficient;
    return result;
  }

  withWallAdhesion(
    adhesion: Adhesion,
    adsorption: Adsorption,
    depositionRate = 0,
  ): Signal {
    const result = this.#withMaterial({
      wallAdhesion: { ...adhesion },
      wallAdsorption: { ...adsorption },
      depositionRate,
    });
    if (depositionRate === 0) delete result.coating?.depositionRate;
    return result;
  }

  withCellAdhesion(
    adhesion: Adhesion,
    partners: NonNullable<Coating["partners"]>,
  ): Signal {
    return this.#withMaterial({ cellAdhesion: { ...adhesion }, partners });
  }
  readonly name: string;

  constructor(name: string) {
    super({ signal: named(name, "signal") });
    this.name = name;
  }
}

// An intracellular concentration, which growth dilutes.
type CellAdhesion = NonNullable<Strain["cellAdhesion"]>[number]["value"];

export class Species extends Expr {
  readonly cellAdhesion?: CellAdhesion;

  withCellAdhesion(rule: CellAdhesion): Species {
    return Object.assign(new Species(this.name), { cellAdhesion: { ...rule } });
  }
  readonly kind = "Species";
  readonly name: string;

  constructor(name: string) {
    super({ species: named(name, "species") });
    this.name = name;
  }
}

// A number each cell carries that only rules change.
export class Property extends Expr {
  readonly kind = "Property";
  readonly name: string;

  constructor(name: string) {
    super({ property: named(name, "property") });
    this.name = name;
  }
}

export function signal(name: string): Signal {
  return new Signal(name);
}

export function species(name: string): Species {
  return new Species(name);
}

export function property(name: string): Property {
  return new Property(name);
}

const terminal = (name: CellTerminal): Expr => Expr.from({ cell: name });

// What a cell knows about itself.
export const cell = Object.freeze({
  x: terminal("X"),
  y: terminal("Y"),
  z: terminal("Z"),
  length: terminal("Length"),
  radius: terminal("Radius"),
  growthRate: terminal("GrowthRate"),
  // The index of the cell's strain among the model's strains.
  type: terminal("Type"),
  volume: terminal("Volume"),
  surfaceArea: terminal("SurfaceArea"),
  // The rate at which the cell's volume changes, which only the rates of a
  // step can read.
  volumeChangeRate: terminal("VolumeChangeRate"),
});

export function max(first: ExprLike, second: ExprLike): Expr {
  return binary("Maximum", first, second);
}

export function min(first: ExprLike, second: ExprLike): Expr {
  return binary("Minimum", first, second);
}

export function pow(base: ExprLike, exponent: ExprLike): Expr {
  return binary("Power", base, exponent);
}

// The natural exponential.
export function exp(operand: ExprLike): Expr {
  return unary("Exponential", operand);
}

// The natural logarithm.
export function log(operand: ExprLike): Expr {
  return unary("Logarithm", operand);
}

export function abs(operand: ExprLike): Expr {
  return max(operand, unary("Negate", operand));
}

// `whenTrue` where the condition is not zero, and `whenFalse` elsewhere.
export function select(
  condition: ExprLike,
  whenTrue: ExprLike,
  whenFalse: ExprLike,
): Expr {
  return Expr.from({
    op: "Select",
    args: [tree(condition), tree(whenTrue), tree(whenFalse)],
  });
}

/**
 * A Monod response to a signal: `rate` at saturation, and half of it where
 * the signal's level is `half`. A level below zero counts as zero.
 */
export function monod(
  signal: Signal,
  { rate = 1, half = 1 }: { rate?: number; half?: number } = {},
): Expr {
  if (!Number.isFinite(rate) || !Number.isFinite(half) || half <= 0) {
    throw new ModelError(
      "a Monod response needs a finite rate and a positive half-saturation",
    );
  }
  const available = max(signal, 0);
  return Expr.of(rate).times(available).over(Expr.of(half).plus(available));
}

/**
 * The amount of a nutrient a cell takes up to grow: the rate at which its
 * volume changes, divided by the volume one unit of nutrient yields.
 */
export function growthYield(volumePerUnit: number): Expr {
  if (!Number.isFinite(volumePerUnit) || volumePerUnit <= 0) {
    throw new ModelError("a growth yield must be positive and finite");
  }
  return cell.volumeChangeRate.over(volumePerUnit);
}
