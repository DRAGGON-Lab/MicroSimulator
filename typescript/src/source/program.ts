// A model as a builder program: the bindings and verbs that state it, in no
// language. `programOf` writes the program of a model, and `modelOf` states
// the model a program describes with the builders.

import {
  chamber,
  substrate,
  dish,
  layout,
  Environment,
} from "../environment.ts";
import {
  abs,
  cell,
  exp,
  Expr,
  growthYield,
  log,
  max,
  min,
  ModelError,
  monod,
  pow,
  property,
  select,
  signal,
  species,
} from "../expr.ts";
import type * as documents from "../generated/documents.ts";
import { canonicalJson, type JsonValue } from "../json.ts";
import {
  exponentialLoad,
  linearLoad,
  model,
  resourceNameFrom,
  type ModelBuilder,
} from "../model.ts";
import {
  constant,
  Distribution,
  noisy,
  normal,
  onContactWith,
  strain,
  uniform,
  when,
  type Strain,
} from "../strain.ts";

export type Op =
  | "+"
  | "-"
  | "*"
  | "/"
  | "**"
  | "neg"
  | "<"
  | "<="
  | ">"
  | ">="
  | "=="
  | "!="
  | "and"
  | "or"
  | "not";

/**
 * One term of a program. Names are in snake case: a language writes them in
 * its own.
 */
export type Node =
  | { k: "num"; v: number }
  | { k: "str"; v: string }
  | { k: "bool"; v: boolean }
  | { k: "list"; items: Node[] }
  // The value each named signal, species, or property takes.
  | { k: "map"; entries: Array<[Node, Node]> }
  | { k: "ref"; name: string }
  // A value stated member by member, such as a founder or a device.
  | { k: "record"; type: string; fields: Array<[string, Node]> }
  | { k: "enum"; type: string; value: string }
  | { k: "call"; fn: string; args: Node[] }
  | { k: "verb"; on: Node; verb: string; args: Node[] }
  // What a cell knows about itself.
  | { k: "cell"; what: string }
  | { k: "op"; op: Op; args: Node[] }
  | { k: "json"; v: JsonValue };

export interface Binding {
  name: string;
  value: Node;
}

// The bindings of a program, in order. The last is the model.
export type Program = Binding[];

// The kinds of value a program holds.
export type Type =
  | "num"
  | "int"
  | "str"
  | "bool"
  | "expr"
  | "dist"
  | "signal"
  | "species"
  | "property"
  | "symbol"
  | "strain"
  | "env"
  | "trigger"
  | "model"
  | "json"
  | { list: Type }
  | { vec: number; of: "num" | "int" }
  | { map: "signal" | "species" | "property" }
  | { record: string }
  | { enum: string }
  | { either: Type[] };

const vec3: Type = { vec: 3, of: "num" };
const region: Type = { enum: "region" };

/**
 * The members of each record, in the order a language states them. A record
 * whose name is a device's makes an environment.
 */
export const records: Record<string, Array<[string, Type]>> = {
  founder: [
    ["position", vec3],
    ["direction", vec3],
    ["length", "num"],
    ["radius", "num"],
    ["fixed", "bool"],
    ["species", { map: "species" }],
    ["properties", { map: "property" }],
  ],
  medium: [
    ["diffusion", "num"],
    ["inlet", { either: ["num", { record: "inlet_schedule" }] }],
    ["outlet", "num"],
    ["initial", "num"],
  ],
  inlet_schedule: [
    ["initial", "num"],
    ["times", { list: "num" }],
    ["values", { list: "num" }],
    ["ramp", "bool"],
  ],
  mechanics: [
    ["contact_stiffness", "num"],
    ["wall_stiffness", "num"],
    ["axial_stiffness", "num"],
    ["overlap_tolerance", "num"],
    ["max_iterations", "int"],
    ["load", { record: "load" }],
  ],
  flow_feedback: [
    ["averaging_radius", "num"],
    ["hindrance", "num"],
    ["max_volume_fraction", "num"],
    ["coupling_tolerance", "num"],
  ],
  fluid: [["viscosity", "num"]],
  surface: [
    ["friction", "num"],
    ["adhesion", { record: "adhesion" }],
  ],
  adsorption: [
    ["binding_rate", "num"],
    ["release_rate", "num"],
    ["saturation_density", "num"],
  ],
  cell_adhesion: [
    ["half_density", "num"],
    ["binding_rate", "num"],
    ["strength", "num"],
    ["basal_rate", "num"],
    ["stiffness", "num"],
    ["reach", "num"],
    ["unbinding_rate", "num"],
    ["force_scale", "num"],
    ["sites", "int"],
  ],
  adhesion: [
    ["strength", "num"],
    ["stiffness", "num"],
    ["reach", "num"],
    ["binding_rate", "num"],
    ["unbinding_rate", "num"],
    ["force_scale", "num"],
    ["sites", "int"],
  ],
  solver: [
    ["max_iterations", "int"],
    ["absolute_tolerance", "num"],
    ["relative_tolerance", "num"],
  ],
  layout: [
    ["boxes", { list: { record: "fluid_box" } }],
    ["size", { vec: 2, of: "num" }],
    ["wall_thickness", "num"],
    ["ports", { list: { record: "port" } }],
    ["resolved_flow", "bool"],
  ],
  substrate: [],
  dish: [
    ["radius", "num"],
    ["height", "num"],
    ["center", vec3],
  ],
  chamber: [
    ["planes", { list: { record: "plane" } }],
    ["spheres", { list: { record: "sphere" } }],
    ["boxes", { list: { record: "box" } }],
    ["cylinders", { list: { record: "cylinder" } }],
    ["lattice", { record: "lattice" }],
    ["walls_block_signals", "bool"],
    ["ports", { list: { record: "port" } }],
  ],
  fluid_box: [
    ["low", vec3],
    ["high", vec3],
  ],
  port: [
    ["side", { enum: "face" }],
    ["low", "num"],
    ["high", "num"],
    ["speed", "num"],
    ["pressure", "num"],
    ["schedule", { record: "port_schedule" }],
    ["reservoir", "str"],
    ["media", { map: "signal" }],
  ],
  reservoir: [
    ["name", "str"],
    ["volume", "num"],
    ["initial", { map: "signal" }],
    ["feed_flow", "num"],
    ["feed", { map: "signal" }],
  ],
  port_schedule: [
    ["times", { list: "num" }],
    ["values", { list: "num" }],
    ["ramp", "bool"],
  ],
  plane: [
    ["point", vec3],
    ["inward_normal", vec3],
  ],
  sphere: [
    ["center", vec3],
    ["radius", "num"],
    ["allowed_region", region],
  ],
  box: [
    ["center", vec3],
    ["half_extents", vec3],
    ["allowed_region", region],
  ],
  cylinder: [
    ["center", vec3],
    ["radius", "num"],
    ["half_height", "num"],
    ["allowed_region", region],
  ],
  lattice: [
    ["origin", vec3],
    ["shape", { vec: 3, of: "int" }],
    ["spacing", vec3],
  ],
};

export const devices = ["layout", "substrate", "dish", "chamber"];

// The values of each enum, as a document writes them.
export const enums: Record<string, string[]> = {
  matrix_partners: ["sameCoating", "anyCell"],
  jitter: ["None", "XY", "XYZ"],
  division_axis: ["Same", "Across", "Any"],
  face: ["XLower", "XUpper", "YLower", "YUpper", "ZLower", "ZUpper"],
  region: ["Outside", "Inside"],
  advection: ["Upwind", "VanLeer"],
  time_unit: ["s", "min", "h"],
  subject: ["Model", "Strain", "Signal", "Species", "Property"],
};

// Parameter names in the order used by the Python Signal methods.
export const signalArguments: Record<string, string[]> = {
  with_coating: ["density", "half_density", "decay_rate", "adsorption"],
  with_coating_reach: [],
  with_aggregation: ["shedding_thickness", "shedding_fraction", "adsorption"],
  with_viscosity: ["coefficient"],
  with_relative_viscosity: ["ratio"],
  with_wall_adhesion: ["adhesion", "adsorption", "deposition_rate"],
  with_cell_adhesion: ["adhesion", "partners"],
};

export interface Signature {
  params: Type[];
  // How many of the parameters must be given.
  required?: number;
  result: Type;
}

const fn = (params: Type[], result: Type, required?: number): Signature =>
  required === undefined ? { params, result } : { params, result, required };

// The functions of a program.
export const functions: Record<string, Signature> = {
  signal: fn(["str"], "signal"),
  species: fn(["str"], "species"),
  property: fn(["str"], "property"),
  strain: fn(["str"], "strain"),
  model: fn(["str"], "model"),
  environment: fn([], "env"),
  constant: fn(["num"], "dist"),
  uniform: fn(["num", "num"], "dist"),
  normal: fn(["num", "num"], "dist"),
  noisy: fn(["num", "num"], "dist"),
  on_contact_with: fn([{ list: "strain" }, "num", "num"], "trigger", 2),
  when: fn(["expr"], "trigger"),
  monod: fn(["signal", "num", "num"], "expr"),
  growth_yield: fn(["num"], "expr"),
  max: fn(["expr", "expr"], "expr"),
  min: fn(["expr", "expr"], "expr"),
  pow: fn(["expr", "expr"], "expr"),
  exp: fn(["expr"], "expr"),
  log: fn(["expr"], "expr"),
  abs: fn(["expr"], "expr"),
  select: fn(["expr", "expr", "expr"], "expr"),
  linear_load: fn(["num", "num"], { record: "load" }, 1),
  exponential_load: fn(["num"], { record: "load" }),
  pulse: fn(["num", "num", "num", "num"], { record: "inlet_schedule" }),
};

const jitter: Type = { enum: "jitter" };

// The verbs of each kind of value. Every verb gives back the kind it is of.
export const verbs: Record<string, Record<string, Signature>> = {
  signal: {
    with_coating: fn(["num", "num", "num", { record: "adsorption" }], "signal"),
    with_coating_reach: fn([], "signal"),
    with_deposition: fn(["num"], "signal"),
    with_aggregation: fn(["num", "num", { record: "adsorption" }], "signal", 2),
    with_aggregate_adsorption: fn([{ record: "adsorption" }], "signal"),
    with_viscosity: fn(["num"], "signal"),
    with_relative_viscosity: fn(["expr"], "signal"),
    with_wall_adhesion: fn(
      [{ record: "adhesion" }, { record: "adsorption" }, "num"],
      "signal",
      2,
    ),
    with_cell_adhesion: fn(
      [{ record: "adhesion" }, { enum: "matrix_partners" }],
      "signal",
    ),
  },
  species: {
    with_cell_adhesion: fn([{ record: "cell_adhesion" }], "species"),
  },
  strain: {
    with_radius: fn(["num"], "strain"),
    grows: fn(["expr"], "strain"),
    expresses: fn(["species", "expr"], "strain"),
    secretes: fn(["signal", "expr"], "strain"),
    consumes: fn(["signal", "expr"], "strain"),
    degrades: fn(["signal", "expr"], "strain"),
    reports: fn(["species", "expr"], "strain"),
    divides_at: fn(["dist", jitter], "strain", 1),
    divides_after_adding: fn(["dist", jitter], "strain", 1),
    divides_when: fn(["expr", jitter], "strain", 1),
    splitting_at: fn(["dist"], "strain"),
    reorienting: fn([{ enum: "division_axis" }], "strain"),
    inheriting: fn([{ list: "species" }, "dist"], "strain"),
    partitioning: fn([{ list: "property" }], "strain"),
    sharing: fn([{ list: "property" }], "strain"),
    reacts: fn([{ map: "property" }, "expr"], "strain"),
    anchoring: fn([], "strain"),
    swims: fn(["expr"], "strain"),
    tumbles: fn(["expr"], "strain"),
    tumbles_in_plane: fn(["expr"], "strain"),
    sticks_to: fn(["strain", "num"], "strain"),
    chains: fn(["num"], "strain"),
    slows_diffusion: fn(["num"], "strain"),
    sheds: fn(["strain", "expr"], "strain"),
    dies_when: fn(["expr"], "strain"),
    becomes: fn(["strain", "trigger"], "strain"),
    starting_with: fn(["symbol", "dist"], "strain"),
  },
  dist: {
    at_least: fn(["num"], "dist"),
    at_most: fn(["num"], "dist"),
  },
  env: {
    carrying: fn(["signal", { record: "medium" }], "env", 1),
    removing_cells_where: fn(["expr"], "env"),
    resolved_at: fn([vec3], "env"),
    advecting: fn([{ enum: "advection" }], "env"),
    solving: fn([{ record: "solver" }], "env"),
    with_fluid: fn([{ record: "fluid" }], "env"),
    with_surface: fn([{ record: "surface" }], "env"),
    with_reservoir: fn([{ record: "reservoir" }], "env"),
  },
  model: {
    resource_name: fn(["str"], "model"),
    describing: fn(["str"], "model"),
    time_unit: fn([{ enum: "time_unit" }], "model"),
    about: fn(["json"], "model"),
    reference: fn([{ enum: "subject" }, "str", "str", "str"], "model"),
    inside: fn(["env"], "model"),
    inoculate: fn(["strain", { list: { record: "founder" } }], "model", 1),
    mechanics: fn([{ record: "mechanics" }], "model"),
    without_mechanics: fn([], "model"),
    resolving_flow_every: fn(["int", { record: "flow_feedback" }], "model", 1),
    solving_flow_to: fn(["num", "int"], "model"),
    refreshing_degradation_every: fn(["int", "num"], "model", 1),
    stepping_by: fn(["num"], "model"),
  },
};

export const camel = (name: string): string =>
  name.replace(/_([a-z0-9])/g, (_, letter: string) => letter.toUpperCase());
export const snake = (name: string): string =>
  name.replace(/[A-Z]/g, (letter) => `_${letter.toLowerCase()}`);

const num = (v: number): Node => ({ k: "num", v });
const str = (v: string): Node => ({ k: "str", v });
const ref = (name: string): Node => ({ k: "ref", name });
const call = (fn: string, ...args: Node[]): Node => ({ k: "call", fn, args });
const verb = (on: Node, name: string, ...args: Node[]): Node => ({
  k: "verb",
  on,
  verb: name,
  args,
});
const same = (first: unknown, second: unknown): boolean =>
  canonicalJson(first) === canonicalJson(second);

type Expression = documents.Expression;
type Operation = Extract<Expression, { op: string }>;

const infix: Record<string, Op> = {
  Add: "+",
  Subtract: "-",
  Multiply: "*",
  Divide: "/",
  Power: "**",
  Less: "<",
  LessEqual: "<=",
  Greater: ">",
  GreaterEqual: ">=",
  Equal: "==",
};
const named: Record<string, string> = {
  Minimum: "min",
  Maximum: "max",
  Exponential: "exp",
  Logarithm: "log",
  Select: "select",
};

const isOp = (expression: Expression, op: string): expression is Operation =>
  typeof expression === "object" && "op" in expression && expression.op === op;

// The words that no language lets a binding be named.
const reserved = new Set(
  (
    "abs and as auto bool box break build case cell class const context continue def default " +
    "delete dish do double else enum exp export extern false float fn for function if impl import " +
    "in int layout let log loop match max min mod model monod move ms mut new normal not null or " +
    "pow pub pulse ref return select self signal species static strain struct super switch this " +
    "true type uniform use var void when where while with property chamber environment substrate"
  ).split(" "),
);

/** Writes the program of a model: one binding for each symbol, strain, and environment, and the model. */
export function programOf(document: documents.Model | documents.Run): Program {
  const resource =
    document.kind === "Model" ? document : (document.spec.model ?? {});
  const spec: documents.ModelSpec = resource.spec ?? {};
  const program: Program = [];
  const taken = new Set<string>();
  const bind = (stem: string, value: Node): Node => {
    let base = stem
      .replace(/[^A-Za-z0-9]+/g, " ")
      .trim()
      .replace(/ +/g, "_")
      .toLowerCase();
    if (base === "" || /^[0-9]/.test(base)) {
      base = `v_${base}`.replace(/_$/, "");
    }
    let name = reserved.has(base) ? `${base}_` : base;
    for (let count = 2; taken.has(name); count += 1) {
      name = `${base}_${count}`;
    }
    taken.add(name);
    program.push({ name, value });
    return ref(name);
  };

  // A symbol is bound the first time it is read.
  const adhesion = new Map(
    (spec.strains ?? []).flatMap((s) =>
      (s.cellAdhesion ?? []).map(({ name, value }) => [name, value] as const),
    ),
  );
  const coatings = new Map(
    (spec.environment?.media ?? []).map((m) => [m.signal, m.coating]),
  );
  const symbols = new Map<string, Node>();
  const symbol = (kind: "signal" | "species" | "property", name: string) => {
    const key = `${kind} ${name}`;
    let held = symbols.get(key);
    if (held === undefined) {
      const rule = kind === "species" ? adhesion.get(name) : undefined;
      const coating = kind === "signal" ? coatings.get(name) : undefined;
      let node = call(kind, str(name));
      if (rule)
        node = verb(node, "with_cell_adhesion", record("cell_adhesion", rule));
      if (coating) {
        const {
          density,
          halfDensity,
          decayRate,
          adsorption,
          viscosityCoefficient,
          relativeViscosity,
          wallAdhesion,
          wallAdsorption,
          cellAdhesion,
          partners,
        } = coating;
        node = verb(
          node,
          "with_coating",
          num(density),
          num(halfDensity),
          num(decayRate ?? 0),
          record("adsorption", { ...adsorption }),
        );
        if (viscosityCoefficient !== undefined)
          node = verb(node, "with_viscosity", num(viscosityCoefficient));
        if (relativeViscosity !== undefined) {
          // The local input names the signal being built. Refer to its bare
          // symbol without expanding the coating recursively.
          symbols.set(key, call("signal", str(name)));
          node = verb(
            node,
            "with_relative_viscosity",
            expression(relativeViscosity),
          );
        }
        if (wallAdhesion && wallAdsorption)
          node = verb(
            node,
            "with_wall_adhesion",
            record("adhesion", { ...wallAdhesion }),
            record("adsorption", { ...wallAdsorption }),
            ...(coating.depositionRate === undefined
              ? []
              : [num(coating.depositionRate)]),
          );
        if (coating.coatingReach) node = verb(node, "with_coating_reach");
        if (
          coating.sheddingThickness !== undefined &&
          coating.sheddingFraction !== undefined
        )
          node = verb(
            node,
            "with_aggregation",
            num(coating.sheddingThickness),
            num(coating.sheddingFraction),
            ...(coating.aggregateAdsorption
              ? [record("adsorption", { ...coating.aggregateAdsorption })]
              : []),
          );
        if (cellAdhesion && partners)
          node = verb(
            node,
            "with_cell_adhesion",
            record("adhesion", { ...cellAdhesion }),
            enumOf("matrix_partners", partners),
          );
      }
      held = bind(name, node);
      symbols.set(key, held);
    }
    return held;
  };

  const expression = (tree: Expression): Node => {
    if (typeof tree === "number") {
      return num(tree);
    }
    if ("signal" in tree) {
      return symbol("signal", tree.signal);
    }
    if ("species" in tree) {
      return symbol("species", tree.species);
    }
    if ("property" in tree) {
      return symbol("property", tree.property);
    }
    if ("cell" in tree) {
      return { k: "cell", what: snake(tree.cell).slice(1) };
    }
    const [first, second, third] = tree.args as Expression[];
    const one = (value: Expression | undefined) =>
      expression(value as Expression);
    if (tree.op === "Select") {
      if (same(second, 0) && same(third, 1)) {
        return isOp(first as Expression, "Equal")
          ? {
              k: "op",
              op: "!=",
              args: (first as Operation).args.map(expression),
            }
          : { k: "op", op: "not", args: [one(first)] };
      }
      const truth = (value: Expression | undefined): Expression | undefined =>
        value !== undefined &&
        isOp(value, "Select") &&
        same(value.args.slice(1), [1, 0])
          ? value.args[0]
          : undefined;
      if (same(third, 0) && truth(second) !== undefined) {
        return { k: "op", op: "and", args: [one(first), one(truth(second))] };
      }
      if (same(second, 1) && truth(third) !== undefined) {
        return { k: "op", op: "or", args: [one(first), one(truth(third))] };
      }
    }
    if (
      tree.op === "Maximum" &&
      same(second, { op: "Negate", args: [first] })
    ) {
      return call("abs", one(first));
    }
    if (tree.op === "Divide") {
      if (
        same(first, { cell: "VolumeChangeRate" }) &&
        typeof second === "number"
      ) {
        return call("growth_yield", num(second));
      }
      // rate * max(signal, 0) / (half + max(signal, 0))
      const top = first as Expression;
      const bottom = second as Expression;
      if (isOp(top, "Multiply") && isOp(bottom, "Add")) {
        const [rate, available] = top.args as Expression[];
        const [half, again] = bottom.args as Expression[];
        if (
          typeof rate === "number" &&
          typeof half === "number" &&
          same(available, again) &&
          isOp(available as Expression, "Maximum")
        ) {
          const [read, floor] = (available as Operation).args as Expression[];
          if (typeof read === "object" && "signal" in read && same(floor, 0)) {
            return call(
              "monod",
              symbol("signal", read.signal),
              num(rate),
              num(half),
            );
          }
        }
      }
    }
    if (tree.op === "Negate") {
      return { k: "op", op: "neg", args: [one(first)] };
    }
    const op = infix[tree.op];
    return op === undefined
      ? call(named[tree.op] as string, ...tree.args.map(expression))
      : { k: "op", op, args: tree.args.map(expression) };
  };

  const distribution = (held: documents.Distribution): Node => {
    let node: Node =
      held.type === "Uniform"
        ? call("uniform", num(held.lower), num(held.upper))
        : held.type === "Normal"
          ? call("normal", num(held.mean), num(held.deviation))
          : held.minimum === undefined && held.maximum === undefined
            ? num(held.value)
            : call("constant", num(held.value));
    if (held.minimum !== undefined) {
      node = verb(node, "at_least", num(held.minimum));
    }
    if (held.maximum !== undefined) {
      node = verb(node, "at_most", num(held.maximum));
    }
    return node;
  };

  const enumOf = (type: string, value: string): Node => ({
    k: "enum",
    type,
    value,
  });

  // The record of an object of a document, member by member as the record
  // lists them.
  const record = (type: string, held: Record<string, unknown>): Node => {
    const fields: Array<[string, Node]> = [];
    const value = (kind: Type, stated: unknown): Node => {
      if (kind === "num" || kind === "int") {
        return num(stated as number);
      }
      if (kind === "bool") {
        return { k: "bool", v: stated as boolean };
      }
      if (kind === "str") {
        return str(stated as string);
      }
      if (typeof kind !== "object") {
        throw new ModelError(`a record holds no ${kind}`);
      }
      if ("vec" in kind) {
        return { k: "list", items: (stated as number[]).map(num) };
      }
      if ("list" in kind) {
        return {
          k: "list",
          items: (stated as unknown[]).map((item) => value(kind.list, item)),
        };
      }
      if ("map" in kind) {
        return {
          k: "map",
          entries: (stated as Array<{ name: string; value: number }>).map(
            (entry) => [symbol(kind.map, entry.name), num(entry.value)],
          ),
        };
      }
      if ("enum" in kind) {
        return enumOf(kind.enum, stated as string);
      }
      if ("record" in kind) {
        return record(kind.record, stated as Record<string, unknown>);
      }
      // A medium's inlet: a concentration, a pulse, or a schedule.
      const inlet = stated as NonNullable<documents.Medium["inlet"]>;
      const { initial = 0, times, values, ramp } = inlet;
      if (
        (times ?? []).length === 0 &&
        (values ?? []).length === 0 &&
        ramp !== true
      ) {
        return num(initial);
      }
      if (
        ramp === undefined &&
        times?.length === 2 &&
        values?.length === 2 &&
        values[1] === initial
      ) {
        return call(
          "pulse",
          num(initial),
          num(values[0] as number),
          num(times[0] as number),
          num(times[1] as number),
        );
      }
      return record("inlet_schedule", inlet);
    };
    for (const [member, kind] of records[type] ?? []) {
      const stated = held[camel(member)];
      if (stated !== undefined) {
        fields.push([member, value(kind, stated)]);
      }
    }
    return { k: "record", type, fields };
  };

  // Strains, each bound before the model inoculates it.
  const strains = spec.strains ?? [];
  const bound = new Map<string, Node>();
  const strainRef = (name: string): Node =>
    bound.get(name) ?? call("strain", str(name));
  for (const rules of strains) {
    let node = call("strain", str(rules.name));
    const state = (name: string, ...args: Node[]) => {
      node = verb(node, name, ...args);
    };
    if (rules.radius !== undefined) {
      state("with_radius", num(rules.radius));
    }
    if (rules.growth !== undefined) {
      state("grows", expression(rules.growth));
    }
    for (const { name, value } of rules.expression ?? []) {
      state("expresses", symbol("species", name), expression(value));
    }
    for (const { name, value } of rules.exchange ?? []) {
      if (isOp(value, "Negate")) {
        state("consumes", symbol("signal", name), expression(value.args[0]));
      } else {
        state("secretes", symbol("signal", name), expression(value));
      }
    }
    for (const { name, value } of rules.degradation ?? []) {
      state("degrades", symbol("signal", name), expression(value));
    }
    for (const { name, value } of rules.assignment ?? []) {
      state("reports", symbol("species", name), expression(value));
    }
    const turn =
      rules.jitter === undefined || rules.jitter === "XY"
        ? []
        : [enumOf("jitter", rules.jitter)];
    if (rules.divisionLength !== undefined) {
      state(
        rules.addsLength === true ? "divides_after_adding" : "divides_at",
        distribution(rules.divisionLength),
        ...turn,
      );
    } else if (rules.divisionCondition !== undefined) {
      state("divides_when", expression(rules.divisionCondition), ...turn);
    }
    if (rules.divisionFraction !== undefined) {
      state("splitting_at", distribution(rules.divisionFraction));
    }
    if (rules.divisionAxis !== undefined && rules.divisionAxis !== "Same") {
      state("reorienting", enumOf("division_axis", rules.divisionAxis));
    }
    // Species that inherit by the same draw are stated together.
    const inherited: Array<{
      factor: documents.Distribution;
      names: string[];
    }> = [];
    for (const { name, value } of rules.inheritance ?? []) {
      const last = inherited.at(-1);
      if (last !== undefined && same(last.factor, value)) {
        last.names.push(name);
      } else {
        inherited.push({ factor: value, names: [name] });
      }
    }
    for (const { factor, names } of inherited) {
      state(
        "inheriting",
        { k: "list", items: names.map((name) => symbol("species", name)) },
        distribution(factor),
      );
    }
    for (const group of rules.partitions ?? []) {
      state("partitioning", {
        k: "list",
        items: group.map((name) => symbol("property", name)),
      });
    }
    if (rules.shares !== undefined && rules.shares.length > 0) {
      state("sharing", {
        k: "list",
        items: rules.shares.map((name) => symbol("property", name)),
      });
    }
    for (const { changes, propensity } of rules.reactions ?? []) {
      state(
        "reacts",
        {
          k: "map",
          entries: changes.map(({ name, value }) => [
            symbol("property", name),
            num(value),
          ]),
        },
        expression(propensity),
      );
    }
    if (rules.anchors === true) {
      state("anchoring");
    }
    if (rules.swimming !== undefined) {
      state("swims", expression(rules.swimming));
    }
    if (rules.tumbling !== undefined) {
      state(
        rules.tumblesInPlane === true ? "tumbles_in_plane" : "tumbles",
        expression(rules.tumbling),
      );
    }
    for (const { name, value } of rules.cohesion ?? []) {
      state("sticks_to", strainRef(name), num(value));
    }
    if ((rules.jointStrength ?? 0) > 0) {
      state("chains", num(rules.jointStrength ?? 0));
    }
    if ((rules.diffusionInside ?? 1) < 1) {
      state("slows_diffusion", num(rules.diffusionInside ?? 1));
    }
    for (const { name, value } of rules.shedding ?? []) {
      state("sheds", strainRef(name), expression(value));
    }
    if (rules.death !== undefined) {
      state("dies_when", expression(rules.death));
    }
    for (const { name, value } of rules.initialSpecies ?? []) {
      state("starting_with", symbol("species", name), distribution(value));
    }
    for (const { name, value } of rules.initialProperties ?? []) {
      state("starting_with", symbol("property", name), distribution(value));
    }
    for (const transition of rules.transitions ?? []) {
      const trigger =
        transition.condition === undefined
          ? call(
              "on_contact_with",
              { k: "list", items: (transition.neighbors ?? []).map(strainRef) },
              num(transition.rate ?? 0),
              num(transition.reach ?? 0.1),
            )
          : call("when", expression(transition.condition));
      state("becomes", strainRef(transition.target), trigger);
    }
    bound.set(rules.name, bind(rules.name, node));
  }

  // The environment, when the model states one.
  const numerics = spec.numerics ?? {};
  let environment: Node | undefined;
  if (
    spec.environment !== undefined ||
    numerics.lattice?.spacing !== undefined ||
    numerics.signals !== undefined
  ) {
    const held = spec.environment ?? {};
    let node: Node;
    if (held.device === undefined) {
      node = call("environment");
    } else {
      const { type, ...members } = held.device;
      node = record(snake(type).slice(1), { ...members });
    }
    const state = (name: string, ...args: Node[]) => {
      node = verb(node, name, ...args);
    };
    if (held.fluid !== undefined) {
      state("with_fluid", record("fluid", held.fluid));
    }
    if (held.surface !== undefined) {
      state("with_surface", record("surface", held.surface));
    }
    for (const reservoir of held.reservoirs ?? []) {
      state("with_reservoir", record("reservoir", reservoir));
    }
    for (const { signal: name, ...medium } of held.media ?? []) {
      const stated = record("medium", medium);
      state(
        "carrying",
        symbol("signal", name),
        ...(stated.k === "record" && stated.fields.length === 0
          ? []
          : [stated]),
      );
    }
    // A removal is its conditions, each of which adds to those before it.
    const conditions: Expression[] = [];
    let rest = held.removal;
    while (rest !== undefined) {
      const added =
        isOp(rest, "Select") &&
        same(rest.args[1], 1) &&
        isOp(rest.args[2] as Expression, "Select")
          ? (rest.args[2] as Operation)
          : undefined;
      if (added !== undefined && same(added.args.slice(1), [1, 0])) {
        conditions.unshift(added.args[0] as Expression);
        rest = (rest as Operation).args[0];
      } else {
        conditions.unshift(rest);
        rest = undefined;
      }
    }
    for (const condition of conditions) {
      state("removing_cells_where", expression(condition));
    }
    if (numerics.lattice?.spacing !== undefined) {
      state("resolved_at", {
        k: "list",
        items: numerics.lattice.spacing.map(num),
      });
    }
    if (numerics.signals?.advection !== undefined) {
      state("advecting", enumOf("advection", numerics.signals.advection));
    }
    if (numerics.signals?.solver !== undefined) {
      state("solving", record("solver", numerics.signals.solver));
    }
    environment = bind(
      held.device === undefined ? "environment" : "device",
      node,
    );
  }

  // The model.
  const name = resource.metadata?.name ?? document.metadata.name;
  const title = spec.title ?? name ?? "model";
  let node = call("model", str(title));
  const state = (verbName: string, ...args: Node[]) => {
    node = verb(node, verbName, ...args);
  };
  if (name !== undefined && name !== resourceNameFrom(title)) {
    state("resource_name", str(name));
  }
  if (spec.description !== undefined) {
    state("describing", str(spec.description));
  }
  if (spec.units?.time !== undefined) {
    state("time_unit", enumOf("time_unit", spec.units.time));
  }
  if (spec.about !== undefined) {
    state("about", { k: "json", v: spec.about as unknown as JsonValue });
  }
  for (const { subject, qualifier, resource: linked } of spec.references ??
    []) {
    state(
      "reference",
      enumOf("subject", subject.type),
      str("name" in subject ? subject.name : ""),
      str(qualifier),
      str(linked),
    );
  }
  if (environment !== undefined) {
    state("inside", environment);
  }
  for (const rules of strains) {
    const founders = (rules.founders ?? []).map((founder) =>
      record("founder", founder as Record<string, unknown>),
    );
    state(
      "inoculate",
      bound.get(rules.name) as Node,
      ...(founders.length === 0
        ? []
        : [{ k: "list", items: founders } as Node]),
    );
  }
  if (spec.mechanics?.enabled === false) {
    state("without_mechanics");
  } else if (spec.mechanics !== undefined || numerics.contact !== undefined) {
    const { load, ...mechanics } = spec.mechanics ?? {};
    const stated = record("mechanics", { ...mechanics, ...numerics.contact });
    if (load !== undefined && stated.k === "record") {
      const {
        type = "None",
        sensitivity = 0,
        freeLoad = 0,
        stallLoad = 1,
      } = load;
      const response =
        type === "Linear"
          ? call(
              "linear_load",
              num(stallLoad),
              ...(freeLoad === 0 ? [] : [num(freeLoad)]),
            )
          : type === "Exponential"
            ? call("exponential_load", num(sensitivity))
            : undefined;
      if (response !== undefined) {
        const order = (records["mechanics"] as Array<[string, Type]>).map(
          ([member]) => member,
        );
        stated.fields.push(["load", response]);
        stated.fields.sort(
          ([first], [second]) => order.indexOf(first) - order.indexOf(second),
        );
      }
    }
    state("mechanics", stated);
  }
  if (
    numerics.flow?.resolveInterval !== undefined &&
    numerics.flow.resolveInterval > 0
  ) {
    const feedback = record("flow_feedback", { ...spec.flowFeedback });
    state(
      "resolving_flow_every",
      num(numerics.flow.resolveInterval),
      ...(feedback.k === "record" && feedback.fields.length === 0
        ? []
        : [feedback]),
    );
  }
  if (
    numerics.flow?.tolerance !== undefined ||
    numerics.flow?.maxIterations !== undefined
  ) {
    state(
      "solving_flow_to",
      num(numerics.flow.tolerance ?? 1e-6),
      num(numerics.flow.maxIterations ?? 50000),
    );
  }
  const interval = numerics.degradation?.interval;
  const radius = spec.degradation?.averagingRadius;
  if (interval !== undefined || radius !== undefined) {
    state(
      "refreshing_degradation_every",
      num(interval ?? 1),
      ...(radius === undefined || radius === 4 ? [] : [num(radius)]),
    );
  }
  if (numerics.timeStep !== undefined) {
    state("stepping_by", num(numerics.timeStep));
  }
  program.push({ name: "model", value: node });
  return program;
}

const cells: Record<string, Expr> = Object.fromEntries(
  Object.entries(cell).map(([name, value]) => [snake(name), value]),
);

const called: Record<string, (...args: never[]) => unknown> = {
  signal,
  species,
  property,
  strain,
  model,
  environment: () => new Environment(),
  constant,
  uniform,
  normal,
  noisy,
  on_contact_with: onContactWith,
  when,
  monod: (read: never, rate: never, half: never) => monod(read, { rate, half }),
  growth_yield: growthYield,
  max,
  min,
  pow,
  exp,
  log,
  abs,
  select,
  linear_load: linearLoad,
  exponential_load: exponentialLoad,
  pulse: (baseline: number, pulsed: number, start: number, end: number) => ({
    initial: baseline,
    times: [start, end],
    values: [pulsed, baseline],
  }),
};

const made: Record<string, (options: never) => Environment> = {
  layout,
  substrate,
  dish,
  chamber,
};

const operators: Record<Op, (first: Expr, second: Expr) => Expr> = {
  "+": (a, b) => a.plus(b),
  "-": (a, b) => a.minus(b),
  "*": (a, b) => a.times(b),
  "/": (a, b) => a.over(b),
  "**": (a, b) => a.toThe(b),
  neg: (a) => a.negated(),
  "<": (a, b) => a.lessThan(b),
  "<=": (a, b) => a.atMost(b),
  ">": (a, b) => a.greaterThan(b),
  ">=": (a, b) => a.atLeast(b),
  "==": (a, b) => a.equals(b),
  "!=": (a, b) => a.notEquals(b),
  and: (a, b) => a.and(b),
  or: (a, b) => a.or(b),
  not: (a) => a.not(),
};

/**
 * States the model a program describes, with the builders. Throws ModelError
 * for a program that names what it does not bind.
 */
export function modelOf(program: Program): ModelBuilder {
  const bound = new Map<string, unknown>();
  const value = (node: Node): unknown => {
    switch (node.k) {
      case "num":
      case "str":
      case "bool":
      case "json":
        return node.v;
      case "enum":
        return node.value;
      case "list":
        return node.items.map(value);
      case "map":
        return Object.fromEntries(
          node.entries.map(([key, held]) => [
            (value(key) as { name: string }).name,
            value(held),
          ]),
        );
      case "ref": {
        if (!bound.has(node.name)) {
          throw new ModelError(`nothing is named ${node.name}`);
        }
        return bound.get(node.name);
      }
      case "cell":
        return cells[node.what];
      case "op": {
        const [first, second] = node.args.map((arg) =>
          Expr.of(value(arg) as Expr),
        );
        return operators[node.op](first as Expr, second as Expr);
      }
      case "record": {
        const fields = Object.fromEntries(
          node.fields.map(([member, held]) => [camel(member), value(held)]),
        );
        const make = made[node.type];
        return make === undefined ? fields : make(fields as never);
      }
      case "call":
        return (called[node.fn] as (...args: unknown[]) => unknown)(
          ...node.args.map(value),
        );
      case "verb": {
        const on = value(node.on);
        const args = node.args.map(value);
        if (node.verb === "reference") {
          const [subject, name, qualifier, resource] = args as string[];
          const about =
            subject === "Model"
              ? "Model"
              : subject === "Strain"
                ? strain(name as string)
                : (
                    called[(subject as string).toLowerCase()] as (
                      name: string,
                    ) => unknown
                  )(name as string);
          return (on as ModelBuilder).reference(
            about as "Model",
            qualifier as never,
            resource as string,
          );
        }
        const target = typeof on === "number" ? Distribution.of(on) : on;
        const method = (target as Record<string, unknown>)[camel(node.verb)];
        if (typeof method !== "function") {
          throw new ModelError(`nothing here has the verb ${node.verb}`);
        }
        return (method as (...args: unknown[]) => unknown).apply(target, args);
      }
    }
  };
  let last: unknown;
  for (const binding of program) {
    last = value(binding.value);
    bound.set(binding.name, last);
  }
  return last as ModelBuilder;
}

export type { Strain };
