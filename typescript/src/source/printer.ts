// Writes a builder program as source text in Python, C++, Rust, or
// TypeScript: a function `build` that states the model.

import type { JsonValue } from "../json.ts";
import {
  camel,
  devices,
  functions,
  records,
  verbs,
  type Node,
  type Op,
  type Program,
  type Type,
} from "./program.ts";

export type Language = "python" | "cpp" | "rust" | "typescript";

export const languages: readonly Language[] = [
  "python",
  "cpp",
  "rust",
  "typescript",
];

// What each language calls a record's type.
export const recordNames: Record<Language, Record<string, string>> = {
  python: {
    founder: "ms.Founder",
    medium: "ms.Medium",
    inlet_schedule: "ms.InletSchedule",
    port_schedule: "ms.PortSchedule",
    reservoir: "ms.Reservoir",
    mechanics: "ms.Mechanics",
    flow_feedback: "ms.FlowFeedback",
    solver: "ms.SignalSolveParameters",
    fluid: "ms.Fluid",
    surface: "ms.Surface",
    adhesion: "ms.Adhesion",
    trap_channel: "ms.TrapChannel",
    biopixel_trap: "ms.BiopixelTrap",
    layout: "ms.Layout",
    substrate: "ms.Substrate",
    dish: "ms.Dish",
    chamber: "ms.Chamber",
    port: "ms.LayoutPort",
    plane: "ms.PlaneConstraintInit",
    sphere: "ms.SphereConstraintInit",
    box: "ms.BoxConstraintInit",
    cylinder: "ms.CylinderConstraintInit",
    lattice: "ms.Lattice",
  },
  cpp: {
    founder: "ms::Founder",
    medium: "ms::Medium",
    inlet_schedule: "ms::InletSchedule",
    port_schedule: "ms::PortSchedule",
    reservoir: "ms::Reservoir",
    mechanics: "ms::Mechanics",
    flow_feedback: "ms::FlowFeedback",
    solver: "ms::SignalSolveParameters",
    fluid: "ms::Fluid",
    surface: "ms::Surface",
    adhesion: "ms::Adhesion",
    trap_channel: "ms::TrapChannel",
    biopixel_trap: "ms::BiopixelTrap",
    layout: "ms::Layout",
    substrate: "ms::Substrate",
    dish: "ms::Dish",
    chamber: "ms::Chamber",
    fluid_box: "ms::FluidBox",
    port: "ms::LayoutPort",
    plane: "ms::PlaneConstraintInit",
    sphere: "ms::SphereConstraintInit",
    box: "ms::BoxConstraintInit",
    cylinder: "ms::CylinderConstraintInit",
    lattice: "ms::Lattice",
  },
  rust: {
    founder: "Founder",
    medium: "Medium",
    inlet_schedule: "MediumInlet",
    port_schedule: "PortSchedule",
    reservoir: "Reservoir",
    mechanics: "Mechanics",
    contact: "Contact",
    flow_feedback: "FlowFeedback",
    solver: "SignalSolver",
    fluid: "Fluid",
    surface: "Surface",
    adhesion: "Adhesion",
    trap_channel: "TrapChannelDevice",
    biopixel_trap: "BiopixelTrapDevice",
    layout: "LayoutDevice",
    substrate: "SubstrateDevice",
    dish: "DishDevice",
    chamber: "ChamberDevice",
    fluid_box: "LayoutDeviceBox",
    port: "Port",
    plane: "ChamberDevicePlane",
    sphere: "ChamberDeviceSphere",
    box: "ChamberDeviceBox",
    cylinder: "ChamberDeviceCylinder",
    lattice: "ChamberDeviceLattice",
  },
  typescript: {},
};

// What each language calls a function, where it is not the function's name.
export const functionNames: Record<Language, Record<string, string>> = {
  python: {
    signal: "ms.Signal",
    species: "ms.Species",
    property: "ms.Property",
    strain: "ms.Strain",
    model: "ms.Model.builder",
    environment: "ms.Environment",
    constant: "ms.Distribution",
  },
  cpp: {
    signal: "ms::Signal",
    species: "ms::Species",
    property: "ms::Property",
    strain: "ms::Strain",
    model: "ms::Model::builder",
    environment: "ms::Environment",
    constant: "ms::Distribution",
  },
  rust: { environment: "Environment::default" },
  typescript: { environment: "new Environment" },
};

// What each language calls an enum's type. TypeScript writes the value alone.
export const enumNames: Record<
  Exclude<Language, "typescript">,
  Record<string, string>
> = {
  python: {
    jitter: "ms.Jitter",
    face: "ms.GridFace",
    region: "ms.ConstraintRegion",
    integration: "ms.SignalIntegrationKind",
    advection: "ms.SignalAdvectionKind",
  },
  cpp: {
    jitter: "ms::Jitter",
    face: "ms::GridFace",
    region: "ms::ConstraintRegion",
    integration: "ms::SignalIntegrationKind",
    advection: "ms::SignalAdvectionKind",
    time_unit: "ms::TimeUnit",
    subject: "ms::ReferenceSubject",
  },
  rust: {
    jitter: "Jitter",
    face: "Face",
    region: "AllowedRegion",
    integration: "SignalIntegration",
    advection: "SignalAdvection",
    time_unit: "TimeUnit",
  },
};

// The units of time as C++ names them.
export const cppTimeUnits: Record<string, string> = {
  s: "second",
  min: "minute",
  h: "hour",
};

// The members a language names otherwise than the record does.
export const memberNames: Record<Language, Record<string, string>> = {
  python: { parallel_sine_threshold: "contact_parallel_sine_threshold" },
  cpp: { parallel_sine_threshold: "contact_parallel_sine_threshold" },
  rust: {},
  typescript: {},
};

// The members of a mechanics record that Rust states with `contact`.
export const contactMembers = [
  "overlap_tolerance",
  "candidate_margin",
  "max_overlap_recovery",
  "max_growth_fraction",
  "max_iterations",
  "max_refinements",
  "max_step_halvings",
  "parallel_sine_threshold",
  "contact_degeneracy_epsilon",
  "constraint_degeneracy_epsilon",
];

// The words of a value written in upper case, each capitalized and an
// acronym as one word: the variant a Rust enum gives it.
export function rustVariant(value: string): string {
  return value
    .split(/[^A-Za-z0-9]/)
    .map((word) =>
      word.length > 1 && /^[A-Z]+$/.test(word) ? word.toLowerCase() : word,
    )
    .map((word) => word.charAt(0).toUpperCase() + word.slice(1))
    .join("");
}

// A value in lower snake case: `CrankNicolson` as `crank_nicolson`, and `XY`
// as `xy`.
export function lowerSnake(value: string): string {
  return value
    .replace(/([a-z0-9])([A-Z])/g, "$1_$2")
    .replace(/^([XYZ])([A-Z][a-z])/, "$1_$2")
    .toLowerCase();
}

// How tightly each operator binds where a language writes it between its
// operands, and the text it is written as.
type Infix = Partial<Record<Op, [binds: number, text: string]>>;
export const infixes: Record<Language, Infix> = {
  python: {
    or: [1, "|"],
    and: [2, "&"],
    "<": [0, "<"],
    "<=": [0, "<="],
    ">": [0, ">"],
    ">=": [0, ">="],
    "==": [0, "=="],
    "!=": [0, "!="],
    "+": [4, "+"],
    "-": [4, "-"],
    "*": [5, "*"],
    "/": [5, "/"],
    "**": [7, "**"],
  },
  cpp: {
    or: [1, "||"],
    and: [2, "&&"],
    "==": [3, "=="],
    "!=": [3, "!="],
    "<": [3.5, "<"],
    "<=": [3.5, "<="],
    ">": [3.5, ">"],
    ">=": [3.5, ">="],
    "+": [4, "+"],
    "-": [4, "-"],
    "*": [5, "*"],
    "/": [5, "/"],
  },
  rust: { "+": [4, "+"], "-": [4, "-"], "*": [5, "*"], "/": [5, "/"] },
  typescript: {},
};
const unaryBinds = 6;

// The method each language without an operator gives the operation.
export const methods: Record<Op, string> = {
  "+": "plus",
  "-": "minus",
  "*": "times",
  "/": "over",
  "**": "to_the",
  neg: "negated",
  "<": "less_than",
  "<=": "at_most",
  ">": "greater_than",
  ">=": "at_least",
  "==": "equals",
  "!=": "not_equals",
  and: "and",
  or: "or",
  not: "not",
};

const width = 88;
const indentOf: Record<Language, string> = {
  python: "    ",
  cpp: "  ",
  rust: "    ",
  typescript: "  ",
};

const multiline = (text: string): boolean => text.includes("\n");

/**
 * A number as text. A real of a document is single precision, so one that is
 * exactly a single-precision value is written with the fewest digits that
 * read back as it.
 */
export function numberText(value: number): string {
  if (Number.isInteger(value) || Math.fround(value) !== value) {
    return String(value);
  }
  for (let digits = 1; digits < 9; digits += 1) {
    const short = Number(value.toPrecision(digits));
    if (Math.fround(short) === value) {
      return String(short);
    }
  }
  return String(value);
}
const shift = (text: string, by: string): string =>
  text.replaceAll("\n", `\n${by}`);

class Printer {
  readonly #language: Language;
  readonly #step: string;
  // The kind of value each binding holds, and the name a symbol was made with.
  readonly #kinds = new Map<string, Type>();
  readonly #symbolNames = new Map<string, string>();
  readonly used = new Set<string>();

  constructor(language: Language) {
    this.#language = language;
    this.#step = indentOf[language];
  }

  get #py() {
    return this.#language === "python";
  }
  get #cpp() {
    return this.#language === "cpp";
  }
  get #rust() {
    return this.#language === "rust";
  }
  get #ts() {
    return this.#language === "typescript";
  }

  #name(name: string): string {
    return this.#ts ? camel(name) : name;
  }

  // Items between brackets, on one line when they fit and one to a line
  // when they do not.
  #group(
    open: string,
    items: string[],
    close: string,
    trailing = true,
  ): string {
    const line = `${open}${items.join(", ")}${close}`;
    if (
      items.length === 0 ||
      (!items.some(multiline) && line.length <= width - 6)
    ) {
      return line;
    }
    const last = items.at(-1) as string;
    const first = last.slice(0, Math.max(0, last.indexOf("\n")));
    const hugs =
      multiline(last) &&
      !items.slice(0, -1).some(multiline) &&
      /[([{]$/.test(first) &&
      /^[)\]}]+$/.test(last.slice(last.lastIndexOf("\n") + 1)) &&
      `${open}${items.slice(0, -1).join(", ")}, ${first}`.length <= width;
    if (hugs) {
      return `${open}${items.join(", ")}${close}`;
    }
    const body = items
      .map((item) => `${this.#step}${shift(item, this.#step)}`)
      .join(",\n");
    return `${open}\n${body}${trailing && !this.#cpp ? "," : ""}\n${close}`;
  }

  #number(value: number, type: Type): string {
    const text = numberText(value);
    if (type === "int" || this.#py || this.#ts) {
      return text;
    }
    const real =
      /[.e]/.test(text) && !/^-?\d+e/.test(text)
        ? text
        : text.replace(/^(-?\d+)/, "$1.0");
    return this.#cpp ? `${real}F` : real;
  }

  #string(value: string): string {
    return JSON.stringify(value);
  }

  #enum(type: string, value: string): string {
    switch (this.#language) {
      case "typescript":
        return this.#string(value);
      case "python":
        return type === "time_unit" || type === "subject"
          ? this.#string(value)
          : `${enumNames.python[type]}.${lowerSnake(value).toUpperCase()}`;
      case "cpp": {
        const held =
          type === "time_unit"
            ? (cppTimeUnits[value] as string)
            : lowerSnake(value);
        return `${enumNames.cpp[type]}::${held}`;
      }
      case "rust":
        return `${enumNames.rust[type]}::${rustVariant(value)}`;
    }
  }

  #json(value: JsonValue, type = "About"): string {
    if (this.#cpp) {
      return `ms::parse_json(R"json(${JSON.stringify(value)})json")`;
    }
    if (value === null) {
      return this.#py ? "None" : "null";
    }
    if (typeof value === "boolean") {
      return this.#py ? (value ? "True" : "False") : String(value);
    }
    if (typeof value === "number") {
      return String(value);
    }
    if (typeof value === "string") {
      return this.#rust
        ? `${this.#string(value)}.to_string()`
        : this.#string(value);
    }
    if (Array.isArray(value)) {
      return this.#group(
        "[",
        value.map((item) => this.#json(item, "Author")),
        "]",
      );
    }
    const entries = Object.entries(value);
    if (this.#rust) {
      this.used.add(type);
      return `${type}::default()${entries
        .map(
          ([key, held]) =>
            `.${key.replace(/[A-Z]/g, (l) => `_${l.toLowerCase()}`)}(${this.#json(held, "Author")})`,
        )
        .join("")}`;
    }
    return this.#group(
      "{",
      entries.map(
        ([key, held]) =>
          `${this.#ts && /^[A-Za-z_$][\w$]*$/.test(key) ? key : this.#string(key)}: ${this.#json(held)}`,
      ),
      "}",
    );
  }

  // The name a symbol or strain was made with, wherever it is named.
  #named(node: Node): string {
    if (node.k === "ref") {
      return this.#symbolNames.get(node.name) ?? node.name;
    }
    const first = node.k === "call" ? node.args[0] : undefined;
    return first?.k === "str" ? first.v : "";
  }

  #record(type: string, fields: Array<[string, Node]>, typed: boolean): string {
    const kinds = new Map(records[type] ?? []);
    const member = (name: string) =>
      this.#name(memberNames[this.#language][name] ?? name);
    // C++ holds a chamber's lattice as one that may be absent, which is made
    // from a lattice that names its type.
    const typedIn = (name: string): Type =>
      this.#cpp && type === "chamber" && name === "lattice"
        ? "env"
        : (kinds.get(name) ?? "num");
    const stated = fields.map(
      ([name, value]) =>
        [member(name), this.node(value, typedIn(name))] as const,
    );
    const typeName = recordNames[this.#language][type] ?? "";
    switch (this.#language) {
      case "python": {
        if (type === "fluid_box") {
          return `(${stated.map(([, value]) => value).join(", ")})`;
        }
        return this.#group(
          `${typeName}(`,
          stated.map(([name, value]) => `${name}=${value}`),
          ")",
        );
      }
      case "cpp": {
        if (type === "inlet_schedule") {
          const held = new Map(fields);
          const one = (name: string, kind: Type, otherwise: Node) =>
            this.node(held.get(name) ?? otherwise, kind);
          return `ms::InletSchedule(${[
            one("initial", "num", { k: "num", v: 0 }),
            one("times", { list: "num" }, { k: "list", items: [] }),
            one("values", { list: "num" }, { k: "list", items: [] }),
            one("ramp", "bool", { k: "bool", v: false }),
          ].join(", ")})`;
        }
        return this.#group(
          `${typed ? typeName : ""}{`,
          stated.map(([name, value]) => `.${name} = ${value}`),
          "}",
        );
      }
      case "rust": {
        this.used.add(typeName);
        const chain = stated.map(([name, value]) => `.${name}(${value})`);
        const line = `${typeName}::default()${chain.join("")}`;
        return line.length <= width - 6 && !chain.some(multiline)
          ? line
          : `${typeName}::default()${chain.map((link) => `\n${this.#step}${shift(link, this.#step)}`).join("")}`;
      }
      case "typescript": {
        const members = stated.map(([name, value]) => `${name}: ${value}`);
        const line = `{ ${members.join(", ")} }`;
        return members.length === 0
          ? "{}"
          : !members.some(multiline) && line.length <= width - 6
            ? line
            : `{\n${members.map((item) => `${this.#step}${shift(item, this.#step)},`).join("\n")}\n}`;
      }
    }
  }

  #call(fn: string, args: Node[]): string {
    const signature = functions[fn];
    const params = signature?.params ?? [];
    const name =
      functionNames[this.#language][fn] ??
      `${this.#py ? "ms." : this.#cpp ? "ms::" : ""}${this.#name(fn)}`;
    if (!name.includes(".") && !name.includes("::")) {
      this.used.add(name.replace(/^new /, ""));
    }
    const texts = args.map((arg, index) =>
      this.node(arg, params[index] ?? "expr"),
    );
    const made = ["signal", "species", "property", "strain"].includes(fn);
    if (this.#cpp && made) {
      return `${name}{${texts.join(", ")}}`;
    }
    if (fn === "monod" && !this.#rust) {
      const [read, rate, half] = texts as [string, string, string];
      const pair = this.#py
        ? `rate=${rate}, half=${half}`
        : this.#cpp
          ? `{.rate = ${rate}, .half = ${half}}`
          : `{ rate: ${rate}, half: ${half} }`;
      return `${name}(${read}, ${pair})`;
    }
    if (fn === "linear_load" && this.#rust && texts.length === 2) {
      return `${name}(${texts[0]}).free_load(${texts[1]})`;
    }
    if (fn === "environment" && this.#cpp) {
      return "ms::Environment{}";
    }
    return this.#group(`${name}(`, texts, ")");
  }

  // An operand, in brackets where its own operator binds less tightly.
  #operand(node: Node, binds: number): string {
    const text = this.node(node, "expr");
    const own =
      node.k === "op"
        ? node.op === "neg" || node.op === "not"
          ? unaryBinds
          : (infixes[this.#language][node.op]?.[0] ?? 9)
        : node.k === "num" && node.v < 0
          ? unaryBinds
          : 9;
    return own < binds ? `(${text})` : text;
  }

  // An expression a method is called on: a number is first made one.
  #receiver(node: Node): string {
    const text = this.node(node, "expr");
    if (node.k === "num") {
      this.used.add("Expr");
      return this.#rust ? `Expr::from(${text})` : `Expr.of(${text})`;
    }
    const plain =
      node.k === "ref" ||
      node.k === "cell" ||
      node.k === "call" ||
      node.k === "verb";
    const method =
      node.k === "op" &&
      infixes[this.#language][node.op] === undefined &&
      !(this.#rust && node.op === "neg");
    return plain || method ? text.replace(/^&/, "") : `(${text})`;
  }

  #operation(op: Op, args: Node[]): string {
    const [first, second] = args as [Node, Node];
    const infix = infixes[this.#language][op];
    if (infix !== undefined) {
      const [binds, text] = infix;
      // Python compares in chains, so each side of a comparison is bracketed
      // unless it is a single term.
      const tight = this.#py && binds === 0 ? 1 : binds;
      // An operand to the right that binds as tightly is bracketed, so that
      // the text reads as the same tree.
      const right = tight + 0.1;
      const left = op === "**" ? tight + 0.1 : tight;
      return `${this.#operand(first, left)} ${text} ${this.#operand(second, op === "**" ? tight : right)}`;
    }
    if (op === "neg" && !this.#ts) {
      // A negation of a negation is bracketed: `--x` is another thing in C++.
      return `-${this.#operand(first, unaryBinds + 0.1)}`;
    }
    if (op === "not" && (this.#py || this.#cpp)) {
      return `${this.#py ? "~" : "!"}${this.#operand(first, unaryBinds)}`;
    }
    if (op === "**" && !this.#ts) {
      return this.#call("pow", args);
    }
    const method = this.#name(methods[op]);
    return second === undefined
      ? `${this.#receiver(first)}.${method}()`
      : `${this.#receiver(first)}.${method}(${this.node(second, "expr")})`;
  }

  // The kind of value a node is, as far as a verb on it needs.
  #kind(node: Node): string {
    switch (node.k) {
      case "verb":
        return this.#kind(node.on);
      case "record":
        return devices.includes(node.type) ? "env" : "record";
      case "call":
        return String(functions[node.fn]?.result ?? "expr");
      case "ref":
        return String(this.#kinds.get(node.name) ?? "expr");
      case "num":
        return "dist";
      default:
        return "expr";
    }
  }

  #chain(node: Extract<Node, { k: "verb" }>): string {
    const links: Array<[string, Node[]]> = [];
    let base: Node = node;
    while (base.k === "verb") {
      links.unshift([base.verb, base.args]);
      base = base.on;
    }
    const kind = this.#kind(base);
    let head =
      base.k === "call"
        ? this.#call(base.fn, base.args)
        : this.node(base, kind as Type);
    if (base.k === "num") {
      // A number that takes a bound is first made a distribution.
      head = this.#call("constant", [base]);
    }
    const texts = links.map(([name, args]) => {
      const params = verbs[kind]?.[name]?.params ?? [];
      if (name === "reference" && (this.#ts || this.#rust)) {
        return `.reference(${this.#subject(args).join(", ")})`;
      }
      return this.#group(
        `.${this.#name(name)}(`,
        args.map((arg, index) => this.node(arg, params[index] ?? "expr")),
        ")",
      );
    });
    const line = `${head}${texts.join("")}`;
    if (links.length < 2 && !multiline(line) && line.length <= width - 8) {
      return line;
    }
    const lead = this.#py ? "" : this.#step;
    return `${head}${texts.map((link) => `\n${lead}${shift(link, lead)}`).join("")}`;
  }

  // What a reference is of and to, where a language takes the thing itself
  // in place of its kind and name.
  #subject(args: Node[]): string[] {
    const [subject, name, qualifier, resource] = args as [
      Node,
      Node,
      Node,
      Node,
    ];
    const kind = subject.k === "enum" ? subject.value : "Model";
    const made = kind === "Model" ? "" : this.#call(kind.toLowerCase(), [name]);
    const text = (node: Node) => this.node(node, "str");
    if (this.#ts) {
      return [
        kind === "Model" ? '"Model"' : made,
        text(qualifier),
        text(resource),
      ];
    }
    const held =
      qualifier.k === "str"
        ? `Qualifier::${rustVariant(qualifier.v)}`
        : text(qualifier);
    return [
      kind === "Model" ? "Subject::Model" : `Subject::${kind}(&${made})`,
      held,
      text(resource),
    ];
  }

  node(node: Node, type: Type): string {
    switch (node.k) {
      case "num":
        return this.#number(node.v, type === "int" ? "int" : "num");
      case "str":
        return this.#string(node.v);
      case "bool":
        return this.#py ? (node.v ? "True" : "False") : String(node.v);
      case "enum":
        return this.#enum(node.type, node.value);
      case "json":
        return this.#json(node.v);
      case "cell": {
        if (this.#rust) {
          this.used.add("cell");
          return `cell::${node.what === "type" ? "kind" : node.what}()`;
        }
        this.used.add("cell");
        return this.#py
          ? `ms.cell.${node.what}`
          : this.#cpp
            ? `ms::cell::${node.what}`
            : `cell.${camel(node.what)}`;
      }
      case "ref": {
        const name = this.#name(node.name);
        const kind = this.#kinds.get(node.name);
        const borrowed =
          this.#rust &&
          (kind === "signal" ||
            kind === "species" ||
            kind === "property" ||
            kind === "strain");
        return borrowed ? `&${name}` : name;
      }
      case "list": {
        const of: Type =
          typeof type === "object" && "list" in type
            ? type.list
            : typeof type === "object" && "vec" in type
              ? type.of
              : "num";
        const items = node.items.map((item) => this.node(item, of));
        const tuple = typeof type === "object" && "vec" in type && this.#py;
        return this.#cpp
          ? this.#group("{", items, "}")
          : tuple
            ? `(${items.join(", ")})`
            : this.#group("[", items, "]");
      }
      case "map": {
        const entries = node.entries.map(
          ([key, value]) => [key, this.node(value, "num")] as const,
        );
        switch (this.#language) {
          case "python":
            return `{${entries.map(([key, value]) => `${this.node(key, "symbol")}: ${value}`).join(", ")}}`;
          case "cpp":
            return `{${entries.map(([key, value]) => `{${this.node(key, "symbol")}, ${value}}`).join(", ")}}`;
          case "rust":
            if (entries.length > 0) {
              this.used.add("Named");
            }
            return `[${entries.map(([key, value]) => `Named::new(${this.#string(this.#named(key))}, ${value})`).join(", ")}]`;
          case "typescript":
            return entries.length === 0
              ? "{}"
              : `{ ${entries
                  .map(([key, value]) => {
                    const name = this.#named(key);
                    return `${/^[A-Za-z_$][\w$]*$/.test(name) ? name : this.#string(name)}: ${value}`;
                  })
                  .join(", ")} }`;
        }
        break;
      }
      case "record": {
        const typed = typeof type !== "object" || this.#py || this.#rust;
        const text = this.#record(node.type, node.fields, typed);
        if (devices.includes(node.type) && (this.#rust || this.#ts)) {
          const make = this.#name(node.type);
          this.used.add(make);
          return this.#group(`${make}(`, [text], ")");
        }
        return text;
      }
      case "call":
        if (this.#rust && node.fn === "strain" && type === "strain") {
          return `&${this.#call(node.fn, node.args)}`;
        }
        return this.#call(node.fn, node.args);
      case "op":
        return this.#operation(node.op, node.args);
      case "verb":
        return this.#chain(node);
    }
    return "";
  }

  // What each binding holds, so that later bindings write it rightly.
  bind(name: string, value: Node): void {
    this.#kinds.set(name, this.#kind(value) as Type);
    let base = value;
    while (base.k === "verb") {
      base = base.on;
    }
    if (base.k === "call" && base.args[0]?.k === "str") {
      this.#symbolNames.set(name, base.args[0].v);
    }
  }
}

// What Rust states apart from what Python gives one verb: the limits of the
// contact solve, of the flow solve, and of a layout's ports, and the turn
// daughters take.
function forRust(program: Program): Program {
  const rewrite = (node: Node): Node => {
    if (node.k !== "verb") {
      if (node.k === "record" && node.type === "layout") {
        const tolerance = node.fields.find(
          ([name]) => name === "flow_tolerance",
        );
        if (tolerance !== undefined) {
          const device: Node = {
            ...node,
            fields: node.fields.filter((field) => field !== tolerance),
          };
          return {
            k: "verb",
            on: device,
            verb: "solving_ports_to",
            args: [tolerance[1]],
          };
        }
      }
      return node;
    }
    const on = rewrite(node.on);
    const [first, second] = node.args;
    if (node.verb === "mechanics" && first?.k === "record") {
      const contact = first.fields.filter(([name]) =>
        contactMembers.includes(name),
      );
      const rest = first.fields.filter(
        ([name]) => !contactMembers.includes(name),
      );
      const stated: Node =
        rest.length > 0 || contact.length === 0
          ? {
              k: "verb",
              on,
              verb: "mechanics",
              args: [{ ...first, fields: rest }],
            }
          : on;
      return contact.length === 0
        ? stated
        : {
            k: "verb",
            on: stated,
            verb: "contact",
            args: [{ k: "record", type: "contact", fields: contact }],
          };
    }
    if (node.verb === "resolving_flow_every") {
      const fields = second?.k === "record" ? second.fields : [];
      const limit = (name: string) =>
        fields.find(([member]) => member === name)?.[1];
      const feedback: Node = {
        k: "record",
        type: "flow_feedback",
        fields: fields.filter(
          ([name]) => name !== "tolerance" && name !== "max_iterations",
        ),
      };
      const stated: Node = {
        k: "verb",
        on,
        verb: "resolving_flow_every",
        args: [first as Node, feedback],
      };
      const tolerance = limit("tolerance");
      const iterations = limit("max_iterations");
      return tolerance === undefined && iterations === undefined
        ? stated
        : {
            k: "verb",
            on: stated,
            verb: "solving_flow_to",
            args: [
              tolerance ?? { k: "num", v: 1e-6 },
              iterations ?? { k: "num", v: 50000 },
            ],
          };
    }
    if (node.verb === "refreshing_degradation_every" && second === undefined) {
      return { ...node, on, args: [first as Node, { k: "num", v: 4 }] };
    }
    if (node.verb === "carrying" && second === undefined) {
      return {
        ...node,
        on,
        args: [first as Node, { k: "record", type: "medium", fields: [] }],
      };
    }
    if (node.verb === "inoculate" && second === undefined) {
      return { ...node, on, args: [first as Node, { k: "list", items: [] }] };
    }
    if (/^divides_/.test(node.verb) && second !== undefined) {
      const divides: Node = { ...node, on, args: [first as Node] };
      return { k: "verb", on: divides, verb: "with_jitter", args: [second] };
    }
    if (node.verb === "reference") {
      return { ...node, on };
    }
    return { ...node, on };
  };
  return program.map(({ name, value }) => ({ name, value: rewrite(value) }));
}

verbs["model"] = {
  ...verbs["model"],
  contact: { params: [{ record: "contact" }], result: "model" },
  solving_flow_to: { params: ["num", "int"], result: "model" },
};
verbs["strain"] = {
  ...verbs["strain"],
  with_jitter: { params: [{ enum: "jitter" }], result: "strain" },
};
verbs["env"] = {
  ...verbs["env"],
  solving_ports_to: { params: ["num"], result: "env" },
};
records["contact"] = (records["mechanics"] ?? []).filter(([name]) =>
  contactMembers.includes(name),
);

/** Writes a program in a language, as a function `build` that states the model. */
export function printProgram(program: Program, language: Language): string {
  const printer = new Printer(language);
  const step = indentOf[language];
  const stated = language === "rust" ? forRust(program) : program;
  const lines: string[] = [];
  stated.forEach(({ name, value }, index) => {
    const last = index === stated.length - 1;
    let text = printer.node(value, "expr");
    const written = language === "typescript" ? camel(name) : name;
    switch (language) {
      case "python": {
        const links = text.split("\n");
        if (last) {
          links.splice(1, 0, ".on(context.on)", ".seed(context.seed)");
          links.push(".build()");
        }
        const block =
          links.length === 1
            ? text
            : `(\n${links.map((link) => `${step}${link}`).join("\n")}\n)`;
        lines.push(last ? `return ${block}` : `${written} = ${block}`);
        break;
      }
      case "cpp": {
        const made =
          value.k === "call" &&
          ["signal", "species", "property"].includes(value.fn);
        lines.push(
          last
            ? `return ${text};`
            : made
              ? `const ${text.slice(0, text.indexOf("{"))} ${written}${text.slice(text.indexOf("{"))};`
              : `auto ${written} = ${text};`,
        );
        break;
      }
      case "rust":
        lines.push(last ? text : `let ${written} = ${text};`);
        break;
      case "typescript":
        lines.push(last ? `return ${text};` : `const ${written} = ${text};`);
        break;
    }
    printer.bind(name, value);
  });
  const body = lines.map((line) => `${step}${shift(line, step)}`).join("\n");
  switch (language) {
    case "python":
      return `import microsimulator as ms\n\n\ndef build(context: ms.ModelContext) -> ms.Model:\n${body}\n`;
    case "cpp":
      return `#include <microsimulator/microsimulator.hpp>\n\nnamespace ms = microsimulator;\n\nms::ModelBuilder build() {\n${body}\n}\n`;
    case "rust": {
      const named = printer.used.has("Named")
        ? "use microsimulator::documents::Named;\n"
        : "";
      return `${named}use microsimulator::model::*;\n\npub fn build() -> ModelBuilder {\n${body}\n}\n`;
    }
    case "typescript": {
      const imports = [...printer.used]
        .filter((name) => /^[A-Za-z]/.test(name))
        .sort((a, b) => (a.toLowerCase() < b.toLowerCase() ? -1 : 1));
      return `import {\n${imports.map((name) => `  ${name},\n`).join("")}} from "@microsimulator/model";\n\nexport function build() {\n${body}\n}\n`;
    }
  }
}
