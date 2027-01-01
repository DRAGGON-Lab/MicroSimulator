// Reads source text in Python, C++, Rust, or TypeScript as a builder program.
// What is read is the builder calls a model is stated with. Anything else a
// language can say, such as a loop or a function of the program's own, is an
// error at the place it stands.

import { modelSchema } from "../schemas.ts";
import type { JsonValue } from "../json.ts";
import {
  contactMembers,
  cppTimeUnits,
  functionNames,
  lowerSnake,
  memberNames,
  methods,
  recordNames,
  rustVariant,
  type Language,
} from "./printer.ts";
import {
  camel,
  devices,
  enums,
  functions,
  records,
  snake,
  signalArguments,
  verbs,
  type Node,
  type Op,
  type Program,
  type Type,
} from "./program.ts";
import { readStatements, SourceError, type Item, type Shape } from "./text.ts";

interface Read {
  node: Node;
  // What the node is: a kind of value, or `record:` and a record's name.
  kind: string;
}

const qualifiers = (modelSchema.$defs?.["reference"]?.properties?.["qualifier"]
  ?.enum ?? []) as string[];

// The operation each operator of a language stands for.
const operators: Record<string, Op> = {
  "+": "+",
  "-": "-",
  "*": "*",
  "/": "/",
  "**": "**",
  "<": "<",
  "<=": "<=",
  ">": ">",
  ">=": ">=",
  "==": "==",
  "!=": "!=",
  "&": "and",
  "&&": "and",
  "|": "or",
  "||": "or",
};
const operations = new Map(
  Object.entries(methods).map(([op, name]) => [name, op as Op]),
);

// The verbs that say where and how a model is built and nothing of the
// model, and those that only change how a value is held.
const passed = new Set([
  "on",
  "seed",
  "reserving",
  "build",
  "document",
  "run",
  "clone",
  "into",
  "to_string",
  "to_owned",
  "as_str",
]);

const plain = (text: string): string =>
  text.replace(/[^A-Za-z0-9]/g, "").toLowerCase();
const describe = (kind: string): string =>
  kind.startsWith("record:")
    ? `a ${kind.slice(7).replaceAll("_", " ")}`
    : `a ${kind}`;

class Reader {
  readonly #language: Language;
  readonly #kinds = new Map<string, string>();
  readonly #values = new Map<string, Node>();
  readonly #functions = new Map<string, string>();
  readonly #records = new Map<string, string>();

  constructor(language: Language) {
    this.#language = language;
    const prefix = language === "python" || language === "cpp" ? "ms." : "";
    for (const name of Object.keys(functions)) {
      const written =
        functionNames[language][name]
          ?.replace(/^new /, "")
          .replaceAll("::", ".") ??
        `${prefix}${language === "typescript" ? camel(name) : name}`;
      this.#functions.set(written, name);
      // C++ finds a function of the library by the type of its arguments.
      if (language === "cpp") {
        this.#functions.set(written.replace(/^ms\./, ""), name);
      }
    }
    for (const [name, written] of Object.entries(recordNames[language])) {
      this.#records.set(written.replaceAll("::", "."), name);
    }
  }

  get #ts() {
    return this.#language === "typescript";
  }
  get #rust() {
    return this.#language === "rust";
  }

  #fail(shape: Shape, message: string): never {
    throw new SourceError(message, shape.from, shape.to);
  }

  // The name a language's verb or member has in a program.
  #canonical(name: string): string {
    return this.#ts ? snake(name) : name;
  }

  #member(record: string, name: string): string {
    const canonical = this.#canonical(name);
    const renamed = Object.entries(memberNames[this.#language]).find(
      ([, written]) => written === canonical,
    );
    return renamed !== undefined &&
      records[record]?.some(([member]) => member === renamed[0])
      ? renamed[0]
      : canonical;
  }

  // The dotted name a shape spells, when it spells one.
  #path(shape: Shape): string | undefined {
    if (shape.s === "name") {
      return shape.path.join(".");
    }
    if (shape.s === "member") {
      const on = this.#path(shape.on);
      return on === undefined ? undefined : `${on}.${shape.name}`;
    }
    return undefined;
  }

  #number(shape: Shape): number {
    if (shape.s === "num") {
      return shape.v;
    }
    if (shape.s === "unary" && shape.op === "-" && shape.arg.s === "num") {
      return -shape.arg.v;
    }
    const name =
      shape.s === "name" && shape.path.length === 1 ? shape.path[0] : undefined;
    return this.#fail(
      shape,
      name !== undefined && !this.#kinds.has(name)
        ? `nothing is named \`${name}\``
        : "a number belongs here",
    );
  }

  #text(shape: Shape): string {
    const read = this.infer(shape);
    return read.node.k === "str"
      ? read.node.v
      : this.#fail(shape, "text in quotes belongs here");
  }

  #json(shape: Shape): JsonValue {
    if (shape.s === "num" || shape.s === "unary") {
      return this.#number(shape);
    }
    if (shape.s === "str") {
      return shape.v;
    }
    if (shape.s === "name") {
      const word = shape.path.join(".");
      if (/^(true|false)$/i.test(word)) {
        return word.toLowerCase() === "true";
      }
      return /^(none|null)$/i.test(word)
        ? null
        : this.#fail(shape, "a value belongs here");
    }
    if (
      shape.s === "seq" &&
      shape.items.every((item) => item.name !== undefined)
    ) {
      if (shape.open === "{" || shape.items.length > 0) {
        return Object.fromEntries(
          shape.items.map((item) => [
            item.name as string,
            this.#json(item.value),
          ]),
        );
      }
    }
    if (shape.s === "seq") {
      return shape.items.map((item) => this.#json(item.value));
    }
    if (shape.s === "call") {
      const callee = this.#path(shape.callee) ?? "";
      const [first] = shape.items;
      if (/parse_json$/.test(callee) && first?.value.s === "str") {
        try {
          return JSON.parse(first.value.v) as JsonValue;
        } catch {
          return this.#fail(first.value, "this is not JSON");
        }
      }
      // What Rust states member by member: `About::default().license(...)`.
      if (/\.default$/.test(callee)) {
        return {};
      }
      if (shape.callee.s === "member") {
        const on = this.#json(shape.callee.on);
        const name = shape.callee.name;
        if (passed.has(name)) {
          return on;
        }
        if (
          first !== undefined &&
          on !== null &&
          typeof on === "object" &&
          !Array.isArray(on)
        ) {
          return { ...on, [camel(name)]: this.#json(first.value) };
        }
      }
    }
    return this.#fail(shape, "a value belongs here");
  }

  #enum(type: string, shape: Shape): Node {
    const values = enums[type] ?? [];
    const written =
      shape.s === "str"
        ? shape.v
        : (this.#path(shape)?.split(".").at(-1) ?? "");
    const found = values.find(
      (value) =>
        plain(value) === plain(written) ||
        plain(lowerSnake(value)) === plain(written) ||
        (type === "time_unit" &&
          (cppTimeUnits[value] === written || rustVariant(value) === written)),
    );
    return found === undefined
      ? this.#fail(shape, `one of ${values.join(", ")} belongs here`)
      : { k: "enum", type, value: found };
  }

  // The members of a record, from items that name them or that stand in the
  // record's order.
  #fields(type: string, items: Item[], at: Shape): Array<[string, Node]> {
    const members = records[type] ?? [];
    return items.map((item, index) => {
      const name =
        item.name === undefined
          ? members[index]?.[0]
          : this.#member(type, item.name);
      const kind = members.find(([member]) => member === name)?.[1];
      if (name === undefined || kind === undefined) {
        return this.#fail(
          item.value,
          `${describe(`record:${type}`)} has no member \`${item.name ?? index + 1}\`: it has ${members.map(([m]) => m).join(", ")}`,
        );
      }
      void at;
      return [name, this.read(item.value, kind)];
    });
  }

  #record(type: string, shape: Shape): Node {
    if (shape.s === "seq") {
      return {
        k: "record",
        type,
        fields: this.#fields(type, shape.items, shape),
      };
    }
    const read = this.infer(shape);
    if (read.kind === `record:${type}`) {
      return read.node;
    }
    return this.#fail(
      shape,
      `${describe(`record:${type}`)} belongs here, where ${describe(read.kind)} is`,
    );
  }

  // A symbol named by its text, where a language keys a value by a name.
  #named(kind: string, name: string): Node {
    return { k: "call", fn: kind, args: [{ k: "str", v: name }] };
  }

  /** Reads a shape as a value of a type. */
  read(shape: Shape, type: Type): Node {
    if (type === "num" || type === "int") {
      return { k: "num", v: this.#number(shape) };
    }
    if (type === "str") {
      return { k: "str", v: this.#text(shape) };
    }
    if (type === "bool") {
      const word = this.#path(shape) ?? "";
      return /^(true|false)$/i.test(word)
        ? { k: "bool", v: word.toLowerCase() === "true" }
        : this.#fail(shape, "true or false belongs here");
    }
    if (type === "json") {
      return { k: "json", v: this.#json(shape) };
    }
    if (typeof type === "object") {
      if ("enum" in type) {
        return this.#enum(type.enum, shape);
      }
      if ("record" in type) {
        return this.#record(type.record, shape);
      }
      if ("either" in type) {
        if (shape.s === "num" || shape.s === "unary") {
          return { k: "num", v: this.#number(shape) };
        }
        return this.#record("inlet_schedule", shape);
      }
      // A vector some languages name: `ms.Vec3(...)`.
      const items =
        shape.s === "seq"
          ? shape.items
          : shape.s === "call" && "vec" in type
            ? shape.items
            : undefined;
      if (items === undefined) {
        return this.#fail(shape, "a list belongs here");
      }
      if ("vec" in type) {
        if (items.length !== type.vec) {
          this.#fail(shape, `${type.vec} numbers belong here`);
        }
        return {
          k: "list",
          items: items.map((item) => this.read(item.value, type.of)),
        };
      }
      if ("list" in type) {
        return {
          k: "list",
          items: items.map((item) => this.read(item.value, type.list)),
        };
      }
      return {
        k: "map",
        entries: items.map((item) => {
          const value = item.value;
          // Rust: `Named::new(&name, 1.0)`. C++: `{name, 1.0F}`.
          const pair =
            value.s === "call" || (value.s === "seq" && item.name === undefined)
              ? value.items
              : undefined;
          if (
            pair !== undefined &&
            item.key === undefined &&
            pair.length === 2
          ) {
            const [key, held] = pair as [Item, Item];
            return [
              key.value.s === "str"
                ? this.#named(type.map, key.value.v)
                : this.read(key.value, type.map),
              this.read(held.value, "num"),
            ];
          }
          if (item.key !== undefined) {
            return [this.read(item.key, type.map), this.read(value, "num")];
          }
          if (item.name === undefined) {
            return this.#fail(value, "a name and its value belong here");
          }
          // Python keys a value by the symbol, and TypeScript by its name.
          const key: Node =
            this.#language === "python" && this.#kinds.has(item.name)
              ? { k: "ref", name: item.name }
              : this.#named(type.map, item.name);
          return [key, this.read(value, "num")];
        }),
      };
    }
    const read = this.infer(shape);
    const fits: Record<string, string[]> = {
      expr: ["expr", "num", "signal", "species", "property"],
      dist: ["dist", "num"],
      symbol: ["species", "property"],
      env: ["env", ...devices.map((device) => `record:${device}`)],
    };
    if (!(fits[type] ?? [type]).includes(read.kind)) {
      this.#fail(
        shape,
        `${describe(type)} belongs here, where ${describe(read.kind)} is`,
      );
    }
    return read.node;
  }

  #args(
    shape: Shape,
    items: Item[],
    params: Type[],
    required: number,
    what: string,
  ): Node[] {
    if (items.length < required || items.length > params.length) {
      const count =
        required === params.length
          ? `${required}`
          : `${required} to ${params.length}`;
      this.#fail(
        shape,
        `${what} takes ${count} value${params.length === 1 ? "" : "s"}, and ${items.length} are given`,
      );
    }
    return items.map((item, index) =>
      this.read(item.value, params[index] as Type),
    );
  }

  #call(shape: Extract<Shape, { s: "call" }>, name: string): Read | undefined {
    const [first] = shape.items;
    if (/^(ms\.)?Expr(\.of|\.from)?$/.test(name) && first !== undefined) {
      return { node: this.read(first.value, "expr"), kind: "expr" };
    }
    // Rust reads what a cell knows with a call.
    const known = /^(ms\.)?cell\.(\w+)$/.exec(name);
    if (known !== null) {
      return this.#cell(shape, known[2] as string);
    }
    if (/parse_json$/.test(name) || /^(About|Author)\.default$/.test(name)) {
      return { node: { k: "json", v: this.#json(shape) }, kind: "json" };
    }
    const fn = this.#functions.get(name);
    if (fn !== undefined) {
      const signature = functions[fn] as (typeof functions)[string];
      let items = shape.items;
      if (fn === "monod" && items.length === 2 && items[1]?.value.s === "seq") {
        // The rate and the half-saturation, given by name.
        const named = new Map(
          items[1].value.items.map((item) => [item.name, item]),
        );
        items = [
          items[0] as Item,
          ...(["rate", "half"]
            .map((key) => named.get(key))
            .filter(Boolean) as Item[]),
        ];
      }
      if (fn === "monod" && items.some((item) => item.name !== undefined)) {
        const named = new Map(items.map((item) => [item.name, item]));
        items = [
          items[0] as Item,
          named.get("rate") ?? items[1],
          named.get("half") ?? items[2],
        ].filter(Boolean) as Item[];
      }
      const args = this.#args(
        shape,
        items,
        signature.params,
        signature.required ?? signature.params.length,
        `\`${fn}\``,
      );
      const result = signature.result;
      return {
        node: { k: "call", fn, args },
        kind:
          typeof result === "object" && "record" in result
            ? `record:${result.record}`
            : String(result),
      };
    }
    // A device a language makes with a function of its record.
    const device = devices.find(
      (candidate) => name === (this.#ts ? camel(candidate) : candidate),
    );
    if (
      device !== undefined &&
      first !== undefined &&
      (this.#ts || this.#rust)
    ) {
      return { node: this.#record(device, first.value), kind: "env" };
    }
    const record = this.#records.get(name.replace(/\.default$/, ""));
    if (record !== undefined) {
      const fields = /\.default$/.test(name)
        ? []
        : this.#fields(record, shape.items, shape);
      return {
        node: { k: "record", type: record, fields },
        kind: `record:${record}`,
      };
    }
    return undefined;
  }

  #cell(shape: Shape, written: string): Read {
    const what = written === "kind" ? "type" : this.#canonical(written);
    const all = [
      "x",
      "y",
      "z",
      "length",
      "radius",
      "growth_rate",
      "type",
      "volume",
      "surface_area",
      "volume_change_rate",
    ];
    return all.includes(what)
      ? { node: { k: "cell", what }, kind: "expr" }
      : this.#fail(shape, `a cell knows ${all.join(", ")}`);
  }

  // What a reference is of, where a language gives the thing itself.
  #subject(shape: Shape): [Node, Node] {
    const subject = (value: string): Node => ({
      k: "enum",
      type: "subject",
      value,
    });
    const text = (value: string): Node => ({ k: "str", v: value });
    const path = this.#path(shape);
    if (
      (shape.s === "str" && shape.v === "Model") ||
      path === "Subject.Model"
    ) {
      return [subject("Model"), text("")];
    }
    const held =
      shape.s === "call" && /^Subject\./.test(this.#path(shape.callee) ?? "")
        ? shape.items[0]?.value
        : shape;
    const read = held === undefined ? undefined : this.infer(held);
    let base = read?.node;
    if (base?.k === "ref") {
      base = this.#values.get(base.name);
    }
    while (base?.k === "verb") {
      base = base.on;
    }
    const name = base?.k === "call" ? base.args[0] : undefined;
    const kind = read?.kind ?? "";
    if (
      name?.k !== "str" ||
      !["strain", "signal", "species", "property"].includes(kind)
    ) {
      return this.#fail(
        shape,
        "the model, or a strain, signal, species, or property of it, belongs here",
      );
    }
    return [subject(kind.charAt(0).toUpperCase() + kind.slice(1)), name];
  }

  #method(
    shape: Extract<Shape, { s: "call" }>,
    callee: Extract<Shape, { s: "member" }>,
  ): Read {
    const on = this.infer(callee.on);
    const verb = this.#canonical(callee.name);
    if (passed.has(verb)) {
      return on;
    }
    const expression = ["expr", "signal", "species", "property"].includes(
      on.kind,
    );
    const op = operations.get(verb);
    if (expression && op !== undefined) {
      const args = shape.items.map((item) => this.read(item.value, "expr"));
      return { node: { k: "op", op, args: [on.node, ...args] }, kind: "expr" };
    }
    // Rust states the load below which growth is free with a method.
    if (
      verb === "free_load" &&
      on.node.k === "call" &&
      on.node.fn === "linear_load"
    ) {
      const free = this.read(
        (shape.items[0] ?? this.#fail(shape, "a number belongs here")).value,
        "num",
      );
      return {
        node: { ...on.node, args: [on.node.args[0] as Node, free] },
        kind: on.kind,
      };
    }
    // Rust states a record's members with a method for each.
    if (on.kind.startsWith("record:") && on.node.k === "record" && this.#rust) {
      const type = on.node.type;
      const [name, value] = this.#fields(
        type,
        [{ name: verb, value: (shape.items[0] as Item).value }],
        shape,
      )[0] as [string, Node];
      return {
        node: { ...on.node, fields: [...on.node.fields, [name, value]] },
        kind: on.kind,
      };
    }
    const kind =
      on.kind.startsWith("record:") && devices.includes(on.kind.slice(7))
        ? "env"
        : on.kind === "num"
          ? "dist"
          : on.kind;
    if (kind === "model" && verb === "reference" && (this.#ts || this.#rust)) {
      const [of, qualifier, resource] = shape.items;
      if (
        of === undefined ||
        qualifier === undefined ||
        resource === undefined ||
        shape.items.length !== 3
      ) {
        this.#fail(
          shape,
          "`reference` takes what it is of, a qualifier, and a resource",
        );
      } else {
        const written = this.#path(qualifier.value)?.split(".").at(-1);
        const held =
          qualifier.value.s === "str"
            ? qualifier.value.v
            : (qualifiers.find((value) => rustVariant(value) === written) ??
              this.#fail(qualifier.value, "a qualifier belongs here"));
        const args: Node[] = [
          ...this.#subject(of.value),
          { k: "str", v: held },
          this.read(resource.value, "str"),
        ];
        return { node: { k: "verb", on: on.node, verb, args }, kind };
      }
    }
    const signature = verbs[kind]?.[verb];
    if (signature === undefined) {
      const known = Object.keys(verbs[kind] ?? {}).map((name) =>
        this.#ts ? camel(name) : name,
      );
      return this.#fail(
        { ...callee, from: callee.to - callee.name.length },
        known.length === 0
          ? `${describe(on.kind)} has no verbs`
          : `${describe(kind)} has no verb \`${callee.name}\`: it has ${known.join(", ")}`,
      );
    }
    // Python also accepts the adhesion record as keyword arguments.
    if (
      this.#language === "python" &&
      kind === "species" &&
      verb === "with_cell_adhesion" &&
      shape.items.length > 0 &&
      shape.items.every(
        (item) => item.name !== undefined && item.name !== "rule",
      )
    ) {
      const fields = this.#fields("cell_adhesion", shape.items, shape);
      const names = new Set(fields.map(([name]) => name));
      if (names.size !== fields.length)
        this.#fail(shape, "duplicate adhesion parameter");
      for (const name of ["half_density", "binding_rate", "strength"]) {
        if (!names.has(name))
          this.#fail(shape, `missing adhesion parameter \`${name}\``);
      }
      const rule: Node = { k: "record", type: "cell_adhesion", fields };
      return { node: { k: "verb", on: on.node, verb, args: [rule] }, kind };
    }
    let items = shape.items;
    if (this.#language === "python" && kind === "signal") {
      const keys = signalArguments[verb] ?? [];
      const positional =
        verb === "with_aggregation"
          ? 2
          : keys[0] === "adhesion" || keys[0] === "ratio"
            ? 1
            : 0;
      const named = new Map(
        items.map((item, index) => [
          item.name ?? (index < positional ? keys[index] : undefined),
          item,
        ]),
      );
      if (
        items.length < (signature.required ?? keys.length) ||
        items.length > keys.length
      )
        this.#fail(shape, `expected ${keys.join(", ")}`);
      items = keys
        .slice(0, items.length)
        .map(
          (key) =>
            named.get(key) ??
            this.#fail(shape, `missing signal parameter \`${key}\``),
        );
    }
    const args = this.#args(
      shape,
      items,
      signature.params,
      signature.required ?? signature.params.length,
      `\`${callee.name}\``,
    );
    return { node: { k: "verb", on: on.node, verb, args }, kind };
  }

  /** Reads a shape as whatever it is, and says what that is. */
  infer(shape: Shape): Read {
    switch (shape.s) {
      case "num":
        return { node: { k: "num", v: shape.v }, kind: "num" };
      case "str":
        return { node: { k: "str", v: shape.v }, kind: "str" };
      case "seq":
        return this.#fail(shape, "brackets do not belong here");
      case "unary": {
        if (shape.op === "-" && shape.arg.s === "num") {
          return { node: { k: "num", v: -shape.arg.v }, kind: "num" };
        }
        const arg = this.read(shape.arg, "expr");
        return {
          node: { k: "op", op: shape.op === "-" ? "neg" : "not", args: [arg] },
          kind: "expr",
        };
      }
      case "binary": {
        const op = operators[shape.op] as Op;
        const args = [
          this.read(shape.left, "expr"),
          this.read(shape.right, "expr"),
        ];
        return { node: { k: "op", op, args }, kind: "expr" };
      }
      case "name":
      case "member": {
        const path = this.#path(shape);
        if (path === undefined) {
          return this.#fail(shape, "a value belongs here");
        }
        const kind = this.#kinds.get(path);
        if (kind !== undefined) {
          // A record that was bound stands wherever it is named.
          const held = this.#values.get(path);
          return kind.startsWith("record:") && held !== undefined
            ? { node: held, kind }
            : { node: { k: "ref", name: path }, kind };
        }
        const known = /^(ms\.)?cell\.(\w+)$/.exec(path);
        if (known !== null) {
          return this.#cell(shape, known[2] as string);
        }
        return this.#fail(
          shape,
          path.includes(".")
            ? `\`${path}\` is not read here`
            : `nothing is named \`${path}\``,
        );
      }
      case "call": {
        const name = this.#path(shape.callee);
        const read = name === undefined ? undefined : this.#call(shape, name);
        if (read !== undefined) {
          return read;
        }
        if (shape.callee.s === "member") {
          return this.#method(shape, shape.callee);
        }
        // A name that is not a function of the library, called on a binding.
        if (shape.callee.s === "name" && shape.callee.path.length > 1) {
          const path = shape.callee.path;
          const on: Shape = {
            s: "name",
            path: path.slice(0, -1),
            from: shape.callee.from,
            to: shape.callee.to,
          };
          if (this.#kinds.has(on.path.join("."))) {
            const callee: Shape = {
              s: "member",
              on,
              name: path.at(-1) as string,
              from: shape.callee.from,
              to: shape.callee.to,
            };
            return this.#method(
              shape,
              callee as Extract<Shape, { s: "member" }>,
            );
          }
        }
        return this.#fail(
          shape.callee,
          `\`${name ?? "this"}\` is not a function of the model API`,
        );
      }
    }
  }

  bind(name: string, read: Read): void {
    this.#kinds.set(name, read.kind);
    this.#values.set(name, read.node);
  }
}

// Gathers what Rust states apart into the records Python gives one verb.
function fromRust(node: Node): Node {
  if (node.k !== "verb") {
    return node;
  }
  const links: Array<Extract<Node, { k: "verb" }>> = [];
  let base: Node = node;
  while (base.k === "verb") {
    links.unshift(base);
    base = base.on;
  }
  const kept: typeof links = [];
  let turn: Node | undefined;
  const fieldsOf = (value: Node | undefined) =>
    value?.k === "record" ? value.fields : [];
  for (const link of links) {
    const [first] = link.args;
    if (
      link.verb === "with_deposition" ||
      link.verb === "with_aggregate_adsorption"
    ) {
      const target =
        link.verb === "with_deposition"
          ? "with_wall_adhesion"
          : "with_aggregation";
      const held = kept.findLast((other) => other.verb === target);
      if (!held || !first)
        throw new SourceError(`${link.verb} requires ${target}`, 0, 0);
      held.args = [...held.args.slice(0, 2), first];
      continue;
    }
    if (link.verb === "contact" || link.verb === "mechanics") {
      const held = kept.find((other) => other.verb === "mechanics");
      const fields = [...fieldsOf(held?.args[0]), ...fieldsOf(first)];
      const order = (records["mechanics"] ?? []).map(([member]) => member);
      fields.sort(
        ([one], [other]) => order.indexOf(one) - order.indexOf(other),
      );
      const stated: Node = { k: "record", type: "mechanics", fields };
      if (held === undefined) {
        kept.push({ ...link, verb: "mechanics", args: [stated] });
      } else {
        held.args = [stated];
      }
    } else if (link.verb === "with_jitter") {
      turn = first;
    } else {
      kept.push({ ...link });
    }
  }
  const divides = kept.findLast((link) => /^divides_/.test(link.verb));
  if (turn !== undefined && divides !== undefined) {
    divides.args = [divides.args[0] as Node, turn];
  }
  return kept.reduce<Node>((on, link) => ({ ...link, on }), base);
}

void contactMembers;

/**
 * Reads source text as a builder program. Throws SourceError, with the place
 * in the text, for text that is not one.
 */
export function readProgram(text: string, language: Language): Program {
  const reader = new Reader(language);
  const program: Program = [];
  let model: Node | undefined;
  let last: { from: number; to: number } = { from: 0, to: text.length };
  for (const statement of readStatements(text, language)) {
    const read = reader.infer(statement.value);
    const node = language === "rust" ? fromRust(read.node) : read.node;
    last = statement.value;
    if (statement.name === undefined) {
      if (read.kind !== "model") {
        throw new SourceError(
          "a program gives back the model it states",
          last.from,
          last.to,
        );
      }
      model = node;
    } else {
      reader.bind(statement.name, { node, kind: read.kind });
      program.push({ name: statement.name, value: node });
      model =
        read.kind === "model" ? { k: "ref", name: statement.name } : model;
    }
  }
  if (model === undefined) {
    throw new SourceError("the text states no model", last.from, last.to);
  }
  if (model.k === "ref") {
    // The model was bound and not given back: it is the last thing stated.
    const at = program.findIndex(
      (binding) => model?.k === "ref" && binding.name === model.name,
    );
    const [binding] = program.splice(at, 1);
    model = (binding as Program[number]).value;
  }
  program.push({ name: "model", value: model });
  return program;
}
