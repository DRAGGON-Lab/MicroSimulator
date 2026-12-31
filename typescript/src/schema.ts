// The JSON Schema vocabulary the specification's schemas use, and a reader
// that holds a value to a schema: it rejects the value at a document path, or
// returns it with every applicable default written out and every real at binary32.

import { isObject, type JsonObject, type JsonValue } from "./json.ts";

export interface Schema {
  readonly $schema?: string;
  readonly $id?: string;
  readonly $ref?: string;
  readonly $defs?: Readonly<Record<string, Schema>>;
  readonly title?: string;
  readonly description?: string;
  readonly type?:
    "object" | "array" | "string" | "number" | "integer" | "boolean";
  readonly properties?: Readonly<Record<string, Schema>>;
  readonly required?: readonly string[];
  readonly dependentRequired?: Readonly<Record<string, readonly string[]>>;
  readonly not?: { readonly required: readonly string[] };
  readonly additionalProperties?: boolean;
  readonly items?: Schema;
  readonly minItems?: number;
  readonly maxItems?: number;
  readonly uniqueItems?: boolean;
  readonly enum?: readonly JsonValue[];
  readonly const?: JsonValue;
  readonly default?: JsonValue;
  readonly minimum?: number;
  readonly maximum?: number;
  readonly exclusiveMinimum?: number;
  readonly pattern?: string;
  readonly minLength?: number;
  readonly maxLength?: number;
  readonly format?: string;
  readonly oneOf?: readonly Schema[];
  readonly anyOf?: readonly Schema[];
}

// A document that the specification rejects, and the JSONPath of the member
// at fault.
export class DocumentError extends Error {
  readonly path: string;
  readonly reason: string;

  constructor(path: string, reason: string) {
    super(`${path}: ${reason}`);
    this.name = "DocumentError";
    this.path = path;
    this.reason = reason;
  }
}

export function fail(path: string, reason: string): never {
  throw new DocumentError(path, reason);
}

function memberPath(path: string, key: string): string {
  return `${path}.${key}`;
}

function itemPath(path: string, index: number): string {
  return `${path}[${index}]`;
}

// A schema and the schema file it sits in, which its references are relative
// to.
interface Located {
  readonly schema: Schema;
  readonly file: string;
}

const timestamp =
  /^\d{4}-\d{2}-\d{2}[Tt]\d{2}:\d{2}:\d{2}(\.\d+)?([Zz]|[+-]\d{2}:\d{2})$/;

function quoted(values: readonly JsonValue[]): string {
  return values.map((value) => JSON.stringify(value)).join(", ");
}

// Whether a value could be what tells one variant of a union from another.
function accepts(schema: Schema, value: JsonValue): boolean {
  if (schema.const !== undefined) {
    return value === schema.const;
  }
  if (schema.enum !== undefined) {
    return schema.enum.includes(value);
  }
  return schema.type === undefined || typeof value === schema.type;
}

export class SchemaReader {
  readonly #files: Readonly<Record<string, Schema>>;
  readonly #patterns = new Map<string, RegExp>();

  // The schema files by name, as references between them name them.
  constructor(files: Readonly<Record<string, Schema>>) {
    this.#files = files;
  }

  // The schema a reference leads to, with the keywords stated beside the
  // reference laid over it.
  resolve(schema: Schema, file: string): Located {
    let located: Located = { schema, file };
    while (located.schema.$ref !== undefined) {
      const { $ref: reference, ...beside } = located.schema;
      const [name, pointer] = reference.split("#") as [string, string];
      const target = name === "" ? located.file : name;
      let found = this.#files[target] as Schema | undefined;
      for (const step of pointer.split("/").slice(1)) {
        found = (found as unknown as Record<string, Schema> | undefined)?.[
          step
        ];
      }
      if (found === undefined) {
        throw new Error(`no schema at ${reference}`);
      }
      const required = [...(found.required ?? []), ...(beside.required ?? [])];
      located = {
        schema: {
          ...found,
          ...beside,
          ...(required.length > 0 ? { required } : {}),
        },
        file: target,
      };
    }
    return located;
  }

  // The value as the schema at a pointer of a file reads it.
  read(
    file: string,
    pointer: string,
    value: JsonValue,
    path: string,
  ): JsonValue {
    return this.#read({ $ref: `${file}#${pointer}` }, file, value, path);
  }

  #pattern(source: string): RegExp {
    let pattern = this.#patterns.get(source);
    if (pattern === undefined) {
      pattern = new RegExp(source);
      this.#patterns.set(source, pattern);
    }
    return pattern;
  }

  #read(node: Schema, from: string, value: JsonValue, path: string): JsonValue {
    const { schema, file } = this.resolve(node, from);
    const variants =
      schema.properties === undefined
        ? (schema.oneOf ?? schema.anyOf)
        : undefined;
    const open =
      variants === undefined &&
      schema.type === undefined &&
      schema.const === undefined &&
      schema.enum === undefined;
    if (open) {
      return value;
    }
    if (value === null) {
      fail(path, "a member with no value is left out, and is never null");
    }
    if (variants !== undefined) {
      return this.#union(variants, file, value, path);
    }
    if (schema.const !== undefined && value !== schema.const) {
      fail(path, `expected ${JSON.stringify(schema.const)}`);
    }
    switch (schema.type) {
      case "object":
        return this.#object(schema, file, value, path);
      case "array":
        return this.#array(schema, file, value, path);
      case "number":
        return this.#real(schema, value, path);
      case "integer":
        return this.#count(schema, value, path);
      case "string":
        return this.#string(schema, value, path);
      case "boolean":
        if (typeof value !== "boolean") {
          fail(path, "expected true or false");
        }
        return value;
      default:
        if (schema.enum !== undefined && !schema.enum.includes(value)) {
          fail(path, `expected one of ${quoted(schema.enum)}`);
        }
        return value;
    }
  }

  // A union is read as the variant its value names: a variant that is not an
  // object for a value that is none, and otherwise the object variant whose
  // first required member the value holds with a value that variant takes.
  #union(
    variants: readonly Schema[],
    from: string,
    value: JsonValue,
    path: string,
  ): JsonValue {
    const resolved = variants.map((variant) => this.resolve(variant, from));
    if (!isObject(value)) {
      const plain = resolved.find(
        ({ schema }) =>
          schema.type !== "object" && typeof value === schema.type,
      );
      if (plain === undefined) {
        fail(path, "expected an object");
      }
      return this.#read(plain.schema, plain.file, value, path);
    }
    const objects = resolved.filter(({ schema }) => schema.type === "object");
    const keys = objects.map(({ schema }) => schema.required?.[0] as string);
    const key = keys.find((candidate) => Object.hasOwn(value, candidate));
    if (key === undefined) {
      const names = [...new Set(keys)].map((name) => `'${name}'`).join(", ");
      fail(path, `expected a member among ${names}`);
    }
    const held = value[key] as JsonValue;
    const chosen = objects.find(
      ({ schema }, index) =>
        keys[index] === key && accepts(schema.properties?.[key] ?? {}, held),
    );
    if (chosen === undefined) {
      fail(memberPath(path, key), `unknown ${key} ${JSON.stringify(held)}`);
    }
    return this.#read(chosen.schema, chosen.file, value, path);
  }

  #object(
    schema: Schema,
    file: string,
    value: JsonValue,
    path: string,
  ): JsonObject {
    if (!isObject(value)) {
      fail(path, "expected an object");
    }
    const properties = schema.properties;
    if (properties === undefined) {
      return value;
    }
    for (const key of Object.keys(value)) {
      if (!Object.hasOwn(properties, key)) {
        fail(path, `unknown member '${key}'`);
      }
    }
    for (const key of schema.required ?? []) {
      if (!Object.hasOwn(value, key)) {
        fail(path, `missing member '${key}'`);
      }
    }
    for (const [key, dependencies] of Object.entries(
      schema.dependentRequired ?? {},
    )) {
      if (!Object.hasOwn(value, key)) continue;
      for (const other of dependencies) {
        if (!Object.hasOwn(value, other)) {
          fail(path, `member '${key}' requires '${other}'`);
        }
      }
    }
    // The schemas use not.required to forbid a combination of members.
    // Reject explicit conflicts and never complete the set with a default.
    const held: JsonObject = {};
    const present = (key: string) =>
      Object.hasOwn(value, key) || Object.hasOwn(held, key);
    const forbidden = schema.not?.required;
    if (forbidden?.every(present)) {
      fail(
        memberPath(path, forbidden.at(-1) as string),
        `members '${forbidden.join("' and '")}' cannot be combined`,
      );
    }
    for (const [key, member] of Object.entries(properties)) {
      const at = memberPath(path, key);
      if (Object.hasOwn(value, key)) {
        held[key] = this.#read(member, file, value[key] as JsonValue, at);
        continue;
      }
      const stated = this.resolve(member, file).schema.default;
      if (stated !== undefined) {
        if (forbidden?.every((name) => name === key || present(name))) continue;
        held[key] = this.#read(member, file, structuredClone(stated), at);
      }
    }
    return held;
  }

  #array(
    schema: Schema,
    file: string,
    value: JsonValue,
    path: string,
  ): JsonValue[] {
    if (!Array.isArray(value)) {
      fail(path, "expected an array");
    }
    const { minItems, maxItems } = schema;
    if (minItems !== undefined && minItems === maxItems) {
      if (value.length !== minItems) {
        fail(path, `expected exactly ${minItems} values`);
      }
    } else if (minItems !== undefined && value.length < minItems) {
      fail(path, `expected at least ${minItems} values`);
    } else if (maxItems !== undefined && value.length > maxItems) {
      fail(path, `expected at most ${maxItems} values`);
    }
    const items = schema.items ?? {};
    const held = value.map((item, index) =>
      this.#read(items, file, item, itemPath(path, index)),
    );
    if (schema.uniqueItems === true) {
      held.forEach((item, index) => {
        if (held.indexOf(item) !== index) {
          fail(itemPath(path, index), `${JSON.stringify(item)} is named twice`);
        }
      });
    }
    return held;
  }

  // A real is rounded to binary32, and its bounds are those of the rounded
  // value.
  #real(schema: Schema, value: JsonValue, path: string): number {
    if (typeof value !== "number") {
      fail(path, "expected a number");
    }
    if (!Number.isFinite(value)) {
      fail(path, "expected a finite number");
    }
    const single = Math.fround(value);
    const { minimum, maximum, exclusiveMinimum } = schema;
    if (maximum !== undefined && (value > maximum || single > maximum)) {
      fail(path, `expected at most ${maximum}`);
    }
    if (minimum !== undefined && (value < minimum || single < minimum)) {
      fail(path, `expected at least ${minimum}`);
    }
    if (exclusiveMinimum !== undefined && !(single > exclusiveMinimum)) {
      fail(path, `expected more than ${exclusiveMinimum}`);
    }
    return single;
  }

  #count(schema: Schema, value: JsonValue, path: string): number {
    if (typeof value !== "number" || !Number.isInteger(value)) {
      fail(path, "expected a number with no fractional part");
    }
    const { minimum, maximum } = schema;
    if (minimum !== undefined && value < minimum) {
      fail(path, `expected at least ${minimum}`);
    }
    if (maximum !== undefined && value > maximum) {
      fail(path, `expected at most ${maximum}`);
    }
    return value === 0 ? 0 : value;
  }

  #string(schema: Schema, value: JsonValue, path: string): string {
    if (typeof value !== "string") {
      fail(path, "expected a string");
    }
    if (schema.enum !== undefined && !schema.enum.includes(value)) {
      fail(path, `expected one of ${quoted(schema.enum)}`);
    }
    if (schema.minLength !== undefined && value.length < schema.minLength) {
      fail(path, "expected a string that is not empty");
    }
    if (schema.maxLength !== undefined && value.length > schema.maxLength) {
      fail(path, `expected at most ${schema.maxLength} characters`);
    }
    if (
      schema.pattern !== undefined &&
      !this.#pattern(schema.pattern).test(value)
    ) {
      fail(path, `expected text of the form ${schema.pattern}`);
    }
    if (schema.format === "date-time" && !timestamp.test(value)) {
      fail(
        path,
        "expected an RFC 3339 date and time such as 2026-11-28T09:30:00Z",
      );
    }
    return value;
  }
}
