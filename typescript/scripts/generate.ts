// Writes src/generated from the schemas of spec/v1alpha1: the document types,
// and the schemas themselves as a module. With --check, writes nothing and
// fails when a generated file differs from what the schemas give.

import { readFileSync, writeFileSync } from "node:fs";
import { fileURLToPath } from "node:url";

import type { Schema } from "../src/schema.ts";

const specification = new URL("../../spec/v1alpha1/", import.meta.url);
const output = new URL("../src/generated/", import.meta.url);
const header =
  "// Written by scripts/generate.ts from the schemas of spec/v1alpha1. Do not edit.\n";

function readSchema(file: string): Schema {
  return JSON.parse(
    readFileSync(new URL(file, specification), "utf8"),
  ) as Schema;
}

function pascal(name: string): string {
  return name.charAt(0).toUpperCase() + name.slice(1);
}

function isScalar(schema: Schema): boolean {
  return (
    schema.type === "number" ||
    schema.type === "integer" ||
    schema.type === "boolean" ||
    (schema.type === "string" && schema.enum === undefined)
  );
}

// The object variants of a union that a `type` member tells apart, by the
// value of that member.
function taggedVariants(schema: Schema): Map<string, Schema> | undefined {
  const variants = new Map<string, Schema>();
  for (const variant of schema.oneOf ?? []) {
    const tag = variant.properties?.["type"]?.const;
    if (typeof tag !== "string") {
      return undefined;
    }
    variants.set(tag, variant);
  }
  return variants.size > 0 ? variants : undefined;
}

// The members of which an object states exactly one, when its `oneOf` only
// requires one member in each branch.
function exclusiveMembers(schema: Schema): string[] {
  const members: string[] = [];
  for (const variant of schema.oneOf ?? []) {
    const keys = Object.keys(variant);
    const required = variant.required;
    if (keys.length !== 1 || required === undefined || required.length !== 1) {
      return [];
    }
    members.push(required[0] as string);
  }
  return members;
}

class Types {
  readonly #definitions: Readonly<Record<string, Schema>>;

  constructor(definitions: Readonly<Record<string, Schema>>) {
    this.#definitions = definitions;
  }

  #comment(schema: Schema, indent: string): string {
    const lines = schema.description === undefined ? [] : [schema.description];
    if (schema.default !== undefined) {
      lines.push(`@default ${JSON.stringify(schema.default)}`);
    }
    if (lines.length === 0) {
      return "";
    }
    if (lines.length === 1) {
      return `${indent}/** ${lines[0]} */\n`;
    }
    return `${indent}/**\n${lines.map((line) => `${indent} * ${line}\n`).join("")}${indent} */\n`;
  }

  #member(
    name: string,
    schema: Schema,
    required: boolean,
    indent: string,
  ): string {
    const type = this.type(schema, indent);
    const separator = type.startsWith("\n") ? ":" : ": ";
    return `${this.#comment(schema, indent)}${indent}${name}${required ? "" : "?"}${separator}${type};\n`;
  }

  #object(schema: Schema, indent: string): string {
    const properties = schema.properties ?? {};
    const required = new Set(schema.required ?? []);
    const exclusive = exclusiveMembers(schema);
    const inner = `${indent}  `;
    let body = "{\n";
    for (const [name, member] of Object.entries(properties)) {
      if (!exclusive.includes(name)) {
        body += this.#member(name, member, required.has(name), inner);
      }
    }
    body += `${indent}}`;
    if (exclusive.length === 0) {
      return body;
    }
    const branches = exclusive.map((stated) => {
      let branch = `${inner}| {\n`;
      for (const name of exclusive) {
        const member = properties[name] as Schema;
        branch +=
          name === stated
            ? this.#member(name, member, true, `${inner}    `)
            : `${inner}    ${name}?: never;\n`;
      }
      return `${branch}${inner}  }`;
    });
    return `${body} & (\n${branches.join("\n")}\n${indent})`;
  }

  #reference(schema: Schema): string {
    const name = (schema.$ref as string).split("/").at(-1) as string;
    const target = this.#definitions[name] as Schema;
    if (isScalar(target)) {
      return this.type(target, "");
    }
    const type = pascal(name);
    const required = schema.required ?? [];
    if (required.length === 0) {
      return type;
    }
    const keys = required.map((key) => JSON.stringify(key)).join(" | ");
    return `${type} & Required<Pick<${type}, ${keys}>>`;
  }

  type(schema: Schema, indent: string): string {
    if (schema.$ref !== undefined) {
      return this.#reference(schema);
    }
    if (schema.const !== undefined) {
      return JSON.stringify(schema.const);
    }
    if (schema.enum !== undefined) {
      return schema.enum.map((value) => JSON.stringify(value)).join(" | ");
    }
    const variants =
      schema.properties === undefined
        ? (schema.oneOf ?? schema.anyOf)
        : undefined;
    if (variants !== undefined) {
      const inner = `${indent}  `;
      return variants
        .map((variant) => `\n${inner}| ${this.type(variant, inner)}`)
        .join("");
    }
    switch (schema.type) {
      case "object":
        if (schema.properties !== undefined) {
          return this.#object(schema, indent);
        }
        if (typeof schema.additionalProperties === "object") {
          return `Record<string, ${this.type(schema.additionalProperties, indent)}>`;
        }
        return "JsonObject";
      case "array": {
        const item = this.type(schema.items ?? {}, indent);
        if (
          schema.minItems !== undefined &&
          schema.minItems === schema.maxItems
        ) {
          return `[${Array.from({ length: schema.minItems }, () => item).join(", ")}]`;
        }
        return /^[\w.]+$|^\{[^|&]*\}$|^\[.*\]$|\]$/s.test(item) &&
          !item.includes(" | ")
          ? `${item}[]`
          : `Array<${item}>`;
      }
      case "number":
      case "integer":
        return "number";
      case "string":
        return "string";
      case "boolean":
        return "boolean";
      default:
        return "JsonValue";
    }
  }

  // The declaration of a named type, with a declaration for each variant a
  // `type` member tells apart.
  declaration(name: string, schema: Schema): string {
    const tagged = taggedVariants(schema);
    if (tagged !== undefined) {
      let text = "";
      const names: string[] = [];
      for (const [tag, variant] of tagged) {
        names.push(`${tag}${name}`);
        text += `${this.#comment(variant, "")}export interface ${tag}${name} ${this.#object(variant, "")}\n\n`;
      }
      return `${text}${this.#comment(schema, "")}export type ${name} = ${names.join(" | ")};\n`;
    }
    const { default: _, ...plain } = schema;
    if (schema.type === "object" && schema.properties !== undefined) {
      const body = this.#object(schema, "");
      return body.endsWith("}")
        ? `${this.#comment(plain, "")}export interface ${name} ${body}\n`
        : `${this.#comment(plain, "")}export type ${name} = ${body};\n`;
    }
    const type = this.type(schema, "");
    const separator = type.startsWith("\n") ? "=" : "= ";
    return `${this.#comment(plain, "")}export type ${name} ${separator}${type};\n`;
  }
}

function documents(model: Schema, run: Schema): string {
  const definitions = model.$defs ?? {};
  const types = new Types(definitions);
  const { $defs: _, ...modelRoot } = model;
  const parts = [
    `${header}\nimport type { JsonObject, JsonValue } from "../json.ts";\n`,
    types.declaration(model.title as string, modelRoot),
    types.declaration(run.title as string, run),
  ];
  for (const [name, definition] of Object.entries(definitions)) {
    if (!isScalar(definition)) {
      parts.push(types.declaration(pascal(name), definition));
    }
  }
  return parts.join("\n");
}

function schemas(model: Schema, run: Schema): string {
  const constant = (name: string, schema: Schema): string =>
    `export const ${name}: Schema = ${JSON.stringify(schema, null, 2)};\n`;
  return [
    `${header}\nimport type { Schema } from "../schema.ts";\n`,
    constant("modelSchema", model),
    constant("runSchema", run),
  ].join("\n");
}

// Each generated file's name and the text the schemas give it.
export function generated(): Map<string, string> {
  const model = readSchema("model.schema.json");
  const run = readSchema("run.schema.json");
  return new Map([
    ["documents.ts", documents(model, run)],
    ["schemas.ts", schemas(model, run)],
  ]);
}

// The names of the generated files whose text on disk is not current.
export function stale(): string[] {
  const names: string[] = [];
  for (const [name, text] of generated()) {
    let present: string | undefined;
    try {
      present = readFileSync(new URL(name, output), "utf8");
    } catch {
      present = undefined;
    }
    if (present !== text) {
      names.push(name);
    }
  }
  return names;
}

if (process.argv[1] === fileURLToPath(import.meta.url)) {
  if (process.argv.includes("--check")) {
    const names = stale();
    for (const name of names) {
      console.error(`src/generated/${name} is stale; run: pnpm generate`);
    }
    process.exit(names.length === 0 ? 0 : 1);
  }
  for (const [name, text] of generated()) {
    writeFileSync(new URL(name, output), text);
  }
}
