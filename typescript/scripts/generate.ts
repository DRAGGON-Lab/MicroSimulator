// Writes src/generated/documents.ts, the document types, from the schemas of
// spec/v1alpha1. With --check, writes nothing and fails when the file differs
// from what the schemas give.

import { readFileSync, writeFileSync } from "node:fs";
import { fileURLToPath } from "node:url";

import type { Schema } from "../src/schema.ts";
import { modelSchema, runSchema } from "../src/schemas.ts";

const output = new URL("../src/generated/documents.ts", import.meta.url);
const header =
  "// Written by scripts/generate.ts from the schemas of spec/v1alpha1. Do not edit.\n";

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
    const inner = `${indent}  `;
    let body = "{\n";
    for (const [name, member] of Object.entries(properties)) {
      body += this.#member(name, member, required.has(name), inner);
    }
    return `${body}${indent}}`;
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
      return `${this.#comment(plain, "")}export interface ${name} ${this.#object(schema, "")}\n`;
    }
    const type = this.type(schema, "");
    const separator = type.startsWith("\n") ? "=" : "= ";
    return `${this.#comment(plain, "")}export type ${name} ${separator}${type};\n`;
  }
}

// The document types the schemas give, as the text of their module.
function documents(model: Schema, run: Schema): string {
  const definitions = model.$defs ?? {};
  const types = new Types(definitions);
  const { $defs: _, ...modelRoot } = model;
  const parts = [
    `${header}\nimport type { JsonObject } from "../json.ts";\n`,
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

// Whether the generated file differs from what the schemas give.
export function stale(): boolean {
  return readFileSync(output, "utf8") !== documents(modelSchema, runSchema);
}

if (process.argv[1] === fileURLToPath(import.meta.url)) {
  if (!process.argv.includes("--check")) {
    writeFileSync(output, documents(modelSchema, runSchema));
  } else if (stale()) {
    console.error("src/generated/documents.ts is stale; run: pnpm generate");
    process.exit(1);
  }
}
