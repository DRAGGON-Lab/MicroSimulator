// The normalized form of a document, and the run a document describes.

import type { Coating, Model, Run } from "./generated/documents.ts";
import {
  canonicalJson,
  isObject,
  type JsonObject,
  type JsonValue,
} from "./json.ts";
import { fail, SchemaReader, type Schema } from "./schema.ts";
import { modelSchema, runSchema } from "./schemas.ts";

export const apiVersion = "microsimulator.org/v1alpha1";

export type Document = Model | Run;

const maxSeed = 2n ** 64n - 1n;
const modelFile = "model.schema.json";
const runFile = "run.schema.json";

export const schemas = new SchemaReader({
  [modelFile]: modelSchema,
  [runFile]: runSchema,
});

const definition = (name: string): string => `/$defs/${name}`;

// The engine omits disabled transfer options even in expanded documents.
function omitDisabledTransfers(value: JsonValue | undefined): void {
  if (!isObject(value)) return;
  if (value["coatingReach"] === false) delete value["coatingReach"];
  if (value["depositionRate"] === 0) delete value["depositionRate"];
}

// Match engine equality, including omitted defaults and binary32 rounding.
export function coatingKey(coating: Coating): string {
  const value = schemas.read(
    modelFile,
    definition("coating"),
    coating as unknown as JsonValue,
    "$",
  );
  omitDisabledTransfers(value);
  return canonicalJson(value);
}

function isEmpty(value: JsonValue | undefined): boolean {
  return (
    value === undefined ||
    value === "" ||
    (Array.isArray(value) && value.length === 0) ||
    (isObject(value) && Object.keys(value).length === 0)
  );
}

function dropEmpty(object: JsonObject, keys: readonly string[]): void {
  for (const key of keys) {
    if (isEmpty(object[key])) {
      delete object[key];
    }
  }
}

// Finishes a model's spec that the schema has read, with what a schema cannot
// state: the title a model has when it states none, the members with no value
// left out, and the members of a feature the model lacks at their defaults.
function finishModelSpec(spec: JsonObject, name: string, path: string): void {
  spec["title"] ??= name;
  // Builders merge repeated transport settings. A document must already
  // contain a single, unambiguous declaration for each signal.
  const environment = spec["environment"] as JsonObject;
  const media = environment["media"] as JsonObject[];
  const signals = new Set<string>();
  for (const [index, medium] of media.entries()) {
    omitDisabledTransfers(medium["coating"]);
    const signal = medium["signal"] as string;
    if (signals.has(signal))
      fail(
        `${path}.environment.media[${index}].signal`,
        `'${signal}' is named twice`,
      );
    signals.add(signal);
  }
  const about = spec["about"];
  if (isObject(about)) {
    for (const author of (about["authors"] ?? []) as JsonObject[]) {
      dropEmpty(author, ["givenName", "affiliation"]);
    }
    dropEmpty(about, [
      "authors",
      "license",
      "citations",
      "derivedFrom",
      "generator",
    ]);
  }
  dropEmpty(spec, [
    "description",
    "about",
    "references",
    "extensions",
    "extensionsRequired",
  ]);

  const numerics = spec["numerics"] as JsonObject;
  const mechanics = spec["mechanics"] as JsonObject;
  if (mechanics["enabled"] === false) {
    spec["mechanics"] = schemas.read(
      modelFile,
      definition("mechanics"),
      { enabled: false },
      "$",
    );
    const defaults = schemas.read(modelFile, definition("numerics"), {}, "$");
    numerics["contact"] = (defaults as JsonObject)["contact"] as JsonValue;
  }
}

function normalizeModel(document: JsonValue): JsonObject {
  const read = schemas.read(modelFile, "", document, "$") as JsonObject;
  const metadata = read["metadata"] as JsonObject;
  const spec = read["spec"] as JsonObject;
  finishModelSpec(spec, metadata["name"] as string, "$.spec");
  return { apiVersion, kind: "Model", metadata, spec };
}

function normalizeRun(document: JsonValue): JsonObject {
  const read = schemas.read(runFile, "", document, "$") as JsonObject;
  const metadata = read["metadata"] as JsonObject;
  const spec = read["spec"] as JsonObject;
  if (BigInt(spec["seed"] as string) > maxSeed) {
    fail("$.spec.seed", "a seed is an unsigned 64-bit integer");
  }
  if (isEmpty(spec["stop"])) {
    delete spec["stop"];
  }
  const model = spec["model"] as JsonObject;
  const held: JsonObject = {
    name: metadata["name"] as string,
    ...(model["metadata"] as JsonObject | undefined),
  };
  const modelSpec = model["spec"] as JsonObject;
  finishModelSpec(modelSpec, held["name"] as string, "$.spec.model.spec");
  spec["model"] = { metadata: held, spec: modelSpec };
  return { apiVersion, kind: "Run", metadata, spec };
}

// The kind a document states, which is Model or Run.
function kindOf(document: JsonValue): "Model" | "Run" {
  if (!isObject(document)) {
    fail("$", "expected an object");
  }
  const kind = document["kind"];
  if (kind === undefined) {
    fail("$", "missing member 'kind'");
  }
  if (kind !== "Model" && kind !== "Run") {
    fail("$.kind", `unknown kind ${JSON.stringify(kind)}`);
  }
  return kind;
}

/**
 * The normalized form of a document has every applicable default written out,
 * every member with no value left out, and every real rounded to binary32.
 * Two documents with the same normalized form state the same model.
 *
 * Throws a `DocumentError` naming the member at fault when the document does
 * not have the form the specification gives it. Rules that span members are
 * the engine's to check.
 */
export function normalizeDocument(document: unknown): Document {
  const value = document as JsonValue;
  const normalized =
    kindOf(value) === "Model" ? normalizeModel(value) : normalizeRun(value);
  return normalized as unknown as Document;
}

// Compare both the schema spelling and the exact binary32 value exported by
// the engine. A nearby non-default number must survive.
function matchesDefault(value: JsonValue, fallback: JsonValue): boolean {
  if (value === fallback) return true;
  if (typeof fallback === "number") return value === Math.fround(fallback);
  if (Array.isArray(value) && Array.isArray(fallback)) {
    return (
      value.length === fallback.length &&
      value.every((v, i) => matchesDefault(v, fallback[i] as JsonValue))
    );
  }
  return (
    isObject(value) &&
    isObject(fallback) &&
    canonicalJson(value) === canonicalJson(fallback)
  );
}

function compactValue(value: JsonValue, node: Schema, from: string): JsonValue {
  const { schema, file } = schemas.resolve(node, from);
  if (Array.isArray(value) && schema.items) {
    const items = schema.items;
    return value.map((item) => compactValue(item, items, file));
  }
  if (!isObject(value)) return value;
  const properties =
    schema.properties ??
    schema.oneOf?.find(
      (variant) => variant.properties?.["type"]?.const === value["type"],
    )?.properties;
  if (!properties) return value;
  const result = { ...value };
  for (const [key, field] of Object.entries(properties)) {
    const held = value[key];
    if (held === undefined) continue;
    const child = compactValue(held, field, file);
    if (field.default !== undefined && matchesDefault(child, field.default)) {
      delete result[key];
    } else result[key] = child;
  }
  return result;
}

/** Omits optional members that hold their schema's default, and keeps metadata and extensions.
 * Array entries are never removed, even empty founders. */
export function compactDocument(document: Document): Document {
  const file = document.kind === "Model" ? modelFile : runFile;
  return compactValue(
    document as unknown as JsonObject,
    { $ref: file + "#" },
    file,
  ) as unknown as Document;
}

/**
 * The run a document describes, normalized: a Run itself, or a run of a Model,
 * named as the model is, with every other member at its default.
 */
export function resolveDocument(document: unknown): Run {
  const value = document as JsonValue;
  if (kindOf(value) === "Run") {
    return normalizeRun(value) as unknown as Run;
  }
  const model = normalizeModel(value);
  const metadata = model["metadata"] as JsonObject;
  return normalizeRun({
    apiVersion,
    kind: "Run",
    metadata: { name: metadata["name"] as string },
    spec: { model: { metadata, spec: model["spec"] as JsonObject } },
  }) as unknown as Run;
}
