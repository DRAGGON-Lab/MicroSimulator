// The normalized form of a document, and the one run a document describes.

import type { Model, ModelSpec, Run } from "./generated/documents.ts";
import { modelSchema, runSchema } from "./generated/schemas.ts";
import { isObject, type JsonObject, type JsonValue } from "./json.ts";
import { checkStated } from "./rules.ts";
import {
  fail,
  itemPath,
  memberPath,
  SchemaReader,
  type Schema,
} from "./schema.ts";

export const apiVersion = "microsimulator.org/v1alpha1";
export const listApiVersion = "v1";

// A Run and the Model it names, or several of either, in one document.
export interface List {
  apiVersion: "v1";
  kind: "List";
  metadata?: JsonObject;
  items: Array<Model | Run>;
}

export type Document = Model | Run | List;

const maxSeed = 2n ** 64n - 1n;
const modelFile = "model.schema.json";
const runFile = "run.schema.json";

export const schemas = new SchemaReader({
  [modelFile]: modelSchema,
  [runFile]: runSchema,
});

const definition = (name: string): string => `/$defs/${name}`;

// The members a reader keeps of a resource's metadata.
function keptMetadata(metadata: JsonObject): JsonObject {
  const kept: JsonObject = { name: metadata["name"] as string };
  if (metadata["namespace"] !== undefined) {
    kept["namespace"] = metadata["namespace"];
  }
  for (const key of ["labels", "annotations"]) {
    const held = metadata[key];
    if (isObject(held) && Object.keys(held).length > 0) {
      kept[key] = held;
    }
  }
  return kept;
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
function finishModelSpec(spec: JsonObject, name: string): void {
  spec["title"] ??= name;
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
  const environment = spec["environment"] as JsonObject;
  if ((environment["device"] as JsonObject)["type"] !== "Layout") {
    const defaults = schemas.read(modelFile, definition("numerics"), {}, "$");
    const flow = (defaults as JsonObject)["flow"] as JsonObject;
    (numerics["flow"] as JsonObject)["portTolerance"] = flow[
      "portTolerance"
    ] as JsonValue;
  }
}

function normalizeModel(document: JsonValue, path: string): JsonObject {
  const read = schemas.read(modelFile, "", document, path) as JsonObject;
  const metadata = keptMetadata(read["metadata"] as JsonObject);
  const spec = read["spec"] as JsonObject;
  checkStated(spec as ModelSpec, `${path}.spec`);
  finishModelSpec(spec, metadata["name"] as string);
  return { apiVersion, kind: "Model", metadata, spec };
}

function normalizeRun(document: JsonValue, path: string): JsonObject {
  const read = schemas.read(runFile, "", document, path) as JsonObject;
  const metadata = keptMetadata(read["metadata"] as JsonObject);
  const spec = read["spec"] as JsonObject;
  if (BigInt(spec["seed"] as string) > maxSeed) {
    fail(`${path}.spec.seed`, "a seed is an unsigned 64-bit integer");
  }
  if (isEmpty(spec["stop"])) {
    delete spec["stop"];
  }
  const model = spec["model"];
  if (isObject(model)) {
    const held = keptMetadata({
      name: metadata["name"] as string,
      ...(model["metadata"] as JsonObject | undefined),
    });
    const modelSpec = model["spec"] as JsonObject;
    checkStated(modelSpec as ModelSpec, `${path}.spec.model.spec`);
    finishModelSpec(modelSpec, held["name"] as string);
    spec["model"] = { metadata: held, spec: modelSpec };
  }
  return { apiVersion, kind: "Run", metadata, spec };
}

// The kind a document states.
export function kindOf(document: JsonValue, path: string): string {
  if (!isObject(document)) {
    fail(path, "expected an object");
  }
  const kind = document["kind"];
  if (kind === undefined) {
    fail(path, "missing member 'kind'");
  }
  if (typeof kind !== "string") {
    fail(memberPath(path, "kind"), "expected a string");
  }
  return kind;
}

// The items of a list document.
export function listItems(document: JsonValue, path: string): JsonValue[] {
  const list = document as JsonObject;
  for (const key of Object.keys(list)) {
    if (!["apiVersion", "kind", "metadata", "items"].includes(key)) {
      fail(path, `unknown member '${key}'`);
    }
  }
  if (list["apiVersion"] === undefined) {
    fail(path, "missing member 'apiVersion'");
  }
  if (list["apiVersion"] !== listApiVersion) {
    fail(memberPath(path, "apiVersion"), "a list's API version is 'v1'");
  }
  const items = list["items"];
  if (items === undefined) {
    fail(path, "missing member 'items'");
  }
  if (!Array.isArray(items)) {
    fail(memberPath(path, "items"), "expected an array");
  }
  return items;
}

// The normalized form of a Model or a Run at a path of a document.
export function normalizeAt(document: JsonValue, path: string): JsonObject {
  const kind = kindOf(document, path);
  if (kind === "Model") {
    return normalizeModel(document, path);
  }
  if (kind === "Run") {
    return normalizeRun(document, path);
  }
  fail(memberPath(path, "kind"), `unknown kind '${kind}'`);
}

/**
 * The normalized form of a document: every member that has a default written
 * out, every member with no value left out, and every real rounded to
 * binary32. Two documents with the same normalized form state the same model.
 *
 * Throws a `DocumentError` naming the member at fault when the document does
 * not have the form the specification gives it. Rules that span members are
 * `validateDocument`'s to check.
 */
export function normalizeDocument(document: unknown): Document {
  const value = document as JsonValue;
  if (kindOf(value, "$") !== "List") {
    return normalizeAt(value, "$") as unknown as Model | Run;
  }
  const items = listItems(value, "$").map((item, index) =>
    normalizeAt(item, itemPath("$.items", index)),
  );
  return { apiVersion: listApiVersion, kind: "List", items } as unknown as List;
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
  if (!isObject(value) || !isObject(fallback)) return false;
  const keys = Object.keys(value);
  return (
    keys.length === Object.keys(fallback).length &&
    keys.every(
      (key) =>
        fallback[key] !== undefined &&
        matchesDefault(value[key] as JsonValue, fallback[key] as JsonValue),
    )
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

/** Omit optional schema defaults without normalizing away metadata, extensions
 * or references. Array entries are never removed, even empty founders. */
export function compactDocument(document: Model | Run): Model | Run;
export function compactDocument(document: Document): Document;
export function compactDocument(document: Document): Document {
  if (document.kind === "List")
    return {
      ...document,
      items: document.items.map((item) => compactDocument(item)),
    };
  const file = document.kind === "Model" ? modelFile : runFile;
  return compactValue(
    document as unknown as JsonObject,
    { $ref: file + "#" },
    file,
  ) as unknown as Model | Run;
}

// A run of a normalized model, named as the model is, with every other member
// at its default.
function runOf(model: JsonObject): JsonObject {
  const metadata = model["metadata"] as JsonObject;
  return normalizeRun(
    {
      apiVersion,
      kind: "Run",
      metadata: { name: metadata["name"] as string },
      spec: { model: { metadata, spec: model["spec"] as JsonObject } },
    },
    "$",
  );
}

/**
 * The one run a document describes, normalized, with its model inline: a Run
 * that holds its model, a run of a Model, or the one Run of a List with the
 * model it names taken from the list.
 *
 * Throws a `DocumentError` for a document that describes no one run.
 */
export function resolveDocument(document: unknown): Run {
  const value = document as JsonValue;
  const kind = kindOf(value, "$");
  if (kind === "Model") {
    return runOf(normalizeModel(value, "$")) as unknown as Run;
  }
  if (kind === "Run") {
    const run = normalizeRun(value, "$");
    const reference = (run["spec"] as JsonObject)["modelRef"];
    if (isObject(reference)) {
      fail(
        "$.spec.modelRef",
        `model '${reference["name"] as string}' is not in this document; put the run and the model in one List`,
      );
    }
    return run as unknown as Run;
  }
  if (kind !== "List") {
    fail("$.kind", `unknown kind '${kind}'`);
  }

  const itemsPath = "$.items";
  let run: JsonObject | undefined;
  let runPath = "";
  const models: JsonObject[] = [];
  for (const [index, item] of listItems(value, "$").entries()) {
    const path = itemPath(itemsPath, index);
    const itemKind = kindOf(item, path);
    if (itemKind === "Model") {
      const model = normalizeModel(item, path);
      const name = (model["metadata"] as JsonObject)["name"] as string;
      if (models.some((other) => nameOf(other) === name)) {
        fail(`${path}.metadata.name`, `model '${name}' is in the list twice`);
      }
      models.push(model);
    } else if (itemKind === "Run") {
      if (run !== undefined) {
        fail(itemsPath, "a list holds exactly one run to be resolved");
      }
      run = normalizeRun(item, path);
      runPath = path;
    } else {
      fail(memberPath(path, "kind"), `unknown kind '${itemKind}'`);
    }
  }
  if (run === undefined) {
    fail(itemsPath, "a list holds exactly one run to be resolved");
  }
  const spec = run["spec"] as JsonObject;
  const reference = spec["modelRef"];
  if (isObject(reference)) {
    const name = reference["name"] as string;
    const model = models.find((candidate) => nameOf(candidate) === name);
    if (model === undefined) {
      fail(
        `${runPath}.spec.modelRef.name`,
        `the list holds no model named '${name}'`,
      );
    }
    delete spec["modelRef"];
    spec["model"] = {
      metadata: model["metadata"] as JsonObject,
      spec: model["spec"] as JsonObject,
    };
  }
  return run as unknown as Run;
}

function nameOf(resource: JsonObject): string {
  return (resource["metadata"] as JsonObject)["name"] as string;
}
