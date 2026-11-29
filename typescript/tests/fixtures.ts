// The fixtures of the specification, read from spec/v1alpha1.

import { readdirSync, readFileSync } from "node:fs";

import { parseDocument, type JsonValue } from "../src/json.ts";

const specification = new URL("../../spec/v1alpha1/", import.meta.url);

export function fixtureText(directory: string, name: string): string {
  return readFileSync(new URL(`${directory}/${name}`, specification), "utf8");
}

export function fixture(directory: string, name: string): JsonValue {
  return parseDocument(fixtureText(directory, name));
}

export function fixtureNames(directory: string): string[] {
  return readdirSync(new URL(`${directory}/`, specification)).sort();
}

// The valid documents: every file of examples/ that is not the expected form
// of another.
export function validDocuments(): string[] {
  return fixtureNames("examples").filter((name) =>
    /^[^.]+\.(model|run|list)\.json$/.test(name),
  );
}

// The name of the sibling that holds a document's expected form, such as
// colony.model.normalized.json beside colony.model.json.
export function sibling(name: string, form: string): string {
  return name.replace(/\.json$/, `.${form}.json`);
}
