// What stops a document from being run, each with the path of the member at
// fault.

import type { ModelSpec } from "./generated/documents.ts";
import { isObject, type JsonObject, type JsonValue } from "./json.ts";
import { kindOf, listItems, normalizeAt } from "./normalize.ts";
import { checkModel } from "./rules.ts";
import { DocumentError, itemPath } from "./schema.ts";

export interface DocumentIssue {
  // The JSONPath of the member at fault, such as `$.spec.strains[1].name`.
  path: string;
  message: string;
}

function issueOf(error: unknown): DocumentIssue {
  if (error instanceof DocumentError) {
    return { path: error.path, message: error.reason };
  }
  throw error;
}

// Checks the model a normalized resource holds, at the path its spec has in
// the document, and adds what stops it to the issues.
function checkSpec(
  spec: JsonValue | undefined,
  path: string,
  issues: DocumentIssue[],
): void {
  try {
    checkModel(spec as ModelSpec, path);
  } catch (error) {
    issues.push(issueOf(error));
  }
}

function modelOf(run: JsonObject): JsonObject | undefined {
  const model = (run["spec"] as JsonObject)["model"];
  return isObject(model) ? model : undefined;
}

function referenceOf(run: JsonObject): string {
  const reference = (run["spec"] as JsonObject)["modelRef"] as JsonObject;
  return reference["name"] as string;
}

function validateList(document: JsonValue): DocumentIssue[] {
  const issues: DocumentIssue[] = [];
  const models: Array<{ path: string; model: JsonObject }> = [];
  const runs: Array<{ path: string; run: JsonObject }> = [];
  for (const [index, item] of listItems(document, "$").entries()) {
    const path = itemPath("$.items", index);
    try {
      const resource = normalizeAt(item, path);
      if (resource["kind"] === "Model") {
        models.push({ path, model: resource });
      } else {
        runs.push({ path, run: resource });
      }
    } catch (error) {
      issues.push(issueOf(error));
    }
  }
  for (const { path, model } of models) {
    checkSpec(model["spec"], `${path}.spec`, issues);
  }
  for (const { path, run } of runs) {
    const held = modelOf(run);
    if (held !== undefined) {
      checkSpec(held["spec"], `${path}.spec.model.spec`, issues);
      continue;
    }
    const name = referenceOf(run);
    const named = models.find(
      ({ model }) => (model["metadata"] as JsonObject)["name"] === name,
    );
    if (named === undefined) {
      issues.push({
        path: `${path}.spec.modelRef.name`,
        message: `the list holds no model named '${name}'`,
      });
      continue;
    }
    checkSpec(named.model["spec"], `${named.path}.spec`, issues);
  }
  return issues;
}

/**
 * What stops a document from being run. An empty list means the document has
 * the form the specification gives it and satisfies the rules that span its
 * members. A Model or a Run reports the first rule it breaks; a List reports
 * one for each item.
 *
 * This checks a document without an engine, so it does not build the device.
 * Two rules stay an engine's to check: that every founder lies where the
 * device's signals can be sampled, and that the device's dimensions describe
 * something that can be built.
 */
export function validateDocument(document: unknown): DocumentIssue[] {
  const value = document as JsonValue;
  try {
    const kind = kindOf(value, "$");
    if (kind === "List") {
      return validateList(value);
    }
    const resource = normalizeAt(value, "$");
    const issues: DocumentIssue[] = [];
    if (kind === "Model") {
      checkSpec(resource["spec"], "$.spec", issues);
      return issues;
    }
    const held = modelOf(resource);
    if (held === undefined) {
      return [
        {
          path: "$.spec.modelRef",
          message: `model '${referenceOf(resource)}' is not in this document; put the run and the model in one List`,
        },
      ];
    }
    checkSpec(held["spec"], "$.spec.model.spec", issues);
    return issues;
  } catch (error) {
    return [issueOf(error)];
  }
}
