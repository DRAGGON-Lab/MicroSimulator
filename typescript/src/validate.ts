// What stops a document from being run, with the path of the member at fault.

import type { JsonValue } from "./json.ts";
import { kindOf, normalizeDocument } from "./normalize.ts";
import type { Model, Run } from "./generated/documents.ts";
import { checkModel } from "./rules.ts";
import { DocumentError } from "./schema.ts";

export interface DocumentIssue {
  // The JSONPath of the member at fault, such as `$.spec.strains[1].name`.
  path: string;
  message: string;
}

/**
 * What stops a document from being run: the first rule it breaks. An empty
 * list means the document has the form the specification gives it and
 * satisfies the rules that span its members.
 *
 * This checks a document without an engine, so it does not build the device.
 * Two rules stay an engine's to check: that every founder lies where the
 * device's signals can be sampled, and that the device's dimensions describe
 * something that can be built.
 */
export function validateDocument(document: unknown): DocumentIssue[] {
  try {
    const normalized = normalizeDocument(document);
    if (kindOf(document as JsonValue) === "Model") {
      checkModel((normalized as Model).spec ?? {}, "$.spec");
    } else {
      checkModel(
        (normalized as Run).spec.model.spec ?? {},
        "$.spec.model.spec",
      );
    }
    return [];
  } catch (error) {
    if (error instanceof DocumentError) {
      return [{ path: error.path, message: error.reason }];
    }
    throw error;
  }
}
