// The document a person has open: a Model or a Run as they wrote it, what it
// comes to with every default filled in, and what stops it from running.

import {
  compactDocument,
  parseDocument,
  resolveDocument,
  symbolsOf,
  type JsonValue,
  type Model,
  type ModelSpec,
  type Run,
  type Symbols,
} from "@microsimulator/model";
import type { DocumentIssue } from "../engine/engine.ts";

// Where a member sits in a model: the keys and indices that lead to it from
// the model's resource, as in ["spec", "strains", 0, "growth"].
export type Path = ReadonlyArray<string | number>;

// A model as a resource: its metadata and its spec, as a Model document holds
// them and as a Run holds them inline.
export interface ModelResource {
  metadata?: { name?: string };
  spec?: ModelSpec;
}

export interface OpenDocument {
  // The file it was read from, or null for one that has no file yet.
  path: string | null;
  // The Model or Run as written, with nothing filled in.
  document: Model | Run;
  // The one run the document describes, with every default written out, or
  // null while the document cannot be read as one.
  run: Run | null;
  // The model with every default written out, as it last could be read. A
  // form shows these where the document states nothing.
  effective: ModelResource;
  symbols: Symbols;
  // What the engine last found to stop the document from running.
  issues: DocumentIssue[];
  // Whether the engine has checked the document as it now stands.
  checked: boolean;
  // Whether the document differs from what its file holds.
  dirty: boolean;
}

// The model a document holds: the Model itself, or the one inline in a Run.
export function modelOf(document: Model | Run): ModelResource {
  if (document.kind === "Model") {
    return document as unknown as ModelResource;
  }
  return (document.spec.model ?? {}) as unknown as ModelResource;
}

// The JSONPath of a member of the document's model, as an issue names it.
export function issuePath(document: Model | Run, path: Path): string {
  const root = document.kind === "Model" ? "$" : "$.spec.model";
  return path.reduce<string>(
    (text, step) =>
      typeof step === "number" ? `${text}[${step}]` : `${text}.${step}`,
    root,
  );
}

// What a value holds at a path, or undefined when the path leads nowhere.
export function valueAt(value: unknown, path: Path): JsonValue | undefined {
  let held: unknown = value;
  for (const step of path) {
    if (typeof held !== "object" || held === null) {
      return undefined;
    }
    held = (held as Record<string | number, unknown>)[step];
  }
  return held as JsonValue | undefined;
}

/**
 * Sets what a value holds at a path, in place, making the objects and lists
 * on the way that are not there. Setting undefined removes the member, and an
 * object left empty by that is removed too.
 */
export function setAt(
  value: object,
  path: Path,
  next: JsonValue | undefined,
): void {
  const steps = [...path];
  const last = steps.pop();
  if (last === undefined) {
    return;
  }
  const parents: Array<{
    holder: Record<string | number, unknown>;
    key: string | number;
  }> = [];
  let holder = value as Record<string | number, unknown>;
  for (const [index, step] of steps.entries()) {
    let inner = holder[step];
    if (typeof inner !== "object" || inner === null) {
      if (next === undefined) {
        return;
      }
      inner = typeof (steps[index + 1] ?? last) === "number" ? [] : {};
      holder[step] = inner;
    }
    parents.push({ holder, key: step });
    holder = inner as Record<string | number, unknown>;
  }
  if (next !== undefined) {
    holder[last] = next;
    return;
  }
  if (Array.isArray(holder)) {
    holder.splice(Number(last), 1);
    return;
  }
  delete holder[last];
  // An object emptied by the removal says nothing, and goes with it.
  while (parents.length > 0) {
    const { holder: parent, key } = parents.pop() as (typeof parents)[number];
    const emptied = parent[key];
    if (
      Array.isArray(parent) ||
      Array.isArray(emptied) ||
      Object.keys(emptied as object).length > 0
    ) {
      return;
    }
    delete parent[key];
  }
}

// What a document comes to, given what it came to before.
export function describe(
  document: Model | Run,
  path: string | null,
  previous?: OpenDocument,
): OpenDocument {
  let run: Run | null = null;
  try {
    run = resolveDocument(document);
  } catch {
    // The engine says why.
  }
  const effective: ModelResource =
    run === null
      ? (previous?.effective ?? {})
      : ((run.spec.model ?? {}) as unknown as ModelResource);
  return {
    path,
    document,
    run,
    effective,
    symbols: symbolsOf(modelOf(document).spec ?? {}),
    issues: previous?.issues ?? [],
    checked: false,
    dirty: previous !== undefined,
  };
}

// Reads the text of a Model or Run document.
export function readDocument(text: string, path: string | null): OpenDocument {
  const document = parseDocument(text) as unknown as Model | Run;
  const kind = (document as { kind?: unknown } | null)?.kind;
  if (kind !== "Model" && kind !== "Run") {
    throw new Error("The file holds no Model and no Run");
  }
  if (kind === "Run" && !(document as Partial<Run>).spec?.model) {
    throw new Error("The run holds no model");
  }
  return describe(document, path);
}

// A model with one strain and one founder, to begin from.
export function newModel(): Model {
  return {
    apiVersion: "microsimulator.org/v1alpha1",
    kind: "Model",
    metadata: { name: "untitled" },
    spec: {
      title: "Untitled model",
      strains: [
        {
          name: "cell",
          growth: 0.5,
          divisionLength: { type: "Uniform", lower: 3.2, upper: 3.8 },
          founders: [{}],
        },
      ],
      numerics: { timeStep: 0.05 },
    },
  };
}

// The document as the text of a file.
export function documentText(document: Model | Run): string {
  return `${JSON.stringify(compactDocument(document), null, 2)}\n`;
}

// The issues at a member or anywhere inside it.
export function issuesAt(open: OpenDocument, path: Path): DocumentIssue[] {
  const at = issuePath(open.document, path);
  return open.issues.filter(
    (issue) =>
      issue.path === at ||
      issue.path.startsWith(`${at}.`) ||
      issue.path.startsWith(`${at}[`),
  );
}
