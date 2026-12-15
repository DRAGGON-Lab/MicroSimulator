// A model as source text: the program that states it, in Python, C++, Rust,
// or TypeScript, and the model that such a program states.

import type * as documents from "../generated/documents.ts";
import { canonicalJson } from "../json.ts";
import { compactDocument, normalizeDocument } from "../normalize.ts";
import { printProgram, type Language } from "./printer.ts";
import { modelOf, programOf } from "./program.ts";
import { readProgram } from "./reader.ts";

export { languages, type Language } from "./printer.ts";
export { SourceError } from "./text.ts";

type Document = documents.Model | documents.Run;

/**
 * Writes a model as a program in a language: a function `build` that states
 * it with the builders. A Run is written as the model it holds inline.
 */
export function sourceOf(document: Document, language: Language): string {
  return printProgram(programOf(compactDocument(document)), language);
}

/**
 * Reads a program as the model it states, and gives `base` with that model in
 * place of its own. What no builder states is kept from `base`: a model's
 * extensions, its labels and annotations, and a run's own settings.
 *
 * Throws SourceError, with the place in the text, for text that is not a
 * program of builder calls, and ModelError for a program no builder accepts.
 */
export function documentFrom<Base extends Document>(
  text: string,
  language: Language,
  base: Base,
): Base {
  const stated = modelOf(readProgram(text, language)).document();
  const held: { metadata?: documents.Metadata; spec?: documents.ModelSpec } =
    base.kind === "Model" ? base : (base.spec.model ?? {});
  const spec: documents.ModelSpec = { ...stated.spec };
  // A model with no title is written with its name for one.
  if (
    held.spec?.title === undefined &&
    spec.title === (held.metadata?.name ?? base.metadata.name)
  ) {
    delete spec.title;
  }
  if (held.spec?.extensions !== undefined) {
    spec.extensions = held.spec.extensions;
  }
  if (held.spec?.extensionsRequired !== undefined) {
    spec.extensionsRequired = held.spec.extensionsRequired;
  }
  if (held.spec?.units?.length !== undefined) {
    spec.units = { ...spec.units, length: held.spec.units.length };
  }
  const metadata = { ...held.metadata, name: stated.metadata.name };
  if (base.kind === "Model") {
    return { ...base, metadata, spec };
  }
  const named =
    held.metadata?.name === undefined && metadata.name === base.metadata.name;
  return {
    ...base,
    spec: { ...base.spec, model: { ...(named ? {} : { metadata }), spec } },
  };
}

// A document's numbers as the single-precision values an engine holds.
function single(value: unknown): unknown {
  if (typeof value === "number") {
    return Math.fround(value);
  }
  if (Array.isArray(value)) {
    return value.map(single);
  }
  return value !== null && typeof value === "object"
    ? Object.fromEntries(
        Object.entries(value).map(([key, held]) => [key, single(held)]),
      )
    : value;
}

/** Whether two documents state the same thing to an engine. */
export function sameDocument(first: Document, second: Document): boolean {
  const form = (document: Document) =>
    canonicalJson(single(normalizeDocument(document)));
  return form(first) === form(second);
}

/**
 * Whether a model's source text states the whole of it. It does not when the
 * model holds what no builder states, such as a load that is neither linear
 * nor exponential: reading the text back then leaves that out.
 */
export function sourceIsWhole(document: Document): boolean {
  try {
    return sameDocument(
      document,
      documentFrom(sourceOf(document, "typescript"), "typescript", document),
    );
  } catch {
    return false;
  }
}
