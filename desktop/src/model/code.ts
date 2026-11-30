// A model as source text in the app: the languages it is written in, and
// what typed text reads as.

import {
  documentFrom,
  ModelError,
  sameDocument,
  SourceError,
  type Model,
  type Run,
  type SourceLanguage,
} from "@microsimulator/model";

export const codeLanguages: ReadonlyArray<{
  value: SourceLanguage;
  label: string;
}> = [
  { value: "python", label: "Python" },
  { value: "cpp", label: "C++" },
  { value: "rust", label: "Rust" },
  { value: "typescript", label: "TypeScript" },
];

// What is wrong with text that is not a model, and where when a place in
// the text is at fault.
export interface CodeProblem {
  message: string;
  from?: number;
  to?: number;
}

export type CodeReading =
  // The document with the model the text states, and whether that model
  // differs from the one the document held.
  { document: Model | Run; changed: boolean } | { problem: CodeProblem };

// Reads text as the model of a document.
export function readCode(
  text: string,
  language: SourceLanguage,
  held: Model | Run,
): CodeReading {
  try {
    const document = documentFrom(text, language, held);
    return { document, changed: !sameDocument(document, held) };
  } catch (thrown) {
    if (thrown instanceof SourceError) {
      return {
        problem: { message: thrown.message, from: thrown.from, to: thrown.to },
      };
    }
    if (thrown instanceof ModelError) {
      return { problem: { message: thrown.message } };
    }
    throw thrown;
  }
}

// The line and column of an offset into text, each counted from one.
export function placeOf(
  text: string,
  offset: number,
): { line: number; column: number } {
  const before = text.slice(0, offset);
  const line = before.split("\n").length;
  return { line, column: offset - before.lastIndexOf("\n") };
}
