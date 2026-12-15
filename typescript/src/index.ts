// The model API: builders that state a model, and the documents they write,
// read, normalize, resolve, and check as the specification in spec/ gives.

export * from "./expr.ts";
export * from "./strain.ts";
export * from "./environment.ts";
export * from "./model.ts";

export type * as documents from "./generated/documents.ts";
export type {
  Expression,
  Model,
  ModelSpec,
  Run,
} from "./generated/documents.ts";
export { modelSchema, runSchema } from "./generated/schemas.ts";

export {
  canonicalJson,
  JsonSyntaxError,
  parseDocument,
  type JsonObject,
  type JsonValue,
} from "./json.ts";
export {
  apiVersion,
  compactDocument,
  normalizeDocument,
  resolveDocument,
  type Document,
  type List,
} from "./normalize.ts";
export { DocumentError, type Schema } from "./schema.ts";
export {
  documentFrom,
  languages as sourceLanguages,
  sameDocument,
  sourceIsWhole,
  sourceOf,
  SourceError,
  type Language as SourceLanguage,
} from "./source/index.ts";
export { symbolsOf, type Symbols } from "./symbols.ts";
export { validateDocument, type DocumentIssue } from "./validate.ts";
