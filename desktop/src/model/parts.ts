// The parts a model is edited in, and what of the model each holds.

import {
  issuesAt,
  modelOf,
  type OpenDocument,
  type Path,
} from "../document/document.ts";

export type Part =
  | { kind: "about" | "channels" | "environment" | "mechanics" | "numerics" }
  | { kind: "strain"; index: number };

// The members of the model that each part of the outline holds.
function pathsOf(part: Part): Path[] {
  switch (part.kind) {
    case "about":
      return [
        ["metadata"],
        ["spec", "title"],
        ["spec", "description"],
        ["spec", "units"],
        ["spec", "about"],
        ["spec", "references"],
        ["spec", "extensionsRequired"],
      ];
    case "channels":
      return [];
    case "environment":
      return [["spec", "environment"]];
    case "mechanics":
      return [
        ["spec", "mechanics"],
        ["spec", "flowFeedback"],
        ["spec", "numerics", "flow", "resolveInterval"],
      ];
    case "numerics":
      return [
        ["spec", "numerics"],
        ["spec", "degradation"],
      ];
    case "strain":
      return [["spec", "strains", part.index]];
  }
}

export function issuesOf(open: OpenDocument, part: Part) {
  return pathsOf(part).flatMap((path) => issuesAt(open, path));
}

// The part that is shown for the one asked for: itself, or About when it
// names a strain the model no longer has.
export function shownPart(open: OpenDocument, part: Part): Part {
  const strains = modelOf(open.document).spec?.strains ?? [];
  return part.kind === "strain" && part.index >= strains.length
    ? { kind: "about" }
    : part;
}

// What a part is called, for the tab its page is under.
export function partLabel(open: OpenDocument, part: Part): string {
  switch (part.kind) {
    case "about":
      return "About";
    case "channels":
      return "Names";
    case "environment":
      return "Environment";
    case "mechanics":
      return "Mechanics";
    case "numerics":
      return "Numerics";
    case "strain": {
      const name = modelOf(open.document).spec?.strains?.[part.index]?.name;
      return name === undefined || name === "" ? "Strain" : name;
    }
  }
}
