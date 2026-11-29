// The order the documents are offered in, beside the page that is open. A
// document that is not named here is still published, and is reached from
// the pages that link to it.

export interface NavSection {
  title: string;
  // Paths in the repository.
  pages: readonly string[];
}

export const navigation: readonly NavSection[] = [
  {
    title: "Start here",
    pages: [
      "docs/README.md",
      "docs/microfluidics.md",
      "docs/tutorials/getting-started.md",
      "docs/tutorials/writing-models.md",
      "docs/tutorials/commands.md",
    ],
  },
  {
    title: "Devices, flow and transport",
    pages: [
      "docs/tutorials/microfluidics.md",
      "docs/tutorials/flow-solvers.md",
      "docs/tutorials/nutrient-validation.md",
    ],
  },
  {
    title: "Cell biology",
    pages: [
      "docs/tutorials/biophysics-and-growth.md",
      "docs/tutorials/intracellular-dynamics.md",
      "docs/tutorials/signaling.md",
      "docs/tutorials/discrete-state-and-contacts.md",
      "docs/tutorials/planarity.md",
      "docs/tutorials/simbol.md",
    ],
  },
  {
    title: "Output and analysis",
    pages: [
      "docs/tutorials/analysis.md",
      "docs/analysis/recipes.md",
      "docs/models/channel-labels.md",
    ],
  },
  {
    title: "The library",
    pages: ["docs/tutorials/cpp.md", "docs/formats/session-c-api.md"],
  },
  {
    title: "Formats",
    pages: [
      "docs/formats/model-v1alpha1.md",
      "docs/formats/scene-v3.md",
      "docs/formats/session-frame.md",
      "docs/formats/replay-v1.md",
    ],
  },
  {
    title: "Architecture",
    pages: [
      "docs/architecture/README.md",
      "docs/architecture/numerical-contract.md",
    ],
  },
];
