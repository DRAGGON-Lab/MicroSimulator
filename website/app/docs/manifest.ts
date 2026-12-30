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
    title: "Start",
    pages: [
      "docs/README.md",
      "docs/quickstart.md",
      "docs/writing-models.md",
      "docs/desktop-app.md",
    ],
  },
  {
    title: "Guides",
    pages: [
      "docs/guides/devices-and-flow.md",
      "docs/guides/growth-and-mechanics.md",
      "docs/guides/gene-circuits.md",
      "docs/guides/signaling.md",
      "docs/guides/motility.md",
      "docs/guides/plasmids-and-contacts.md",
      "docs/guides/analysis.md",
      "docs/guides/cpp.md",
    ],
  },
  {
    title: "How it works",
    pages: [
      "docs/engine/architecture.md",
      "docs/engine/flow.md",
      "docs/engine/transport.md",
      "docs/engine/mechanics.md",
      "docs/engine/growth.md",
      "docs/engine/numerics.md",
    ],
  },
  {
    title: "Mathematics",
    pages: [
      "docs/engine/formalization.md",
      "docs/engine/well-posedness.md",
      "docs/engine/convergence.md",
    ],
  },
  {
    title: "Reference",
    pages: [
      "docs/reference/command-line.md",
      "docs/reference/model-documents.md",
      "docs/reference/checkpoints.md",
      "docs/reference/frames.md",
      "docs/reference/session-c-api.md",
      "docs/reference/datasets.md",
    ],
  },
];
