// The models that come with the app: those of the Python programs under
// examples, in each of the scenarios a program has, as the specification's
// fixtures hold them.

import type { Model } from "@microsimulator/model";

import type { DeviceType } from "../app/format.ts";

const fixtures = import.meta.glob<Model>(
  "../../../spec/v1alpha1/examples/{example,tutorial}-*.model.json",
  { eager: true, import: "default" },
);

export type Group =
  | "Start here"
  | "Devices and flow"
  | "Growth and mechanics"
  | "Gene circuits"
  | "Signals between cells"
  | "Plasmids and contact";

export const groups: readonly Group[] = [
  "Start here",
  "Devices and flow",
  "Growth and mechanics",
  "Gene circuits",
  "Signals between cells",
  "Plasmids and contact",
];

export interface Example {
  title: string;
  group: Group;
  // A time step that suits the model, for one that states none.
  timeStep: number;
  document: Model;
  device: DeviceType;
  strains: number;
  signals: string[];
}

function entry(
  title: string,
  group: Group,
  timeStep: number,
  fixture: string,
  description?: string,
): Example {
  const held =
    fixtures[`../../../spec/v1alpha1/examples/${fixture}.model.json`];
  if (held === undefined) {
    throw new Error(`no fixture is named ${fixture}`);
  }
  const document =
    description === undefined
      ? held
      : { ...held, spec: { ...held.spec, description } };
  const spec = document.spec ?? {};
  return {
    title,
    group,
    timeStep,
    document,
    device: spec.environment?.device?.type ?? "Substrate",
    strains: spec.strains?.length ?? 0,
    signals: (spec.environment?.media ?? []).map((medium) => medium.signal),
  };
}

export const examples: Example[] = [
  entry("Minimal model", "Start here", 0.05, "example-minimal-model"),
  entry("Microfluidic trap", "Start here", 0.02, "example-microfluidic-trap"),
  entry("Culture dish", "Start here", 0.02, "example-culture-dish"),

  entry("Biopixel trap", "Devices and flow", 0.02, "tutorial-biopixel-trap"),
  entry("Pillar channel", "Devices and flow", 0.01, "tutorial-pillar-channel"),
  entry(
    "Named channels",
    "Devices and flow",
    0.01,
    "example-named-channels",
    "Compare reporters and signals\n" +
      "The cell stays still and does not grow. In Display, set Color by to Species level and switch between Green reporter and Red reporter. The square beside the cell is a slice of the surrounding medium. Switch Signal between Nutrient and Extracellular cue to see their levels.",
  ),

  entry(
    "One strain growing",
    "Growth and mechanics",
    0.05,
    "tutorial-biophysics",
  ),
  entry(
    "Two types side by side",
    "Growth and mechanics",
    0.02,
    "tutorial-biophysics-two-types",
  ),
  entry(
    "Short, round cells",
    "Growth and mechanics",
    0.01,
    "tutorial-biophysics-short-cells",
  ),
  entry(
    "Cocci in chains and clusters",
    "Growth and mechanics",
    0.02,
    "tutorial-biophysics-cocci",
  ),
  entry(
    "Cells that hold on in a stream",
    "Growth and mechanics",
    0.5,
    "tutorial-sticky-mat",
  ),
  entry(
    "A filament that folds",
    "Growth and mechanics",
    0.5,
    "tutorial-filament",
  ),
  entry(
    "A biofilm in its matrix",
    "Growth and mechanics",
    0.5,
    "tutorial-biofilm",
  ),
  entry(
    "Three types competing",
    "Growth and mechanics",
    0.01,
    "tutorial-biophysics-competition",
  ),
  entry(
    "A colony in an open box",
    "Growth and mechanics",
    0.01,
    "tutorial-biophysics-box",
  ),
  entry(
    "One cell, no mechanics",
    "Growth and mechanics",
    0.05,
    "example-batch-model",
    "Measure growth in isolation\n" +
      "Select the cell and take one step at a time. At the default time step its length increases by 1% per step. The cell stays in place and has no division rule, so the count stays at one.",
  ),
  entry(
    "Growth, division, removal",
    "Growth and mechanics",
    0.2,
    "example-replay-demo",
    "Follow one division and removal\n" +
      "Take three single steps at the default time step. The founder grows past length 4.2 on step 1 and divides on step 2. On step 3 the daughter with x below −1 leaves, bringing the count back to one.",
  ),

  entry(
    "Constitutive expression",
    "Gene circuits",
    0.01,
    "tutorial-gene-expression",
  ),
  entry(
    "Dilution by growth",
    "Gene circuits",
    0.01,
    "tutorial-gene-expression-dilution",
  ),
  entry(
    "Derepression",
    "Gene circuits",
    0.01,
    "tutorial-gene-expression-derepression",
  ),
  entry(
    "An oscillator",
    "Gene circuits",
    0.005,
    "tutorial-gene-expression-oscillator",
  ),
  entry("One gene in two colors", "Gene circuits", 0.5, "tutorial-gene-noise"),
  entry(
    "BioBrick 0001: a reporter",
    "Gene circuits",
    0.01,
    "tutorial-simbol-circuits",
  ),
  entry(
    "BioBrick 0002: a repressed reporter",
    "Gene circuits",
    0.01,
    "tutorial-simbol-circuits-bba-0002",
  ),
  entry(
    "BioBrick 0004: an inverter",
    "Gene circuits",
    0.01,
    "tutorial-simbol-circuits-bba-0004",
  ),
  entry(
    "BioBrick 0005: two repressors",
    "Gene circuits",
    0.01,
    "tutorial-simbol-circuits-bba-0005",
  ),
  entry(
    "BioBrick I5200: a ring of three",
    "Gene circuits",
    0.01,
    "tutorial-simbol-circuits-bba-i5200",
  ),

  entry(
    "Cells that climb a gradient",
    "Signals between cells",
    0.1,
    "tutorial-chemotaxis",
  ),
  entry(
    "A signal every cell makes",
    "Signals between cells",
    0.01,
    "tutorial-signaling",
  ),
  entry(
    "Senders and receivers",
    "Signals between cells",
    0.01,
    "tutorial-signaling-communication",
  ),
  entry(
    "Two strains that feed each other",
    "Signals between cells",
    0.01,
    "tutorial-signaling-mutualism",
  ),
  entry(
    "BioBrick 0003: quorum sensing",
    "Signals between cells",
    0.01,
    "tutorial-simbol-circuits-bba-0003",
  ),
  entry(
    "Quorum clock in a trap",
    "Signals between cells",
    0.005,
    "tutorial-danino-clock",
  ),

  entry(
    "Conjugation on contact",
    "Plasmids and contact",
    0.02,
    "tutorial-conjugation",
  ),
  entry(
    "Plasmid segregation",
    "Plasmids and contact",
    0.02,
    "tutorial-plasmid-segregation",
  ),
];
