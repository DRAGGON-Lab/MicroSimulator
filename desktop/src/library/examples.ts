// The models that come with the app. Each is stated by one of the programs
// under typescript/examples with the builders of the model API, in each of
// the scenarios the program has.

import type { Model, ModelBuilder } from "@microsimulator/model";

import { build as batchModel } from "../../../typescript/examples/batch-model.ts";
import { build as cultureDish } from "../../../typescript/examples/culture-dish.ts";
import { build as microfluidicTrap } from "../../../typescript/examples/microfluidic-trap.ts";
import { build as minimalModel } from "../../../typescript/examples/minimal-model.ts";
import { build as namedChannels } from "../../../typescript/examples/named-channels.ts";
import { build as replayDemo } from "../../../typescript/examples/replay-demo.ts";
import { build as biophysics } from "../../../typescript/examples/tutorials/biophysics.ts";
import { build as conjugation } from "../../../typescript/examples/tutorials/conjugation.ts";
import { build as daninoClock } from "../../../typescript/examples/tutorials/danino-clock.ts";
import { build as geneExpression } from "../../../typescript/examples/tutorials/gene-expression.ts";
import { build as pillarChannel } from "../../../typescript/examples/tutorials/pillar-channel.ts";
import { build as plasmidSegregation } from "../../../typescript/examples/tutorials/plasmid-segregation.ts";
import { build as signaling } from "../../../typescript/examples/tutorials/signaling.ts";
import { build as simbolCircuits } from "../../../typescript/examples/tutorials/simbol-circuits.ts";
import biopixelTrap from "../../../spec/v1alpha1/examples/tutorial-biopixel-trap.model.json?raw";
import type { DeviceType } from "../app/format.ts";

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
  source: ModelBuilder | string,
): Example {
  const document =
    typeof source === "string"
      ? (JSON.parse(source) as Model)
      : source.document();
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
  entry("Minimal model", "Start here", 0.05, minimalModel()),
  entry("Microfluidic trap", "Start here", 0.02, microfluidicTrap()),
  entry("Culture dish", "Start here", 0.02, cultureDish()),

  entry("Biopixel trap", "Devices and flow", 0.02, biopixelTrap),
  entry("Pillar channel", "Devices and flow", 0.01, pillarChannel()),
  entry(
    "Named channels",
    "Devices and flow",
    0.01,
    namedChannels().describing(
      "Compare reporters and signals\n" +
        "The cell stays still and does not grow. In Display, set Color by to Species level and switch between Green reporter and Red reporter. The square beside the cell is a slice of the surrounding medium. Switch Signal between Nutrient and Extracellular cue to see their levels.",
    ),
  ),

  entry(
    "One strain growing",
    "Growth and mechanics",
    0.05,
    biophysics("basics"),
  ),
  entry(
    "Two types side by side",
    "Growth and mechanics",
    0.02,
    biophysics("two_types"),
  ),
  entry(
    "Short, round cells",
    "Growth and mechanics",
    0.01,
    biophysics("short_cells"),
  ),
  entry(
    "Three types competing",
    "Growth and mechanics",
    0.01,
    biophysics("competition"),
  ),
  entry(
    "A colony in an open box",
    "Growth and mechanics",
    0.01,
    biophysics("box"),
  ),
  entry(
    "One cell, no mechanics",
    "Growth and mechanics",
    0.05,
    batchModel().describing(
      "Measure growth in isolation\n" +
        "Select the cell and take one step at a time. At the default time step its length increases by 1% per step. The cell stays in place and has no division rule, so the count stays at one.",
    ),
  ),
  entry(
    "Growth, division, removal",
    "Growth and mechanics",
    0.2,
    replayDemo().describing(
      "Follow one division and removal\n" +
        "Take three single steps at the default time step. The founder grows past length 4.2 on step 1 and divides on step 2. On step 3 the daughter with x below −1 leaves, bringing the count back to one.",
    ),
  ),

  entry(
    "Constitutive expression",
    "Gene circuits",
    0.01,
    geneExpression("constitutive"),
  ),
  entry(
    "Dilution by growth",
    "Gene circuits",
    0.01,
    geneExpression("dilution"),
  ),
  entry("Derepression", "Gene circuits", 0.01, geneExpression("derepression")),
  entry("An oscillator", "Gene circuits", 0.005, geneExpression("oscillator")),
  entry(
    "BioBrick 0001: a reporter",
    "Gene circuits",
    0.01,
    simbolCircuits("bba_0001"),
  ),
  entry(
    "BioBrick 0002: a repressed reporter",
    "Gene circuits",
    0.01,
    simbolCircuits("bba_0002"),
  ),
  entry(
    "BioBrick 0004: an inverter",
    "Gene circuits",
    0.01,
    simbolCircuits("bba_0004"),
  ),
  entry(
    "BioBrick 0005: two repressors",
    "Gene circuits",
    0.01,
    simbolCircuits("bba_0005"),
  ),
  entry(
    "BioBrick I5200: a ring of three",
    "Gene circuits",
    0.01,
    simbolCircuits("bba_i5200"),
  ),

  entry(
    "A signal every cell makes",
    "Signals between cells",
    0.01,
    signaling("single_gene"),
  ),
  entry(
    "Senders and receivers",
    "Signals between cells",
    0.01,
    signaling("communication"),
  ),
  entry(
    "Two strains that feed each other",
    "Signals between cells",
    0.01,
    signaling("mutualism"),
  ),
  entry(
    "BioBrick 0003: quorum sensing",
    "Signals between cells",
    0.01,
    simbolCircuits("bba_0003"),
  ),
  entry(
    "Quorum clock in a trap",
    "Signals between cells",
    0.005,
    daninoClock(),
  ),

  entry("Conjugation on contact", "Plasmids and contact", 0.02, conjugation()),
  entry(
    "Plasmid segregation",
    "Plasmids and contact",
    0.02,
    plasmidSegregation(),
  ),
];
