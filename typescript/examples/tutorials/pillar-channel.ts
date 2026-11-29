// Colonies seeded on a pillar array in a flowing channel.
//
// The device is a monolayer channel crossed by a staggered array of
// cylindrical pillars, geometry with no analytic flow profile, so the field
// comes from the numerical solve, which routes the media around every pillar.
// Founder cells are fixed in pillar wakes; each division keeps the mother
// attached and releases the daughter into the stream, which carries it
// between the pillars and washes it out at the end of the channel.

import {
  chamber,
  growthYield,
  model,
  monod,
  signal,
  strain,
  uniform,
  type Environment,
  type ModelBuilder,
} from "../../src/index.ts";

const channelHalfWidth = 40;
const channelHalfLength = 120;
const channelHalfHeight = 3;
const pillarRadius = 10;
const pillars = [
  [-20, -60],
  [20, -60],
  [0, 0],
  [-20, 60],
  [20, 60],
] as const;
const flowSpeed = 20;
const cellRadius = 0.5;
const washoutDistance = channelHalfLength - 10;
// Adhesion sites in pillar wakes; the anchored cell of each lineage stays
// within a cell length of its site.
const founderSites = [
  [-20, -46],
  [20, -46],
  [0, 14],
] as const;
const nutrientDiffusion = 40;
const nutrientInlet = 10;
const baseGrowthRate = 1;
const nutrientHalfSaturation = 5;
const nutrientYield = 0.5;
// Resistance feedback uses only fixed cells. Free cells do not form a matrix.
const resolveInterval = 100;
const dragCoefficient = 100;

// The channel as a box that holds the cells in, and the pillars that keep
// them out. The same walls are solid to the medium: a lattice site outside
// the channel or inside a pillar carries no signal and no flow.
function device(): Environment {
  return chamber({
    boxes: [
      {
        center: [0, 0, 0],
        halfExtents: [channelHalfWidth, channelHalfLength, channelHalfHeight],
        coefficient: 1,
        allowedRegion: "Inside",
      },
    ],
    cylinders: pillars.map(([x, y]) => ({
      center: [x, y, 0],
      radius: pillarRadius,
      halfHeight: channelHalfHeight + 1,
      coefficient: 1,
      allowedRegion: "Outside",
    })),
    // The lattice reaches one site past the side walls, the floor, and the
    // roof, and its end faces along y are the channel's inlet and outlet.
    lattice: {
      origin: [-42, -118, -4.5],
      shape: [22, 60, 4],
      spacing: [4, 4, 3],
    },
    wallsBlockSignals: true,
    yFlowFaces: true,
  });
}

export function build(): ModelBuilder {
  const nutrient = signal("nutrient");
  // Daughters inherit adhesion. The daughter nearer the adhesion site stays
  // attached and the other is released into the stream, which keeps the
  // attached lineage at its wake.
  const biofilm = strain("biofilm")
    .withRadius(cellRadius)
    .grows(
      monod(nutrient, { rate: baseGrowthRate, half: nutrientHalfSaturation }),
    )
    .consumes(nutrient, growthYield(nutrientYield))
    .dividesAt(uniform(3.2, 3.8), "XY")
    .anchoring();
  // The device is loaded flooded with fresh media before flow starts.
  const channel = device()
    .flowing(flowSpeed)
    .carrying(nutrient, {
      diffusion: nutrientDiffusion,
      inlet: nutrientInlet,
      initial: nutrientInlet,
    })
    .washingOutBeyond(washoutDistance);
  return model("pillar channel")
    .inside(channel)
    .inoculate(
      biofilm,
      founderSites.map(([x, y]) => ({
        position: [x, y, 0],
        direction: [0, 1, 0],
        length: 3.5,
        fixed: true,
      })),
    )
    .mechanics({ flowDrift: true })
    .resolvingFlowEvery(resolveInterval, {
      drag: dragCoefficient,
      fixedCellsOnly: true,
    });
}
