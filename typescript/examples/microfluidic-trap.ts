// A cell trap fed by a flowing channel.
//
// Fresh nutrient enters at the channel inlet, is carried past the trap mouth
// by the device's flow, and reaches the colony by diffusion through the open
// trap face. Growth follows Monod kinetics on the local nutrient level and
// consumes nutrient at a fixed yield, and a cell elongates more slowly the
// larger the axial load its contacts put on it. The cells at the trap mouth
// keep growing, spill into the channel, and are carried to the outlet.

import {
  growthYield,
  linearLoad,
  model,
  monod,
  signal,
  strain,
  trapChannel,
  uniform,
  type ModelBuilder,
} from "../src/index.ts";

const flowSpeed = 20;
const cellRadius = 0.5;
// Lengths are micrometers. The device is 1.5 deep, half again a cell's
// diameter, so the colony is a monolayer, and the trap is 40 long by 20 wide.
const trap = [40, 20, 1.5] as const;
const channelWidth = 20;
const channelLength = 120;
// Every wall lies midway between two planes of lattice sites.
const spacing = [2, 2, 0.75] as const;
const nutrientDiffusion = 40;
const nutrientInlet = 10;
const baseGrowthRate = 1;
const nutrientHalfSaturation = 5;
const nutrientYield = 0.5;
// Elongation falls linearly with the axial load on a cell and stops here.
const growthStallLoad = 200;
// The trap is about as high as a cell is wide, so the medium drags on a cell
// there far harder than on one in open fluid.
const fluidDragFactor = 1e4;
// Cells carried this far along the channel from the trap leave the model.
const washoutDistance = channelLength * 0.5 - 10;

export function build(): ModelBuilder {
  const nutrient = signal("nutrient");
  const ecoli = strain("E. coli")
    .withRadius(cellRadius)
    .grows(
      monod(nutrient, { rate: baseGrowthRate, half: nutrientHalfSaturation }),
    )
    .consumes(nutrient, growthYield(nutrientYield))
    .dividesAt(uniform(3.2, 3.8), "XY");
  // The device is loaded flooded with fresh media before flow starts.
  const chip = trapChannel({ trap: [...trap], channelWidth, channelLength })
    .flowing(flowSpeed)
    .carrying(nutrient, {
      diffusion: nutrientDiffusion,
      inlet: nutrientInlet,
      initial: nutrientInlet,
    })
    .washingOutBeyond(washoutDistance)
    .resolvedAt([...spacing]);
  return model("microfluidic trap")
    .inside(chip)
    .inoculate(ecoli, [{ position: [trap[0] - 5, 0, 0], length: 3.5 }])
    .mechanics({
      fluidDragFactor,
      load: linearLoad(growthStallLoad),
    })
    .resolvingFlowEvery(5, { maxVolumeFraction: 0.5 });
}
