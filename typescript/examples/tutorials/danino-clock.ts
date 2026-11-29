// The Danino quorum-sensing clock in a flow-fed microfluidic trap.
//
// Each cell makes LuxI, which makes the signal AHL, and AiiA, which removes
// it, and reports the same activation with GFP; all three respond to the AHL
// around the cell. Media flows along the channel: it delivers nutrient,
// carries secreted AHL downstream, and washes out cells that escape the trap.
// At a fixed cadence the flow is solved again against the drag of the cells
// attached to the device.

import {
  cell,
  Expr,
  growthYield,
  max,
  model,
  monod,
  noisy,
  signal,
  species,
  strain,
  trapChannel,
  uniform,
  type ModelBuilder,
} from "../../src/index.ts";

const flowSpeed = 20;
// The trap is 120 deep, 30 wide, and 6 high, beside a channel 40 wide and
// 240 long.
const trap = [120, 30, 6] as const;
const channelWidth = 40;
const channelLength = 240;
// Two lattice layers span the trap's six-micrometer depth exactly, so its
// fluid volume is the device's.
const spacing = [4, 4, 3] as const;
const cellRadius = 0.5;
// Cells leave the analysis region well before the channel's end. Flow here is
// compressed relative to growth, so a cell swept the full channel length
// would divide several times on the way out.
const washoutDistance = 40;
// The clock's rate constants share one scale. Growth sets the model's unit of
// time, so the scale places the clock's period relative to a doubling: this
// value gives about two doubling times.
const clockRate = 25;
// AiiA's removal of AHL, per unit of each. It is a loss proportional to the
// AHL already there, so the strain declares it as degradation.
const ahlRemoval = 1;
// The AHL concentration at which the Hill response is half activated.
const ahlThreshold = 4;
// AHL crosses the trap in about the square of its width over this
// coefficient. Much below this the trap oscillates in independent patches
// and not as one quorum.
const ahlDiffusion = 10_000;
const nutrientDiffusion = 20;
const nutrientInlet = 10;
const baseGrowthRate = 1;
const nutrientHalfSaturation = 5;
const nutrientYield = 0.5;
// Resistance feedback uses only fixed cells. Free cells do not form a matrix.
const resolveInterval = 400;
const dragCoefficient = 100;
// How often AiiA is spread into the lattice's AHL loss.
const removalInterval = 10;

const n = Expr.of;

export function build(): ModelBuilder {
  const ahl = signal("AHL");
  const nutrient = signal("nutrient");
  const luxi = species("LuxI");
  const aiia = species("AiiA");
  const gfp = species("GFP");

  // Negative levels, which a large step can leave behind, count as none.
  const sensed = max(ahl, 0);
  const sensedCubed = sensed.toThe(3);
  const hill = sensedCubed.over(n(ahlThreshold ** 3).plus(sensedCubed));
  const activated = n(clockRate).times(n(0.02).plus(n(8).times(hill)));
  const decaying = (protein: Expr, rate: number) =>
    activated.minus(n(clockRate * rate).times(max(protein, 0)));
  const clock = strain("clock")
    .withRadius(cellRadius)
    .grows(
      monod(nutrient, { rate: baseGrowthRate, half: nutrientHalfSaturation }),
    )
    .consumes(nutrient, growthYield(nutrientYield))
    .expresses(luxi, decaying(luxi, 1.2))
    .expresses(aiia, decaying(aiia, 0.3))
    .expresses(gfp, decaying(gfp, 0.5))
    .secretes(
      ahl,
      n(clockRate * 8)
        .times(max(luxi, 0))
        .times(cell.volume),
    )
    .degrades(ahl, n(clockRate * ahlRemoval).times(max(aiia, 0)))
    .dividesAt(uniform(3.2, 3.8), "XY")
    // Each daughter's share of every protein is its parent's level, give or
    // take a tenth.
    .inheriting([luxi, aiia, gfp], noisy(0.9, 1.1))
    .startingWith(luxi, uniform(0, 0.2))
    .startingWith(aiia, uniform(0, 0.2))
    .startingWith(gfp, 0);

  // The device is loaded flooded with fresh media before flow starts; AHL
  // starts at zero everywhere.
  const chip = trapChannel({ trap: [...trap], channelWidth, channelLength })
    .flowing(flowSpeed)
    .carrying(ahl, { diffusion: ahlDiffusion })
    .carrying(nutrient, {
      diffusion: nutrientDiffusion,
      inlet: nutrientInlet,
      initial: nutrientInlet,
    })
    .washingOutBeyond(washoutDistance)
    .resolvedAt([...spacing]);
  return (
    model("danino clock")
      .inside(chip)
      // The founder sits five micrometers in front of the trap's back wall.
      .inoculate(clock, [{ position: [trap[0] - 5, 0, 0], length: 3.5 }])
      .mechanics({ flowDrift: true })
      .resolvingFlowEvery(resolveInterval, {
        drag: dragCoefficient,
        fixedCellsOnly: true,
      })
      .refreshingDegradationEvery(removalInterval)
  );
}
