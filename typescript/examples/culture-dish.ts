// Colony growth confined to a round culture dish.
//
// The dish is a cylinder that holds the cells inside it: its barrel is the
// circular dish wall and its caps hold the colony in a shallow layer. The
// caps leave a cell diameter of play, so the colony stays essentially planar
// but is free to relieve crowding in z.

import {
  dish,
  model,
  strain,
  uniform,
  type Founder,
  type ModelBuilder,
} from "../src/index.ts";
import { between, seeded } from "./placement.ts";

const dishRadius = 30;
const dishHeight = 2;
const cellRadius = 0.5;
const founderCount = 5;

export function build({ seed = 0 }: { seed?: number } = {}): ModelBuilder {
  // The founders are scattered once, from the seed.
  const draw = seeded(seed);
  const founders: Founder[] = [];
  for (let index = 0; index < founderCount; index += 1) {
    const placement = between(draw, 0, 2 * Math.PI);
    // The square root spreads founders evenly over the seeded area and does
    // not crowd them toward the middle.
    const distance = dishRadius * 0.5 * Math.sqrt(draw());
    const angle = between(draw, 0, 2 * Math.PI);
    founders.push({
      position: [
        distance * Math.cos(placement),
        distance * Math.sin(placement),
        0,
      ],
      direction: [Math.cos(angle), Math.sin(angle), 0],
      length: 3.0 + 0.2 * index,
    });
  }

  const ecoli = strain("E. coli")
    .withRadius(cellRadius)
    .grows(1)
    .dividesAt(uniform(3.2, 3.8), "XY");
  return model("culture dish")
    .inside(dish({ radius: dishRadius, height: dishHeight }))
    .inoculate(ecoli, founders);
}
