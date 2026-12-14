import { expect, it } from "vitest";

import { examples } from "../src/library/examples.ts";

it.each([
  ["One cell, no mechanics", 0.05, "1% per step"],
  ["Growth, division, removal", 0.2, "divides on step 2"],
] as const)(
  "keeps the instructions for %s with their time step",
  (title, dt, instruction) => {
    const example = examples.find((item) => item.title === title);
    expect(example?.timeStep).toBe(dt);
    expect(example?.document.spec?.description).toContain(instruction);
  },
);
