// The three calculations of a run and the relation each one solves, typeset
// when the site is built.

import katex from "katex";

// A quantity one calculation hands to another is colored wherever it is
// written, so it can be followed from the relation that produces it to the
// one that uses it.
const u = String.raw`\htmlClass{math-flow}{\mathbf{u}}`;
const c = String.raw`\htmlClass{math-solute}{c}`;
const uptake = String.raw`\htmlClass{math-uptake}{\dot B/Y}`;

const calculations = [
  {
    name: "Viscous flow",
    relation: "Stokes–Brinkman equations",
    equation: String.raw`\mu\nabla^{2}${u}-\mu d\,${u}=\nabla p,\qquad\nabla\!\cdot${u}=0`,
    text: "Medium creeps through the device from its inlets to its outlets, and attached biomass resists it.",
    symbols: [
      [u, "Fluid velocity"],
      ["p", "Pressure"],
      [String.raw`\mu`, "Viscosity"],
      ["d", "Biomass drag"],
    ],
  },
  {
    name: "Solute transport",
    relation: "Advection–diffusion with uptake",
    equation: String.raw`\partial_t${c}=D\nabla^{2}${c}-\nabla\!\cdot(${u}\,${c})-${uptake}`,
    text: "Each solute diffuses, is carried by the flow, and is drawn down by the cells in proportion to the biomass they gain.",
    symbols: [
      [c, "Solute concentration"],
      ["D", "Diffusivity"],
      [String.raw`\htmlClass{math-uptake}{B}`, "Cell biomass"],
      [String.raw`\htmlClass{math-uptake}{Y}`, "Biomass yield"],
    ],
  },
  {
    name: "Cell growth",
    relation: "Unilateral contact, load-dependent growth",
    equation: String.raw`0\le\lambda_j\perp s_j\ge0,\qquad\dot l=g(${c})\,f(F)\,l`,
    text: "Rods and walls cannot overlap, and a contact carries force only while its surfaces touch. A rod elongates at a rate set by the nutrient it samples and slowed by the load on its ends.",
    symbols: [
      [String.raw`\lambda_j`, "Contact force"],
      ["s_j", "Contact gap"],
      ["l", "Rod length"],
      ["F", "Axial load"],
    ],
  },
] as const;

function typeset(source: string, displayMode: boolean): string {
  return katex.renderToString(source, {
    displayMode,
    strict: "ignore",
    trust: ({ command }) => command === "\\htmlClass",
  });
}

export interface Calculation {
  name: string;
  relation: string;
  text: string;
  /** The relation, as HTML. */
  equation: string;
  symbols: { symbol: string; meaning: string }[];
}

export function mathematics(): Calculation[] {
  return calculations.map((calculation) => ({
    name: calculation.name,
    relation: calculation.relation,
    text: calculation.text,
    equation: typeset(calculation.equation, true),
    symbols: calculation.symbols.map(([symbol, meaning]) => ({
      symbol: typeset(symbol, false),
      meaning,
    })),
  }));
}
