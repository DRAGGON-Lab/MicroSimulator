// The coupled model that a run solves, one law to a row, and what is proved of
// it, typeset when the site is built.

import katex from "katex";

// A quantity one calculation hands to another is colored wherever it is
// written, so it can be followed from the relation that produces it to the
// one that uses it.
const u = String.raw`\htmlClass{math-flow}{\mathbf{u}}`;
const c = String.raw`\htmlClass{math-solute}{c}`;
const uptake = String.raw`\htmlClass{math-uptake}{\dot B/Y}`;

export interface Relation {
  name: string;
  /** What kind of relation it is. */
  kind: string;
  /** The relation, in TeX here and as HTML once typeset. */
  equation: string;
  /** The page of the docs about it. */
  page: string;
}

const relations: Relation[] = [
  {
    name: "Viscous flow",
    kind: "Stokes–Brinkman equations",
    equation: String.raw`\mu\nabla^{2}${u}-\mu d\,${u}=\nabla p,\qquad\nabla\!\cdot${u}=0`,
    page: "/docs/engine/flow",
  },
  {
    name: "Solute transport",
    kind: "Advection–diffusion with uptake",
    equation: String.raw`\partial_t${c}=D\nabla^{2}${c}-\nabla\!\cdot(${u}\,${c})-${uptake}`,
    page: "/docs/engine/transport",
  },
  {
    name: "Cell growth",
    kind: "Elastic contact, load-dependent growth",
    equation: String.raw`N=k\,\max(\delta,0),\qquad\dot R=g(${c})\,f(F)\,(R+2r)`,
    page: "/docs/engine/mechanics",
  },
];

export interface Theorem {
  name: string;
  /** What the property means. */
  text: string;
  /** The statement, in TeX here and as HTML once typeset. */
  equation: string;
  /** Which models it is proved for. */
  scope: string;
  /** The page of the docs about it. */
  page: string;
}

const theorems: Theorem[] = [
  {
    name: "Well-posedness",
    text: "A model is well-posed if its equations have exactly one solution, which varies continuously with the starting state.",
    equation: String.raw`\exists!\,X_T(x_0,\omega),\quad X_T(x,\omega)\xrightarrow[x\to x_0]{}X_T(x_0,\omega)`,
    scope: "Proved in Lean for every valid model",
    page: "/docs/engine/well-posedness",
  },
  {
    name: "Convergence",
    text: "A numerical method converges if its results approach that solution as the grid and the time step are refined.",
    equation: String.raw`X_T^{h,\Delta t}\longrightarrow X_T\qquad\text{as }h,\Delta t\to0`,
    scope: "Proved in Lean for every valid model",
    page: "/docs/engine/convergence",
  },
];

function typeset(source: string): string {
  return katex.renderToString(source, {
    displayMode: true,
    strict: "ignore",
    trust: ({ command }) => command === "\\htmlClass",
  });
}

function typesetAll<T extends { equation: string }>(entries: T[]): T[] {
  return entries.map((entry) => ({
    ...entry,
    equation: typeset(entry.equation),
  }));
}

export function mathematics() {
  return {
    relations: typesetAll(relations),
    theorems: typesetAll(theorems),
  };
}
