import { describe, expect, it } from "vitest";

import { build as batchModel } from "../examples/batch-model.ts";
import { build as cultureDish } from "../examples/culture-dish.ts";
import { build as microfluidicTrap } from "../examples/microfluidic-trap.ts";
import { build as minimalModel } from "../examples/minimal-model.ts";
import { build as namedChannels } from "../examples/named-channels.ts";
import { build as replayDemo } from "../examples/replay-demo.ts";
import { build as biophysics } from "../examples/tutorials/biophysics.ts";
import { build as conjugation } from "../examples/tutorials/conjugation.ts";
import { build as daninoClock } from "../examples/tutorials/danino-clock.ts";
import { build as geneExpression } from "../examples/tutorials/gene-expression.ts";
import { build as pillarChannel } from "../examples/tutorials/pillar-channel.ts";
import { build as plasmidSegregation } from "../examples/tutorials/plasmid-segregation.ts";
import { build as signaling } from "../examples/tutorials/signaling.ts";
import { build as simbolCircuits } from "../examples/tutorials/simbol-circuits.ts";
import {
  canonicalJson,
  normalizeDocument,
  resolveDocument,
  validateDocument,
  type Model,
  type ModelBuilder,
} from "../src/index.ts";
import { fixture } from "./fixtures.ts";

type Example = readonly [fixture: string, build: () => ModelBuilder];

// Each program under examples/ and the fixture of the specification that
// holds the model the Python program of the same name declares.
const examples: readonly Example[] = [
  ["example-microfluidic-trap", microfluidicTrap],
  ["example-named-channels", namedChannels],
  ["example-replay-demo", replayDemo],
  ["tutorial-biophysics", biophysics],
  ["tutorial-conjugation", conjugation],
  ["tutorial-danino-clock", daninoClock],
  ["tutorial-gene-expression", geneExpression],
  ["tutorial-pillar-channel", pillarChannel],
  ["tutorial-plasmid-segregation", plasmidSegregation],
  ["tutorial-signaling", signaling],
  ["tutorial-simbol-circuits", simbolCircuits],
];

// The examples that place their founders with random draws from a seed. A
// program in another language draws other numbers, so these declare the
// fixture's model but for where its founders lie.
const placed: readonly Example[] = [
  ["example-batch-model", batchModel],
  ["example-culture-dish", cultureDish],
  ["example-minimal-model", minimalModel],
];

function withoutPlacement(document: Model): Model {
  const copy = structuredClone(document);
  for (const strain of copy.spec?.strains ?? []) {
    for (const founder of strain.founders ?? []) {
      delete founder.position;
      delete founder.direction;
    }
  }
  return copy;
}

describe("an example", () => {
  it.each(examples)("%s declares the model of its fixture", (name, build) => {
    const document = build().document();
    expect(validateDocument(document)).toEqual([]);
    expect(canonicalJson(normalizeDocument(document))).toBe(
      canonicalJson(
        normalizeDocument(fixture("examples", `${name}.model.json`)),
      ),
    );
  });

  it.each(placed)(
    "%s declares the model of its fixture, but for where founders lie",
    (name, build) => {
      const document = build().document();
      expect(validateDocument(document)).toEqual([]);
      const expected = fixture("examples", `${name}.model.json`);
      expect(
        canonicalJson(withoutPlacement(normalizeDocument(document) as Model)),
      ).toBe(
        canonicalJson(withoutPlacement(normalizeDocument(expected) as Model)),
      );
    },
  );

  it("places its founders the same way for the same seed", () => {
    const first = canonicalJson(cultureDish({ seed: 7 }).document());
    expect(canonicalJson(cultureDish({ seed: 7 }).document())).toBe(first);
    expect(canonicalJson(cultureDish({ seed: 8 }).document())).not.toBe(first);
  });

  it("writes a run that resolves to itself", () => {
    const run = microfluidicTrap().runDocument({
      seed: 42,
      stop: { steps: 200 },
    });
    expect(validateDocument(run)).toEqual([]);
    expect(canonicalJson(resolveDocument(run))).toBe(
      canonicalJson(normalizeDocument(run)),
    );
  });

  it.each([
    [
      "biophysics",
      ["two_types", "short_cells", "competition", "box"].map((scenario) =>
        biophysics(scenario as never),
      ),
    ],
    [
      "gene expression",
      ["unit_rate_constitutive", "dilution", "derepression", "oscillator"].map(
        (scenario) => geneExpression(scenario as never),
      ),
    ],
    [
      "signaling",
      ["communication", "mutualism"].map((scenario) =>
        signaling(scenario as never),
      ),
    ],
    [
      "circuits",
      ["bba_0002", "bba_0003", "bba_0004", "bba_0005", "bba_i5200"].map(
        (circuit) => simbolCircuits(circuit as never),
      ),
    ],
  ])("%s states a valid model in every scenario", (_, builders) => {
    for (const builder of builders) {
      expect(validateDocument(builder.document())).toEqual([]);
    }
  });
});
