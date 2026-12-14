// A model is written as a program in Python, C++, Rust, and TypeScript, and
// each program is read back as the model it states.

import { describe, expect, it } from "vitest";

import * as api from "../src/index.ts";
import {
  documentFrom,
  sameDocument,
  sourceIsWhole,
  sourceLanguages,
  sourceOf,
  SourceError,
  type Model,
  type Run,
  type SourceLanguage,
} from "../src/index.ts";
import { everything, stale } from "../scripts/sources.ts";
import { fixture, validDocuments } from "./fixtures.ts";

const documents = validDocuments()
  .filter((name) => !name.endsWith(".list.json"))
  .map(
    (name) =>
      [name, fixture("examples", name) as unknown as Model | Run] as const,
  )
  .filter(
    ([, document]) =>
      document.kind === "Model" || document.spec.model !== undefined,
  );

// Runs a TypeScript program against the builders and gives the model it
// states.
function run(text: string): Model {
  const body = text
    .replace(
      /^import \{([^}]*)\} from "@microsimulator\/model";/m,
      "const {$1} = api;",
    )
    .replace("export function build", "function build");
  const build = new Function("api", `${body}\nreturn build();`) as (
    held: typeof api,
  ) => api.ModelBuilder;
  return build(api).document();
}

describe("a model as source text", () => {
  it.each(documents)(
    "%s reads back as itself from every language",
    (_, document) => {
      for (const language of sourceLanguages) {
        const text = sourceOf(document, language);
        expect(
          sameDocument(documentFrom(text, language, document), document),
          language,
        ).toBe(true);
      }
    },
  );

  it("emits overrides only, even when given a fully resolved model", () => {
    const model: Model = {
      apiVersion: api.apiVersion,
      kind: "Model",
      metadata: { name: "overrides" },
      spec: {
        strains: [{ name: "rod", founders: [{}] }],
        mechanics: { pairResistance: 0.125 },
        numerics: { signals: { solver: { maxIterations: 37 } } },
      },
    };
    const resolved = api.normalizeDocument(model) as Model;
    for (const language of sourceLanguages) {
      const text = sourceOf(resolved, language);
      expect(text).toBe(sourceOf(model, language));
      expect(text).not.toMatch(
        /roof|wall_?stiffness|contact_?stiffness|with_?radius/i,
      );
      expect(text).toContain("0.125");
      expect(text).toContain("37");
      expect(
        sameDocument(documentFrom(text, language, model), model),
        language,
      ).toBe(true);
    }
  });

  it("preserves pair resistance in all four languages", () => {
    const document = everything();
    document.spec!.mechanics = { pairResistance: 0.125 };
    for (const language of sourceLanguages) {
      const text = sourceOf(document, language);
      expect(text).toContain("0.125");
      expect(
        sameDocument(documentFrom(text, language, document), document),
        language,
      ).toBe(true);
    }
    expect(sameDocument(run(sourceOf(document, "typescript")), document)).toBe(
      true,
    );
  });

  it("preserves each division rule, including an explicit opt-out, in all languages", () => {
    const document = everything();
    const spec = document.spec!;
    spec.divisionOrientation = api.isotropicTurn(
      api.normal(0, 0.01).atMost(0.03),
    );
    const [first, second] = spec.strains!;
    delete first!.jitter;
    first!.divisionOrientation = api.exactOrientation();
    second!.divisionOrientation = api.planarTurn(0.02, [1, 2, 3]);
    for (const language of sourceLanguages) {
      const text = sourceOf(document, language);
      expect(
        sameDocument(documentFrom(text, language, document), document),
        language,
      ).toBe(true);
    }
    expect(sameDocument(run(sourceOf(document, "typescript")), document)).toBe(
      true,
    );
    expect(() => api.planarTurn(0.1, [0, 0, 0])).toThrow("nonzero");
    expect(() =>
      api
        .strain("a")
        .dividesAt(4, "None")
        .divisionOrientation(api.exactOrientation())
        .toJSON(),
    ).toThrow("jitter");
  });

  it("states everything a builder can, in every language", () => {
    const document = everything();
    expect(sourceIsWhole(document)).toBe(true);
    for (const language of sourceLanguages) {
      const text = sourceOf(document, language);
      expect(
        sameDocument(documentFrom(text, language, document), document),
        language,
      ).toBe(true);
      // The text is the same when written again from what was read.
      expect(
        sourceOf(documentFrom(text, language, document), language),
        language,
      ).toBe(text);
    }
  });

  it.each(documents.filter(([, document]) => document.kind === "Model"))(
    "%s runs as TypeScript and states itself",
    (_, document) => {
      const stated = run(sourceOf(document, "typescript"));
      expect(
        sameDocument(
          documentFrom(sourceOf(stated, "typescript"), "typescript", document),
          document,
        ),
      ).toBe(true);
    },
  );

  it("runs everything as TypeScript", () => {
    const document = everything();
    expect(sameDocument(run(sourceOf(document, "typescript")), document)).toBe(
      true,
    );
  });

  it("is the text of the programs under tests/source", () => {
    // The test suites of Python, C++, and Rust run those programs.
    expect(stale(), "run: pnpm sources").toEqual([]);
  });

  it("keeps what no builder states", () => {
    const document = fixture(
      "examples",
      "trap-channel.model.json",
    ) as unknown as Model;
    expect(document.spec?.extensions).toBeDefined();
    const back = documentFrom(sourceOf(document, "python"), "python", document);
    expect(back.spec?.extensions).toEqual(document.spec?.extensions);
    expect(back.metadata).toEqual(document.metadata);

    // A run keeps its own settings, and takes the model the text states.
    const held = fixture("examples", "colony.run.json") as unknown as Run;
    const text = sourceOf(held, "rust").replace("grows(0.5)", "grows(0.75)");
    const edited = documentFrom(text, "rust", held);
    expect(edited.spec.seed).toBe(held.spec.seed);
    expect(edited.spec.stop).toEqual(held.spec.stop);
    expect(edited.spec.model?.spec?.strains?.[0]?.growth).toBe(0.75);
  });

  it("says when the text cannot state the whole of a model", () => {
    const document = everything();
    // No builder states how a colony resists a flow that is never re-solved.
    const { numerics: _, ...spec } = document.spec ?? {};
    expect(
      sourceIsWhole({
        ...document,
        spec: { ...spec, flowFeedback: { hindrance: 7 } },
      }),
    ).toBe(false);
    expect(sourceIsWhole(document)).toBe(true);
  });
});

const written: Record<SourceLanguage, string> = {
  python: `import microsimulator as ms

nutrient = ms.Signal("nutrient")

ecoli = (
    ms.Strain("E. coli")
    .grows(ms.monod(nutrient, rate=1.0, half=5.0))
    .consumes(nutrient, ms.growth_yield(0.5))
    .divides_at(ms.uniform(3.2, 3.8), ms.Jitter.XY)
)

chip = (
    ms.TrapChannel(trap=(40, 20, 1.5), channel_width=20)
    .flowing(20.0)
    .carrying(nutrient, ms.Medium(diffusion=40, inlet=10, initial=10))
    .washing_out_beyond(50.0)
)

model = (
    ms.Model.builder("trap")
    .seed(42)
    .inside(chip)
    .inoculate(ecoli, [ms.Founder(position=(35, 0, 0), length=3.5)])
    .mechanics(ms.Mechanics(load=ms.linear_load(200.0)))
    .build()
)

model.run(steps=1000, dt=0.02, output="trap.json")`,
  cpp: `#include <microsimulator/microsimulator.hpp>

namespace ms = microsimulator;

int main() {
  const ms::Signal nutrient{"nutrient"};

  auto ecoli = ms::Strain{"E. coli"}
                   .grows(ms::monod(nutrient, {.rate = 1.0F, .half = 5.0F}))
                   .consumes(nutrient, ms::growth_yield(0.5F))
                   .divides_at(ms::uniform(3.2F, 3.8F), ms::Jitter::xy);

  auto chip = ms::TrapChannel{.trap = {40, 20, 1.5F}, .channel_width = 20}
                  .flowing(20.0F)
                  .carrying(nutrient, {.diffusion = 40, .inlet = 10, .initial = 10})
                  .washing_out_beyond(50.0F);

  auto model = ms::Model::builder("trap")
                   .seed(42)
                   .inside(chip)
                   .inoculate(ecoli, {{.position = {35, 0, 0}, .length = 3.5F}})
                   .mechanics({.load = ms::linear_load(200.0F)})
                   .build();

  model.run({.steps = 1000, .dt = 0.02F, .output = "trap.json"});
}`,
  rust: `use microsimulator::model::*;

fn main() {
    let nutrient = signal("nutrient");

    // A strain that grows on the nutrient.
    let ecoli = strain("E. coli")
        .grows(monod(&nutrient, 1.0, 5.0))
        .consumes(&nutrient, growth_yield(0.5))
        .divides_at(uniform(3.2, 3.8), Jitter::Xy);

    let device = TrapChannelDevice::default()
        .trap([40.0, 20.0, 1.5])
        .channel_width(20.0);
    let medium = Medium::default().diffusion(40.0).inlet(10.0).initial(10.0);
    let chip = trap_channel(device)
        .flowing(20.0)
        .carrying(&nutrient, medium)
        .washing_out_beyond(50.0);

    let founder = Founder::default().position([35.0, 0.0, 0.0]).length(3.5);
    let mechanics = Mechanics::default()
        .load(linear_load(200.0));

    model("trap")
        .inside(chip)
        .inoculate(&ecoli, [founder])
        .mechanics(mechanics)
}`,
  typescript: `import {
  growthYield,
  linearLoad,
  model,
  monod,
  signal,
  strain,
  trapChannel,
  uniform,
} from "@microsimulator/model";

const nutrient = signal("nutrient");

const ecoli = strain("E. coli")
  .grows(monod(nutrient, { rate: 1, half: 5 }))
  .consumes(nutrient, growthYield(0.5))
  .dividesAt(uniform(3.2, 3.8), "XY");

const chip = trapChannel({ trap: [40, 20, 1.5], channelWidth: 20 })
  .flowing(20)
  .carrying(nutrient, { diffusion: 40, inlet: 10, initial: 10 })
  .washingOutBeyond(50);

const trap = model("trap")
  .inside(chip)
  .inoculate(ecoli, [{ position: [35, 0, 0], length: 3.5 }])
  .mechanics({ load: linearLoad(200) });

await trap.run({
  seed: 42,
  timeStep: 0.02,
  stop: { steps: 1000 },
  output: { path: "trap.json" },
});`,
};

describe("a program written by hand", () => {
  const empty: Model = {
    apiVersion: api.apiVersion,
    kind: "Model",
    metadata: { name: "trap" },
  };
  const stated = documentFrom(written.typescript, "typescript", empty);

  it.each(sourceLanguages)("states the same trap in %s", (language) => {
    const read = documentFrom(written[language], language, empty);
    expect(api.validateDocument(read)).toEqual([]);
    expect(sameDocument(read, stated)).toBe(true);
  });

  const at = (language: SourceLanguage, text: string): [string, string] => {
    try {
      documentFrom(text, language, empty);
    } catch (error) {
      if (error instanceof SourceError) {
        return [error.message, text.slice(error.from, error.to)];
      }
      throw error;
    }
    return ["", ""];
  };

  it("says what is wrong, and where", () => {
    expect(
      at("python", written.python.replace(".flowing(20.0)", ".flowing(fast)")),
    ).toEqual(["nothing is named `fast`", "fast"]);
    expect(at("python", written.python.replace(".grows(", ".grow("))[1]).toBe(
      "grow",
    );
    expect(
      at("python", written.python.replace(".grows(", ".grow("))[0],
    ).toContain("a strain has no verb `grow`: it has with_radius, grows");
    expect(
      at("typescript", written.typescript.replace("channelWidth", "width"))[0],
    ).toContain("a trap channel has no member `width`");
    expect(
      at("cpp", written.cpp.replace("ms::Jitter::xy", "ms::Jitter::sideways")),
    ).toEqual(["one of None, XY, XYZ belongs here", "ms::Jitter::sideways"]);
    expect(
      at("rust", written.rust.replace("uniform(3.2, 3.8)", "uniform(3.2)"))[0],
    ).toBe("`uniform` takes 2 values, and 1 are given");
    expect(
      at(
        "rust",
        written.rust.replace(
          "let nutrient",
          "for x in 0..3 {}\n    let nutrient",
        ),
      )[1],
    ).not.toBe("");
    expect(at("python", "import microsimulator as ms\n")[0]).toBe(
      "the text states no model",
    );
    expect(at("typescript", 'const x = signal("a";')[0]).toContain(
      "belongs here",
    );
  });
});
