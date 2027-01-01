import { expect, it } from "vitest";

import cases from "../../tests/fixtures/eps-materials.json" with { type: "json" };
import { Environment, model, signal, strain } from "../src/index.ts";

function material(kind: string) {
  const bare = signal("EPS");
  if (kind === "plain") return bare;
  const half = kind === "equivalent" ? Math.fround(0.05) : 0.05;
  const eps = bare.withCoating(2, half, 0, {
    bindingRate: 0,
    releaseRate: kind === "other" ? 1 : 0,
    saturationDensity: 0.5,
  });
  if (kind === "equivalent") return eps.withViscosity(0);
  if (kind === "expression") return eps.withRelativeViscosity(bare.plus(1));
  if (kind === "differentExpression")
    return eps.withRelativeViscosity(bare.times(2).plus(1));
  return eps;
}

const conflict = "conflicting coating definitions for 'EPS'";

it("checks the coating of a reused medium against its signal", () => {
  const medium = { diffusion: 1, coating: material("other").coating };
  expect(() => new Environment().carrying(material("eps"), medium)).toThrow(
    conflict,
  );
});

it.each(cases)(
  "resolves EPS media $media and exchange $exchange",
  ({ media, exchange, accepted }) => {
    function build() {
      const env = new Environment();
      media.forEach((kind, i) =>
        env.carrying(material(kind), { diffusion: i + 1 }),
      );
      const source = strain("source");
      exchange.forEach((kind, i) => source.secretes(material(kind), i + 1));
      return model("identity").inoculate(source).inside(env);
    }
    if (!accepted) {
      expect(() => build().document()).toThrow(conflict);
      expect(() => build().runDocument()).toThrow(conflict);
      return;
    }
    const builder = build();
    const { spec } = builder.document();
    expect(builder.runDocument().spec.model.spec).toEqual(spec);
    expect(spec?.environment?.media).toHaveLength(1);
    const held = spec?.environment?.media?.[0];
    expect(held?.diffusion).toBe(media.length);
    expect(!!held?.coating).toBe(media.some((k) => k !== "plain"));
    expect(spec?.strains?.[0]?.exchange).toEqual([
      { name: "EPS", value: exchange.length },
    ]);
  },
);

it("checks consumption and degradation against the medium", () => {
  const env = new Environment().carrying(material("eps"), { diffusion: 1 });
  for (const source of [
    strain("sink").consumes(material("other"), 1),
    strain("sink").degrades(material("other"), 1),
  ]) {
    expect(() =>
      model("sink").inside(env).inoculate(source).document(),
    ).toThrow(conflict);
  }
});
