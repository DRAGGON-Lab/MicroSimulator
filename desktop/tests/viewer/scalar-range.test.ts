import { describe, expect, it } from "vitest";
import { mapScalarColors, viridis } from "../../src/viewer/color.ts";
import {
  normalizeScalar,
  resolveScalarRange,
  validateScalarRange,
} from "../../src/viewer/scalar-range.ts";

const fixed = { mode: "fixed" as const, minimum: 0, maximum: 10 };

describe("scalar normalization", () => {
  it("keeps shared values identical across different frame and slice extrema", () => {
    const first = mapScalarColors([2, 4], fixed);
    const second = mapScalarColors([2, 40], fixed);
    expect(first.colors[0]).toEqual(second.colors[0]);
    expect(first.colors[0]).toEqual(viridis(0.2));
    expect(second.colors[1]).toEqual(viridis(1));
  });
  it("clips display intensity without modifying negative/out-of-range data", () => {
    const values = Object.freeze([-30, -10, 0, 10, 300]);
    expect(
      mapScalarColors(values, { mode: "fixed", minimum: -10, maximum: 10 })
        .colors,
    ).toEqual([viridis(0), viridis(0), viridis(0.5), viridis(1), viridis(1)]);
    expect(values).toEqual([-30, -10, 0, 10, 300]);
  });
  it("represents automatic empty data without invented extrema", () => {
    expect(mapScalarColors([])).toEqual({
      colors: [],
      range: { mode: "automatic", minimum: null, maximum: null, count: 0 },
    });
    expect(mapScalarColors([], fixed)).toEqual({
      colors: [],
      range: { ...fixed, count: 0 },
    });
  });
  it("uses the midpoint for constant automatic data and fixed bounds for constant fixed data", () => {
    expect(mapScalarColors([7, 7]).colors).toEqual([
      viridis(0.5),
      viridis(0.5),
    ]);
    expect(mapScalarColors([7, 7], fixed).colors).toEqual([
      viridis(0.7),
      viridis(0.7),
    ]);
    expect(resolveScalarRange([7, 7])).toMatchObject({
      minimum: 7,
      maximum: 7,
    });
  });
  it("rejects non-finite source values rather than generating NaN colors", () => {
    for (const invalid of [NaN, Infinity, -Infinity]) {
      expect(() => mapScalarColors([invalid])).toThrow("must be finite");
      expect(() =>
        normalizeScalar(invalid, resolveScalarRange([0, 1])),
      ).toThrow("must be finite");
    }
  });
  it("handles extreme finite bounds without overflowing normalization", () => {
    const range = resolveScalarRange([-Number.MAX_VALUE, 0, Number.MAX_VALUE], {
      mode: "fixed",
      minimum: -Number.MAX_VALUE,
      maximum: Number.MAX_VALUE,
    });
    expect(normalizeScalar(0, range)).toBe(0.5);
    expect(normalizeScalar(-Number.MAX_VALUE / 2, range)).toBe(0.25);
    expect(normalizeScalar(Number.MAX_VALUE / 2, range)).toBe(0.75);
    const tiny = resolveScalarRange([0], {
      mode: "fixed",
      minimum: 0,
      maximum: Number.MIN_VALUE,
    });
    expect(normalizeScalar(Number.MIN_VALUE, tiny)).toBe(1);
  });
});

describe("fixed range validation", () => {
  it("rejects infinite, missing, equal and reversed bounds", () => {
    for (const [minimum, maximum] of [
      [NaN, 2],
      [0, Infinity],
      [2, 2],
      [3, 2],
    ]) {
      expect(() =>
        validateScalarRange({
          mode: "fixed",
          minimum: minimum!,
          maximum: maximum!,
        }),
      ).toThrow(RangeError);
    }
  });
});
