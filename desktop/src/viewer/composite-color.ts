import { Color, SRGBColorSpace } from "three";
import type { Ground, RGB } from "./color.ts";
import { channelLabel, type SceneFrame } from "./scene.ts";
import {
  normalizeScalar,
  resolveScalarRange,
  type ResolvedScalarRange,
  type ScalarRangeConfig,
} from "./scalar-range.ts";

export const COMPOSITE_NEUTRAL: RGB = [0.55, 0.6, 0.58];
export interface CompositeChannelConfig {
  readonly index: number;
  readonly enabled: boolean;
  /** A six-digit CSS hexadecimal color in sRGB display space. */
  readonly tint: string;
  readonly range: ScalarRangeConfig;
}
export interface CompositeChannelLegend {
  readonly index: number;
  readonly label: string;
  readonly tint: string;
  readonly range: ResolvedScalarRange;
}

export function validateTint(tint: string): void {
  if (!/^#[0-9a-fA-F]{6}$/.test(tint))
    throw new RangeError(
      "Use a six-digit hexadecimal tint, for example #ff0000.",
    );
}

type ChannelGroup = "species" | "signals";

/**
 * Blend the enabled channels of one group into one sRGB display color per
 * item. `valuesOf(index)` gives a channel's value for every item.
 *
 * On a dark ground the channels add as light does: nothing is black, and a
 * channel at its most is its tint. On a light ground they take from white
 * as inks do: nothing is white, a channel at its most is its tint, and
 * channels that overlap darken.
 */
function mapComposite(
  frame: SceneFrame,
  group: ChannelGroup,
  channelCount: number,
  itemCount: number,
  valuesOf: (index: number) => readonly number[],
  configuration: readonly CompositeChannelConfig[],
  ground: Ground = "dark",
): { colors: readonly RGB[]; channels: readonly CompositeChannelLegend[] } {
  const name = group === "species" ? "species" : "signal";
  const seen = new Set<number>();
  const active = configuration.filter((channel) => channel.enabled);
  for (const channel of active) {
    if (
      !Number.isSafeInteger(channel.index) ||
      channel.index < 0 ||
      channel.index >= channelCount
    )
      throw new RangeError(`${name} channel ${channel.index} is out of range`);
    if (seen.has(channel.index))
      throw new RangeError(`duplicate ${name} channel ${channel.index}`);
    seen.add(channel.index);
    validateTint(channel.tint);
  }
  // Canonical summation order makes results bitwise independent of UI order.
  const resolved = active
    .toSorted((a, b) => a.index - b.index)
    .map((channel) => {
      const values = valuesOf(channel.index);
      return {
        channel,
        values,
        tint: new Color(channel.tint), // Three.js decodes CSS sRGB into linear RGB.
        range: resolveScalarRange(values, channel.range),
      };
    });
  const colors: RGB[] = Array.from({ length: itemCount }, (_, item) => {
    if (resolved.length === 0) return COMPOSITE_NEUTRAL;
    const linear = ground === "dark" ? new Color(0, 0, 0) : new Color(1, 1, 1);
    for (const { values, tint, range } of resolved) {
      const intensity = normalizeScalar(values[item] ?? 0, range);
      if (ground === "dark") {
        linear.r += intensity * tint.r;
        linear.g += intensity * tint.g;
        linear.b += intensity * tint.b;
      } else {
        linear.r *= 1 - intensity * (1 - tint.r);
        linear.g *= 1 - intensity * (1 - tint.g);
        linear.b *= 1 - intensity * (1 - tint.b);
      }
    }
    linear.r = Math.min(1, linear.r);
    linear.g = Math.min(1, linear.g);
    linear.b = Math.min(1, linear.b);
    const display = linear.getRGB({ r: 0, g: 0, b: 0 }, SRGBColorSpace);
    return [display.r, display.g, display.b];
  });
  const byIndex = new Map(
    resolved.map((value) => [value.channel.index, value]),
  );
  return {
    colors,
    channels: active.map(({ index, tint }) => ({
      index,
      tint,
      label: channelLabel(frame, group, index),
      range: byIndex.get(index)!.range,
    })),
  };
}

/** Return sRGB display colors, as required by ColonyViewer.setCellColors(). */
export function mapCompositeSpecies(
  frame: SceneFrame,
  configuration: readonly CompositeChannelConfig[],
): { colors: readonly RGB[]; channels: readonly CompositeChannelLegend[] } {
  return mapComposite(
    frame,
    "species",
    frame.speciesCount,
    frame.cells.length,
    (index) => frame.cells.map((cell) => cell.species[index] ?? 0),
    configuration,
  );
}

/**
 * Return one sRGB display color per pixel of a signal slice, as required by
 * ColonyViewer.setSignalComposite(). `valuesOf(index)` gives a signal
 * channel's values over the slice, each of `pixelCount` values; each
 * channel's range resolves over those values, as a single channel's does.
 * The slice lies on the stage's ground, so the blend is the ground's.
 */
export function mapCompositeSignals(
  frame: SceneFrame,
  pixelCount: number,
  valuesOf: (index: number) => readonly number[],
  configuration: readonly CompositeChannelConfig[],
  ground: Ground = "dark",
): { colors: readonly RGB[]; channels: readonly CompositeChannelLegend[] } {
  return mapComposite(
    frame,
    "signals",
    frame.signalGrid?.signalCount ?? 0,
    pixelCount,
    valuesOf,
    configuration,
    ground,
  );
}
