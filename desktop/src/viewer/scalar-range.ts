export type ScalarRangeConfig =
  | Readonly<{ mode: "automatic" }>
  | Readonly<{ mode: "fixed"; minimum: number; maximum: number }>;
export type FixedScalarRange = Extract<ScalarRangeConfig, { mode: "fixed" }>;
export interface ResolvedScalarRange {
  readonly mode: ScalarRangeConfig["mode"];
  readonly minimum: number | null;
  readonly maximum: number | null;
  readonly count: number;
}
export const AUTOMATIC_SCALAR_RANGE: ScalarRangeConfig = Object.freeze({
  mode: "automatic",
});

export function validateScalarRange(config: ScalarRangeConfig): void {
  if (config.mode === "automatic") return;
  if (!Number.isFinite(config.minimum))
    throw new RangeError("Minimum must be a finite number.");
  if (!Number.isFinite(config.maximum))
    throw new RangeError("Maximum must be a finite number.");
  if (config.minimum >= config.maximum)
    throw new RangeError("Minimum must be less than maximum.");
}

/** Empty automatic ranges have no bounds; fixed bounds still describe a configured scale. */
export function resolveScalarRange(
  values: readonly number[],
  config: ScalarRangeConfig = AUTOMATIC_SCALAR_RANGE,
): ResolvedScalarRange {
  validateScalarRange(config);
  let minimum: number | null = null;
  let maximum: number | null = null;
  for (const value of values) {
    if (!Number.isFinite(value))
      throw new RangeError("Scalar values must be finite.");
    minimum = minimum === null ? value : Math.min(minimum, value);
    maximum = maximum === null ? value : Math.max(maximum, value);
  }
  return {
    mode: config.mode,
    minimum: config.mode === "fixed" ? config.minimum : minimum,
    maximum: config.mode === "fixed" ? config.maximum : maximum,
    count: values.length,
  };
}

/** Return display intensity only; the source value is never modified. */
export function normalizeScalar(
  value: number,
  range: ResolvedScalarRange,
): number {
  if (!Number.isFinite(value))
    throw new RangeError("Scalar values must be finite.");
  const { minimum, maximum } = range;
  if (minimum === null || maximum === null)
    throw new RangeError("Cannot normalize without scalar bounds.");
  if (maximum === minimum) return 0.5;
  if (value <= minimum) return 0;
  if (value >= maximum) return 1;
  const span = maximum - minimum;
  // Extreme finite user bounds can overflow their difference. Scaling both
  // numerator and denominator preserves the ratio without overflowing.
  const normalized = Number.isFinite(span)
    ? (value - minimum) / span
    : (value / 2 - minimum / 2) / (maximum / 2 - minimum / 2);
  return Math.min(1, Math.max(0, normalized));
}
