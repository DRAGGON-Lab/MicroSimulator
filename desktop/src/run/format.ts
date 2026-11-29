// How numbers and counts are written for a person.

export function formatNumber(value: number): string {
  if (value === 0) {
    return "0";
  }
  const magnitude = Math.abs(value);
  return magnitude >= 10_000 || magnitude < 0.001
    ? value.toExponential(3)
    : value.toLocaleString("en-US", { maximumSignificantDigits: 6 });
}

export function formatCount(count: number, one: string, many: string): string {
  return `${count.toLocaleString("en-US")} ${count === 1 ? one : many}`;
}

/**
 * A real of a document as a person would write it. A document holds reals at
 * binary32, so 0.05 comes back as 0.05000000074505806; this is the shortest
 * decimal that names the same binary32 value.
 */
export function formatReal(value: number): string {
  for (let digits = 1; digits < 9; digits += 1) {
    const short = Number(value.toPrecision(digits));
    if (Math.fround(short) === Math.fround(value)) {
      return String(short);
    }
  }
  return String(value);
}
