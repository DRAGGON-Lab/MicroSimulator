// How numbers, counts, and the names of things are written for a person.

import type { documents } from "@microsimulator/model";

export { numberText as formatReal } from "@microsimulator/ui";

export function formatNumber(value: number): string {
  if (value === 0) {
    return "0";
  }
  const magnitude = Math.abs(value);
  return magnitude >= 100_000 || magnitude < 0.001
    ? value.toExponential(3)
    : value.toLocaleString("en-US", { maximumSignificantDigits: 5 });
}

export function formatCount(count: number, one: string, many: string): string {
  return `${count.toLocaleString("en-US")} ${count === 1 ? one : many}`;
}

export type DeviceType = documents.Device["type"];

export const deviceNames: Record<DeviceType, string> = {
  Substrate: "Substrate",
  Chamber: "Chamber",
  TrapChannel: "Trap and channel",
  BiopixelTrap: "Biopixel trap",
  Layout: "Layout",
  Dish: "Dish",
};

// A title with its first letter in upper case, and no underscores.
export function titleCase(title: string): string {
  const spaced = title.replaceAll("_", " ");
  return spaced.charAt(0).toUpperCase() + spaced.slice(1);
}

// The last part of a path.
export function fileName(path: string): string {
  return path.split(/[/\\]/).at(-1) ?? path;
}
