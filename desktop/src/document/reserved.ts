// The property names the engine keeps for itself.
const reserved = new Set([
  "division length",
  "anchor x",
  "anchor y",
  "anchor z",
]);

export function isReserved(property: string): boolean {
  return reserved.has(property);
}
