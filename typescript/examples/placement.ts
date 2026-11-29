// Random draws for the examples that place their founders from a seed.

// A generator of numbers evenly spread over [0, 1), the same for the same
// seed.
export function seeded(seed: number): () => number {
  let state = seed >>> 0;
  return () => {
    state = (state + 0x6d2b79f5) >>> 0;
    let mixed = Math.imul(state ^ (state >>> 15), state | 1);
    mixed ^= mixed + Math.imul(mixed ^ (mixed >>> 7), mixed | 61);
    return ((mixed ^ (mixed >>> 14)) >>> 0) / 4294967296;
  };
}

// A draw evenly spread between two bounds.
export function between(draw: () => number, low: number, high: number): number {
  return low + (high - low) * draw();
}
