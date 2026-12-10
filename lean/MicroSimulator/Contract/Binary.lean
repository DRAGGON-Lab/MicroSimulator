module

public import Mathlib.Algebra.Order.Ring.Rat /- |q| on ℚ -/

/-!
# Binary formats

A fixture hands a kernel exact rationals, and the kernel must hold each one exactly in the binary
format of its buffer. A rational is a number of a binary format of precision `p` when it is zero,
or `m 2ᵉ` with an odd `m` below `2ᵖ` and a magnitude in the format's range of normal numbers. This
module states that test, for binary32, `p = 24`, and binary64, `p = 53`, with the range of each
taken from the least normal number to below the greatest power of two the format holds, and the
test of an exact power of two, which every format multiplies and divides by without rounding
within its range.
-/

@[expose] public section

namespace MicroSimulator

namespace Contract

/-- **Whether a rational is a number of a binary format**: zero, or `m 2ᵉ` with an odd `m`
below `2ᵖ` for the precision `p`, and a magnitude from `2⁻ᵉᵐⁱⁿ` to below `2ᵉᵐᵃˣ`. -/
def binary (precision minExponent maxExponent : ℕ) (q : ℚ) : Bool :=
  if q = 0 then true
  else
    let n := q.num.natAbs
    let odd := n / Nat.gcd n (2 ^ Nat.log2 n)
    q.den = 2 ^ Nat.log2 q.den && Nat.log2 odd < precision &&
      decide ((1 : ℚ) / 2 ^ minExponent ≤ |q|) && decide (|q| < 2 ^ maxExponent)

/-- **Whether a rational is a binary32 number**: zero, or `m 2ᵉ` with an odd `m` below `2²⁴` and
a magnitude from `2⁻¹²⁶`, the least normal number, to below `2¹²⁷`. -/
def binary32 (q : ℚ) : Bool := binary 24 126 127 q

/-- **Whether a rational is a binary64 number**: zero, or `m 2ᵉ` with an odd `m` below `2⁵³` and
a magnitude from `2⁻¹⁰²²`, the least normal number, to below `2¹⁰²³`. -/
def binary64 (q : ℚ) : Bool := binary 53 1022 1023 q

/-- **Whether a rational is a power of two**, up to its sign. -/
def powerOfTwo (q : ℚ) : Bool :=
  q ≠ 0 && q.num.natAbs = 2 ^ Nat.log2 q.num.natAbs && q.den = 2 ^ Nat.log2 q.den

end Contract

end MicroSimulator
