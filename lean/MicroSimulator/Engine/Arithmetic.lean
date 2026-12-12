module

public import Mathlib.Tactic.TypeStar /- Type* -/

/-!
# The arithmetic of the kernels

A specification takes any type `K` with the operations it uses, so that over `ℝ` it unfolds to
Mathlib's own operations and over `ℚ` and `Float` it runs. A kernel uses a few quantities that
such a type does not provide by name. This module states them from the operations alone: the
kernels' `0.5` as `1 / (1 + 1)`, and the magnitude `std::abs` and `fabs` return as the larger of
a value and its negation. Over `ℝ` they are `1 / 2` and `|a|`.
-/

@[expose] public section

namespace MicroSimulator

namespace Engine

variable {K : Type*}

/-- **One half**, `0.5` of the kernels, as `1 / (1 + 1)`. -/
def half [Add K] [Div K] [One K] : K := 1 / (1 + 1)

/-- **The magnitude** `max a (-a)`, as `std::abs` returns it. -/
def magnitude [Max K] [Neg K] (a : K) : K :=
  max a (-a)

end Engine

end MicroSimulator
