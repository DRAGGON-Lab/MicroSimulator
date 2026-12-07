# The drag series close to a sphere

**Kind:** proof. **Size:** large.

## Claim

`Scheme/Contact/SpheroidDrag` states the four resistances of a prolate spheroid as closed forms in the eccentricity `e`, and the rational series in `e²` that the kernel uses in their place where `1 - r²/a² < 0.05`. Each closed form is a quotient whose numerator and denominator both vanish at the sphere, which is why the kernel switches. The module proves the closed forms positive and proves nothing about the series beyond their value at the sphere.

This package proves that the switch is sound: on the range where the kernel uses a series, the series is within `e⁶` of the closed form. Since `e² ≤ 1/20` there, the two differ by at most `1.25 × 10⁻⁴` of a sphere's resistance at the edge of the range, and the error falls as the cube of `e²` toward the sphere.

Evaluated to sixty digits, the differences divided by `e⁶` are close to `-0.190`, `-0.120`, `-0.047`, and `-0.190` for the resistance along the axis, across it, to spin, and to tumbling, across the whole range. The bound `e⁶` therefore has a factor of five to spare, and the closed form is the smaller of the two in each case.

## Engine source

`step_spheroid_drag`, in

* `cpp/cpu/kernels/contact_step.hpp`
* `cpp/cuda/kernels/contact_step.cuh`
* `cpp/metal/kernels/contact_step_kernels.metal`

## Statement

The module `MicroSimulator/Scheme/Contact/SpheroidSeries.lean`. Every `sorry` is to be replaced by a proof, the title docstring is to be written out as STYLE.md asks, and nothing else in a signature changes.

```lean
module

public import MicroSimulator.Scheme.Contact.SpheroidDrag /- the closed forms and the series -/

/-! # The drag series close to a sphere -/

@[expose] public section

namespace MicroSimulator

variable {e : ℝ}

/-- Close to a sphere the series for the resistance along the axis is within `e⁶` of the
closed form. -/
theorem abs_openAlong_sub_nearAlong_le (e_pos : 0 < e) (near_sphere : e ^ 2 ≤ 1 / 20) :
    |openAlong e - nearAlong (e ^ 2)| ≤ e ^ 6 := by
  sorry

/-- Close to a sphere the series for the resistance across the axis is within `e⁶` of the
closed form. -/
theorem abs_openAcross_sub_nearAcross_le (e_pos : 0 < e) (near_sphere : e ^ 2 ≤ 1 / 20) :
    |openAcross e - nearAcross (e ^ 2)| ≤ e ^ 6 := by
  sorry

/-- Close to a sphere the series for the resistance to spin is within `e⁶` of the closed
form. -/
theorem abs_openSpin_sub_nearSpin_le (e_pos : 0 < e) (near_sphere : e ^ 2 ≤ 1 / 20) :
    |openSpin e - nearSpin (e ^ 2)| ≤ e ^ 6 := by
  sorry

/-- Close to a sphere the series for the resistance to tumbling is within `e⁶` of the closed
form. -/
theorem abs_openTumble_sub_nearTumble_le (e_pos : 0 < e) (near_sphere : e ^ 2 ≤ 1 / 20) :
    |openTumble e - nearTumble (e ^ 2)| ≤ e ^ 6 := by
  sorry

end MicroSimulator
```

## Acceptance

The file `MicroSimulatorTest/SpheroidSeries.lean`, verbatim:

```lean
import MicroSimulator.Scheme.Contact.SpheroidSeries

/-!
# Use of the drag series close to a sphere

Each statement about the series, at the type the roadmap gave it.
-/

open MicroSimulator

example {e : ℝ} (e_pos : 0 < e) (near_sphere : e ^ 2 ≤ 1 / 20) :
    |openAlong e - nearAlong (e ^ 2)| ≤ e ^ 6 :=
  abs_openAlong_sub_nearAlong_le e_pos near_sphere

example {e : ℝ} (e_pos : 0 < e) (near_sphere : e ^ 2 ≤ 1 / 20) :
    |openAcross e - nearAcross (e ^ 2)| ≤ e ^ 6 :=
  abs_openAcross_sub_nearAcross_le e_pos near_sphere

example {e : ℝ} (e_pos : 0 < e) (near_sphere : e ^ 2 ≤ 1 / 20) :
    |openSpin e - nearSpin (e ^ 2)| ≤ e ^ 6 :=
  abs_openSpin_sub_nearSpin_le e_pos near_sphere

example {e : ℝ} (e_pos : 0 < e) (near_sphere : e ^ 2 ≤ 1 / 20) :
    |openTumble e - nearTumble (e ^ 2)| ≤ e ^ 6 :=
  abs_openTumble_sub_nearTumble_le e_pos near_sphere
```

## Builds on

`Scheme/Contact/SpheroidDrag`:

* `span`, `span_eq`, and the two bounds `le_span` (three terms of the series from below) and `span_lt` (the geometric series from above). Both come from `Real.hasSum_log_sub_log_of_abs_lt_one`, and the proofs show how to take a partial sum (`sum_le_hasSum`) and how to compare with another series term by term (`hasSum_lt`).
* `lengthwise_pos`, `across_denominator_pos`, `spin_denominator_pos`: the denominators are positive.
* `openAlong`, `openAcross`, `openSpin`, `openTumble`, and `nearAlong`, `nearAcross`, `nearSpin`, `nearTumble`.

## Approach

The two bounds on `span` that the module has are too coarse: the numerators of the closed forms are of order `e³`, and so are the denominators, so an error of order `e⁶` in the quotient needs `span` to order `e⁹` or better. The work is:

1. Two-sided bounds on `span e` from its series, with enough terms. From below, a partial sum through `e⁹` or `e¹¹` by `sum_le_hasSum`. From above, the same partial sum plus a geometric tail: for `e² ≤ 1/20` the terms beyond index `N` sum to at most the first of them over `1 - e²`.
2. For each resistance, clear denominators (all are positive) so that the claim becomes two polynomial inequalities in `e` and `span e`, and close each with the bounds of step 1 and `nlinarith` or `polyrith`-style certificates, on `0 < e`, `e² ≤ 1/20`.

Check each inequality numerically before trying to prove it, and decide the number of series terms from how much room it leaves.

## Owns

* `MicroSimulator/Scheme/Contact/SpheroidSeries.lean`
* `MicroSimulatorTest/SpheroidSeries.lean`

## Risk

The polynomial inequalities after clearing denominators are of high degree, and `nlinarith` may not close them unaided. Substituting `s = e²` and splitting the range lowers the degree. If one resistance resists and the others do not, say which and deliver nothing: the module is committed whole or not at all.
