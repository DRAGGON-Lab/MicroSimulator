module

public import MicroSimulator.Foundations.Calculus /- ℝ³ -/
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic /- π -/

/-!
# Rods

A cell is a *rod*: a cylinder of centerline length `l` and radius `r`, closed by a hemisphere at
each end, with a center `x` and a unit axis `p` in `ℝ³`. Growth lengthens the cylinder and leaves
the radius alone.

Three quantities measure a rod.

* Its *full length*, from one tip to the other, is

    `L = l + 2r`.

* Its *biomass* is the volume of a cylinder as long as the whole rod,

    `B = πr²(l + 2r)`.

* Its *capsule volume* is the volume the rod displaces,

    `V = πr²l + (4/3)πr³`.

Biomass is the quantity every balance uses. It exceeds the capsule volume by `(2/3)πr³`, and the
difference is deliberate: `Division` shows that the biomass of two daughters is that of their
parent, which the capsule volume is not.

The *tips* of a rod are the two points of its surface on its axis, `x ± (L/2)p`. The *aspect
ratio* `a = L / 2r` is the full length over the width, and is `1` for a sphere.
-/

@[expose] public section

open Real

namespace MicroSimulator

/-- **Rods.** A cylinder of centerline length `l` and radius `r`, closed by a hemisphere at each
end, centered at `x` with unit axis `p`. -/
structure Rod where
  /-- `x`, the center -/
  x : ℝ³
  /-- `p`, the axis -/
  p : ℝ³
  /-- `l`, the length of the centerline, which is the length of the cylinder -/
  l : ℝ
  /-- `r`, the radius -/
  r : ℝ
  /-- the axis is a unit vector -/
  unit_p : ‖p‖ = 1
  /-- the cylinder has a length, which is zero for a sphere -/
  l_nonneg : 0 ≤ l
  /-- the radius is positive -/
  r_pos : 0 < r

namespace Rod

variable (rod : Rod)

/-- **Full length**, `L = l + 2r`, from one tip to the other. -/
def L : ℝ :=
  rod.l + 2 * rod.r

/-- **Biomass**, `B = πr²(l + 2r)`: the volume of a cylinder as long as the whole rod. -/
noncomputable def B : ℝ :=
  π * rod.r ^ 2 * (rod.l + 2 * rod.r)

/-- **Capsule volume**, `V = πr²l + (4/3)πr³`: the volume the rod displaces. -/
noncomputable def capsuleVolume : ℝ :=
  π * rod.r ^ 2 * rod.l + 4 / 3 * π * rod.r ^ 3

/-- **Aspect ratio**, `a = L / 2r`: the full length over the width. -/
noncomputable def a : ℝ :=
  rod.L / (2 * rod.r)

/-- **The lower tip**, `x - (L/2)p`. -/
noncomputable def lowerTip : ℝ³ :=
  rod.x - (rod.L / 2) • rod.p

/-- **The upper tip**, `x + (L/2)p`. -/
noncomputable def upperTip : ℝ³ :=
  rod.x + (rod.L / 2) • rod.p

/-- The full length is positive. -/
theorem L_pos : 0 < rod.L := by
  have l_nonneg := rod.l_nonneg
  have r_pos := rod.r_pos
  unfold L
  linarith

/-- The biomass is positive. -/
theorem B_pos : 0 < rod.B := by
  have l_nonneg := rod.l_nonneg
  have r_pos := rod.r_pos
  unfold B
  positivity

/-- A rod that is at least as thick as `r₀` has at least the biomass `2πr₀³`. -/
theorem le_B {r₀ : ℝ} (r₀_nonneg : 0 ≤ r₀) (thick : r₀ ≤ rod.r) : 2 * π * r₀ ^ 3 ≤ rod.B := by
  have l_nonneg := rod.l_nonneg
  have cube := pow_le_pow_left₀ r₀_nonneg thick 3
  have more : 0 ≤ π * rod.r ^ 2 * rod.l := by positivity
  unfold B
  nlinarith [pi_pos]

/-- The capsule volume is positive. -/
theorem capsuleVolume_pos : 0 < rod.capsuleVolume := by
  have l_nonneg := rod.l_nonneg
  have r_pos := rod.r_pos
  unfold capsuleVolume
  positivity

/-- **Biomass exceeds capsule volume** by `(2/3)πr³`, half the volume of the two caps. -/
theorem B_sub_capsuleVolume : rod.B - rod.capsuleVolume = 2 / 3 * π * rod.r ^ 3 := by
  unfold B capsuleVolume
  ring

/-- **Biomass exceeds capsule volume.** -/
theorem capsuleVolume_lt_B : rod.capsuleVolume < rod.B := by
  have difference := rod.B_sub_capsuleVolume
  have difference_pos : 0 < 2 / 3 * π * rod.r ^ 3 := by
    have r_cubed_pos := pow_pos rod.r_pos 3
    positivity
  linarith

open Classical in
/-- **The rod turned towards** the vector `d`, about its center. No vector leaves it as it is. -/
noncomputable def towards (d : ℝ³) : Rod where
  x := rod.x
  p := if d = 0 then rod.p else ‖d‖⁻¹ • d
  l := rod.l
  r := rod.r
  unit_p := by
    split_ifs with none
    · exact rod.unit_p
    · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr none)]
  l_nonneg := rod.l_nonneg
  r_pos := rod.r_pos

/-- **The rod made longer** by `d` at the same center, or shorter where `d` is negative. No rod is
shorter than a point. -/
def lengthened (d : ℝ) : Rod where
  x := rod.x
  p := rod.p
  l := max (rod.l + d) 0
  r := rod.r
  unit_p := rod.unit_p
  l_nonneg := le_max_right _ _
  r_pos := rod.r_pos

/-- A turn does not change the biomass. -/
theorem B_towards (d : ℝ³) : (rod.towards d).B = rod.B :=
  rfl

end Rod

end MicroSimulator
