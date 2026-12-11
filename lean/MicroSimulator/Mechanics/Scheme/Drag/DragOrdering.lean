module

public import MicroSimulator.Mechanics.Scheme.Contact.AssembledProblem /- separationMatrix -/
public import MicroSimulator.Mechanics.Scheme.Drag.Drag /- slenderness, bedDrag -/
public import MicroSimulator.Mechanics.Scheme.Drag.SpheroidDrag /- the four resistances -/
public import Mathlib.Analysis.Normed.Module.RCLike.Real /- exists_norm_eq -/

/-!
# The ordering of a cell's drags

A cell answers a force `F` with the velocity `t F + w ⟪p, F⟫ p` and a torque `T` with the angular
velocity `τ T + (α - τ) ⟪p, T⟫ p`, for its axis `p` and the mobilities `t`, `w`, `τ`, `α` of
`ContactBody`. `Rows` proves that neither works against itself where the mobilities pass the
engine's validation and the axis is no longer than a unit vector. The kernels hold the axis in
single precision, and nothing makes its length at most one. This module removes the condition on
the axis: the drags of a cell are *ordered*, the drag along the axis at most that across it and
the drag of spin at most that of tumbling, and for ordered drags the length of the axis does not
matter.

## The algebra

For a vector `p` and numbers `c` and `d`,

  `c ‖F‖² + d ⟪p, F⟫² ≥ 0` for every `F`   if and only if   `0 ≤ c` and `0 ≤ c + d ‖p‖²`,

the two numbers being the eigenvalues of `c I + d p pᵀ`. So the form is not negative for an axis
of every length if and only if `0 ≤ c` and `0 ≤ d`. For the velocity, `c = t` and `d = w`, the
mobility along the axis less that across it; for the angular velocity, `c = τ` and `d = α - τ`.
A body is *ordered* where `0 ≤ t`, `0 ≤ w`, `0 ≤ τ`, and `τ ≤ α`. An ordered body passes the
validation, and it is exactly a body no force and no torque works against whatever axis it is
given.

## The spheroid in open fluid

`SpheroidDrag` proves that the resistance of a prolate spheroid along its axis is at most that
across it, for the closed forms and for the series close to a sphere. For the rotations, with
`s = e²` and the span `L`, the closed forms give

  `openSpin e ≤ openTumble e`   if and only if   `3 (1 - s) L ≤ 2 e (3 - 2 s)`,

which holds by the series of the span: every term of `L = 2e (1 + s/3 + s²/5 + ⋯)` after the
first is at most `(2/3) e s^k`. The module proves it for every eccentricity `0 < e < 1`, and
proves the same of the series the kernel uses close to a sphere, for every `s ≥ 0`.

A crowd raises the two rotational drags by different factors, and to keep their order the open
drags must satisfy more:

  `spin · across ≤ tumble · along`.

For the closed forms, with `δ = 2e - (1 - s) L`, this is

  `0 ≤ -32 e² s² + 4 e s (6 + 3 s) δ - s (11 - s) δ²`,

a concave quadratic in `δ`, which is not negative between two values of `δ` where it is not. The
series of the span gives `2e ((2/3) s + (2/15) s²) ≤ δ ≤ 2e ((2/3) s + (1/3) s²)`, and at these
two values the quadratic is `(16/225) e² s³ (1 - s) (40 - s²)` and
`(4/9) e² s³ (1 - s) (28 + 6 s - s²)`. It is an equality at the sphere and in the limit of a
needle, which is not proved here. The series close to a sphere satisfy it for `0 ≤ s ≤ 1`.

`stepSpheroidDrag` is the drag the kernel computes, by the series where `s < 0.05` and by the
closed forms elsewhere, and it is ordered for every cell of positive radius whose half length is
at least its radius, which is every aspect ratio at least one.

## A crowd

`stepCrowdedDrag` adds to the drag along the axis `A = (1 + 0.13 σ) · bed` and to the drag across
it `C = (1 + 0.72 σ) · bed`, and raises the spin by the factor `1 + A / along` and the tumble by
`1 + C / across`. The translations stay ordered because `A ≤ C`. The rotations stay ordered for
every bed if and only if

  `spin ≤ tumble`   and   `spin (1 + 0.13 σ) / along ≤ tumble (1 + 0.72 σ) / across`,

and the second follows from `spin · across ≤ tumble · along` and `0.13 ≤ 0.72`. The factor of the
spin can exceed that of the tumble: for a spheroid more than about twenty times as long as wide,
`along / across` is below `1.13 / 1.72`, which is not proved here. The order is kept all the
same, because the spin of such a rod is far below its tumble.

## Friction

`stepResisted` adds the friction `f` to both translational drags, which keeps their order, and
`f r² / 2` to the spin and `f (L² + 3 r²) / 12` to the tumble, which keeps theirs where
`3 r² ≤ L²`. A cell's full length `L` is at least `2 r`.

## The consequence

The body `stepBodies` builds from the drag of `stepFluidDrag`, and the body `stepSurface` makes
of it, are ordered, for a cell of positive radius and a centerline that is not negative, a
positive viscosity, a crowding that is not negative, and any friction. So the separation of the
engine's rows and bodies is positive semidefinite whatever the lengths of the axes:
`posSemidef_separationMatrix_of_isOrdered`.

`IsContactSystem` asks that every axis be no longer than a unit vector. `ContactBody.unitAxis`
is the body with the axis scaled to a unit vector and the mobilities scaled to match, which
moves and turns exactly as the body does. With ordered bodies the system of these bodies is a
contact system, and the gap of its problem is the gap the engine computes with the bodies as
they are: `gap_assembledProblem_unitAxis`. The theorems of `Complementarity` are then about the
engine's solve with axes of any length.

## What is idealized

The statements are over the reals. The kernel's constants `18.849556` and `25.132741` are stated
as `6 π` and `8 π`. In the closed forms the kernel writes `s` and `e s` where this module has
`e²` and `e³` for `e = √s`. That the ordering survives rounding to single precision is not
proved.

The engine computes these in `step_spheroid_drag`, `step_crowded_drag`, `step_resisted`,
`step_bodies`, and `step_surface`, in `cpp/cpu/kernels/contact_step.hpp`,
`cpp/cuda/kernels/contact_step.cuh`, and `cpp/metal/kernels/contact_step_kernels.metal`. The
three backends hold the same arithmetic.
-/

@[expose] public section

open Matrix Real
open scoped RealInnerProductSpace

namespace MicroSimulator

open Numerics

/-! ## The algebra -/

section Algebra

variable {p : ℝ³} {c d : ℝ}

/-- A vector of space has a vector at right angles to it that is not zero. -/
private theorem exists_ne_zero_inner_eq_zero (p : ℝ³) : ∃ F : ℝ³, F ≠ 0 ∧ ⟪p, F⟫ = 0 := by
  by_cases flat : p 0 = 0
  · refine ⟨EuclideanSpace.single 0 1, ?_, ?_⟩
    · intro zero
      have entry := congrArg (fun F : ℝ³ => F 0) zero
      simp at entry
    · simp [EuclideanSpace.inner_single_right, flat]
  · refine ⟨WithLp.toLp 2 ![p 1, -p 0, 0], ?_, ?_⟩
    · intro zero
      have entry : p 0 = 0 := by simpa using congrArg (fun F : ℝ³ => F 1) zero
      exact flat entry
    · simp [PiLp.inner_apply, Fin.sum_univ_three]
      ring

/-- **The form of an axial tensor is not negative exactly where its two eigenvalues are not**:
`c ‖F‖² + d ⟪p, F⟫² ≥ 0` for every `F` if and only if `0 ≤ c` and `0 ≤ c + d ‖p‖²`. It says
which mobilities an axis of a given length allows. -/
theorem axialForm_nonneg_iff :
    (∀ F : ℝ³, 0 ≤ c * ⟪F, F⟫ + d * (⟪p, F⟫ * ⟪p, F⟫)) ↔ 0 ≤ c ∧ 0 ≤ c + d * ‖p‖ ^ 2 := by
  constructor
  · intro form
    obtain ⟨F, F_ne, perpendicular⟩ := exists_ne_zero_inner_eq_zero p
    have across := form F
    rw [perpendicular, mul_zero, mul_zero, add_zero, real_inner_self_eq_norm_sq] at across
    have c_nonneg : 0 ≤ c :=
      nonneg_of_mul_nonneg_left across (pow_pos (norm_pos_iff.mpr F_ne) 2)
    refine ⟨c_nonneg, ?_⟩
    by_cases axis : p = 0
    · rw [axis, norm_zero]
      linarith
    · have along := form p
      rw [real_inner_self_eq_norm_sq] at along
      have factored : ‖p‖ ^ 2 * (c + d * ‖p‖ ^ 2) = c * ‖p‖ ^ 2 + d * (‖p‖ ^ 2 * ‖p‖ ^ 2) := by
        ring
      rw [← factored] at along
      exact nonneg_of_mul_nonneg_right along (pow_pos (norm_pos_iff.mpr axis) 2)
  · rintro ⟨c_nonneg, sum_nonneg⟩ F
    have aligned : |⟪p, F⟫| ≤ ‖p‖ * ‖F‖ := abs_real_inner_le_norm p F
    have square_le : ⟪p, F⟫ * ⟪p, F⟫ ≤ ‖p‖ ^ 2 * ‖F‖ ^ 2 := by
      rw [← abs_mul_abs_self ⟪p, F⟫, ← mul_pow, sq]
      exact mul_self_le_mul_self (abs_nonneg _) aligned
    rw [real_inner_self_eq_norm_sq]
    rcases le_total 0 d with d_nonneg | d_nonpos
    · have along := mul_nonneg d_nonneg (mul_self_nonneg ⟪p, F⟫)
      have across := mul_nonneg c_nonneg (sq_nonneg ‖F‖)
      linarith
    · have along := mul_le_mul_of_nonpos_left square_le d_nonpos
      have across := mul_nonneg sum_nonneg (sq_nonneg ‖F‖)
      nlinarith

/-- **The form of an axial tensor is not negative for an axis of every length exactly where
`0 ≤ c` and `0 ≤ d`.** It is why the ordering of the drags is the condition that makes the length
of the axis immaterial, and no weaker one does. -/
theorem forall_axialForm_nonneg_iff :
    (∀ p F : ℝ³, 0 ≤ c * ⟪F, F⟫ + d * (⟪p, F⟫ * ⟪p, F⟫)) ↔ 0 ≤ c ∧ 0 ≤ d := by
  constructor
  · intro form
    have c_nonneg : 0 ≤ c := (axialForm_nonneg_iff.mp (form 0)).1
    refine ⟨c_nonneg, ?_⟩
    by_contra d_neg
    rw [not_le] at d_neg
    have ratio_nonneg : 0 ≤ (c + 1) / -d := div_nonneg (by linarith) (by linarith)
    obtain ⟨p, norm_p⟩ := exists_norm_eq ℝ³ (Real.sqrt_nonneg ((c + 1) / -d))
    have eigenvalue := (axialForm_nonneg_iff.mp (form p)).2
    rw [norm_p, Real.sq_sqrt ratio_nonneg, mul_div_assoc', div_neg,
      mul_div_cancel_left₀ _ d_neg.ne] at eigenvalue
    linarith
  · rintro ⟨c_nonneg, d_nonneg⟩ p
    exact axialForm_nonneg_iff.mpr ⟨c_nonneg, add_nonneg c_nonneg (by positivity)⟩

end Algebra

namespace ContactBody

variable {body : ContactBody}

/-- **A body with ordered mobilities**: a force moves the cell at least as easily along its axis
as across it, and a torque turns it at least as easily about its axis as across it. -/
structure IsOrdered (body : ContactBody) : Prop where
  /-- a force across the axis does not move the cell against itself -/
  translational_nonneg : 0 ≤ body.translational
  /-- the cell moves at least as easily along its axis as across it -/
  axialTranslational_nonneg : 0 ≤ body.axialTranslational
  /-- a torque across the axis does not turn the cell against itself -/
  transverse_nonneg : 0 ≤ body.transverse
  /-- the cell turns at least as easily about its axis as across it -/
  transverse_le_axial : body.transverse ≤ body.axial

/-- **No force moves a cell against itself exactly where** `0 ≤ t` and `0 ≤ t + w ‖p‖²`. It is
the condition on the mobilities and the length of the axis together that the separation needs. -/
theorem inner_moved_self_nonneg_iff :
    (∀ F, 0 ≤ ⟪F, body.moved F⟫) ↔
      0 ≤ body.translational
        ∧ 0 ≤ body.translational + body.axialTranslational * ‖body.axis‖ ^ 2 := by
  simp only [inner_moved]
  exact axialForm_nonneg_iff

/-- **No torque turns a cell against itself exactly where** `0 ≤ τ` and
`0 ≤ τ + (α - τ) ‖p‖²`. It is the condition on the mobilities and the length of the axis
together that the separation needs. -/
theorem inner_turned_self_nonneg_iff :
    (∀ T, 0 ≤ ⟪T, body.turned T⟫) ↔
      0 ≤ body.transverse
        ∧ 0 ≤ body.transverse + (body.axial - body.transverse) * ‖body.axis‖ ^ 2 := by
  simp only [inner_turned]
  exact axialForm_nonneg_iff

/-- **An ordered body passes the validation.** It lets every theorem about a valid body be used
of an ordered one. -/
theorem IsOrdered.isValid (ordered : body.IsOrdered) : body.IsValid where
  translational_nonneg := ordered.translational_nonneg
  along_nonneg := add_nonneg ordered.translational_nonneg ordered.axialTranslational_nonneg
  transverse_nonneg := ordered.transverse_nonneg
  axial_nonneg := ordered.transverse_nonneg.trans ordered.transverse_le_axial

/-- **A force never moves an ordered cell against itself**, whatever the length of its axis. It
replaces `inner_moved_self_nonneg` where the axis is not known to be a unit vector. -/
theorem IsOrdered.inner_moved_self_nonneg (ordered : body.IsOrdered) (F : ℝ³) :
    0 ≤ ⟪F, body.moved F⟫ :=
  inner_moved_self_nonneg_iff.mpr
    ⟨ordered.translational_nonneg,
      add_nonneg ordered.translational_nonneg
        (mul_nonneg ordered.axialTranslational_nonneg (sq_nonneg _))⟩ F

/-- **A torque never turns an ordered cell against itself**, whatever the length of its axis. It
replaces `inner_turned_self_nonneg` where the axis is not known to be a unit vector. -/
theorem IsOrdered.inner_turned_self_nonneg (ordered : body.IsOrdered) (T : ℝ³) :
    0 ≤ ⟪T, body.turned T⟫ :=
  inner_turned_self_nonneg_iff.mpr
    ⟨ordered.transverse_nonneg,
      add_nonneg ordered.transverse_nonneg
        (mul_nonneg (sub_nonneg.mpr ordered.transverse_le_axial) (sq_nonneg _))⟩ T

/-- **A body is ordered exactly where no force and no torque works against it whatever axis it
is given.** It shows that the ordering is the weakest condition on the mobilities alone under
which no force and no torque works against the cell for every axis. -/
theorem isOrdered_iff_forall_axis :
    body.IsOrdered ↔
      ∀ p F T : ℝ³, 0 ≤ ⟪F, { body with axis := p }.moved F⟫
        ∧ 0 ≤ ⟪T, { body with axis := p }.turned T⟫ := by
  constructor
  · intro ordered p F T
    have turned_axis : ({ body with axis := p } : ContactBody).IsOrdered :=
      ⟨ordered.translational_nonneg, ordered.axialTranslational_nonneg,
        ordered.transverse_nonneg, ordered.transverse_le_axial⟩
    exact ⟨turned_axis.inner_moved_self_nonneg F, turned_axis.inner_turned_self_nonneg T⟩
  · intro form
    have moved_form : ∀ p F : ℝ³, 0 ≤ body.translational * ⟪F, F⟫
        + body.axialTranslational * (⟪p, F⟫ * ⟪p, F⟫) := by
      intro p F
      have power := (form p F 0).1
      rwa [inner_moved] at power
    have turned_form : ∀ p T : ℝ³, 0 ≤ body.transverse * ⟪T, T⟫
        + (body.axial - body.transverse) * (⟪p, T⟫ * ⟪p, T⟫) := by
      intro p T
      have power := (form p 0 T).2
      rwa [inner_turned] at power
    have moved_signs := forall_axialForm_nonneg_iff.mp moved_form
    have turned_signs := forall_axialForm_nonneg_iff.mp turned_form
    exact ⟨moved_signs.1, moved_signs.2, turned_signs.1, sub_nonneg.mp turned_signs.2⟩

/-- **The body with its axis scaled to a unit vector**, and its mobilities along the axis scaled
by the square of the axis's length so that it moves and turns as the body does. -/
noncomputable def unitAxis (body : ContactBody) : ContactBody :=
  { body with
    axis := ‖body.axis‖⁻¹ • body.axis
    axialTranslational := body.axialTranslational * ‖body.axis‖ ^ 2
    axial := body.transverse + (body.axial - body.transverse) * ‖body.axis‖ ^ 2 }

/-- The axis of `unitAxis` is no longer than a unit vector. -/
theorem norm_axis_unitAxis_le : ‖body.unitAxis.axis‖ ≤ 1 := by
  change ‖‖body.axis‖⁻¹ • body.axis‖ ≤ 1
  rw [norm_smul, norm_inv, norm_norm]
  exact inv_mul_le_one

/-- A projection on a scaled axis, with the scale brought out. -/
private theorem scaled_projection (w : ℝ) (p F : ℝ³) :
    (w * ‖p‖ ^ 2 * ⟪‖p‖⁻¹ • p, F⟫) • ‖p‖⁻¹ • p = (w * ⟪p, F⟫) • p := by
  by_cases axis : p = 0
  · rw [axis, smul_zero, smul_zero, smul_zero]
  · have norm_ne : ‖p‖ ≠ 0 := norm_ne_zero_iff.mpr axis
    rw [real_inner_smul_left, smul_smul]
    congr 1
    field_simp

/-- **`unitAxis` moves as the body does.** It lets a body with an axis of any length be replaced
by one with a unit axis in the contact problem. -/
theorem moved_unitAxis (F : ℝ³) : body.unitAxis.moved F = body.moved F := by
  change body.translational • F
      + (body.axialTranslational * ‖body.axis‖ ^ 2 * ⟪‖body.axis‖⁻¹ • body.axis, F⟫)
        • ‖body.axis‖⁻¹ • body.axis = _
  rw [scaled_projection]
  rfl

/-- **`unitAxis` turns as the body does.** It lets a body with an axis of any length be replaced
by one with a unit axis in the contact problem. -/
theorem turned_unitAxis (T : ℝ³) : body.unitAxis.turned T = body.turned T := by
  change body.transverse • T
      + ((body.transverse + (body.axial - body.transverse) * ‖body.axis‖ ^ 2 - body.transverse)
        * ⟪‖body.axis‖⁻¹ • body.axis, T⟫) • ‖body.axis‖⁻¹ • body.axis = _
  rw [add_sub_cancel_left, scaled_projection]
  rfl

/-- **`unitAxis` of an ordered body passes the validation.** With `norm_axis_unitAxis_le` it
gives the two conditions `IsContactSystem` places on a body. -/
theorem IsOrdered.isValid_unitAxis (ordered : body.IsOrdered) : body.unitAxis.IsValid where
  translational_nonneg := ordered.translational_nonneg
  along_nonneg :=
    add_nonneg ordered.translational_nonneg
      (mul_nonneg ordered.axialTranslational_nonneg (sq_nonneg _))
  transverse_nonneg := ordered.transverse_nonneg
  axial_nonneg :=
    add_nonneg ordered.transverse_nonneg
      (mul_nonneg (sub_nonneg.mpr ordered.transverse_le_axial) (sq_nonneg _))

end ContactBody

/-! ## The spheroid in open fluid -/

section Spheroid

variable {e s : ℝ}

/-- **The span from above**, by three terms of its series and a geometric tail, for every
eccentricity. It is the bound from which the ordering of the rotational drags follows. -/
theorem span_le_tail (e_pos : 0 < e) (e_lt_one : e < 1) :
    span e ≤ 2 * e + 2 / 3 * e ^ 3 + 2 / 5 * e ^ 5 + 2 / 7 * e ^ 7 / (1 - e ^ 2) := by
  have series := hasSum_log_sub_log_of_abs_lt_one (abs_lt.mpr ⟨by linarith, e_lt_one⟩)
  have tail := (hasSum_nat_add_iff' 3).mpr series
  have square_lt_one : e ^ 2 < 1 := by nlinarith
  have geometric :=
    (hasSum_geometric_of_lt_one (sq_nonneg e) square_lt_one).mul_left (2 / 7 * e ^ 7)
  have termwise : ∀ k : ℕ,
      (2 : ℝ) * (1 / (2 * ((k + 3 : ℕ) : ℝ) + 1)) * e ^ (2 * (k + 3) + 1)
        ≤ 2 / 7 * e ^ 7 * (e ^ 2) ^ k := by
    intro k
    have power : e ^ (2 * (k + 3) + 1) = e ^ 7 * (e ^ 2) ^ k := by
      rw [show 2 * (k + 3) + 1 = 7 + 2 * k by ring, pow_add, pow_mul]
    have power_nonneg : 0 ≤ e ^ 7 * (e ^ 2) ^ k := by positivity
    have share : (1 : ℝ) / (2 * ((k + 3 : ℕ) : ℝ) + 1) ≤ 1 / 7 := by
      have index_nonneg : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      apply one_div_le_one_div_of_le (by norm_num)
      push_cast
      linarith
    rw [power]
    nlinarith
  have bound := hasSum_le termwise tail geometric
  rw [span_eq e_pos e_lt_one, div_eq_mul_inv (2 / 7 * e ^ 7)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at bound
  norm_num at bound
  linarith

/-- The gap `δ = 2e - (1 - e²) L` of the spin's denominator from below. -/
private theorem spin_gap_ge (e_pos : 0 < e) (e_lt_one : e < 1) :
    2 * e * (2 / 3 * e ^ 2 + 2 / 15 * e ^ 4) ≤ 2 * e - (1 - e ^ 2) * span e := by
  have upper := span_le_tail e_pos e_lt_one
  have room : 0 < 1 - e ^ 2 := by nlinarith
  have seventh_pos : 0 < e ^ 7 := by positivity
  have scaled := mul_le_mul_of_nonneg_left upper room.le
  have cancel : (1 - e ^ 2) * (2 / 7 * e ^ 7 / (1 - e ^ 2)) = 2 / 7 * e ^ 7 := by
    field_simp
  rw [mul_add, cancel] at scaled
  nlinarith

/-- The gap `δ = 2e - (1 - e²) L` of the spin's denominator from above. -/
private theorem spin_gap_le (e_pos : 0 < e) (e_lt_one : e < 1) :
    2 * e - (1 - e ^ 2) * span e ≤ 2 * e * (2 / 3 * e ^ 2 + 1 / 3 * e ^ 4) := by
  have lower := le_span e_pos e_lt_one
  have room : 0 < 1 - e ^ 2 := by nlinarith
  have fifth_pos : 0 < e ^ 5 := by positivity
  have scaled := mul_le_mul_of_nonneg_left lower room.le
  nlinarith

/-- **A spheroid resists spin about its axis no more than tumbling**, for the closed forms at
every eccentricity. It is the ordering of the rotational drags in open fluid. -/
theorem openSpin_le_openTumble (e_pos : 0 < e) (e_lt_one : e < 1) :
    openSpin e ≤ openTumble e := by
  have spin_denominator := spin_denominator_pos e_pos e_lt_one
  have tumble_denominator := lengthwise_pos e_pos e_lt_one
  have gap := spin_gap_ge e_pos e_lt_one
  have cube_pos : 0 < e ^ 3 := by positivity
  have fifth_pos : 0 < e ^ 5 := by positivity
  have weaker : 2 * e * (2 / 3 * e ^ 2) ≤ 2 * e - (1 - e ^ 2) * span e := by nlinarith
  have scaled := mul_le_mul_of_nonneg_left weaker cube_pos.le
  unfold openSpin openTumble
  rw [div_le_div_iff₀ spin_denominator tumble_denominator]
  unfold lengthwise
  nlinarith

/-- The quadratic in the gap `δ` that the ordering under a crowd comes to is not negative
between the two bounds on the gap. -/
private theorem crowd_quadratic_nonneg {δ : ℝ} (e_pos : 0 < e) (e_lt_one : e < 1)
    (gap_ge : 2 * e * (2 / 3 * e ^ 2 + 2 / 15 * e ^ 4) ≤ δ)
    (gap_le : δ ≤ 2 * e * (2 / 3 * e ^ 2 + 1 / 3 * e ^ 4)) :
    0 ≤ -32 * e ^ 6 + 4 * e ^ 3 * (6 + 3 * e ^ 2) * δ - e ^ 2 * (11 - e ^ 2) * δ ^ 2 := by
  have room : 0 ≤ 1 - e ^ 2 := by nlinarith
  have fourth_le : e ^ 4 ≤ 1 := by nlinarith
  have at_lower : 0 ≤ 16 / 225 * e ^ 8 * (1 - e ^ 2) * (40 - e ^ 4) :=
    mul_nonneg (mul_nonneg (by positivity) room) (by linarith)
  have at_upper : 0 ≤ 4 / 9 * e ^ 8 * (1 - e ^ 2) * (28 + 6 * e ^ 2 - e ^ 4) :=
    mul_nonneg (mul_nonneg (by positivity) room) (by nlinarith [sq_nonneg e])
  have above := sub_nonneg.mpr gap_ge
  have below := sub_nonneg.mpr gap_le
  have curvature : 0 ≤ e ^ 2 * (11 - e ^ 2) := mul_nonneg (sq_nonneg e) (by linarith)
  have width_pos : 0 < 2 / 5 * e ^ 5 := by positivity
  have chord :
      2 / 5 * e ^ 5
          * (-32 * e ^ 6 + 4 * e ^ 3 * (6 + 3 * e ^ 2) * δ - e ^ 2 * (11 - e ^ 2) * δ ^ 2)
        = (2 * e * (2 / 3 * e ^ 2 + 1 / 3 * e ^ 4) - δ)
            * (16 / 225 * e ^ 8 * (1 - e ^ 2) * (40 - e ^ 4))
          + (δ - 2 * e * (2 / 3 * e ^ 2 + 2 / 15 * e ^ 4))
            * (4 / 9 * e ^ 8 * (1 - e ^ 2) * (28 + 6 * e ^ 2 - e ^ 4))
          + e ^ 2 * (11 - e ^ 2) * (2 / 5 * e ^ 5)
            * ((δ - 2 * e * (2 / 3 * e ^ 2 + 2 / 15 * e ^ 4))
              * (2 * e * (2 / 3 * e ^ 2 + 1 / 3 * e ^ 4) - δ)) := by
    ring
  refine nonneg_of_mul_nonneg_right ?_ width_pos
  rw [chord]
  exact add_nonneg (add_nonneg (mul_nonneg below at_lower) (mul_nonneg above at_upper))
    (mul_nonneg (mul_nonneg curvature width_pos.le) (mul_nonneg above below))

/-- **The spin of a spheroid is to its tumble at most as its drag along the axis is to that
across it**, `spin · across ≤ tumble · along`, for the closed forms at every eccentricity. It is
what keeps the rotational drags ordered in a crowd, which raises the spin with the drag along
the axis and the tumble with the drag across it. -/
theorem openSpin_mul_openAcross_le (e_pos : 0 < e) (e_lt_one : e < 1) :
    openSpin e * openAcross e ≤ openTumble e * openAlong e := by
  have spin_denominator := spin_denominator_pos e_pos e_lt_one
  have across_denominator := across_denominator_pos e_pos e_lt_one
  have along_denominator := lengthwise_pos e_pos e_lt_one
  have room : 0 < 1 - e ^ 2 := by nlinarith
  have quadratic := crowd_quadratic_nonneg e_pos e_lt_one (spin_gap_ge e_pos e_lt_one)
    (spin_gap_le e_pos e_lt_one)
  have core : 0 ≤ (2 - e ^ 2) * (2 * e - (1 - e ^ 2) * span e)
      * (2 * e + (3 * e ^ 2 - 1) * span e) - 2 * (1 - e ^ 2) * (lengthwise e * lengthwise e) := by
    refine nonneg_of_mul_nonneg_right ?_ room
    have factored : (1 - e ^ 2) * ((2 - e ^ 2) * (2 * e - (1 - e ^ 2) * span e)
        * (2 * e + (3 * e ^ 2 - 1) * span e) - 2 * (1 - e ^ 2) * (lengthwise e * lengthwise e))
        = -32 * e ^ 6 + 4 * e ^ 3 * (6 + 3 * e ^ 2) * (2 * e - (1 - e ^ 2) * span e)
          - e ^ 2 * (11 - e ^ 2) * (2 * e - (1 - e ^ 2) * span e) ^ 2 := by
      unfold lengthwise
      ring
    rw [factored]
    exact quadratic
  have scaled := mul_nonneg (by positivity : (0 : ℝ) ≤ 32 / 9 * e ^ 6) core
  unfold openSpin openAcross openTumble openAlong
  rw [div_mul_div_comm, div_mul_div_comm,
    div_le_div_iff₀ (mul_pos spin_denominator across_denominator)
      (mul_pos along_denominator along_denominator)]
  nlinarith

/-- **Close to a sphere a spheroid resists spin no more than tumbling**, for the series the
kernel uses. It is the ordering of the rotational drags on the kernel's other branch. -/
theorem nearSpin_le_nearTumble (s_nonneg : 0 ≤ s) : nearSpin s ≤ nearTumble s := by
  have spin_series : 0 < 1 + 1 / 5 * s + 3 / 35 * s ^ 2 := by positivity
  have along_series : 0 < 1 + 2 / 5 * s + 9 / 35 * s ^ 2 := by positivity
  have cube_nonneg : 0 ≤ s ^ 3 := by positivity
  have tumble : nearTumble s = 1 / 2 * (2 - s) / (1 + 2 / 5 * s + 9 / 35 * s ^ 2) := by
    unfold nearTumble nearAlong
    ring
  rw [tumble]
  unfold nearSpin
  rw [div_le_div_iff₀ spin_series along_series]
  nlinarith [sq_nonneg s]

/-- **Close to a sphere the spin is to the tumble at most as the drag along the axis is to that
across it**, for the series the kernel uses. It is what keeps the rotational drags ordered in a
crowd on the kernel's other branch. -/
theorem nearSpin_mul_nearAcross_le (s_nonneg : 0 ≤ s) (s_le_one : s ≤ 1) :
    nearSpin s * nearAcross s ≤ nearTumble s * nearAlong s := by
  have spin_series : 0 < 1 + 1 / 5 * s + 3 / 35 * s ^ 2 := by positivity
  have across_series : 0 < 1 + 3 / 10 * s + 6 / 35 * s ^ 2 := by positivity
  have along_series : 0 < 1 + 2 / 5 * s + 9 / 35 * s ^ 2 := by positivity
  have room := sub_nonneg.mpr s_le_one
  have core : (1 - s) * ((1 + 2 / 5 * s + 9 / 35 * s ^ 2) * (1 + 2 / 5 * s + 9 / 35 * s ^ 2))
      ≤ 1 / 2 * (2 - s)
        * ((1 + 1 / 5 * s + 3 / 35 * s ^ 2) * (1 + 3 / 10 * s + 6 / 35 * s ^ 2)) := by
    nlinarith [mul_nonneg s_nonneg room, mul_nonneg (mul_nonneg s_nonneg s_nonneg) room,
      mul_nonneg (mul_nonneg (mul_nonneg s_nonneg s_nonneg) s_nonneg) room,
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg s_nonneg s_nonneg) s_nonneg) s_nonneg) room]
  have left : nearSpin s * nearAcross s
      = (1 - s) / ((1 + 1 / 5 * s + 3 / 35 * s ^ 2) * (1 + 3 / 10 * s + 6 / 35 * s ^ 2)) := by
    unfold nearSpin nearAcross
    rw [div_mul_div_comm, mul_one]
  have right : nearTumble s * nearAlong s
      = 1 / 2 * (2 - s)
        / ((1 + 2 / 5 * s + 9 / 35 * s ^ 2) * (1 + 2 / 5 * s + 9 / 35 * s ^ 2)) := by
    unfold nearTumble nearAlong
    rw [mul_one_div, mul_one_div, div_div]
  rw [left, right,
    div_le_div_iff₀ (mul_pos spin_series across_series) (mul_pos along_series along_series)]
  linarith

end Spheroid

/-! ## The drag the kernel computes -/

namespace FluidDrag

/-- **An ordered drag**: positive, with the drag along the axis at most that across it and the
drag of spin at most that of tumbling. -/
structure IsOrdered (fluid : FluidDrag) : Prop where
  /-- the fluid resists motion along the axis -/
  along_pos : 0 < fluid.along
  /-- the fluid resists motion along the axis no more than across it -/
  along_le_across : fluid.along ≤ fluid.across
  /-- the fluid resists spin about the axis -/
  spin_pos : 0 < fluid.spin
  /-- the fluid resists spin about the axis no more than tumbling -/
  spin_le_tumble : fluid.spin ≤ fluid.tumble

end FluidDrag

/-- **The squared eccentricity** of the spheroid of half length `a` and radius `r`,
`1 - (r/a)²`. -/
noncomputable def eccentricitySquare (halfLength radius : ℝ) : ℝ :=
  1 - radius / halfLength * (radius / halfLength)

/-- **The drag of open fluid on a cell**, as that on the prolate spheroid of its half length and
radius: the series in the squared eccentricity `s` where `s < 0.05`, with a negative `s` taken
as zero, and the closed forms elsewhere, times `6 π μ a` for the translations and `8 π μ a³` for
the rotations. The engine computes it as `step_spheroid_drag`, in
`cpp/cpu/kernels/contact_step.hpp`, `cpp/cuda/kernels/contact_step.cuh`, and
`cpp/metal/kernels/contact_step_kernels.metal`. -/
noncomputable def stepSpheroidDrag (halfLength radius μ : ℝ) : FluidDrag :=
  if eccentricitySquare halfLength radius < 0.05 then
    { along := 6 * π * μ * halfLength * nearAlong (max (eccentricitySquare halfLength radius) 0)
      across := 6 * π * μ * halfLength * nearAcross (max (eccentricitySquare halfLength radius) 0)
      spin := 8 * π * μ * halfLength * halfLength * halfLength
        * nearSpin (max (eccentricitySquare halfLength radius) 0)
      tumble := 8 * π * μ * halfLength * halfLength * halfLength
        * nearTumble (max (eccentricitySquare halfLength radius) 0) }
  else
    { along := 6 * π * μ * halfLength * openAlong √(eccentricitySquare halfLength radius)
      across := 6 * π * μ * halfLength * openAcross √(eccentricitySquare halfLength radius)
      spin := 8 * π * μ * halfLength * halfLength * halfLength
        * openSpin √(eccentricitySquare halfLength radius)
      tumble := 8 * π * μ * halfLength * halfLength * halfLength
        * openTumble √(eccentricitySquare halfLength radius) }

/-- **The drag of a cell among others**: the open drag, with `(1 + 0.13 σ)` times the bed's drag
added along the axis and `(1 + 0.72 σ)` times it across, the spin raised by the factor the drag
along the axis rises by, and the tumble by the factor the drag across it rises by. The engine
computes it as `step_crowded_drag`, in `cpp/cpu/kernels/contact_step.hpp`,
`cpp/cuda/kernels/contact_step.cuh`, and `cpp/metal/kernels/contact_step_kernels.metal`. -/
noncomputable def stepCrowdedDrag (openFluid : FluidDrag) (crowding totalLength radius μ : ℝ) :
    FluidDrag where
  along := openFluid.along
    + (1 + 0.13 * slenderness totalLength radius)
      * bedDrag μ (totalLength - 2 * radius) radius crowding
  across := openFluid.across
    + (1 + 0.72 * slenderness totalLength radius)
      * bedDrag μ (totalLength - 2 * radius) radius crowding
  spin := openFluid.spin
    + openFluid.spin
      * ((1 + 0.13 * slenderness totalLength radius)
        * bedDrag μ (totalLength - 2 * radius) radius crowding) / openFluid.along
  tumble := openFluid.tumble
    + openFluid.tumble
      * ((1 + 0.72 * slenderness totalLength radius)
        * bedDrag μ (totalLength - 2 * radius) radius crowding) / openFluid.across

/-- **The drag `step_bodies` gives a cell**: the open drag on the spheroid of the cell's full
length and width, crowded. The engine computes it within `step_bodies`, in
`cpp/cpu/kernels/contact_step.hpp`, `cpp/cuda/kernels/contact_step.cuh`, and
`cpp/metal/kernels/contact_step_kernels.metal`, and keeps it for `step_surface`. -/
noncomputable def stepFluidDrag (cell : StepCell) (crowding μ : ℝ) : FluidDrag :=
  stepCrowdedDrag (stepSpheroidDrag (1 / 2 * (cell.l + 2 * cell.r)) cell.r μ) crowding
    (cell.l + 2 * cell.r) cell.r μ

section Kernel

variable {halfLength radius μ crowding totalLength : ℝ} {openFluid : FluidDrag}

/-- The squared eccentricity of a cell at least as long as wide lies in `[0, 1)`. -/
theorem eccentricitySquare_mem (radius_pos : 0 < radius) (radius_le : radius ≤ halfLength) :
    0 ≤ eccentricitySquare halfLength radius ∧ eccentricitySquare halfLength radius < 1 := by
  have half_pos : 0 < halfLength := radius_pos.trans_le radius_le
  have ratio_pos : 0 < radius / halfLength := div_pos radius_pos half_pos
  have ratio_le : radius / halfLength ≤ 1 := (div_le_one half_pos).mpr radius_le
  unfold eccentricitySquare
  constructor <;> nlinarith

/-- A quadruple of resistances that are ordered, scaled to drags. -/
private theorem scaled_isOrdered {translate rotate along across spin tumble : ℝ}
    (translate_pos : 0 < translate) (rotate_pos : 0 < rotate) (along_pos : 0 < along)
    (along_le : along ≤ across) (spin_pos : 0 < spin) (spin_le : spin ≤ tumble) :
    FluidDrag.IsOrdered
      { along := translate * along
        across := translate * across
        spin := rotate * spin
        tumble := rotate * tumble } where
  along_pos := mul_pos translate_pos along_pos
  along_le_across := mul_le_mul_of_nonneg_left along_le translate_pos.le
  spin_pos := mul_pos rotate_pos spin_pos
  spin_le_tumble := mul_le_mul_of_nonneg_left spin_le rotate_pos.le

/-- **The open drag the kernel computes is ordered**, for every cell of positive radius at least
as long as wide, on both of the kernel's branches. It is the ordering at every aspect ratio. -/
theorem stepSpheroidDrag_isOrdered (radius_pos : 0 < radius) (radius_le : radius ≤ halfLength)
    (μ_pos : 0 < μ) : (stepSpheroidDrag halfLength radius μ).IsOrdered := by
  have half_pos : 0 < halfLength := radius_pos.trans_le radius_le
  obtain ⟨square_nonneg, square_lt_one⟩ := eccentricitySquare_mem radius_pos radius_le
  have translate_pos : 0 < 6 * π * μ * halfLength := by positivity
  have rotate_pos : 0 < 8 * π * μ * halfLength * halfLength * halfLength := by positivity
  unfold stepSpheroidDrag
  split_ifs with near
  · rw [max_eq_left square_nonneg]
    have spin_series : 0 < 1 + 1 / 5 * eccentricitySquare halfLength radius
        + 3 / 35 * eccentricitySquare halfLength radius ^ 2 := by positivity
    exact scaled_isOrdered translate_pos rotate_pos
      (by unfold nearAlong; positivity) (nearAlong_le_nearAcross square_nonneg)
      (div_pos (by linarith) spin_series)
      (nearSpin_le_nearTumble square_nonneg)
  · have square_pos : 0 < eccentricitySquare halfLength radius := by
      rw [not_lt] at near
      exact lt_of_lt_of_le (by norm_num) near
    have e_pos := Real.sqrt_pos.mpr square_pos
    have e_lt_one : √(eccentricitySquare halfLength radius) < 1 := by
      rw [Real.sqrt_lt' one_pos]
      linarith
    exact scaled_isOrdered translate_pos rotate_pos (openAlong_pos e_pos e_lt_one)
      (openAlong_le_openAcross e_pos e_lt_one) (openSpin_pos e_pos e_lt_one)
      (openSpin_le_openTumble e_pos e_lt_one)

/-- **The open drag the kernel computes has `spin · across ≤ tumble · along`**, on both of the
kernel's branches. It is the condition under which a crowd keeps the rotational drags ordered. -/
theorem stepSpheroidDrag_spin_mul_across_le (radius_pos : 0 < radius)
    (radius_le : radius ≤ halfLength) (μ_pos : 0 < μ) :
    (stepSpheroidDrag halfLength radius μ).spin * (stepSpheroidDrag halfLength radius μ).across
      ≤ (stepSpheroidDrag halfLength radius μ).tumble
        * (stepSpheroidDrag halfLength radius μ).along := by
  have half_pos : 0 < halfLength := radius_pos.trans_le radius_le
  obtain ⟨square_nonneg, square_lt_one⟩ := eccentricitySquare_mem radius_pos radius_le
  have scale_nonneg :
      0 ≤ 8 * π * μ * halfLength * halfLength * halfLength * (6 * π * μ * halfLength) := by
    positivity
  have scaled : ∀ {along across spin tumble : ℝ}, spin * across ≤ tumble * along →
      8 * π * μ * halfLength * halfLength * halfLength * spin * (6 * π * μ * halfLength * across)
        ≤ 8 * π * μ * halfLength * halfLength * halfLength * tumble
          * (6 * π * μ * halfLength * along) := by
    intro along across spin tumble shape
    have product := mul_le_mul_of_nonneg_left shape scale_nonneg
    linarith
  unfold stepSpheroidDrag
  split_ifs with near
  · rw [max_eq_left square_nonneg]
    exact scaled (nearSpin_mul_nearAcross_le square_nonneg square_lt_one.le)
  · have square_pos : 0 < eccentricitySquare halfLength radius := by
      rw [not_lt] at near
      exact lt_of_lt_of_le (by norm_num) near
    have e_pos := Real.sqrt_pos.mpr square_pos
    have e_lt_one : √(eccentricitySquare halfLength radius) < 1 := by
      rw [Real.sqrt_lt' one_pos]
      linarith
    exact scaled (openSpin_mul_openAcross_le e_pos e_lt_one)

/-- **Drags raised by factors stay ordered for every bed exactly where** `spin ≤ tumble` and
`spin · a / along ≤ tumble · c / across`, for the weights `a` and `c` of the bed's drag along and
across the axis. It is the condition on the open drags and the two weights under which crowding
keeps the rotational ordering. -/
theorem crowded_spin_le_tumble_iff {along across spin tumble a c : ℝ} :
    (∀ bed, 0 ≤ bed → spin + spin * (a * bed) / along ≤ tumble + tumble * (c * bed) / across)
      ↔ spin ≤ tumble ∧ spin * a / along ≤ tumble * c / across := by
  have linear : ∀ bed, spin + spin * (a * bed) / along ≤ tumble + tumble * (c * bed) / across
      ↔ bed * (spin * a / along - tumble * c / across) ≤ tumble - spin := by
    intro bed
    rw [show spin * (a * bed) / along = bed * (spin * a / along) by ring,
      show tumble * (c * bed) / across = bed * (tumble * c / across) by ring]
    constructor <;> intro bound <;> linarith
  constructor
  · intro ordered
    have uncrowded := (linear 0).mp (ordered 0 le_rfl)
    rw [zero_mul] at uncrowded
    refine ⟨sub_nonneg.mp uncrowded, ?_⟩
    by_contra slope
    rw [not_le, ← sub_pos] at slope
    have bed_nonneg : 0 ≤ (tumble - spin + 1) / (spin * a / along - tumble * c / across) :=
      div_nonneg (by linarith) slope.le
    have crowded := (linear _).mp (ordered _ bed_nonneg)
    rw [div_mul_cancel₀ _ slope.ne'] at crowded
    linarith
  · rintro ⟨uncrowded, slope⟩ bed bed_nonneg
    rw [linear]
    have product := mul_nonneg bed_nonneg (sub_nonneg.mpr slope)
    linarith

/-- **A crowd keeps an ordered drag ordered**, where the open drag has
`spin · across ≤ tumble · along`. It carries the ordering from open fluid to a bed of any
volume fraction, though the bed weighs differently along the axis and across it. -/
theorem stepCrowdedDrag_isOrdered (ordered : openFluid.IsOrdered)
    (spin_mul_across_le : openFluid.spin * openFluid.across ≤ openFluid.tumble * openFluid.along)
    (μ_nonneg : 0 ≤ μ) (crowding_nonneg : 0 ≤ crowding)
    (shaft_nonneg : 0 ≤ totalLength - 2 * radius) (radius_nonneg : 0 ≤ radius) :
    (stepCrowdedDrag openFluid crowding totalLength radius μ).IsOrdered := by
  have bed := bedDrag_nonneg μ_nonneg crowding_nonneg shaft_nonneg radius_nonneg
  have slender := (slenderness_mem (L := totalLength) (r := radius)).1
  have along_pos := ordered.along_pos
  have across_pos := along_pos.trans_le ordered.along_le_across
  have tumble_pos := ordered.spin_pos.trans_le ordered.spin_le_tumble
  have added_along : 0 ≤ (1 + 0.13 * slenderness totalLength radius)
      * bedDrag μ (totalLength - 2 * radius) radius crowding := by positivity
  have added_le : (1 + 0.13 * slenderness totalLength radius)
      * bedDrag μ (totalLength - 2 * radius) radius crowding
        ≤ (1 + 0.72 * slenderness totalLength radius)
          * bedDrag μ (totalLength - 2 * radius) radius crowding := by
    nlinarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · change 0 < openFluid.along + _
    linarith
  · change openFluid.along + _ ≤ openFluid.across + _
    linarith [ordered.along_le_across]
  · change 0 < openFluid.spin + openFluid.spin * _ / openFluid.along
    have raised := div_nonneg (mul_nonneg ordered.spin_pos.le added_along) along_pos.le
    linarith [ordered.spin_pos]
  · change openFluid.spin + openFluid.spin * _ / openFluid.along
      ≤ openFluid.tumble + openFluid.tumble * _ / openFluid.across
    have raised : openFluid.spin
        * ((1 + 0.13 * slenderness totalLength radius)
          * bedDrag μ (totalLength - 2 * radius) radius crowding) / openFluid.along
        ≤ openFluid.tumble
          * ((1 + 0.72 * slenderness totalLength radius)
            * bedDrag μ (totalLength - 2 * radius) radius crowding) / openFluid.across := by
      rw [div_le_div_iff₀ along_pos across_pos]
      have first := mul_le_mul_of_nonneg_right spin_mul_across_le added_along
      have second := mul_le_mul_of_nonneg_left added_le (mul_pos tumble_pos along_pos).le
      linarith
    linarith [ordered.spin_le_tumble]

/-- **The drag `step_bodies` gives a cell is ordered**, for a cell of positive radius and a
centerline that is not negative, a positive viscosity, and a crowding that is not negative. It is
the ordering for every aspect ratio and every volume fraction the engine allows. -/
theorem stepFluidDrag_isOrdered {cell : StepCell} (l_nonneg : 0 ≤ cell.l) (r_pos : 0 < cell.r)
    (μ_pos : 0 < μ) (crowding_nonneg : 0 ≤ crowding) :
    (stepFluidDrag cell crowding μ).IsOrdered := by
  have radius_le : cell.r ≤ 1 / 2 * (cell.l + 2 * cell.r) := by linarith
  exact stepCrowdedDrag_isOrdered (stepSpheroidDrag_isOrdered r_pos radius_le μ_pos)
    (stepSpheroidDrag_spin_mul_across_le r_pos radius_le μ_pos) μ_pos.le crowding_nonneg
    (by linarith) r_pos.le

end Kernel

/-! ## Friction, and the bodies of the step -/

section Bodies

variable {body : ContactBody} {fluid : FluidDrag} {friction totalLength radius : ℝ}

/-- **Friction keeps the mobilities ordered**, where the drag is ordered, the friction is not
negative, and `3 r² ≤ L²`. Friction adds the same to both translational drags, and more to the
tumble than to the spin for a cell that long. -/
theorem stepResisted_isOrdered (ordered : fluid.IsOrdered) (friction_nonneg : 0 ≤ friction)
    (long_enough : 3 * radius * radius ≤ totalLength * totalLength) :
    (stepResisted body fluid friction totalLength radius).IsOrdered where
  translational_nonneg := by
    change 0 ≤ 1 / (friction + fluid.across)
    exact one_div_nonneg.mpr (by linarith [ordered.along_pos, ordered.along_le_across])
  axialTranslational_nonneg := by
    change 0 ≤ 1 / (friction + fluid.along) - 1 / (friction + fluid.across)
    have slower := one_div_le_one_div_of_le (by linarith [ordered.along_pos] :
      0 < friction + fluid.along) (by linarith [ordered.along_le_across] :
      friction + fluid.along ≤ friction + fluid.across)
    linarith
  transverse_nonneg := by
    change 0 ≤
      1 / (friction * (totalLength * totalLength + 3 * radius * radius) / 12 + fluid.tumble)
    have rubbed : 0 ≤ friction * (totalLength * totalLength + 3 * radius * radius) / 12 :=
      div_nonneg (mul_nonneg friction_nonneg
        (by nlinarith [mul_self_nonneg totalLength, mul_self_nonneg radius])) (by norm_num)
    exact one_div_nonneg.mpr (by linarith [ordered.spin_pos, ordered.spin_le_tumble])
  transverse_le_axial := by
    change 1 / (friction * (totalLength * totalLength + 3 * radius * radius) / 12 + fluid.tumble)
      ≤ 1 / (1 / 2 * friction * radius * radius + fluid.spin)
    have rubbed : 0 ≤ 1 / 2 * friction * radius * radius := by
      nlinarith [mul_nonneg friction_nonneg (mul_self_nonneg radius)]
    have more := mul_nonneg friction_nonneg (sub_nonneg.mpr long_enough)
    exact one_div_le_one_div_of_le (by linarith [ordered.spin_pos])
      (by linarith [ordered.spin_le_tumble])

variable {cell : StepCell} {growthRate restLength compression axialCompliance dt : ℝ}
  {driftLinear driftAngular : ℝ³} {fixed : Bool}

/-- **The body of every cell is ordered as a substep begins**, fixed or not, where its drag is
ordered and its centerline is not negative. It makes the separation of the bodies `step_bodies`
builds positive semidefinite whatever the axes are. -/
theorem stepBodies_isOrdered (ordered : fluid.IsOrdered) (l_nonneg : 0 ≤ cell.l)
    (r_nonneg : 0 ≤ cell.r) :
    (stepBodies cell growthRate restLength compression driftLinear driftAngular axialCompliance
      dt fluid fixed).IsOrdered := by
  cases fixed
  · exact stepResisted_isOrdered ordered le_rfl (by nlinarith [mul_nonneg l_nonneg r_nonneg])
  · exact
      { translational_nonneg := le_refl (0 : ℝ)
        axialTranslational_nonneg := le_refl (0 : ℝ)
        transverse_nonneg := le_refl (0 : ℝ)
        transverse_le_axial := le_refl (0 : ℝ) }

variable {surfaceFriction pressed : ℝ}

/-- **Surfaces leave the mobilities of a cell ordered**, where the body and the drag are ordered
and `3 r² ≤ L²`. It makes the separation of the bodies `step_surface` builds positive
semidefinite whatever the axes are. -/
theorem stepSurface_isOrdered (body_ordered : body.IsOrdered) (ordered : fluid.IsOrdered)
    (totalLength_nonneg : 0 ≤ totalLength)
    (long_enough : 3 * radius * radius ≤ totalLength * totalLength) :
    (stepSurface body fluid surfaceFriction pressed totalLength radius driftLinear driftAngular
      fixed).IsOrdered := by
  unfold stepSurface
  split_ifs with unrubbed pressing
  · exact body_ordered
  · have rubbing : 0 < surfaceFriction := by
      by_contra not_rubbing
      exact unrubbed (Or.inl not_rubbing)
    have half_nonneg : (0 : ℝ) ≤ 1 / 2 := by norm_num
    exact stepResisted_isOrdered ordered
      (mul_nonneg (mul_nonneg (mul_nonneg rubbing.le half_nonneg) totalLength_nonneg)
        pressing.le) long_enough
  · exact body_ordered

/-- **The bodies the step builds from the kernel's drag are ordered**, before and after the
friction of surfaces, for a cell of positive radius and a centerline that is not negative, a
positive viscosity, and a crowding that is not negative. It is the hypothesis of
`posSemidef_separationMatrix_of_isOrdered` for the engine's own bodies. -/
theorem stepSurface_stepBodies_isOrdered {μ crowding : ℝ} {surfaceDriftLinear
    surfaceDriftAngular : ℝ³} (l_nonneg : 0 ≤ cell.l) (r_pos : 0 < cell.r) (μ_pos : 0 < μ)
    (crowding_nonneg : 0 ≤ crowding) :
    (stepSurface
      (stepBodies cell growthRate restLength compression driftLinear driftAngular
        axialCompliance dt (stepFluidDrag cell crowding μ) fixed)
      (stepFluidDrag cell crowding μ) surfaceFriction pressed (cell.l + 2 * cell.r) cell.r
      surfaceDriftLinear surfaceDriftAngular fixed).IsOrdered := by
  have ordered := stepFluidDrag_isOrdered l_nonneg r_pos μ_pos crowding_nonneg
  exact stepSurface_isOrdered (stepBodies_isOrdered ordered l_nonneg r_pos.le) ordered
    (by linarith) (by nlinarith [mul_nonneg l_nonneg r_pos.le])

end Bodies

/-! ## The separation, whatever the axes -/

section Separation

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
  (rows : ι → ContactRow κ) (bodies : κ → ContactBody)

/-- **Forces never bring ordered cells closer together**, whatever the lengths of their axes. It
is `sum_mul_separationRate_self_nonneg` without the condition on the axes. -/
theorem sum_mul_separationRate_self_nonneg_of_isOrdered (ordered : ∀ b, (bodies b).IsOrdered)
    (g : ι → ℝ) : 0 ≤ ∑ j, g j * separationRate rows bodies g j := by
  rw [sum_mul_separationRate]
  exact Finset.sum_nonneg fun b _ =>
    add_nonneg ((ordered b).inner_moved_self_nonneg _) ((ordered b).inner_turned_self_nonneg _)

omit [Fintype ι] in
/-- **The separation of ordered bodies is positive semidefinite**, whatever the lengths of their
axes. It is `posSemidef_separationMatrix` without the condition on the axes, which the engine
does not check. -/
theorem posSemidef_separationMatrix_of_isOrdered [Finite ι]
    (ordered : ∀ b, (bodies b).IsOrdered) : (separationMatrix rows bodies).PosSemidef := by
  have := Fintype.ofFinite ι
  have hermitian : (separationMatrix rows bodies).IsHermitian :=
    (conjTranspose_eq_transpose_of_trivial _).trans (transpose_separationMatrix rows bodies)
  refine PosSemidef.of_dotProduct_mulVec_nonneg hermitian fun x => ?_
  rw [star_trivial, separationMatrix_mulVec]
  exact sum_mul_separationRate_self_nonneg_of_isOrdered rows bodies ordered x

variable {rows bodies} {dt : ℝ}

omit [Fintype ι] [Fintype κ] [DecidableEq κ] in
/-- **Ordered bodies with their axes scaled to unit vectors are a contact system.** It supplies
the condition on the axes that `IsContactSystem` asks and the engine does not check. -/
theorem isContactSystem_unitAxis (dt_pos : 0 < dt) (rows_valid : ∀ j, (rows j).IsValid)
    (ordered : ∀ b, (bodies b).IsOrdered) (elastic_nonneg : ∀ b, 0 ≤ (bodies b).elastic) :
    IsContactSystem rows (fun b => (bodies b).unitAxis) dt where
  dt_pos := dt_pos
  rows_valid := rows_valid
  bodies_valid b := (ordered b).isValid_unitAxis
  norm_axis _ := ContactBody.norm_axis_unitAxis_le
  elastic_nonneg := elastic_nonneg

omit [Fintype κ] in
/-- **A cell answers the multipliers the same with its axis scaled to a unit vector.** It is why
the problem of the scaled bodies is the engine's. -/
theorem contactRespondBody_unitAxis (body : ContactBody) (factor : ℝ → ℝ) (g : ι → ℝ) (b : κ) :
    contactRespondBody rows body.unitAxis factor g b = contactRespondBody rows body factor g b := by
  unfold contactRespondBody
  rw [ContactBody.moved_unitAxis, ContactBody.turned_unitAxis]
  rfl

/-- **The engine's gap, with axes of any length, is the gap of a contact problem**: that of the
bodies with their axes scaled to unit vectors. It makes the theorems of `Complementarity` and
`AssembledProblem` statements about the solve as the engine runs it, with no condition on the
axes. -/
theorem gap_assembledProblem_unitAxis {f : LoadResponse}
    (system : IsContactSystem rows (fun b => (bodies b).unitAxis) dt) (g : ι → ℝ) (j : ι) :
    (assembledProblem rows (fun b => (bodies b).unitAxis) f dt system).gap g j =
      contactRowGap (rows j) (fun b => contactRespondBody rows (bodies b) f g b) (g j) dt := by
  rw [gap_assembledProblem]
  simp only [contactRespondBody_unitAxis]

end Separation

end MicroSimulator
