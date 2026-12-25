module

public import MicroSimulator.Mechanics.Contact.Geometry.RodPlace /- RodPlace -/
public import Mathlib.Topology.EMetricSpace.Lipschitz /- LocallyLipschitz -/

/-!
# How near two rods are

What two cells do to each other on contact, such as handing over a plasmid, does not begin at the
instant at which their surfaces meet. A pilus or a sheath bridges a small gap, and a law that jumped
at contact would let the least error in a place decide whether two cells are neighbors at all.

Let `d` be the least distance between the centerlines of two rods. Their surfaces are `d - r₁ - r₂`
apart, their *gap*, which is negative where the rods overlap. For the distance `ρ` that cells reach
over, their *nearness* is

  `min 1 (1 - gap / ρ)`,  or zero where that is negative.

It is one for rods that touch or overlap, falls evenly as they part, and is zero from the gap `ρ`.

**It has no jump**, `locallyLipschitz_nearness`. The points of the centerlines that are nearest may
jump as the rods move, as they do where rods become parallel, but the least distance does not: it is
the least of the distances between all pairs of points, and each of these changes by at most a
multiple of how far the rods move.
-/

@[expose] public section

open Set

namespace MicroSimulator

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **A point of a centerline**, for a number `s` that is minus one at one end and one at the
other. -/
noncomputable def RodPlace.along (x : RodPlace E) (s : ℝ) : E :=
  x.1 + (s * (x.2.2.1 / 2)) • x.2.1

/-- **The least distance between two centerlines.** -/
noncomputable def centerlineDistance (x y : RodPlace E) : ℝ :=
  ⨅ s : Icc (-1 : ℝ) 1 × Icc (-1 : ℝ) 1, ‖x.along s.1 - y.along s.2‖

/-- **The gap between the surfaces of two rods**, negative where they overlap. -/
noncomputable def surfaceGap (x y : RodPlace E) : ℝ :=
  centerlineDistance x y - (x.2.2.2 + y.2.2.2)

/-- **How near two surfaces are** across a gap, for the distance `ρ` that cells reach over: one
where they touch, and zero where the gap is at least `ρ`. -/
noncomputable def nearnessAcross (ρ gap : ℝ) : ℝ :=
  max (min 1 (1 - gap / ρ)) 0

/-- **How near two rods are.** -/
noncomputable def nearness (ρ : ℝ) (x y : RodPlace E) : ℝ :=
  nearnessAcross ρ (surfaceGap x y)

variable {ρ : ℝ} {x y : RodPlace E}

/-- The nearness is not negative. -/
theorem nearness_nonneg : 0 ≤ nearness ρ x y :=
  le_max_right _ _

/-- It is at most one. -/
theorem nearness_le_one : nearness ρ x y ≤ 1 :=
  max_le (min_le_left _ _) zero_le_one

/-- **It is one for rods that touch or overlap.** -/
theorem nearness_eq_one (ρ_pos : 0 < ρ) (touch : surfaceGap x y ≤ 0) : nearness ρ x y = 1 := by
  have := div_nonpos_of_nonpos_of_nonneg touch ρ_pos.le
  unfold nearness nearnessAcross
  rw [min_eq_left (by linarith), max_eq_left zero_le_one]

/-- **It is zero for rods further apart than cells reach.** -/
theorem nearness_eq_zero (ρ_pos : 0 < ρ) (far : ρ ≤ surfaceGap x y) : nearness ρ x y = 0 := by
  have := (one_le_div ρ_pos).mpr far
  exact max_eq_right ((min_le_right _ _).trans (by linarith))

/-- No pair of points is nearer than the centerlines are. -/
theorem centerlineDistance_le (s : Icc (-1 : ℝ) 1 × Icc (-1 : ℝ) 1) :
    centerlineDistance x y ≤ ‖x.along s.1 - y.along s.2‖ :=
  ciInf_le ⟨0, by rintro _ ⟨_, rfl⟩; exact norm_nonneg _⟩ s

/-- A point of a centerline moves by at most a multiple of how far the rod does. -/
private theorem norm_along_sub_le {B : ℝ} {x x' : RodPlace E} (axis : ‖x.2.1‖ ≤ B)
    (length : |x'.2.2.1| ≤ B) (s : Icc (-1 : ℝ) 1) :
    ‖x.along s - x'.along s‖ ≤ (1 + B) * dist x x' := by
  have place : ‖x.1 - x'.1‖ ≤ dist x x' := by
    rw [← dist_eq_norm]
    exact le_max_left _ _
  have rest : dist x.2 x'.2 ≤ dist x x' := le_max_right _ _
  have turned : ‖x.2.1 - x'.2.1‖ ≤ dist x x' := by
    rw [← dist_eq_norm]
    exact (le_max_left _ _).trans rest
  have longer : |x.2.2.1 - x'.2.2.1| ≤ dist x x' := by
    rw [← Real.dist_eq]
    exact ((le_max_left _ _).trans (le_max_right _ _)).trans rest
  have small : |(s : ℝ)| ≤ 1 := abs_le.mpr s.2
  have B_nonneg : 0 ≤ B := (norm_nonneg _).trans axis
  have split : x.along s - x'.along s = (x.1 - x'.1) +
      ((s : ℝ) / 2) • ((x.2.2.1 - x'.2.2.1) • x.2.1 + x'.2.2.1 • (x.2.1 - x'.2.1)) := by
    unfold RodPlace.along
    module
  rw [split]
  refine (norm_add_le _ _).trans ?_
  have half : |(s : ℝ) / 2| ≤ 1 / 2 := by
    rw [abs_div, abs_two]
    linarith
  have inner : ‖(x.2.2.1 - x'.2.2.1) • x.2.1 + x'.2.2.1 • (x.2.1 - x'.2.1)‖ ≤
      2 * (B * dist x x') := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    have one := mul_le_mul longer axis (norm_nonneg _) dist_nonneg
    have two := mul_le_mul length turned (norm_nonneg _) B_nonneg
    linarith
  have scaled : ‖((s : ℝ) / 2) • ((x.2.2.1 - x'.2.2.1) • x.2.1 + x'.2.2.1 • (x.2.1 - x'.2.1))‖ ≤
      1 / 2 * (2 * (B * dist x x')) := by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul half inner (norm_nonneg _) (by norm_num)
  linarith

/-- **The least distance between two centerlines has no jump.** -/
theorem locallyLipschitz_centerlineDistance :
    LocallyLipschitz fun q : RodPlace E × RodPlace E => centerlineDistance q.1 q.2 := by
  intro q
  set B := ‖q‖ + 1
  have B_nonneg : 0 ≤ B := by positivity
  have bounded (q' : RodPlace E × RodPlace E) (near : q' ∈ Metric.ball q 1) : ‖q'‖ ≤ B := by
    have := norm_le_norm_add_norm_sub' q' q
    rw [← dist_eq_norm, dist_comm] at this
    linarith [Metric.mem_ball'.mp near]
  refine ⟨⟨2 * (1 + B), by positivity⟩, Metric.ball q 1, Metric.ball_mem_nhds q one_pos, ?_⟩
  have one_side (a b : RodPlace E × RodPlace E) (a_mem : a ∈ Metric.ball q 1)
      (b_mem : b ∈ Metric.ball q 1) :
      centerlineDistance a.1 a.2 ≤ centerlineDistance b.1 b.2 + 2 * (1 + B) * dist a b := by
    have zero : (0 : ℝ) ∈ Icc (-1) 1 := by constructor <;> norm_num
    have : Nonempty (Icc (-1 : ℝ) 1 × Icc (-1 : ℝ) 1) := ⟨⟨0, zero⟩, ⟨0, zero⟩⟩
    rw [← sub_le_iff_le_add]
    refine le_ciInf fun s => ?_
    have a_le := bounded a a_mem
    have b_le := bounded b b_mem
    have parts {x : RodPlace E} (le : ‖x‖ ≤ B) : ‖x.2.1‖ ≤ B ∧ |x.2.2.1| ≤ B :=
      ⟨((norm_fst_le x.2).trans (norm_snd_le x)).trans le,
        (((norm_fst_le x.2.2).trans (norm_snd_le x.2)).trans (norm_snd_le x)).trans le⟩
    have first := norm_along_sub_le (parts ((norm_fst_le a).trans a_le)).1
      (parts ((norm_fst_le b).trans b_le)).2 s.1
    have second := norm_along_sub_le (parts ((norm_snd_le a).trans a_le)).1
      (parts ((norm_snd_le b).trans b_le)).2 s.2
    have near_first : dist a.1 b.1 ≤ dist a b := le_max_left _ _
    have near_second : dist a.2 b.2 ≤ dist a b := le_max_right _ _
    have factor : 0 ≤ 1 + B := by linarith
    have first := first.trans (mul_le_mul_of_nonneg_left near_first factor)
    have second := second.trans (mul_le_mul_of_nonneg_left near_second factor)
    have least := centerlineDistance_le (x := a.1) (y := a.2) s
    have split : a.1.along s.1 - a.2.along s.2 = (b.1.along s.1 - b.2.along s.2) +
        ((a.1.along s.1 - b.1.along s.1) - (a.2.along s.2 - b.2.along s.2)) := by abel
    rw [split] at least
    have sum := norm_add_le (b.1.along s.1 - b.2.along s.2)
      ((a.1.along s.1 - b.1.along s.1) - (a.2.along s.2 - b.2.along s.2))
    have rest := norm_sub_le (a.1.along s.1 - b.1.along s.1) (a.2.along s.2 - b.2.along s.2)
    linarith
  refine LipschitzOnWith.of_dist_le_mul fun a a_mem b b_mem => ?_
  rw [Real.dist_eq, abs_le]
  have one := one_side a b a_mem b_mem
  have two := one_side b a b_mem a_mem
  rw [dist_comm b a] at two
  change -(2 * (1 + B) * dist a b) ≤ _ ∧ _ ≤ 2 * (1 + B) * dist a b
  constructor <;> linarith

/-- **How near two surfaces are has no jump** as the gap between them changes. -/
theorem locallyLipschitz_nearnessAcross (ρ : ℝ) : LocallyLipschitz (nearnessAcross ρ) := by
  have scaled : LipschitzWith (Real.nnabs ρ⁻¹) fun a : ℝ => 1 - a / ρ :=
    .of_dist_le_mul fun a b => by
      rw [Real.dist_eq, Real.dist_eq, Real.coe_nnabs, ← abs_mul, abs_sub_comm]
      exact (congrArg abs (by ring)).le
  exact (scaled.locallyLipschitz.const_min 1).max_const 0

/-- **How near two rods are has no jump.** -/
theorem locallyLipschitz_nearness (ρ : ℝ) :
    LocallyLipschitz fun q : RodPlace E × RodPlace E => nearness ρ q.1 q.2 := by
  have radii : LipschitzWith 2 fun q : RodPlace E × RodPlace E => q.1.2.2.2 + q.2.2.2.2 := by
    have radius : LipschitzWith 1 fun x : RodPlace E => x.2.2.2 := .of_dist_le_mul fun a b => by
      rw [NNReal.coe_one, one_mul]
      exact ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
    have both := (radius.comp LipschitzWith.prod_fst).add
      (radius.comp (LipschitzWith.prod_snd (α := RodPlace E) (β := RodPlace E)))
    simpa [one_add_one_eq_two] using both
  have gap : LocallyLipschitz fun q : RodPlace E × RodPlace E => surfaceGap q.1 q.2 :=
    locallyLipschitz_centerlineDistance.sub radii.locallyLipschitz
  exact (locallyLipschitz_nearnessAcross ρ).comp gap

end MicroSimulator
