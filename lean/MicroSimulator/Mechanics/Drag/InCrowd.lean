module

public import MicroSimulator.Mechanics.Drag.Crowded /- crowdedAlong, crowdedAcross -/
public import MicroSimulator.Mechanics.Drag.OpenFluid /- dragAlong, dragAcross -/

/-!
# The drag on a cell of any length in a crowd

`OpenFluid` gives the drag on a cell that is alone, and `Crowded` what a bed of cells adds to it.
Here are the four resistances of a cell under the crowding `c`. The bed adds to those along and
across the axis. It raises the resistance to spinning by the same factor as that along the axis, and
the resistance to tumbling by the same factor as that across.

A crowd only adds drag, so each resistance stays above that of open fluid, and with it above a
positive number (`le_alongIn`, `le_acrossIn`, `le_tumbleIn`). None has a jump as the cell grows or
as the crowd closes in (`isSteady_alongIn`, `isSteady_acrossIn`, `isSteady_tumbleIn`). A cell that
nothing crowds has the drag of open fluid.
-/

@[expose] public section

open Real

namespace MicroSimulator

/-- **The drag along the axis** of a cell under the crowding `c`. -/
noncomputable def alongIn (μ l r c : ℝ) : ℝ :=
  crowdedAlong (dragAlong μ l r) μ l r c

/-- **The drag across the axis** of a cell under the crowding `c`. -/
noncomputable def acrossIn (μ l r c : ℝ) : ℝ :=
  crowdedAcross (dragAcross μ l r) μ l r c

/-- **The resistance to spinning** of a cell under the crowding `c`. -/
noncomputable def spinIn (μ l r c : ℝ) : ℝ :=
  dragSpin μ l r * (alongIn μ l r c / dragAlong μ l r)

/-- **The resistance to tumbling** of a cell under the crowding `c`. -/
noncomputable def tumbleIn (μ l r c : ℝ) : ℝ :=
  dragTumble μ l r * (acrossIn μ l r c / dragAcross μ l r)

section Floors

variable {μ l r c : ℝ} (μ_pos : 0 < μ) (l_nonneg : 0 ≤ l) (r_pos : 0 < r) (c_nonneg : 0 ≤ c)
include μ_pos l_nonneg r_pos

omit c_nonneg in
/-- **A cell that nothing crowds has the drag of open fluid.** -/
theorem inCrowd_zero : alongIn μ l r 0 = dragAlong μ l r ∧ acrossIn μ l r 0 = dragAcross μ l r ∧
    spinIn μ l r 0 = dragSpin μ l r ∧ tumbleIn μ l r 0 = dragTumble μ l r := by
  have along := dragAlong_pos μ_pos l_nonneg r_pos
  have across := dragAcross_pos μ_pos l_nonneg r_pos
  simp only [spinIn, tumbleIn, alongIn, acrossIn, crowdedAlong_zero, crowdedAcross_zero,
    div_self along.ne', div_self across.ne', mul_one, and_self]

include c_nonneg

/-- A crowd only adds to the drag along the axis. -/
theorem le_alongIn : dragAlong μ l r ≤ alongIn μ l r c :=
  le_crowdedAlong μ_pos.le c_nonneg l_nonneg r_pos.le

/-- A cell in a crowd is dragged no less across its axis than along it. -/
theorem alongIn_le_acrossIn : alongIn μ l r c ≤ acrossIn μ l r c := by
  have bed := crowdedAlong_sub_le (ζ := 0) μ_pos.le c_nonneg l_nonneg r_pos.le
  have drags := dragAlong_le_dragAcross μ_pos l_nonneg r_pos
  unfold alongIn acrossIn
  unfold crowdedAlong crowdedAcross at bed ⊢
  linarith

/-- A crowd only adds to the drag across the axis. -/
theorem le_acrossIn : dragAcross μ l r ≤ acrossIn μ l r c := by
  have bed := crowdedAlong_sub_le (ζ := dragAcross μ l r) μ_pos.le c_nonneg l_nonneg r_pos.le
  have adds := le_crowdedAlong (ζ := dragAcross μ l r) μ_pos.le c_nonneg l_nonneg r_pos.le
  unfold acrossIn
  linarith

/-- **The drag is at most a multiple of the length of a cell**, for a crowding that is at most a
given one. -/
theorem acrossIn_le : acrossIn μ l r c ≤ 11 * Real.pi * μ * (1 + c) * (l + 2 * r) := by
  have pull_nonneg : 0 ≤ Real.pi * μ * (l + 2 * r) := by positivity
  have open_le : dragAcross μ l r ≤ 8 * (Real.pi * μ * (l + 2 * r)) := by
    obtain ⟨m_nonneg, m_lt⟩ := eccentricitySq_mem l_nonneg r_pos
    have least := one_le_denominator_across m_nonneg m_lt
    unfold dragAcross
    calc _ ≤ 6 * Real.pi * μ * (l / 2 + r) * (8 / 3) :=
          mul_le_mul_of_nonneg_left (div_le_self (by norm_num) least) (by positivity)
      _ = _ := by ring
  have radius_le : equivalentRadius l r ≤ l + 2 * r := by
    have base : r ^ 2 * (3 / 4 * l + r) ≤ (l + 2 * r) ^ 3 := by
      have : 0 ≤ l * r ^ 2 := by positivity
      have : 0 ≤ l ^ 2 * r := by positivity
      have : 0 ≤ l ^ 3 := by positivity
      have : 0 ≤ r ^ 3 := by positivity
      nlinarith
    unfold equivalentRadius
    refine (Real.rpow_le_rpow (by positivity) base (by norm_num)).trans_eq ?_
    exact Real.pow_rpow_inv_natCast (n := 3) (by positivity) (by norm_num)
  have bed_le : bedDrag μ l r c ≤ 6 * (Real.pi * μ * (l + 2 * r)) * c := by
    unfold bedDrag
    calc _ ≤ 6 * Real.pi * μ * (l + 2 * r) * c := by gcongr
      _ = _ := by ring
  have bed_nonneg := bedDrag_nonneg μ_pos.le c_nonneg l_nonneg r_pos.le
  obtain ⟨-, slender⟩ := slenderness_mem (L := l + 2 * r) (r := r)
  have bed : (1 + 0.72 * slenderness (l + 2 * r) r) * bedDrag μ l r c ≤
      1.72 * (6 * (Real.pi * μ * (l + 2 * r)) * c) :=
    mul_le_mul (by linarith) bed_le bed_nonneg (by norm_num)
  unfold acrossIn crowdedAcross
  nlinarith [mul_nonneg pull_nonneg c_nonneg]

/-- A crowd only adds to the resistance to tumbling. -/
theorem le_tumbleIn : dragTumble μ l r ≤ tumbleIn μ l r c :=
  le_mul_of_one_le_right (dragTumble_pos μ_pos l_nonneg r_pos).le
    ((one_le_div (dragAcross_pos μ_pos l_nonneg r_pos)).mpr
      (le_acrossIn μ_pos l_nonneg r_pos c_nonneg))

/-- The drag along the axis is positive. -/
theorem alongIn_pos : 0 < alongIn μ l r c :=
  (dragAlong_pos μ_pos l_nonneg r_pos).trans_le (le_alongIn μ_pos l_nonneg r_pos c_nonneg)

/-- The drag across the axis is positive. -/
theorem acrossIn_pos : 0 < acrossIn μ l r c :=
  (dragAcross_pos μ_pos l_nonneg r_pos).trans_le (le_acrossIn μ_pos l_nonneg r_pos c_nonneg)

/-- The resistance to spinning is positive. -/
theorem spinIn_pos : 0 < spinIn μ l r c :=
  mul_pos (dragSpin_pos μ_pos l_nonneg r_pos)
    (div_pos (alongIn_pos μ_pos l_nonneg r_pos c_nonneg) (dragAlong_pos μ_pos l_nonneg r_pos))

/-- The resistance to tumbling is positive. -/
theorem tumbleIn_pos : 0 < tumbleIn μ l r c :=
  (dragTumble_pos μ_pos l_nonneg r_pos).trans_le (le_tumbleIn μ_pos l_nonneg r_pos c_nonneg)

end Floors

/-! ### No jump -/

section Steady

variable {X : Type*} [PseudoMetricSpace X] {S : Set X} {l r c : X → ℝ} {least : ℝ} (μ : ℝ)
  (least_pos : 0 < least) (steady_l : IsSteady S l) (steady_r : IsSteady S r)
  (steady_c : IsSteady S c) (l_nonneg : ∀ x ∈ S, 0 ≤ l x) (least_le : ∀ x ∈ S, least ≤ r x)
include least_pos

/-- The cube root of a steady number that stays above the cube of a positive one is steady. -/
theorem IsSteady.cubeRoot {a : X → ℝ} (steady : IsSteady S a)
    (above : ∀ x ∈ S, least ^ 3 ≤ a x) : IsSteady S fun x => a x ^ (3 : ℝ)⁻¹ := by
  have a_nonneg (x) (x_mem : x ∈ S) : 0 ≤ a x := (pow_pos least_pos 3).le.trans (above x x_mem)
  have cubed (x) (x_mem : x ∈ S) : (a x ^ (3 : ℝ)⁻¹) ^ 3 = a x :=
    Real.rpow_inv_natCast_pow (a_nonneg x x_mem) (by norm_num)
  have root_ge (x) (x_mem : x ∈ S) : least ≤ a x ^ (3 : ℝ)⁻¹ :=
    le_of_pow_le_pow_left₀ three_ne_zero (Real.rpow_nonneg (a_nonneg x x_mem) _)
      ((above x x_mem).trans_eq (cubed x x_mem).symm)
  obtain ⟨B, B_le⟩ := steady.bounded
  refine IsSteady.of_le ⟨1 + B, fun x x_mem => ?_⟩ steady (C := (least ^ 2)⁻¹) (by positivity)
    fun x x_mem y y_mem => ?_
  · have root_pos := least_pos.trans_le (root_ge x x_mem)
    have below := (le_abs_self _).trans (B_le x x_mem)
    rw [Real.norm_of_nonneg root_pos.le]
    rw [← cubed x x_mem] at below
    set u := a x ^ (3 : ℝ)⁻¹
    nlinarith [mul_nonneg root_pos.le (sq_nonneg (u - 1)), sq_nonneg (u - 1)]
  · have u_ge := root_ge x x_mem
    have v_ge := root_ge y y_mem
    have u_cubed := cubed x x_mem
    have v_cubed := cubed y y_mem
    set u := a x ^ (3 : ℝ)⁻¹
    set v := a y ^ (3 : ℝ)⁻¹
    have split : a x - a y = (u ^ 2 + u * v + v ^ 2) * (u - v) := by
      rw [← u_cubed, ← v_cubed]
      ring
    have big : least ^ 2 ≤ u ^ 2 + u * v + v ^ 2 := by nlinarith
    rw [split, norm_mul, Real.norm_of_nonneg ((sq_nonneg least).trans big), ← div_eq_inv_mul,
      le_div_iff₀ (by positivity), mul_comm]
    exact mul_le_mul_of_nonneg_right big (norm_nonneg _)

include steady_l steady_r steady_c l_nonneg least_le

/-- What a bed adds to a sphere's drag has no jump. -/
theorem isSteady_bedDrag : IsSteady S fun x => bedDrag μ (l x) (r x) (c x) := by
  have radius : IsSteady S fun x => equivalentRadius (l x) (r x) := by
    unfold equivalentRadius
    simp only [sq]
    refine ((steady_r.mul steady_r).mul (((IsSteady.const (3 / 4)).mul steady_l).add
      steady_r)).cubeRoot least_pos fun x x_mem => ?_
    have low := least_le x x_mem
    have r_pos := least_pos.trans_le low
    have length : least ≤ 3 / 4 * l x + r x := by linarith [l_nonneg x x_mem]
    calc least ^ 3 = least * least * least := by ring
      _ ≤ r x * r x * (3 / 4 * l x + r x) := by gcongr
  unfold bedDrag
  exact ((IsSteady.const _).mul radius).mul steady_c

omit steady_c l_nonneg in
/-- The slenderness has no jump. -/
theorem isSteady_slenderness : IsSteady S fun x => slenderness (l x + 2 * r x) (r x) := by
  unfold slenderness
  simp only [div_eq_mul_inv]
  exact (IsSteady.const 0).max ((IsSteady.const 1).min
    ((((steady_l.add ((IsSteady.const 2).mul steady_r)).mul
      (((IsSteady.const 2).mul steady_r).inv (δ := 2 * least) (by positivity)
        fun x x_mem => by linarith [least_le x x_mem])).sub (.const 1)).mul (.const _)))

/-- **The drag along the axis has no jump.** -/
theorem isSteady_alongIn : IsSteady S fun x => alongIn μ (l x) (r x) (c x) :=
  (isSteady_dragAlong μ least_pos steady_l steady_r l_nonneg least_le).add
    (((IsSteady.const 1).add ((IsSteady.const _).mul
      (isSteady_slenderness least_pos steady_l steady_r least_le))).mul
        (isSteady_bedDrag μ least_pos steady_l steady_r steady_c l_nonneg least_le))

/-- **The drag across the axis has no jump.** -/
theorem isSteady_acrossIn : IsSteady S fun x => acrossIn μ (l x) (r x) (c x) :=
  (isSteady_dragAcross μ least_pos steady_l steady_r l_nonneg least_le).add
    (((IsSteady.const 1).add ((IsSteady.const _).mul
      (isSteady_slenderness least_pos steady_l steady_r least_le))).mul
        (isSteady_bedDrag μ least_pos steady_l steady_r steady_c l_nonneg least_le))

/-- **The resistance to tumbling has no jump.** -/
theorem isSteady_tumbleIn (μ_pos : 0 < μ) :
    IsSteady S fun x => tumbleIn μ (l x) (r x) (c x) := by
  unfold tumbleIn
  simp only [div_eq_mul_inv]
  refine (isSteady_dragTumble μ least_pos steady_l steady_r l_nonneg least_le).mul
    ((isSteady_acrossIn μ least_pos steady_l steady_r steady_c l_nonneg least_le).mul
      ((isSteady_dragAcross μ least_pos steady_l steady_r l_nonneg least_le).inv
        (δ := π * μ * least / 5) (by positivity) fun x x_mem => ?_))
  have r_pos := least_pos.trans_le (least_le x x_mem)
  refine le_trans ?_ ((le_dragAlong μ_pos (l_nonneg x x_mem) r_pos).trans
    (dragAlong_le_dragAcross μ_pos (l_nonneg x x_mem) r_pos))
  gcongr
  exact least_le x x_mem

end Steady

end MicroSimulator
