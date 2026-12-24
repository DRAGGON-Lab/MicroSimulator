module

public import MicroSimulator.Mechanics.Contact.Load /- IsSteady.yieldRate -/
public import MicroSimulator.Mechanics.Contact.Law /- ContactForce -/
public import MicroSimulator.Mechanics.Drag.Mobility /- axial, wallFriction -/
public import MicroSimulator.Mechanics.Drag.OpenFluid /- dragAlong -/

/-!
# How a pushed cell moves

In fluid at rest a cell moves only where something pushes it. Its *drift* is the force of its
contacts over what resists it, along its axis and across, and its *turn* is the moment of the force
across the axis over what resists tumbling. Its load *presses* it shorter against the drag along
its axis.

Each is a function of the place of the cell and of what its contacts do, and none has a jump, since
no drag falls to zero (`isSteady_drift`, `isSteady_turn`, `isSteady_press`). The drag is that of a
cell of the least radius or more, so the speed is at most a multiple of the force
(`norm_drift_le`).

A turn is across the axis, so the axis stays a unit vector.
-/

@[expose] public section

open scoped RealInnerProductSpace

namespace MicroSimulator

/-- What walls resist, for the friction `κ`. -/
noncomputable def rubbing (κ : ℝ) (x : RodPlace ℝ³) (g : ContactForce) : ℝ :=
  wallFriction κ (x.2.2.1 + 2 * x.2.2.2) (max 0 g.pressing)

/-- **The velocity of a pushed cell** in fluid of viscosity `μ` at rest. -/
noncomputable def drift (μ κ : ℝ) (x : RodPlace ℝ³) (g : ContactForce) : ℝ³ :=
  axial x.2.1 (1 / (rubbing κ x g + dragAlong μ x.2.2.1 x.2.2.2))
    (1 / (rubbing κ x g + dragAcross μ x.2.2.1 x.2.2.2)) g.F

/-- **How fast the axis of a pushed cell turns.** -/
noncomputable def turn (μ κ : ℝ) (x : RodPlace ℝ³) (g : ContactForce) : ℝ³ :=
  (1 / (rubbing κ x g * ((x.2.2.1 + 2 * x.2.2.2) ^ 2 + 3 * x.2.2.2 ^ 2) / 12 +
    dragTumble μ x.2.2.1 x.2.2.2)) • (g.Q - ⟪x.2.1, g.Q⟫ • x.2.1)

/-- **How fast a load presses a cell shorter** that is short of its length at rest by `C`, for the
axial stiffness `K`. -/
noncomputable def press (μ K : ℝ) (x : RodPlace ℝ³) (C : ℝ) (g : ContactForce) : ℝ :=
  yieldRate x.2.2.1 C g.load K
    (yieldDelay (dragAlong μ x.2.2.1 x.2.2.2) (x.2.2.1 + 2 * x.2.2.2) K)

/-- **A cell that nothing pushes stays.** -/
theorem drift_zero (μ κ : ℝ) (x : RodPlace ℝ³) : drift μ κ x ⟨0, 0, 0, 0⟩ = 0 :=
  map_zero _

variable {thin thick R μ κ K : ℝ}

/-- **The speed of a cell is at most a multiple of the force on it.** -/
theorem exists_norm_drift_le (μ_pos : 0 < μ) (κ_nonneg : 0 ≤ κ) (thin_pos : 0 < thin) :
    ∃ A, 0 ≤ A ∧ ∀ (thick R : ℝ), ∀ x ∈ rodsWithin ℝ³ thin thick R, ∀ g,
      ‖drift μ κ x g‖ ≤ A * ‖g.F‖ := by
  refine ⟨3 * (Real.pi * μ * thin / 5)⁻¹, by positivity, fun thick R x within g => ?_⟩
  have l_nonneg := within.2.2.1.1
  have r_pos := thin_pos.trans_le within.2.2.2.1
  have rubs : 0 ≤ rubbing κ x g := by
    unfold rubbing wallFriction
    positivity
  have along : Real.pi * μ * thin / 5 ≤ rubbing κ x g + dragAlong μ x.2.2.1 x.2.2.2 := by
    have least := le_dragAlong μ_pos l_nonneg r_pos
    have : Real.pi * μ * thin / 5 ≤ Real.pi * μ * x.2.2.2 / 5 := by
      gcongr
      exact within.2.2.2.1
    linarith
  have across : Real.pi * μ * thin / 5 ≤ rubbing κ x g + dragAcross μ x.2.2.1 x.2.2.2 :=
    along.trans (by gcongr; exact dragAlong_le_dragAcross μ_pos l_nonneg r_pos)
  have floor_pos : 0 < Real.pi * μ * thin / 5 := by positivity
  set a := 1 / (rubbing κ x g + dragAlong μ x.2.2.1 x.2.2.2) with a_eq
  set c := 1 / (rubbing κ x g + dragAcross μ x.2.2.1 x.2.2.2) with c_eq
  set B := (Real.pi * μ * thin / 5)⁻¹
  have a_nonneg : 0 ≤ a := by rw [a_eq]; exact one_div_nonneg.mpr (floor_pos.le.trans along)
  have c_nonneg : 0 ≤ c := by rw [c_eq]; exact one_div_nonneg.mpr (floor_pos.le.trans across)
  have a_le : a ≤ B := by rw [a_eq, one_div]; exact inv_anti₀ floor_pos along
  have c_le : c ≤ B := by rw [c_eq, one_div]; exact inv_anti₀ floor_pos across
  have part : ‖⟪x.2.1, g.F⟫ • x.2.1‖ ≤ ‖g.F‖ := by
    rw [norm_smul]
    calc ‖⟪x.2.1, g.F⟫‖ * ‖x.2.1‖ ≤ ‖x.2.1‖ * ‖g.F‖ * ‖x.2.1‖ := by
          gcongr
          exact norm_inner_le_norm _ _
      _ ≤ 1 * ‖g.F‖ * 1 := by
          have := within.2.1
          gcongr
      _ = ‖g.F‖ := by ring
  unfold drift
  rw [axial_apply]
  have first : ‖a • ⟪x.2.1, g.F⟫ • x.2.1‖ ≤ B * ‖g.F‖ := by
    rw [norm_smul, Real.norm_of_nonneg a_nonneg]
    exact mul_le_mul a_le part (norm_nonneg _) (a_nonneg.trans a_le)
  have second : ‖c • (g.F - ⟪x.2.1, g.F⟫ • x.2.1)‖ ≤ B * (2 * ‖g.F‖) := by
    rw [norm_smul, Real.norm_of_nonneg c_nonneg]
    refine mul_le_mul c_le ?_ (norm_nonneg _) (c_nonneg.trans c_le)
    exact (norm_sub_le _ _).trans (by linarith)
  refine (norm_add_le_of_le first second).trans_eq ?_
  ring

section Steady

variable {X : Type*} [PseudoMetricSpace X] {S : Set X} {x : X → RodPlace ℝ³} {g : X → ContactForce}
  (μ_pos : 0 < μ) (κ_nonneg : 0 ≤ κ) (thin_pos : 0 < thin)
  (within : ∀ s ∈ S, x s ∈ rodsWithin ℝ³ thin thick R)
  (steady_p : IsSteady S fun s => (x s).2.1) (steady_l : IsSteady S fun s => (x s).2.2.1)
  (steady_r : IsSteady S fun s => (x s).2.2.2)
include μ_pos thin_pos within steady_l steady_r

omit μ_pos thin_pos within in
/-- What walls resist has no jump. -/
theorem isSteady_rubbing (steady_pressing : IsSteady S fun s => (g s).pressing) :
    IsSteady S fun s => rubbing κ (x s) (g s) := by
  unfold rubbing wallFriction
  simp only [div_eq_mul_inv]
  exact (((IsSteady.const κ).mul ((IsSteady.const 0).max steady_pressing)).mul
    (steady_l.add ((IsSteady.const 2).mul steady_r))).mul (.const _)

omit [PseudoMetricSpace X] steady_l steady_r in
/-- What resists a cell is never below a positive number. -/
private theorem floors (κ_nonneg : 0 ≤ κ) (s : X) (s_mem : s ∈ S) :
    0 ≤ rubbing κ (x s) (g s) ∧
      Real.pi * μ * thin / 5 ≤ dragAlong μ (x s).2.2.1 (x s).2.2.2 ∧
      Real.pi * μ * thin / 5 ≤ dragAcross μ (x s).2.2.1 (x s).2.2.2 ∧
      Real.pi * μ * thin ^ 3 / 8 ≤ dragTumble μ (x s).2.2.1 (x s).2.2.2 := by
  have l_nonneg := (within s s_mem).2.2.1.1
  have thin_le := (within s s_mem).2.2.2.1
  have r_pos := thin_pos.trans_le thin_le
  have along : Real.pi * μ * thin / 5 ≤ dragAlong μ (x s).2.2.1 (x s).2.2.2 :=
    le_trans (by gcongr) (le_dragAlong μ_pos l_nonneg r_pos)
  refine ⟨?_, along, along.trans (dragAlong_le_dragAcross μ_pos l_nonneg r_pos),
    le_trans (by gcongr) (le_dragTumble μ_pos l_nonneg r_pos)⟩
  unfold rubbing wallFriction
  positivity

include κ_nonneg steady_p

/-- **The velocity of a pushed cell has no jump.** -/
theorem isSteady_drift (steady_F : IsSteady S fun s => (g s).F)
    (steady_pressing : IsSteady S fun s => (g s).pressing) :
    IsSteady S fun s => drift μ κ (x s) (g s) := by
  have rubs := isSteady_rubbing (κ := κ) steady_l steady_r steady_pressing
  have least (s) (s_mem : s ∈ S) := floors (g := g) μ_pos thin_pos within κ_nonneg s s_mem
  have l_nonneg : ∀ s ∈ S, 0 ≤ (x s).2.2.1 := fun s s_mem => (within s s_mem).2.2.1.1
  have thin_le : ∀ s ∈ S, thin ≤ (x s).2.2.2 := fun s s_mem => (within s s_mem).2.2.2.1
  have along := (rubs.add (isSteady_dragAlong μ thin_pos steady_l steady_r l_nonneg thin_le)).inv
    (δ := Real.pi * μ * thin / 5) (by positivity) fun s s_mem => by linarith [least s s_mem]
  have across := (rubs.add
    (isSteady_dragAcross μ thin_pos steady_l steady_r l_nonneg thin_le)).inv
      (δ := Real.pi * μ * thin / 5) (by positivity) fun s s_mem => by linarith [least s s_mem]
  have part := (steady_p.inner steady_F).smul steady_p
  unfold drift
  simp only [axial_apply, one_div]
  exact (along.smul part).add (across.smul (steady_F.sub part))

/-- **The turn of a pushed cell has no jump.** -/
theorem isSteady_turn (steady_Q : IsSteady S fun s => (g s).Q)
    (steady_pressing : IsSteady S fun s => (g s).pressing) :
    IsSteady S fun s => turn μ κ (x s) (g s) := by
  have rubs := isSteady_rubbing (κ := κ) steady_l steady_r steady_pressing
  have least (s) (s_mem : s ∈ S) := floors (g := g) μ_pos thin_pos within κ_nonneg s s_mem
  have l_nonneg : ∀ s ∈ S, 0 ≤ (x s).2.2.1 := fun s s_mem => (within s s_mem).2.2.1.1
  have thin_le : ∀ s ∈ S, thin ≤ (x s).2.2.2 := fun s s_mem => (within s s_mem).2.2.2.1
  have L := steady_l.add ((IsSteady.const 2).mul steady_r)
  have spread := (rubs.mul ((L.mul L).add ((IsSteady.const 3).mul (steady_r.mul steady_r)))).mul
    (.const (12 : ℝ)⁻¹)
  unfold turn
  simp only [one_div, div_eq_mul_inv _ (12 : ℝ), sq]
  refine ((spread.add (isSteady_dragTumble μ thin_pos steady_l steady_r l_nonneg thin_le)).inv
    (δ := Real.pi * μ * thin ^ 3 / 8) (by positivity) fun s s_mem => ?_).smul
      (steady_Q.sub ((steady_p.inner steady_Q).smul steady_p))
  have := least s s_mem
  have : 0 ≤ rubbing κ (x s) (g s) * (((x s).2.2.1 + 2 * (x s).2.2.2) * ((x s).2.2.1 +
      2 * (x s).2.2.2) + 3 * ((x s).2.2.2 * (x s).2.2.2)) * 12⁻¹ :=
    mul_nonneg (mul_nonneg this.1 (add_nonneg (mul_self_nonneg _)
      (mul_nonneg (by norm_num) (mul_self_nonneg _)))) (by norm_num)
  linarith

omit κ_nonneg steady_p in
/-- **The rate at which a load presses a cell shorter has no jump.** -/
theorem isSteady_press (K_pos : 0 < K) {C : X → ℝ} (steady_C : IsSteady S C)
    (steady_load : IsSteady S fun s => (g s).load) :
    IsSteady S fun s => press μ K (x s) (C s) (g s) := by
  have l_nonneg : ∀ s ∈ S, 0 ≤ (x s).2.2.1 := fun s s_mem => (within s s_mem).2.2.1.1
  have thin_le : ∀ s ∈ S, thin ≤ (x s).2.2.2 := fun s s_mem => (within s s_mem).2.2.2.1
  exact IsSteady.yieldRate K_pos thin_pos (least := Real.pi * μ * thin / 5) (by positivity)
    steady_l steady_r steady_C steady_load
    (isSteady_dragAlong μ thin_pos steady_l steady_r l_nonneg thin_le) l_nonneg thin_le
    fun s s_mem => (floors (g := g) (κ := 0) μ_pos thin_pos within le_rfl s s_mem).2.1

end Steady

/-- What resists tumbling is never below a positive number. -/
theorem one_div_tumbling_le (μ_pos : 0 < μ) (κ_nonneg : 0 ≤ κ) (thin_pos : 0 < thin)
    {x : RodPlace ℝ³} (within : x ∈ rodsWithin ℝ³ thin thick R) (g : ContactForce) :
    0 ≤ 1 / (rubbing κ x g * ((x.2.2.1 + 2 * x.2.2.2) ^ 2 + 3 * x.2.2.2 ^ 2) / 12 +
        dragTumble μ x.2.2.1 x.2.2.2) ∧
      1 / (rubbing κ x g * ((x.2.2.1 + 2 * x.2.2.2) ^ 2 + 3 * x.2.2.2 ^ 2) / 12 +
        dragTumble μ x.2.2.1 x.2.2.2) ≤ (Real.pi * μ * thin ^ 3 / 8)⁻¹ := by
  obtain ⟨rubs, _, _, tumbles⟩ := floors (S := Set.univ) (x := fun _ : ℝ => x) (g := fun _ => g)
    μ_pos thin_pos (fun _ _ => within) κ_nonneg 0 trivial
  have floor_pos : 0 < Real.pi * μ * thin ^ 3 / 8 := by positivity
  have friction : 0 ≤ rubbing κ x g * ((x.2.2.1 + 2 * x.2.2.2) ^ 2 + 3 * x.2.2.2 ^ 2) / 12 :=
    div_nonneg (mul_nonneg rubs (by positivity)) (by norm_num)
  have least := le_add_of_nonneg_of_le friction tumbles
  exact ⟨one_div_nonneg.mpr (floor_pos.le.trans least),
    (one_div _).trans_le (inv_anti₀ floor_pos least)⟩

end MicroSimulator
