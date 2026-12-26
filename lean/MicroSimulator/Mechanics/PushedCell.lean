module

public import MicroSimulator.Flow.Drift.Jeffery /- jefferyRate -/
public import MicroSimulator.Mechanics.Contact.Force.Load /- IsSteady.yieldRate -/
public import MicroSimulator.Mechanics.Contact.Law /- ContactForce -/
public import MicroSimulator.Mechanics.Drag.InCrowd /- alongIn, acrossIn, tumbleIn -/
public import MicroSimulator.Mechanics.Drag.Mobility /- axial, wallFriction -/

/-!
# How a pushed cell moves

A cell moves where its contacts push it and where the fluid carries it. Fluid that moves at the
velocity `w` pulls on a cell at rest by the drag times `w`, along its axis and across. The *drift*
of a cell is the force of its contacts and that pull over what resists it. Its *turn* is the moment
of its contacts across the axis, and that by which the fluid would turn it as Jeffery's equation
says, over what resists tumbling. Its load *presses* it shorter against the drag along its axis. The
drag is that of a cell under the crowding `c`, which is zero for one that is alone.

Each is a function of the place of the cell, of its crowding, and of what its contacts do, and none
has a jump, since no drag falls to zero (`isSteady_drift`, `isSteady_turn`, `isSteady_press`). The
drag is that of a cell of the least radius or more, so the speed is at most a multiple of the force
(`exists_norm_drift_le`). The fluid adds at most a multiple of its own speed (`norm_drift_le_add`),
and it carries a cell that nothing pushes and no wall rubs at its own velocity.

A turn is across the axis, so the axis stays a unit vector.
-/

@[expose] public section

open scoped RealInnerProductSpace

namespace MicroSimulator

/-- What walls resist, for the friction `κ`. -/
noncomputable def rubbing (κ : ℝ) (x : RodPlace ℝ³) (g : ContactForce) : ℝ :=
  wallFriction κ (x.2.2.1 + 2 * x.2.2.2) (max 0 g.pressing)

/-- **The pull of fluid** of viscosity `μ` and velocity `w` on a cell at rest, under the crowding
`c`. -/
noncomputable def pull (μ c : ℝ) (x : RodPlace ℝ³) (w : ℝ³) : ℝ³ :=
  axial x.2.1 (alongIn μ x.2.2.1 x.2.2.2 c) (acrossIn μ x.2.2.1 x.2.2.2 c) w

/-- **The velocity of a pushed cell** in fluid of viscosity `μ` and velocity `w`, under
the crowding `c`. -/
noncomputable def drift (μ κ c : ℝ) (x : RodPlace ℝ³) (w : ℝ³) (g : ContactForce) : ℝ³ :=
  axial x.2.1 (1 / (rubbing κ x g + alongIn μ x.2.2.1 x.2.2.2 c))
    (1 / (rubbing κ x g + acrossIn μ x.2.2.1 x.2.2.2 c)) (g.F + pull μ c x w)

/-- **How fast the axis of a pushed cell turns** in fluid whose velocity has the gradient `G`. -/
noncomputable def turn (μ κ c : ℝ) (x : RodPlace ℝ³) (G : ℝ³ →L[ℝ] ℝ³) (g : ContactForce) :
    ℝ³ :=
  (1 / (rubbing κ x g * ((x.2.2.1 + 2 * x.2.2.2) ^ 2 + 3 * x.2.2.2 ^ 2) / 12 +
    tumbleIn μ x.2.2.1 x.2.2.2 c)) •
      (tumbleIn μ x.2.2.1 x.2.2.2 c •
          jefferyRate ((x.2.2.1 + 2 * x.2.2.2) / (2 * x.2.2.2)) G x.2.1 +
        (g.Q - ⟪x.2.1, g.Q⟫ • x.2.1))

/-- **How fast a load presses a cell shorter** that is short of its length at rest by `C`, for the
axial stiffness `K`. -/
noncomputable def press (μ K c : ℝ) (x : RodPlace ℝ³) (C : ℝ) (g : ContactForce) : ℝ :=
  yieldRate x.2.2.1 C g.load K
    (yieldDelay (alongIn μ x.2.2.1 x.2.2.2 c) (x.2.2.1 + 2 * x.2.2.2) K)

variable {thin thick R μ κ K c : ℝ}

/-- Fluid at rest does not pull. -/
@[simp] theorem pull_zero (x : RodPlace ℝ³) : pull μ c x 0 = 0 :=
  map_zero _

/-- **The speed of a cell in fluid at rest is at most a multiple of the force on it.** -/
theorem exists_norm_drift_le (μ_pos : 0 < μ) (κ_nonneg : 0 ≤ κ) (thin_pos : 0 < thin) :
    ∃ A, 0 ≤ A ∧ ∀ (thick R : ℝ), ∀ x ∈ rodsWithin ℝ³ thin thick R, ∀ c, 0 ≤ c → ∀ g,
      ‖drift μ κ c x 0 g‖ ≤ A * ‖g.F‖ := by
  refine ⟨3 * (Real.pi * μ * thin / 5)⁻¹, by positivity, fun thick R x within c crowd g => ?_⟩
  have l_nonneg := within.2.2.1.1
  have r_pos := thin_pos.trans_le within.2.2.2.1
  have rubs : 0 ≤ rubbing κ x g := by
    unfold rubbing wallFriction
    positivity
  have along : Real.pi * μ * thin / 5 ≤ rubbing κ x g + alongIn μ x.2.2.1 x.2.2.2 c := by
    have least := (le_dragAlong μ_pos l_nonneg r_pos).trans
      (le_alongIn μ_pos l_nonneg r_pos crowd)
    have : Real.pi * μ * thin / 5 ≤ Real.pi * μ * x.2.2.2 / 5 := by
      gcongr
      exact within.2.2.2.1
    linarith
  have across : Real.pi * μ * thin / 5 ≤ rubbing κ x g + acrossIn μ x.2.2.1 x.2.2.2 c :=
    along.trans (by gcongr; exact alongIn_le_acrossIn μ_pos l_nonneg r_pos crowd)
  have floor_pos : 0 < Real.pi * μ * thin / 5 := by positivity
  set a := 1 / (rubbing κ x g + alongIn μ x.2.2.1 x.2.2.2 c) with a_eq
  set b := 1 / (rubbing κ x g + acrossIn μ x.2.2.1 x.2.2.2 c) with b_eq
  set B := (Real.pi * μ * thin / 5)⁻¹
  have a_nonneg : 0 ≤ a := by rw [a_eq]; exact one_div_nonneg.mpr (floor_pos.le.trans along)
  have b_nonneg : 0 ≤ b := by rw [b_eq]; exact one_div_nonneg.mpr (floor_pos.le.trans across)
  have a_le : a ≤ B := by rw [a_eq, one_div]; exact inv_anti₀ floor_pos along
  have b_le : b ≤ B := by rw [b_eq, one_div]; exact inv_anti₀ floor_pos across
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
  rw [pull_zero, add_zero, axial_apply]
  have first : ‖a • ⟪x.2.1, g.F⟫ • x.2.1‖ ≤ B * ‖g.F‖ := by
    rw [norm_smul, Real.norm_of_nonneg a_nonneg]
    exact mul_le_mul a_le part (norm_nonneg _) (a_nonneg.trans a_le)
  have second : ‖b • (g.F - ⟪x.2.1, g.F⟫ • x.2.1)‖ ≤ B * (2 * ‖g.F‖) := by
    rw [norm_smul, Real.norm_of_nonneg b_nonneg]
    refine mul_le_mul b_le ?_ (norm_nonneg _) (b_nonneg.trans b_le)
    exact (norm_sub_le _ _).trans (by linarith)
  refine (norm_add_le_of_le first second).trans_eq ?_
  ring

/-- **A load shortens a cell at a bounded speed**, for cells that are neither too thin nor too long,
in any crowd. -/
theorem exists_abs_press_le (μ_pos : 0 < μ) (K_pos : 0 < K) (thin_pos : 0 < thin) (R : ℝ) :
    ∃ A, 0 ≤ A ∧ ∀ (thick : ℝ), ∀ x ∈ rodsWithin ℝ³ thin thick R, ∀ c, 0 ≤ c → ∀ C, ∀ g,
      0 ≤ g.load → |press μ K c x C g| ≤ A * (g.load + |C|) := by
  set least := Real.pi * μ * thin / 5 * (2 * thin) / (12 * K) with least_eq
  have least_pos : 0 < least := by positivity
  refine ⟨least⁻¹ * (|R| / K + 1), by positivity, fun thick x within c crowd C g presses => ?_⟩
  have l_nonneg := within.2.2.1.1
  have thick_enough := within.2.2.2.1
  have r_pos := thin_pos.trans_le thick_enough
  have drags : Real.pi * μ * thin / 5 ≤ alongIn μ x.2.2.1 x.2.2.2 c :=
    le_trans (by gcongr) ((le_dragAlong μ_pos l_nonneg r_pos).trans
      (le_alongIn μ_pos l_nonneg r_pos crowd))
  have delay : least ≤ yieldDelay (alongIn μ x.2.2.1 x.2.2.2 c) (x.2.2.1 + 2 * x.2.2.2) K := by
    have drag_nonneg := (alongIn_pos μ_pos l_nonneg r_pos crowd).le
    rw [least_eq, yieldDelay]
    gcongr
    linarith
  have long : x.2.2.1 * g.load / K ≤ |R| / K * g.load := by
    rw [mul_div_right_comm]
    have := within.2.2.1.2.trans (le_abs_self R)
    gcongr
  have pressed : |x.2.2.1 * g.load / K - C| ≤ (|R| / K + 1) * (g.load + |C|) := by
    refine (abs_sub _ _).trans ?_
    rw [abs_of_nonneg (by positivity : 0 ≤ x.2.2.1 * g.load / K)]
    have : 0 ≤ |R| / K * |C| := by positivity
    linarith
  unfold press yieldRate
  rw [abs_div, abs_of_pos (least_pos.trans_le delay), div_eq_inv_mul, mul_assoc]
  exact mul_le_mul (inv_anti₀ least_pos delay) pressed (abs_nonneg _) (by positivity)

/-- A map with one axis whose two numbers are between zero and `m` stretches by at most `3 m`. -/
theorem norm_axial_le {p : ℝ³} (short : ‖p‖ ≤ 1) {a c m : ℝ} (a_mem : a ∈ Set.Icc 0 m)
    (c_mem : c ∈ Set.Icc 0 m) (w : ℝ³) : ‖axial p a c w‖ ≤ 3 * m * ‖w‖ := by
  have m_nonneg := a_mem.1.trans a_mem.2
  have part : ‖⟪p, w⟫ • p‖ ≤ ‖w‖ := by
    rw [norm_smul]
    calc ‖⟪p, w⟫‖ * ‖p‖ ≤ ‖p‖ * ‖w‖ * ‖p‖ := by
          gcongr
          exact norm_inner_le_norm _ _
      _ ≤ 1 * ‖w‖ * 1 := by gcongr
      _ = ‖w‖ := by ring
  have first : ‖a • ⟪p, w⟫ • p‖ ≤ m * ‖w‖ := by
    rw [norm_smul, Real.norm_of_nonneg a_mem.1]
    exact mul_le_mul a_mem.2 part (norm_nonneg _) m_nonneg
  have second : ‖c • (w - ⟪p, w⟫ • p)‖ ≤ m * (2 * ‖w‖) := by
    rw [norm_smul, Real.norm_of_nonneg c_mem.1]
    refine mul_le_mul c_mem.2 ?_ (norm_nonneg _) m_nonneg
    exact (norm_sub_le _ _).trans (by linarith)
  rw [axial_apply]
  exact (norm_add_le_of_le first second).trans_eq (by ring)

/-- **Moving fluid adds at most three times its speed** to that of a cell. -/
theorem norm_drift_le_add (μ_pos : 0 < μ) (κ_nonneg : 0 ≤ κ) {x : RodPlace ℝ³}
    (unit : ‖x.2.1‖ = 1) (l_nonneg : 0 ≤ x.2.2.1) (r_pos : 0 < x.2.2.2) (crowd : 0 ≤ c) (w : ℝ³)
    (g : ContactForce) : ‖drift μ κ c x w g‖ ≤ ‖drift μ κ c x 0 g‖ + 3 * ‖w‖ := by
  have along := alongIn_pos μ_pos l_nonneg r_pos crowd
  have across := acrossIn_pos μ_pos l_nonneg r_pos crowd
  have rubs : 0 ≤ rubbing κ x g := by
    unfold rubbing wallFriction
    positivity
  have share {ζ : ℝ} (ζ_pos : 0 < ζ) : 1 / (rubbing κ x g + ζ) * ζ ∈ Set.Icc (0 : ℝ) 1 := by
    refine ⟨by positivity, ?_⟩
    rw [one_div_mul_eq_div]
    exact div_le_one_of_le₀ (le_add_of_nonneg_left rubs) (by positivity)
  have split : drift μ κ c x w g = drift μ κ c x 0 g +
      axial x.2.1
        (1 / (rubbing κ x g + alongIn μ x.2.2.1 x.2.2.2 c) * alongIn μ x.2.2.1 x.2.2.2 c)
        (1 / (rubbing κ x g + acrossIn μ x.2.2.1 x.2.2.2 c) * acrossIn μ x.2.2.1 x.2.2.2 c) w := by
    unfold drift
    rw [pull_zero, add_zero, map_add, pull, axial_axial unit]
  rw [split]
  exact (norm_add_le _ _).trans
    (add_le_add le_rfl ((norm_axial_le unit.le (share along) (share across) w).trans_eq
      (by rw [mul_one])))

section Steady

variable {X : Type*} [PseudoMetricSpace X] {S : Set X} {x : X → RodPlace ℝ³} {g : X → ContactForce}
  {c : X → ℝ}
  (μ_pos : 0 < μ) (κ_nonneg : 0 ≤ κ) (thin_pos : 0 < thin)
  (within : ∀ s ∈ S, x s ∈ rodsWithin ℝ³ thin thick R) (crowd : ∀ s ∈ S, 0 ≤ c s)
  (steady_c : IsSteady S c)
  (steady_p : IsSteady S fun s => (x s).2.1) (steady_l : IsSteady S fun s => (x s).2.2.1)
  (steady_r : IsSteady S fun s => (x s).2.2.2)
include μ_pos thin_pos within crowd steady_c steady_l steady_r

omit μ_pos thin_pos within crowd steady_c in
/-- What walls resist has no jump. -/
theorem isSteady_rubbing (steady_pressing : IsSteady S fun s => (g s).pressing) :
    IsSteady S fun s => rubbing κ (x s) (g s) := by
  unfold rubbing wallFriction
  simp only [div_eq_mul_inv]
  exact (((IsSteady.const κ).mul ((IsSteady.const 0).max steady_pressing)).mul
    (steady_l.add ((IsSteady.const 2).mul steady_r))).mul (.const _)

omit [PseudoMetricSpace X] steady_c steady_l steady_r in
/-- What resists a cell is never below a positive number. -/
theorem drags_ge (κ_nonneg : 0 ≤ κ) (s : X) (s_mem : s ∈ S) :
    0 ≤ rubbing κ (x s) (g s) ∧
      Real.pi * μ * thin / 5 ≤ alongIn μ (x s).2.2.1 (x s).2.2.2 (c s) ∧
      Real.pi * μ * thin / 5 ≤ acrossIn μ (x s).2.2.1 (x s).2.2.2 (c s) ∧
      Real.pi * μ * thin ^ 3 / 8 ≤ tumbleIn μ (x s).2.2.1 (x s).2.2.2 (c s) := by
  have l_nonneg := (within s s_mem).2.2.1.1
  have thin_le := (within s s_mem).2.2.2.1
  have r_pos := thin_pos.trans_le thin_le
  have along : Real.pi * μ * thin / 5 ≤ alongIn μ (x s).2.2.1 (x s).2.2.2 (c s) :=
    le_trans (by gcongr) ((le_dragAlong μ_pos l_nonneg r_pos).trans
      (le_alongIn μ_pos l_nonneg r_pos (crowd s s_mem)))
  refine ⟨?_, along, along.trans (alongIn_le_acrossIn μ_pos l_nonneg r_pos (crowd s s_mem)),
    le_trans (by gcongr) ((le_dragTumble μ_pos l_nonneg r_pos).trans
      (le_tumbleIn μ_pos l_nonneg r_pos (crowd s s_mem)))⟩
  unfold rubbing wallFriction
  positivity

include κ_nonneg steady_p

/-- **The velocity of a pushed cell has no jump.** -/
theorem isSteady_drift {w : X → ℝ³} (steady_w : IsSteady S w)
    (steady_F : IsSteady S fun s => (g s).F)
    (steady_pressing : IsSteady S fun s => (g s).pressing) :
    IsSteady S fun s => drift μ κ (c s) (x s) (w s) (g s) := by
  have rubs := isSteady_rubbing (κ := κ) steady_l steady_r steady_pressing
  have least (s) (s_mem : s ∈ S) := drags_ge (g := g) μ_pos thin_pos within crowd κ_nonneg s s_mem
  have l_nonneg : ∀ s ∈ S, 0 ≤ (x s).2.2.1 := fun s s_mem => (within s s_mem).2.2.1.1
  have thin_le : ∀ s ∈ S, thin ≤ (x s).2.2.2 := fun s s_mem => (within s s_mem).2.2.2.1
  have drag_along := isSteady_alongIn μ thin_pos steady_l steady_r steady_c l_nonneg thin_le
  have drag_across := isSteady_acrossIn μ thin_pos steady_l steady_r steady_c l_nonneg thin_le
  have along := (rubs.add drag_along).inv
    (δ := Real.pi * μ * thin / 5) (by positivity) fun s s_mem => by linarith [least s s_mem]
  have across := (rubs.add drag_across).inv
    (δ := Real.pi * μ * thin / 5) (by positivity) fun s s_mem => by linarith [least s s_mem]
  have carried := (steady_p.inner steady_w).smul steady_p
  have force := steady_F.add
    ((drag_along.smul carried).add (drag_across.smul (steady_w.sub carried)))
  have part := (steady_p.inner force).smul steady_p
  unfold drift pull
  simp only [axial_apply, one_div]
  exact (along.smul part).add (across.smul (force.sub part))

/-- **The turn of a pushed cell has no jump.** -/
theorem isSteady_turn {G : X → ℝ³ →L[ℝ] ℝ³} (steady_G : IsSteady S G)
    (steady_Q : IsSteady S fun s => (g s).Q)
    (steady_pressing : IsSteady S fun s => (g s).pressing) :
    IsSteady S fun s => turn μ κ (c s) (x s) (G s) (g s) := by
  have rubs := isSteady_rubbing (κ := κ) steady_l steady_r steady_pressing
  have least (s) (s_mem : s ∈ S) := drags_ge (g := g) μ_pos thin_pos within crowd κ_nonneg s s_mem
  have l_nonneg : ∀ s ∈ S, 0 ≤ (x s).2.2.1 := fun s s_mem => (within s s_mem).2.2.1.1
  have thin_le : ∀ s ∈ S, thin ≤ (x s).2.2.2 := fun s s_mem => (within s s_mem).2.2.2.1
  have L := steady_l.add ((IsSteady.const 2).mul steady_r)
  have spread := (rubs.mul ((L.mul L).add ((IsSteady.const 3).mul (steady_r.mul steady_r)))).mul
    (.const (12 : ℝ)⁻¹)
  have tumbles := isSteady_tumbleIn μ thin_pos steady_l steady_r steady_c l_nonneg thin_le
    μ_pos
  have shape := L.mul (((IsSteady.const 2).mul steady_r).inv (δ := 2 * thin) (by positivity)
    fun s s_mem => by linarith [thin_le s s_mem])
  unfold turn
  simp only [div_eq_mul_inv, one_mul, sq]
  refine ((spread.add tumbles).inv
    (δ := Real.pi * μ * thin ^ 3 / 8) (by positivity) fun s s_mem => ?_).smul
      ((tumbles.smul (shape.jefferyRate steady_G steady_p)).add
        (steady_Q.sub ((steady_p.inner steady_Q).smul steady_p)))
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
    IsSteady S fun s => press μ K (c s) (x s) (C s) (g s) := by
  have l_nonneg : ∀ s ∈ S, 0 ≤ (x s).2.2.1 := fun s s_mem => (within s s_mem).2.2.1.1
  have thin_le : ∀ s ∈ S, thin ≤ (x s).2.2.2 := fun s s_mem => (within s s_mem).2.2.2.1
  exact IsSteady.yieldRate K_pos thin_pos (least := Real.pi * μ * thin / 5) (by positivity)
    steady_l steady_r steady_C steady_load
    (isSteady_alongIn μ thin_pos steady_l steady_r steady_c l_nonneg thin_le) l_nonneg thin_le
    fun s s_mem => (drags_ge (g := g) (κ := 0) μ_pos thin_pos within crowd le_rfl s s_mem).2.1

end Steady

/-- What resists tumbling is never below a positive number. -/
theorem one_div_tumbling_le (μ_pos : 0 < μ) (κ_nonneg : 0 ≤ κ) (thin_pos : 0 < thin)
    {x : RodPlace ℝ³} (within : x ∈ rodsWithin ℝ³ thin thick R) (crowd : 0 ≤ c)
    (g : ContactForce) :
    0 ≤ 1 / (rubbing κ x g * ((x.2.2.1 + 2 * x.2.2.2) ^ 2 + 3 * x.2.2.2 ^ 2) / 12 +
        tumbleIn μ x.2.2.1 x.2.2.2 c) ∧
      1 / (rubbing κ x g * ((x.2.2.1 + 2 * x.2.2.2) ^ 2 + 3 * x.2.2.2 ^ 2) / 12 +
        tumbleIn μ x.2.2.1 x.2.2.2 c) ≤ (Real.pi * μ * thin ^ 3 / 8)⁻¹ := by
  obtain ⟨rubs, _, _, tumbles⟩ := drags_ge (S := Set.univ) (x := fun _ : ℝ => x) (g := fun _ => g)
    (c := fun _ => c) μ_pos thin_pos (fun _ _ => within) (fun _ _ => crowd) κ_nonneg 0 trivial
  have floor_pos : 0 < Real.pi * μ * thin ^ 3 / 8 := by positivity
  have friction : 0 ≤ rubbing κ x g * ((x.2.2.1 + 2 * x.2.2.2) ^ 2 + 3 * x.2.2.2 ^ 2) / 12 :=
    div_nonneg (mul_nonneg rubs (by positivity)) (by norm_num)
  have least := le_add_of_nonneg_of_le friction tumbles
  exact ⟨one_div_nonneg.mpr (floor_pos.le.trans least),
    (one_div _).trans_le (inv_anti₀ floor_pos least)⟩

/-- The fluid has at most the whole say in how a cell turns. -/
theorem one_div_tumbling_mul_le (μ_pos : 0 < μ) (κ_nonneg : 0 ≤ κ) (thin_pos : 0 < thin)
    {x : RodPlace ℝ³} (within : x ∈ rodsWithin ℝ³ thin thick R) (crowd : 0 ≤ c)
    (g : ContactForce) :
    0 ≤ 1 / (rubbing κ x g * ((x.2.2.1 + 2 * x.2.2.2) ^ 2 + 3 * x.2.2.2 ^ 2) / 12 +
        tumbleIn μ x.2.2.1 x.2.2.2 c) * tumbleIn μ x.2.2.1 x.2.2.2 c ∧
      1 / (rubbing κ x g * ((x.2.2.1 + 2 * x.2.2.2) ^ 2 + 3 * x.2.2.2 ^ 2) / 12 +
        tumbleIn μ x.2.2.1 x.2.2.2 c) * tumbleIn μ x.2.2.1 x.2.2.2 c ≤ 1 := by
  have tumbles := tumbleIn_pos μ_pos within.2.2.1.1 (thin_pos.trans_le within.2.2.2.1) crowd
  have friction : 0 ≤ rubbing κ x g * ((x.2.2.1 + 2 * x.2.2.2) ^ 2 + 3 * x.2.2.2 ^ 2) / 12 := by
    unfold rubbing wallFriction
    have := within.2.2.1.1
    have := thin_pos.trans_le within.2.2.2.1
    positivity
  refine ⟨mul_nonneg (one_div_nonneg.mpr (by positivity)) tumbles.le, ?_⟩
  rw [one_div_mul_eq_div]
  exact div_le_one_of_le₀ (le_add_of_nonneg_left friction) (by positivity)

end MicroSimulator
