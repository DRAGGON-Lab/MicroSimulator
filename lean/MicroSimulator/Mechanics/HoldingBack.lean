module

public import MicroSimulator.Mechanics.Drag.Answer /- Resistance.resists, Resistance.pushes -/
public import MicroSimulator.Mechanics.PushedColony /- Contacts.isSteady_drift -/

/-!
# How a pushed cell holds the fluid back

`Resistance` divides what a cell does to the fluid into what it resists of the velocity around it
and a push. Here both are functions of the place of the cell, of its crowding, and of what its
contacts do, as its drift is. A cell that nothing holds and no wall rubs resists nothing, and a wall
that rubs lets it resist by its friction and the drag in series.

The two have no jump as the cells of a colony move (`Contacts.isSteady_holdBack`,
`Contacts.isSteady_pushBack`), and what a cell resists takes energy from the fluid or none
(`inner_holdBack_nonneg`). So the flow among the cells follows them.

The fluid then feels the mean drag of a cell on its own velocity less the one that the cell gives,
`giveBack`. That one follows what the cell reads, and it changes by no more than that does
(`norm_giveBack_sub_le`). A run that takes it from an old velocity does not make its error larger.
-/

@[expose] public section

open scoped RealInnerProductSpace

namespace MicroSimulator

/-! ### Maps with one axis -/

/-- **A map symmetric about an axis**, as a continuous one. -/
noncomputable def axialMap (p : ℝ³) (a c : ℝ) : ℝ³ →L[ℝ] ℝ³ :=
  (axial p a c).toContinuousLinearMap

/-- It is a multiple of the part along the axis and one of the whole. -/
theorem axialMap_eq (p : ℝ³) (a c : ℝ) :
    axialMap p a c = (a - c) • (innerSL ℝ p).smulRight p + c • .id ℝ ℝ³ := by
  refine ContinuousLinearMap.ext fun w => ?_
  change axial p a c w = (a - c) • ⟪p, w⟫ • p + c • w
  rw [axial_apply]
  module

/-- **Such a map has no jump** where its axis and its two numbers have none. -/
theorem IsSteady.axialMap {X : Type*} [PseudoMetricSpace X] {S : Set X} {p : X → ℝ³} {a c : X → ℝ}
    (steady_p : IsSteady S p) (steady_a : IsSteady S a) (steady_c : IsSteady S c) :
    IsSteady S fun x => MicroSimulator.axialMap (p x) (a x) (c x) := by
  have part : IsSteady S fun x => (innerSL ℝ (p x)).smulRight (p x) :=
    IsSteady.bilinear (fun u v : ℝ³ => (innerSL ℝ u).smulRight v)
      (fun u v w => by ext x : 1; simp [sub_smul])
      (fun u v w => by ext x : 1; simp [smul_sub])
      (fun u v => by rw [ContinuousLinearMap.norm_smulRight_apply, innerSL_apply_norm])
      steady_p steady_p
  simp only [axialMap_eq]
  exact ((steady_a.sub steady_c).smul part).add (steady_c.smul (.const _))

/-! ### One cell -/

/-- What two resistances in series resist. -/
noncomputable def inSeries (s ζ : ℝ) : ℝ := s * ζ / (s + ζ)

/-- It is not negative, and not more than the second. -/
theorem inSeries_mem {s ζ : ℝ} (s_nonneg : 0 ≤ s) (ζ_pos : 0 < ζ) : inSeries s ζ ∈ Set.Icc 0 ζ := by
  unfold inSeries
  refine ⟨by positivity, ?_⟩
  rw [div_le_iff₀ (by positivity), mul_comm]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right ζ_pos.le) ζ_pos.le

variable {μ κ c thin thick R : ℝ} (held : Prop) [Decidable held]

/-- **What a pushed cell resists of the velocity of the fluid** around it: by its whole drag if it
is held in place, and otherwise by its drag and the friction of the walls in series. -/
noncomputable def holdBack (μ κ c : ℝ) (x : RodPlace ℝ³) (g : ContactForce) : ℝ³ →L[ℝ] ℝ³ :=
  let along := alongIn μ x.2.2.1 x.2.2.2 c
  let across := acrossIn μ x.2.2.1 x.2.2.2 c
  if held then axialMap x.2.1 along across
  else axialMap x.2.1 (inSeries (rubbing κ x g) along) (inSeries (rubbing κ x g) across)

/-- **The push of a cell on the fluid** where it swims at the speed `w`: what it does to fluid at
rest. -/
noncomputable def pushBack (μ κ c : ℝ) (x : RodPlace ℝ³) (w : ℝ) (g : ContactForce) : ℝ³ :=
  if held then pull μ c x (w • x.2.1)
  else rubbing κ x g • drift μ κ c x (w • x.2.1) g - g.F

variable {held} in
/-- Cells that are held alike, and bear and swim the same, push the fluid alike. -/
theorem pushBack_congr {held' : Prop} [Decidable held'] {c' : ℝ} {x x' : RodPlace ℝ³} {w w' : ℝ}
    {g g' : ContactForce} (held_iff : held ↔ held') (c_eq : c = c') (x_eq : x = x') (w_eq : w = w')
    (g_eq : g = g') : pushBack held μ κ c x w g = pushBack held' μ κ c' x' w' g' := by
  subst c_eq x_eq w_eq g_eq
  exact ite_congr (propext held_iff) (fun _ => rfl) fun _ => rfl

section Resistance

variable (cell : Resistance) {x : RodPlace ℝ³} {g : ContactForce} (p_eq : cell.p = x.2.1)
  (along_eq : cell.ζAlong = alongIn μ x.2.2.1 x.2.2.2 c)
  (across_eq : cell.ζAcross = acrossIn μ x.2.2.1 x.2.2.2 c)
include p_eq along_eq across_eq

variable {held} in
/-- **The two are what the fluid does to a cell that is held in place**, which what holds it
returns. -/
theorem fluidForce_of_held (holds : held) (u : ℝ³) (w : ℝ) :
    (cell.balance u g.F).Z (u + w • cell.p) =
      holdBack held μ κ c x g u + pushBack held μ κ c x w g := by
  unfold holdBack pushBack pull
  rw [ite_eq_left holds, ite_eq_left holds, ← p_eq, ← along_eq, ← across_eq]
  exact map_add (axial cell.p cell.ζAlong cell.ζAcross) u (w • cell.p)

variable {held} in
/-- **They are the force of the fluid on a cell that is free.** -/
theorem fluidForce_of_free (free : ¬ held) (s_eq : cell.s = rubbing κ x g) (u : ℝ³) (w : ℝ) :
    ((cell.balance u g.F).swimming w).fluidForce =
      holdBack held μ κ c x g u + pushBack held μ κ c x w g := by
  have thrust : axial cell.p cell.ζAlong cell.ζAcross (w • cell.p) =
      (cell.ζAlong * w) • cell.p := (cell.balance u g.F).Z_smul_p w
  rw [cell.fluidForce_free u g.F w, Resistance.resists, Resistance.pushes,
    ite_eq_right not_false, ite_eq_right not_false, ← thrust]
  unfold holdBack pushBack drift pull
  rw [ite_eq_right free, ite_eq_right free, ← p_eq, ← along_eq, ← across_eq, ← s_eq]
  rfl

end Resistance

/-- **The mean drag** on a cell, over all directions in which the fluid may pass it. -/
noncomputable def meanDragIn (μ c : ℝ) (x : RodPlace ℝ³) : ℝ :=
  (alongIn μ x.2.2.1 x.2.2.2 c + 2 * acrossIn μ x.2.2.1 x.2.2.2 c) / 3

/-- **A place that a cell can have**: its length is not negative, its radius is positive, and its
axis is no longer than one. -/
structure IsPlace (x : RodPlace ℝ³) : Prop where
  /-- the axis is no longer than one -/
  short : ‖x.2.1‖ ≤ 1
  /-- the length is not negative -/
  l_nonneg : 0 ≤ x.2.2.1
  /-- the radius is positive -/
  r_pos : 0 < x.2.2.2

/-- The mean drag resists. -/
theorem meanDragIn_nonneg (μ_pos : 0 < μ) {x : RodPlace ℝ³} (place : IsPlace x) (crowd : 0 ≤ c) :
    0 ≤ meanDragIn μ c x := by
  have := alongIn_pos μ_pos place.l_nonneg place.r_pos crowd
  have := acrossIn_pos μ_pos place.l_nonneg place.r_pos crowd
  unfold meanDragIn
  positivity

/-- Friction resists and never drives. -/
theorem rubbing_nonneg (κ_nonneg : 0 ≤ κ) {x : RodPlace ℝ³} (l_nonneg : 0 ≤ x.2.2.1)
    (r_pos : 0 < x.2.2.2) (g : ContactForce) : 0 ≤ rubbing κ x g := by
  unfold rubbing wallFriction
  positivity

/-- **By what it resists a cell takes energy from the fluid** or none. -/
theorem inner_holdBack_nonneg (μ_pos : 0 < μ) (κ_nonneg : 0 ≤ κ) {x : RodPlace ℝ³}
    (place : IsPlace x) (crowd : 0 ≤ c) (g : ContactForce) (u : ℝ³) :
    0 ≤ ⟪holdBack held μ κ c x g u, u⟫ := by
  have along := alongIn_pos μ_pos place.l_nonneg place.r_pos crowd
  have across := acrossIn_pos μ_pos place.l_nonneg place.r_pos crowd
  have rubs := rubbing_nonneg κ_nonneg place.l_nonneg place.r_pos g
  rw [real_inner_comm]
  unfold holdBack
  split_ifs
  · exact inner_axial_self_nonneg place.short along.le across.le
  · exact inner_axial_self_nonneg place.short (inSeries_mem rubs along).1
      (inSeries_mem rubs across).1

/-! ### How much a cell does to the fluid -/

section Most

variable (μ_pos : 0 < μ) {x : RodPlace ℝ³} (place : IsPlace x) (crowd : 0 ≤ c)
include μ_pos place crowd

/-- The mean drag is at most that across the axis. -/
theorem meanDragIn_le : meanDragIn μ c x ≤ acrossIn μ x.2.2.1 x.2.2.2 c := by
  have := alongIn_le_acrossIn μ_pos place.l_nonneg place.r_pos crowd
  unfold meanDragIn
  linarith

/-- The drags lie between zero and that across the axis. -/
private theorem drags_mem :
    alongIn μ x.2.2.1 x.2.2.2 c ∈ Set.Icc 0 (acrossIn μ x.2.2.1 x.2.2.2 c) ∧
      acrossIn μ x.2.2.1 x.2.2.2 c ∈ Set.Icc 0 (acrossIn μ x.2.2.1 x.2.2.2 c) :=
  ⟨⟨(alongIn_pos μ_pos place.l_nonneg place.r_pos crowd).le,
    alongIn_le_acrossIn μ_pos place.l_nonneg place.r_pos crowd⟩,
    (acrossIn_pos μ_pos place.l_nonneg place.r_pos crowd).le, le_rfl⟩

/-- **What a cell resists of the velocity of the fluid** is at most a multiple of its drag. -/
theorem norm_holdBack_le (κ_nonneg : 0 ≤ κ) (g : ContactForce) :
    ‖holdBack held μ κ c x g‖ ≤ 3 * acrossIn μ x.2.2.1 x.2.2.2 c := by
  have along := alongIn_pos μ_pos place.l_nonneg place.r_pos crowd
  have across := acrossIn_pos μ_pos place.l_nonneg place.r_pos crowd
  have rubs := rubbing_nonneg κ_nonneg place.l_nonneg place.r_pos g
  obtain ⟨along_mem, across_mem⟩ := drags_mem μ_pos place crowd
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u => ?_
  unfold holdBack
  split_ifs
  · exact norm_axial_le place.short along_mem across_mem u
  · exact norm_axial_le place.short
      ⟨(inSeries_mem rubs along).1, (inSeries_mem rubs along).2.trans along_mem.2⟩
        (inSeries_mem rubs across) u

/-- **The push of a cell on the fluid** is at most a multiple of the drag that it swims against and
of the force of its contacts. -/
theorem norm_pushBack_le (κ_nonneg : 0 ≤ κ) (w : ℝ) (g : ContactForce) :
    ‖pushBack held μ κ c x w g‖ ≤ 9 * (acrossIn μ x.2.2.1 x.2.2.2 c * |w|) + 4 * ‖g.F‖ := by
  have along := alongIn_pos μ_pos place.l_nonneg place.r_pos crowd
  have across := acrossIn_pos μ_pos place.l_nonneg place.r_pos crowd
  have rubs := rubbing_nonneg κ_nonneg place.l_nonneg place.r_pos g
  obtain ⟨along_mem, across_mem⟩ := drags_mem μ_pos place crowd
  have pulls : ‖pull μ c x (w • x.2.1)‖ ≤ 3 * (acrossIn μ x.2.2.1 x.2.2.2 c * |w|) := by
    refine (norm_axial_le place.short along_mem across_mem _).trans ?_
    rw [norm_smul, Real.norm_eq_abs, mul_assoc]
    gcongr
    exact mul_le_of_le_one_right (abs_nonneg w) place.short
  have thrust_nonneg := mul_nonneg across.le (abs_nonneg w)
  have F_nonneg := norm_nonneg g.F
  unfold pushBack
  split_ifs
  · linarith
  · have share {ζ : ℝ} (ζ_pos : 0 < ζ) :
        rubbing κ x g * (1 / (rubbing κ x g + ζ)) ∈ Set.Icc (0 : ℝ) 1 := by
      refine ⟨by positivity, ?_⟩
      rw [mul_one_div]
      exact div_le_one_of_le₀ (le_add_of_nonneg_right ζ_pos.le) (by positivity)
    have rubbed : rubbing κ x g • drift μ κ c x (w • x.2.1) g =
        axial x.2.1 (rubbing κ x g * (1 / (rubbing κ x g + alongIn μ x.2.2.1 x.2.2.2 c)))
          (rubbing κ x g * (1 / (rubbing κ x g + acrossIn μ x.2.2.1 x.2.2.2 c)))
            (g.F + pull μ c x (w • x.2.1)) := by
      unfold drift
      rw [axial_apply, axial_apply, smul_add, smul_smul, smul_smul, smul_smul]
    have moved := norm_axial_le place.short (share along) (share across)
      (g.F + pull μ c x (w • x.2.1))
    rw [← rubbed] at moved
    have sum := norm_add_le g.F (pull μ c x (w • x.2.1))
    linarith [norm_sub_le (rubbing κ x g • drift μ κ c x (w • x.2.1) g) g.F]

end Most

/-! ### The velocity that a cell gives -/

/-- **The velocity that a cell gives the fluid** which it reads to move at `u`. The fluid feels the
mean drag of the cell on its own velocity less this one, which is the opposite of the force of the
fluid on the cell. -/
noncomputable def giveBack (μ κ c : ℝ) (x : RodPlace ℝ³) (w : ℝ) (g : ContactForce) (u : ℝ³) : ℝ³ :=
  u - (1 / meanDragIn μ c x) • (holdBack held μ κ c x g u + pushBack held μ κ c x w g)

/-- A map symmetric about an axis takes no vector to a longer one, if its two numbers are
at most two and not negative. -/
theorem norm_sub_axial_le {p : ℝ³} (short : ‖p‖ ≤ 1) {a c : ℝ} (a_mem : a ∈ Set.Icc 0 2)
    (c_mem : c ∈ Set.Icc 0 2) (v : ℝ³) : ‖v - axial p a c v‖ ≤ ‖v‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg v)
  set s := ⟪p, v⟫
  set P := ‖p‖ ^ 2
  have P_mem : P ∈ Set.Icc (0 : ℝ) 1 := ⟨sq_nonneg _, pow_le_one₀ (norm_nonneg _) short⟩
  have s_sq : s ^ 2 ≤ P * ‖v‖ ^ 2 := by
    rw [← mul_pow, ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm p v) 2
  have split : v - axial p a c v = (1 - c) • v + ((c - a) * s) • p := by
    rw [axial_apply]
    module
  have size : ‖v - axial p a c v‖ ^ 2 = (1 - c) ^ 2 * ‖v‖ ^ 2 +
      2 * ((1 - c) * (c - a)) * s ^ 2 + (c - a) ^ 2 * P * s ^ 2 := by
    rw [split, norm_add_sq_real, norm_smul, norm_smul, real_inner_smul_left, real_inner_smul_right,
      real_inner_comm, mul_pow, mul_pow, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
    ring
  rw [size]
  set k := 2 * ((1 - c) * (c - a)) + (c - a) ^ 2 * P with k_eq
  have n_nonneg : 0 ≤ ‖v‖ ^ 2 := sq_nonneg _
  have one_sub {x : ℝ} (x_mem : x ∈ Set.Icc (0 : ℝ) 1) : x ^ 2 ≤ 1 := pow_le_one₀ x_mem.1 x_mem.2
  have ends (x : ℝ) (x_mem : x ∈ Set.Icc (0 : ℝ) 2) : (1 - x) ^ 2 ≤ 1 := by
    rw [sq_le_one_iff_abs_le_one, abs_le]
    exact ⟨by linarith [x_mem.2], by linarith [x_mem.1]⟩
  have whole : (1 - c) ^ 2 * ‖v‖ ^ 2 + k * s ^ 2 ≤ ‖v‖ ^ 2 := by
    rcases le_total k 0 with falls | rises
    · have one := mul_le_mul_of_nonneg_right (ends c c_mem) n_nonneg
      have two := mul_nonpos_of_nonpos_of_nonneg falls (sq_nonneg s)
      linarith
    · have between := ends (c * (1 - P) + a * P)
        ⟨add_nonneg (mul_nonneg c_mem.1 (sub_nonneg.mpr P_mem.2)) (mul_nonneg a_mem.1 P_mem.1), by
          have one := mul_le_mul_of_nonneg_right c_mem.2 (sub_nonneg.mpr P_mem.2)
          have two := mul_le_mul_of_nonneg_right a_mem.2 P_mem.1
          linarith⟩
      have one := mul_le_mul_of_nonneg_left s_sq rises
      have two := mul_le_mul_of_nonneg_right between n_nonneg
      have same : (1 - c) ^ 2 * ‖v‖ ^ 2 + k * (P * ‖v‖ ^ 2) =
          (1 - (c * (1 - P) + a * P)) ^ 2 * ‖v‖ ^ 2 := by
        rw [k_eq]
        ring
      linarith
  linarith

/-- What a cell gives of a difference. -/
theorem giveBack_sub (x : RodPlace ℝ³) (w : ℝ) (g : ContactForce) (u u' : ℝ³) :
    giveBack held μ κ c x w g u - giveBack held μ κ c x w g u' =
      u - u' - (1 / meanDragIn μ c x) • holdBack held μ κ c x g (u - u') := by
  unfold giveBack
  rw [map_sub]
  module

/-- **A cell gives back no more of a difference than it reads.** Both of its resistances lie between
zero and twice its mean drag. -/
theorem norm_giveBack_sub_le (μ_pos : 0 < μ) (κ_nonneg : 0 ≤ κ) {x : RodPlace ℝ³}
    (place : IsPlace x) (crowd : 0 ≤ c) (w : ℝ) (g : ContactForce) (u u' : ℝ³) :
    ‖giveBack held μ κ c x w g u - giveBack held μ κ c x w g u'‖ ≤ ‖u - u'‖ := by
  have along := alongIn_pos μ_pos place.l_nonneg place.r_pos crowd
  have across := acrossIn_pos μ_pos place.l_nonneg place.r_pos crowd
  have le := alongIn_le_acrossIn μ_pos place.l_nonneg place.r_pos crowd
  have rubs := rubbing_nonneg κ_nonneg place.l_nonneg place.r_pos g
  have mean_pos : 0 < meanDragIn μ c x := by
    unfold meanDragIn
    positivity
  have share {ζ : ℝ} (ζ_nonneg : 0 ≤ ζ) (ζ_le : ζ ≤ acrossIn μ x.2.2.1 x.2.2.2 c) :
      1 / meanDragIn μ c x * ζ ∈ Set.Icc (0 : ℝ) 2 := by
    refine ⟨by positivity, ?_⟩
    rw [one_div_mul_eq_div, div_le_iff₀ mean_pos]
    unfold meanDragIn
    linarith
  have scaled (a b : ℝ) (v : ℝ³) : (1 / meanDragIn μ c x) • axial x.2.1 a b v =
      axial x.2.1 (1 / meanDragIn μ c x * a) (1 / meanDragIn μ c x * b) v := by
    rw [axial_apply, axial_apply]
    module
  rw [giveBack_sub]
  unfold holdBack
  split_ifs
  · exact (congrArg (‖u - u' - ·‖) (scaled _ _ _)).trans_le
      (norm_sub_axial_le place.short (share along.le le) (share across.le le_rfl) _)
  · have one := inSeries_mem rubs along
    have two := inSeries_mem rubs across
    exact (congrArg (‖u - u' - ·‖) (scaled _ _ _)).trans_le (norm_sub_axial_le place.short
      (share one.1 (one.2.trans le)) (share two.1 two.2) _)

section Steady

variable {X : Type*} [PseudoMetricSpace X] {S : Set X} {x : X → RodPlace ℝ³} {g : X → ContactForce}
  {c : X → ℝ}
  (μ_pos : 0 < μ) (κ_nonneg : 0 ≤ κ) (thin_pos : 0 < thin)
  (within : ∀ s ∈ S, x s ∈ rodsWithin ℝ³ thin thick R) (crowd : ∀ s ∈ S, 0 ≤ c s)
  (steady_c : IsSteady S c)
  (steady_p : IsSteady S fun s => (x s).2.1) (steady_l : IsSteady S fun s => (x s).2.2.1)
  (steady_r : IsSteady S fun s => (x s).2.2.2)
  (steady_pressing : IsSteady S fun s => (g s).pressing)
include μ_pos κ_nonneg thin_pos within crowd steady_c steady_p steady_l steady_r steady_pressing

/-- **What a pushed cell resists has no jump.** -/
theorem isSteady_holdBack : IsSteady S fun s => holdBack held μ κ (c s) (x s) (g s) := by
  have rubs := isSteady_rubbing (κ := κ) steady_l steady_r steady_pressing
  have least (s) (s_mem : s ∈ S) := drags_ge (g := g) μ_pos thin_pos within crowd κ_nonneg s s_mem
  have l_nonneg : ∀ s ∈ S, 0 ≤ (x s).2.2.1 := fun s s_mem => (within s s_mem).2.2.1.1
  have thin_le : ∀ s ∈ S, thin ≤ (x s).2.2.2 := fun s s_mem => (within s s_mem).2.2.2.1
  have along := isSteady_alongIn μ thin_pos steady_l steady_r steady_c l_nonneg thin_le
  have across := isSteady_acrossIn μ thin_pos steady_l steady_r steady_c l_nonneg thin_le
  unfold holdBack
  split_ifs
  · exact .axialMap steady_p along across
  · unfold inSeries
    simp only [div_eq_mul_inv]
    exact .axialMap steady_p
      ((rubs.mul along).mul ((rubs.add along).inv (δ := Real.pi * μ * thin / 5) (by positivity)
        fun s s_mem => by linarith [least s s_mem]))
      ((rubs.mul across).mul ((rubs.add across).inv (δ := Real.pi * μ * thin / 5) (by positivity)
        fun s s_mem => by linarith [least s s_mem]))

/-- **Its push has no jump.** -/
theorem isSteady_pushBack {w : X → ℝ} (steady_w : IsSteady S w)
    (steady_F : IsSteady S fun s => (g s).F) :
    IsSteady S fun s => pushBack held μ κ (c s) (x s) (w s) (g s) := by
  have thrust := steady_w.smul steady_p
  unfold pushBack
  split_ifs
  · have l_nonneg : ∀ s ∈ S, 0 ≤ (x s).2.2.1 := fun s s_mem => (within s s_mem).2.2.1.1
    have thin_le : ∀ s ∈ S, thin ≤ (x s).2.2.2 := fun s s_mem => (within s s_mem).2.2.2.1
    have along := (steady_p.inner thrust).smul steady_p
    unfold pull
    simp only [axial_apply]
    exact ((isSteady_alongIn μ thin_pos steady_l steady_r steady_c l_nonneg thin_le).smul
      along).add ((isSteady_acrossIn μ thin_pos steady_l steady_r steady_c l_nonneg thin_le).smul
        (thrust.sub along))
  · exact ((isSteady_rubbing (κ := κ) steady_l steady_r steady_pressing).smul
      (isSteady_drift μ_pos κ_nonneg thin_pos within crowd steady_c steady_p steady_l steady_r
        thrust steady_F steady_pressing)).sub steady_F

end Steady

/-- **The mean drag has no jump.** -/
theorem isSteady_meanDragIn {X : Type*} [PseudoMetricSpace X] {S : Set X} {x : X → RodPlace ℝ³}
    {c : X → ℝ} (thin_pos : 0 < thin) (within : ∀ s ∈ S, x s ∈ rodsWithin ℝ³ thin thick R)
    (steady_c : IsSteady S c) (steady_l : IsSteady S fun s => (x s).2.2.1)
    (steady_r : IsSteady S fun s => (x s).2.2.2) :
    IsSteady S fun s => meanDragIn μ (c s) (x s) := by
  have l_nonneg : ∀ s ∈ S, 0 ≤ (x s).2.2.1 := fun s s_mem => (within s s_mem).2.2.1.1
  have thin_le : ∀ s ∈ S, thin ≤ (x s).2.2.2 := fun s s_mem => (within s s_mem).2.2.2.1
  unfold meanDragIn
  simp only [div_eq_mul_inv]
  exact ((isSteady_alongIn μ thin_pos steady_l steady_r steady_c l_nonneg thin_le).add
    ((IsSteady.const 2).mul
      (isSteady_acrossIn μ thin_pos steady_l steady_r steady_c l_nonneg thin_le))).mul (.const _)

/-! ### The cells of a colony -/

namespace Contacts

variable {S : Type} {contacts : Contacts S} {ι : Type} [Fintype ι] [LinearOrder ι]
  (μ_pos : 0 < μ) (κ_nonneg : 0 ≤ κ) (thin_pos : 0 < thin) (regular : contacts.IsRegular thin thick)
  {c : (ι → RodPlace ℝ³) → ℝ} (crowd : ∀ x, 0 ≤ c x)
  (steady_c : ∀ R, IsSteady (coloniesWithin ι thin thick R) c)
include μ_pos κ_nonneg thin_pos regular crowd steady_c

/-- **What each cell of a colony resists has no jump**, for the places of all and the pull of its
links. -/
theorem isSteady_holdBack (R : ℝ) (who : ι → S × Tips) (i : ι) :
    IsSteady (coloniesWithin ι thin thick R ×ˢ {a : Pull | ‖a‖ ≤ R})
      fun s => holdBack held μ κ (c s.1) (s.1 i) (contacts.on who s.1 i s.2) := by
  have place {F : Type} [NormedAddCommGroup F] {f : (ι → RodPlace ℝ³) → F}
      (steady : IsSteady (coloniesWithin ι thin thick R) f) :
      IsSteady (coloniesWithin ι thin thick R ×ˢ {a : Pull | ‖a‖ ≤ R}) fun s => f s.1 :=
    steady.along (fun _ within => within.1) fun _ _ => le_max_left _ _
  exact MicroSimulator.isSteady_holdBack (x := fun s : (ι → RodPlace ℝ³) × Pull => s.1 i)
    (g := fun s => contacts.on who s.1 i s.2) held μ_pos κ_nonneg thin_pos
    (fun _ within => within.1 i) (fun s _ => crowd s.1) (place (steady_c R))
    (place (isSteady_axis.ofCell i)) (place (isSteady_length.ofCell i))
    (place ((isSteady_radius thin_pos).ofCell i))
    (contacts.isSteady_on thin_pos regular R who i).2.2.2

/-- **The push of each cell has no jump**, for the places of all, the speed at which it swims, and
the pull of its links. -/
theorem isSteady_pushBack (R : ℝ) (who : ι → S × Tips) (i : ι) :
    IsSteady (coloniesWithin ι thin thick R ×ˢ {v : ℝ × Pull | ‖v‖ ≤ R})
      fun s => pushBack held μ κ (c s.1) (s.1 i) s.2.1 (contacts.on who s.1 i s.2.2) := by
  obtain ⟨steady_F, _, _, steady_pressing⟩ := contacts.isSteady_on thin_pos regular R who i
  have place {F : Type} [NormedAddCommGroup F] {f : (ι → RodPlace ℝ³) → F}
      (steady : IsSteady (coloniesWithin ι thin thick R) f) :
      IsSteady (coloniesWithin ι thin thick R ×ˢ {v : ℝ × Pull | ‖v‖ ≤ R}) fun s => f s.1 :=
    steady.along (fun _ within => within.1) fun _ _ => le_max_left _ _
  exact MicroSimulator.isSteady_pushBack (x := fun s : (ι → RodPlace ℝ³) × ℝ × Pull => s.1 i)
    (g := fun s => contacts.on who s.1 i s.2.2) held μ_pos κ_nonneg thin_pos
    (fun _ within => within.1 i) (fun s _ => crowd s.1) (place (steady_c R))
    (place (isSteady_axis.ofCell i)) (place (isSteady_length.ofCell i))
    (place ((isSteady_radius thin_pos).ofCell i)) steady_pressing.beside isSteady_quantity
    steady_F.beside

end Contacts

end MicroSimulator
