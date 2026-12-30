module

public import MicroSimulator.Convergence.Advancing /- eventually_isSubstep_near -/
public import MicroSimulator.Mechanics.Turned /- rotated -/

/-!
# The step of a method

A method moves the cells of a colony in a step. This module defines the step, `Model.IsStep`, and
proves that a short one advances the cells as a run of the document must,
`Model.exists_isAdvanced`.

Where nothing pushes, the numbers of the cells go on for the step at the rates that they have. Cells
that push do so in substeps, as many and as long as the method likes. Each solves the contact
problem at the places where it begins, and any multipliers may be its answer that pass the test of
the length `δ`. With their velocities it moves the centers, turns the axes by the angle that their
angular velocities make, and changes the lengths and the compressions, `Model.movedBy`. There is
always such an answer, so there is always a step, `Model.exists_isStep`.

A step keeps the numbers *in order*, `Model.IsInOrder`: an axis has length one, and no length, no
compression, and no wait is negative. For the length this takes a short substep. A load makes the
length yield at a rate that is in proportion to it, so in a short substep a cell loses at most a
part of what it has.
-/

@[expose] public section

open Filter Topology
open scoped RealInnerProductSpace

namespace MicroSimulator.Model

open Document

variable {model : Model} {start : model.State} {limits : model.Limits} {reach : ℝ}

/-- **What a substep makes of the numbers** `z`, if it is of the length `h` and its solve finds the
multipliers `g`. What a step takes once is that of the cells that sense `s` and read `φ`. -/
noncomputable def movedBy (pushes : model.mechanics.enabled) (s : Sensed start)
    (φ : Spot start → ℝ³) (z : Number start → ℝ) {h : ℝ} (h_pos : 0 < h)
    (g : ColonyLaw.Contact start.alive (model.colonyLaw pushes) ⊕
      ColonyLaw.Group (nowOf s φ z) × Fin 3 → ℝ) : Number start → ℝ
  | (i, .place j) => z (i, .place j) +
      h * ((model.colonyLaw pushes).motion (nowOf s φ z) h_pos g i).1 j
  | (i, .axis j) => rotated
      (h • (model.colonyLaw pushes).spin (nowOf s φ z) h_pos g i) (axisOf z i) j
  | (i, .length) => z (i, .length) +
      h * (((model.colonyLaw pushes).motion (nowOf s φ z) h_pos g i).2.2.1 -
        ((model.colonyLaw pushes).motion (nowOf s φ z) h_pos g i).2.2.2)
  | (i, .compression) => z (i, .compression) +
      h * ((model.colonyLaw pushes).motion (nowOf s φ z) h_pos g i).2.2.2
  | n => z n + h * rateBy s φ n

/-- **The numbers `z'` come from a step** of the length `Δt` of cells that sense `s` and read `φ`,
whose solves stop by a test of the length `δ`. -/
def IsStep (δ : ℝ) (s : Sensed start) (φ : Spot start → ℝ³) (Δt : ℝ) (z' : Number start → ℝ) :
    Prop :=
  if pushes : model.mechanics.enabled then
    ∃ (K : ℕ) (h : ℕ → ℝ) (Z : ℕ → Number start → ℝ), Z 0 = s.2 ∧ Z K = z' ∧
      ∑ k ∈ Finset.range K, h k = Δt ∧ ∀ k < K, ∃ (h_pos : 0 < h k) (g : _),
        (model.colonyLaw pushes).Solves (nowOf s φ (Z k)) h_pos δ g ∧
          Z (k + 1) = movedBy pushes s φ (Z k) h_pos g
  else z' = s.2 + Δt • rateBy s φ

/-- The growth of a cell answers its load without a jump. -/
theorem continuousOn_loadResponse (model : Model) :
    ContinuousOn model.loadResponse (Set.Ici 0) := by
  obtain ⟨K, K_nonneg, near⟩ := model.exists_loadResponse_sub_le
  refine (LipschitzOnWith.of_dist_le_mul (K := ⟨K, K_nonneg⟩)
    fun F F_mem F' F'_mem => ?_).continuousOn
  exact near F F' F_mem F'_mem

/-- **There is always a step.** -/
theorem exists_isStep {δ : ℝ} (δ_nonneg : 0 ≤ δ) (s : Sensed start) (φ : Spot start → ℝ³)
    {Δt : ℝ} (Δt_pos : 0 < Δt) : ∃ z', IsStep δ s φ Δt z' := by
  by_cases pushes : model.mechanics.enabled
  · obtain ⟨g, solves⟩ := (model.colonyLaw pushes).exists_solves model.continuousOn_loadResponse
      (nowOf s φ s.2) Δt_pos δ_nonneg
    let Z : ℕ → Number start → ℝ
      | 0 => s.2
      | _ + 1 => movedBy pushes s φ s.2 Δt_pos g
    refine ⟨Z 1, ?_⟩
    unfold IsStep
    rw [dite_eq_left pushes]
    refine ⟨1, fun _ => Δt, Z, rfl, rfl, by simp, fun k k_lt => ?_⟩
    obtain rfl : k = 0 := by omega
    exact ⟨Δt_pos, g, solves, rfl⟩
  · exact ⟨_, (dite_eq_right pushes).mpr rfl⟩

/-- **Numbers are in order** if they are those of cells, whatever sign the amounts of the species
have. -/
structure IsInOrder (z : Number start → ℝ) : Prop where
  /-- an axis has length one -/
  unit : ∀ i, ‖axisOf z i‖ = 1
  /-- no length is negative -/
  length_nonneg : ∀ i, 0 ≤ z (i, .length)
  /-- nor is a compression -/
  compression_nonneg : ∀ i, 0 ≤ z (i, .compression)
  /-- which is zero where nothing pushes -/
  unpressed : model.mechanics.enabled = false → ∀ i, z (i, .compression) = 0
  /-- nor is a wait -/
  waited_nonneg : ∀ i sort, 0 ≤ z (i, .waited sort)

/-- The numbers of a state in range are in order. -/
theorem InRange.isInOrder (inRange : InRange limits reach start) :
    IsInOrder (numbersOf start.cell) where
  unit i := (start.cell i).rest.unit_p
  length_nonneg i := (start.cell i).pressed.l_nonneg
  compression_nonneg i := (inRange.orderly.pressed i).1
  unpressed := inRange.unpressed
  waited_nonneg := inRange.orderly.waited_nonneg

/-- Random events come at rates that are not negative. -/
theorem hazardOf_nonneg (s : Sensed start) (i : start.alive) (sort : model.names.Chance) :
    0 ≤ hazardOf s i sort := by
  cases sort with
  | tumble =>
    change 0 ≤ tumbleOf s i
    unfold tumbleOf
    split_ifs
    exacts [le_rfl, le_max_right _ _]
  | react strain j =>
    change 0 ≤ reactOf s i strain j
    unfold reactOf
    cases (model.strain strain).reactions j with
    | none => exact le_rfl
    | some reaction =>
      dsimp only [Option.elim]
      split_ifs
      exacts [le_max_right _ _, le_rfl]
  | meet target => exact Strain.meeting_nonneg _ _ _ _ i
  | shed m =>
    exact mul_nonneg (le_max_right _ _) (div_nonneg (Rod.B_pos _).le (Rod.B_pos _).le)
  | bind up =>
    change 0 ≤ bindOf s i up
    unfold bindOf
    split_ifs
    · exact le_rfl
    · exact mul_nonneg (mul_nonneg (by exact_mod_cast model.environment.adhesion.bindingRate.2)
        (Contacts.touch_mem _ _ _ _).1) (Nat.cast_nonneg _)
  | unbind up =>
    exact mul_nonneg (Nat.cast_nonneg _) (mul_nonneg
      (by exact_mod_cast model.environment.adhesion.unbindingRate.2) (Real.exp_pos _).le)

/-- A length that yields at a rate in proportion to it is not used up. -/
private theorem length_left {l h grows yields recovers M : ℝ} (l_nonneg : 0 ≤ l) (h_pos : 0 < h)
    (short : h * M ≤ 1) (grows_nonneg : 0 ≤ grows) (recovers_nonneg : 0 ≤ recovers)
    (yields_le : yields ≤ M * l) : 0 ≤ l + h * (grows - (yields - recovers)) := by
  have lost := mul_le_mul_of_nonneg_left yields_le h_pos.le
  have left := mul_le_mul_of_nonneg_right short l_nonneg
  have gained := mul_nonneg h_pos.le (add_nonneg grows_nonneg recovers_nonneg)
  linarith

/-- Nor is a compression by its recovery. -/
private theorem compression_left {C h yields τ : ℝ} (C_nonneg : 0 ≤ C) (h_pos : 0 < h)
    (yields_nonneg : 0 ≤ yields) (τ_pos : 0 < τ) :
    0 ≤ C + h * (yields - recoveryRate C h τ) := by
  have share : h * recoveryRate C h τ ≤ C := by
    rw [recoveryRate, mul_div_assoc', div_le_iff₀ (by linarith), mul_comm]
    exact mul_le_mul_of_nonneg_left (by linarith) C_nonneg
  have := mul_nonneg h_pos.le yields_nonneg
  linarith

/-- What goes on by a change has changed by it. -/
private theorem abs_change_le {a b e : ℝ} (e_nonneg : 0 ≤ e) : |a + b - a - b| ≤ e := by
  rwa [add_sub_cancel_left, sub_self, abs_zero]

section Moved

variable {pushes : model.mechanics.enabled} {s : Sensed start} {φ : Spot start → ℝ³}
  {z : Number start → ℝ} {h : ℝ} {h_pos : 0 < h}
  {g : ColonyLaw.Contact start.alive (model.colonyLaw pushes) ⊕
    ColonyLaw.Group (nowOf s φ z) × Fin 3 → ℝ}

/-- **A short substep keeps the numbers in order**, if its load makes a length yield at no more than
`M` for each unit of it. -/
theorem IsInOrder.movedBy (order : IsInOrder z) {M : ℝ} (short : h * M ≤ 1)
    (yields : ∀ i, (model.colonyLaw pushes).yielding (nowOf s φ z) h_pos g i ≤
      M * ((nowOf s φ z).rod i).l) : IsInOrder (movedBy pushes s φ z h_pos g) := by
  have length (i : start.alive) : ((nowOf s φ z).rod i).l = z (i, .length) :=
    (pressed_cellOf_l z i).trans (max_eq_left (order.length_nonneg i))
  have pressed (i : start.alive) : (nowOf s φ z).C i = z (i, .compression) := by
    change compressionOf z i = _
    rw [compressionOf, ite_eq_left pushes, max_eq_left (order.compression_nonneg i)]
  have delay (i : start.alive) := (model.colonyLaw pushes).delay_pos (nowOf s φ z) i
  refine ⟨fun i => ?_, fun i => ?_, fun i => ?_, fun none => absurd pushes (by simp [none]),
    fun i sort => ?_⟩
  · change ‖rotated (h • _) (axisOf z i)‖ = 1
    rw [norm_rotated]
    exact order.unit i
  · change 0 ≤ z (i, .length) + h * (((model.colonyLaw pushes).motion _ h_pos g i).2.2.1 -
      ((model.colonyLaw pushes).motion _ h_pos g i).2.2.2)
    rw [ColonyLaw.motion_presses]
    refine length_left (order.length_nonneg i) h_pos short (ColonyLaw.motion_grows_nonneg ..) ?_
      ((yields i).trans_eq (congrArg (M * ·) (length i)))
    rw [pressed]
    exact div_nonneg (order.compression_nonneg i) (by linarith [delay i])
  · change 0 ≤ z (i, .compression) + h * ((model.colonyLaw pushes).motion _ h_pos g i).2.2.2
    rw [ColonyLaw.motion_presses, pressed]
    exact compression_left (order.compression_nonneg i) h_pos (ColonyLaw.yielding_nonneg ..)
      (delay i)
  · exact add_nonneg (order.waited_nonneg i sort) (mul_nonneg h_pos.le (hazardOf_nonneg _ i sort))

/-- **It is one of a run**, if it turns each cell by a small angle. -/
theorem isSubstep_movedBy (order : IsInOrder z) {δ d M : ℝ}
    (solves : (model.colonyLaw pushes).Solves (nowOf s φ z) h_pos δ g) (δ_le : δ ≤ d)
    (d_nonneg : 0 ≤ d) (short : h * M ≤ 1) (exact : 2 * (h * M ^ 2) ≤ d)
    (turns : ∀ i, ‖(model.colonyLaw pushes).spin (nowOf s φ z) h_pos g i‖ ≤ M) :
    IsSubstep pushes s φ d h z (movedBy pushes s φ z h_pos g) := by
  have none : 0 ≤ h * d := mul_nonneg h_pos.le d_nonneg
  refine ⟨order.unit, ⟨h_pos, g, solves.mono δ_le, fun i => ⟨?_, ?_, abs_change_le none,
    abs_change_le none⟩⟩, fun i q => abs_change_le none, fun i sort => abs_change_le none⟩
  · have whole : centerOf (movedBy pushes s φ z h_pos g) i = centerOf z i +
        h • ((model.colonyLaw pushes).motion (nowOf s φ z) h_pos g i).1 := rfl
    change ‖centerOf _ i - centerOf z i -
      h • ((model.colonyLaw pushes).motion (nowOf s φ z) h_pos g i).1‖ ≤ _
    rwa [whole, add_sub_cancel_left, sub_self, norm_zero]
  · have p_eq : ((nowOf s φ z).rod i).p = axisOf z i := ite_eq_left (order.unit i)
    have whole : axisOf (movedBy pushes s φ z h_pos g) i = rotated
        (h • (model.colonyLaw pushes).spin (nowOf s φ z) h_pos g i) (axisOf z i) := rfl
    change ‖axisOf _ i - axisOf z i -
      h • ((model.colonyLaw pushes).motion (nowOf s φ z) h_pos g i).2.1‖ ≤ _
    rw [whole, ColonyLaw.motion_turns, p_eq, ← torqueOf_smul_left]
    have small := turns i
    generalize (model.colonyLaw pushes).spin (nowOf s φ z) h_pos g i = ω at *
    have size : ‖h • ω‖ ≤ h * M := by
      rw [norm_smul, Real.norm_of_nonneg h_pos.le]
      exact mul_le_mul_of_nonneg_left small h_pos.le
    refine (norm_rotated_sub_le (size.trans short) (order.unit i).le).trans ?_
    calc 2 * ‖h • ω‖ ^ 2 ≤ 2 * (h * M) ^ 2 := by gcongr
      _ = h * (2 * (h * M ^ 2)) := by ring
      _ ≤ h * d := mul_le_mul_of_nonneg_left exact h_pos.le

end Moved

/-! ### A whole step -/

section Whole

variable {pushes : model.mechanics.enabled} {s : Sensed start} {φ : Spot start → ℝ³}

/-- **A short step of cells that push is one of a run**, where the substeps have bounds: `B` is one
of the rates, `M₁` one of what a solve finds, `ρ` a way that leaves the joints nearly as they are,
and `e` how short and exact a substep must be to move the cells at nearly their rates. -/
private theorem isAdvanced_of_bounds {M B M₁ ρ e δ d Δt : ℝ} {z' : Number start → ℝ}
    (step : IsStep δ s φ Δt z') (order : IsInOrder s.2) (s_le : ‖s.2‖ ≤ M)
    (holds : ∀ i, model.contacts.past (fun j => (start.cell j).mark.who) (placeOf s.2) i ≤ d)
    (moves : ∀ (z z' : Number start → ℝ) (h : ℝ), ‖z‖ ≤ M + 1 → h ≤ e →
      (∀ i, model.contacts.past (fun j => (start.cell j).mark.who) (placeOf z) i ≤ e) →
        IsSubstep pushes s φ d h z z' → ‖z' - z - h • slideOf s φ z‖ ≤ h * 1)
    (rates : ∀ z : Number start → ℝ, ‖z‖ ≤ M + 1 → ‖slideOf s φ z‖ ≤ B)
    (joints : ∀ z : Number start → ℝ, ‖z‖ ≤ M + 1 → ‖z - s.2‖ ≤ ρ → ∀ i,
      model.contacts.past (fun j => (start.cell j).mark.who) (placeOf z) i ≤
        model.contacts.past (fun j => (start.cell j).mark.who) (placeOf s.2) i + e / 2)
    (finds : ∀ (z : Number start → ℝ) (h : ℝ) (h_pos : 0 < h) g, ‖z‖ ≤ M + 1 →
      (∀ i, ‖axisOf z i‖ = 1) → h ≤ 1 →
        (∀ i, model.contacts.past (fun j => (start.cell j).mark.who) (placeOf z) i ≤ 1) →
          (model.colonyLaw pushes).Solves (nowOf s φ z) h_pos δ g → ∀ i,
            ‖(model.colonyLaw pushes).spin (nowOf s φ z) h_pos g i‖ ≤ M₁ ∧
              (model.colonyLaw pushes).yielding (nowOf s φ z) h_pos g i ≤
                M₁ * ((nowOf s φ z).rod i).l)
    (e_le : e ≤ 1) (d_nonneg : 0 ≤ d) (d_le : d ≤ e / 2) (δ_le : δ ≤ d) (Δt_le : Δt ≤ e)
    (M₁_nonneg : 0 ≤ M₁) (near : Δt * (B + 1) ≤ 1) (near' : Δt * (B + 1) ≤ ρ)
    (short : Δt * M₁ ≤ 1) (exact : 2 * (Δt * M₁ ^ 2) ≤ d) :
    IsAdvanced s φ d Δt z' ∧ IsInOrder z' ∧ ∀ i q,
      z' (i, .species q) = s.2 (i, .species q) + Δt * rateBy s φ (i, .species q) := by
  have B_nonneg : 0 ≤ B := (norm_nonneg _).trans (rates s.2 (by linarith))
  unfold IsStep at step
  rw [dite_eq_left pushes] at step
  obtain ⟨K, h, Z, begins, ends, sum_eq, substeps⟩ := step
  have h_nonneg (k) (k_lt : k < K) : 0 ≤ h k := (substeps k k_lt).1.le
  have part_le {k : ℕ} (k_le : k ≤ K) : ∑ j ∈ Finset.range k, h j ≤ Δt :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono k_le) fun j mem _ =>
      h_nonneg j (Finset.mem_range.mp mem)).trans_eq sum_eq
  have each_le {k : ℕ} (k_lt : k < K) : h k ≤ Δt :=
    (Finset.single_le_sum (fun j mem => h_nonneg j (Finset.mem_range.mp mem))
      (Finset.mem_range.mpr k_lt)).trans_eq sum_eq
  have all (k : ℕ) (k_le : k ≤ K) : ‖Z k - s.2‖ ≤ (∑ j ∈ Finset.range k, h j) * (B + 1) ∧
      IsInOrder (Z k) ∧ (∀ i q, Z k (i, .species q) = s.2 (i, .species q) +
        (∑ j ∈ Finset.range k, h j) * rateBy s φ (i, .species q)) ∧
          ∀ j < k, IsSubstep pushes s φ d (h j) (Z j) (Z (j + 1)) := by
    induction k with
    | zero => simp [begins, order]
    | succ k before =>
      obtain ⟨close, order, species, done⟩ := before (by omega)
      have k_lt : k < K := by omega
      obtain ⟨h_pos, g, solves, next⟩ := substeps k k_lt
      have close' := close.trans (mul_le_mul_of_nonneg_right (part_le k_lt.le) (by linarith))
      have size : ‖Z k‖ ≤ M + 1 := by
        have := norm_le_norm_add_norm_sub' (Z k) s.2
        linarith
      have held (i) := (joints (Z k) size (close'.trans near') i).trans
        (add_le_add_left (holds i) _)
      have found := finds (Z k) (h k) h_pos g size order.unit
        ((each_le k_lt).trans (Δt_le.trans e_le)) (fun i => (held i).trans (by linarith)) solves
      have short' : h k * M₁ ≤ 1 :=
        (mul_le_mul_of_nonneg_right (each_le k_lt) M₁_nonneg).trans short
      have sub := isSubstep_movedBy order solves δ_le d_nonneg short' (by
        refine le_trans ?_ exact
        have := mul_le_mul_of_nonneg_right (each_le k_lt) (sq_nonneg M₁)
        linarith) fun i => (found i).1
      rw [← next] at sub
      have moved := moves (Z k) (Z (k + 1)) (h k) size ((each_le k_lt).trans Δt_le)
        (fun i => (held i).trans (by linarith)) sub
      refine ⟨?_, ?_, fun i q => ?_, fun j j_lt => ?_⟩
      · have split : Z (k + 1) - s.2 = (Z k - s.2) + (h k • slideOf s φ (Z k) +
            (Z (k + 1) - Z k - h k • slideOf s φ (Z k))) := by abel
        rw [split, Finset.sum_range_succ, add_mul]
        refine norm_add_le_of_le close ?_
        rw [mul_add]
        refine norm_add_le_of_le ?_ moved
        rw [norm_smul, Real.norm_of_nonneg h_pos.le]
        exact mul_le_mul_of_nonneg_left (rates (Z k) size) h_pos.le
      · rw [next]
        exact order.movedBy short' fun i => (found i).2
      · rw [next, Finset.sum_range_succ, add_mul, ← add_assoc, ← species i q]
        rfl
      · rcases Nat.lt_succ_iff_lt_or_eq.mp j_lt with earlier | rfl
        exacts [done j earlier, sub]
  obtain ⟨-, order', species, done⟩ := all K le_rfl
  rw [ends] at order' species
  rw [sum_eq] at species
  refine ⟨?_, order', species⟩
  unfold IsAdvanced
  rw [dite_eq_left pushes]
  exact ⟨holds, K, h, Z, fun _ => φ, begins, ends, sum_eq, fun k k_lt =>
    ⟨by rwa [sub_self, norm_zero], done k k_lt⟩⟩

end Whole

/-- Without mechanics a cell stays where it is, and nothing presses it. -/
private theorem rateBy_of_still (still : model.mechanics.enabled = false) (s : Sensed start)
    (φ : Spot start → ℝ³) (i : start.alive) : (∀ j, rateBy s φ (i, .axis j) = 0) ∧
      rateBy s φ (i, .compression) = 0 := by
  have held : model.holds (start.cell i).mark = true := by simp [holds, still]
  refine ⟨fun j => ?_, ?_⟩
  · simp [rateBy, changeOf, turnOf, held]
  · simp [rateBy, changeOf, pressOf, still]

/-- A step of cells that nothing pushes is one of a run. -/
private theorem isAdvanced_of_still (sound : model.isSound) (inRange : InRange limits reach start)
    (still : model.mechanics.enabled = false) {δ : ℝ} {s : Sensed start} {φ : Spot start → ℝ³}
    {d Δt : ℝ} {z' : Number start → ℝ} (step : IsStep δ s φ Δt z') (order : IsInOrder s.2)
    (d_nonneg : 0 ≤ d) (Δt_nonneg : 0 ≤ Δt) :
    IsAdvanced s φ d Δt z' ∧ IsInOrder z' ∧ ∀ i q,
      z' (i, .species q) = s.2 (i, .species q) + Δt * rateBy s φ (i, .species q) := by
  unfold IsStep at step
  rw [dite_eq_right (by simp [still])] at step
  subst step
  have press (i : start.alive) :
      (s.2 + Δt • rateBy s φ : Number start → ℝ) (i, .compression) = 0 := by
    change s.2 (i, .compression) + Δt * rateBy s φ (i, .compression) = 0
    rw [order.unpressed still i, (rateBy_of_still still s φ i).2, mul_zero, add_zero]
  refine ⟨?_, ⟨fun i => ?_, fun i => ?_, fun i => (press i).ge, fun _ => press, fun i sort => ?_⟩,
    fun i q => rfl⟩
  · unfold IsAdvanced
    rw [dite_eq_right (by simp [still]), add_sub_cancel_left, sub_self, norm_zero]
    exact mul_nonneg Δt_nonneg d_nonneg
  · have same : axisOf (s.2 + Δt • rateBy s φ : Number start → ℝ) i = axisOf s.2 i := by
      ext j
      change s.2 (i, .axis j) + Δt * rateBy s φ (i, .axis j) = _
      rw [(rateBy_of_still still s φ i).1 j, mul_zero, add_zero]
      rfl
    rw [same]
    exact order.unit i
  · refine add_nonneg (order.length_nonneg i) (mul_nonneg Δt_nonneg ?_)
    change 0 ≤ growthOf s i * (cellOf s.2 i).rest.L - pressOf s.2 i
    rw [show pressOf s.2 i = 0 by simp [pressOf, still], sub_zero]
    exact mul_nonneg (growthOf_nonneg sound inRange s i) (Rod.L_pos _).le
  · exact add_nonneg (order.waited_nonneg i sort)
      (mul_nonneg Δt_nonneg (hazardOf_nonneg s i sort))

/-- **A short step is one of a run**, for all colonies near a given one whose numbers have a bound,
and it keeps the numbers in order. The solves have to be as exact as the run asks, and the step
shorter than its errors by a factor that is the same for all of them. The amounts of the species go
on at the rates that they have where the step begins. -/
theorem exists_isAdvanced (sound : model.isSound) (inRange : InRange limits reach start) (M : ℝ) :
    ∃ e > 0, ∀ᶠ alike in 𝓝 (Alike.self inRange), ∀ (s : Sensed start) (φ : Spot start → ℝ³)
      (z' : Number start → ℝ) (δ d Δt : ℝ), ‖s‖ ≤ M → ‖φ‖ ≤ M → 0 < Δt → Δt ≤ e * d → d ≤ e →
        0 ≤ δ → δ ≤ d → IsInOrder (start := alike.state) s.2 → (model.mechanics.enabled → ∀ i,
          model.contacts.past (fun j => (alike.state.cell j).mark.who)
            (placeOf (start := alike.state) s.2) i ≤ d) →
          IsStep (start := alike.state) δ s φ Δt z' →
            IsAdvanced (start := alike.state) s φ d Δt z' ∧ IsInOrder (start := alike.state) z' ∧
              ∀ i q, z' (i, .species q) = s.2 (i, .species q) +
                Δt * (rateBy (start := alike.state) s φ : Number start → ℝ) (i, .species q) := by
  by_cases pushes : model.mechanics.enabled
  swap
  · refine ⟨1, one_pos, .of_forall
      fun alike s φ z' δ d Δt _ _ Δt_pos Δt_le _ _ _ order _ step => ?_⟩
    exact isAdvanced_of_still (start := alike.state) sound alike.inRange (by simpa using pushes)
      step order (by linarith) Δt_pos.le
  obtain ⟨e₁, e₁_pos, moves⟩ := eventually_isSubstep_near sound pushes inRange (M + 1) one_pos
  let e : ℝ := min e₁ 1
  have e_pos : 0 < e := by positivity
  obtain ⟨B, rates⟩ := exists_eventually_norm_le (locallyLipschitz_slideOf (limits := limits)
    (reach := reach) (start := start) sound).continuous (Alike.self inRange) (M + 1)
  obtain ⟨ρ, ρ_pos, joints⟩ := eventually_past_near inRange (M + 1) (half_pos e_pos)
  obtain ⟨R, N, within⟩ := exists_nowOf_isWithin sound inRange (M + 1)
  obtain ⟨M₁, M₁_nonneg, finds⟩ := ColonyLaw.exists_solves_le (model.colonyLaw pushes)
    limits.thinnest_pos (isRegular_of_isSound sound limits) model.exists_loadResponse_sub_le
      (fun i : start.alive => (start.cell i).mark.who) R N
  let C : ℝ := (|B| + 1) * (1 + ρ⁻¹) + M₁ + 2 * M₁ ^ 2 + 2 / e
  have C_pos : 0 < C := by positivity
  have fits {d Δt : ℝ} (Δt_pos : 0 < Δt) (Δt_le : Δt ≤ C⁻¹ * d) {c : ℝ} (c_le : c ≤ C) :
      Δt * c ≤ d := by
    have := (mul_le_mul_of_nonneg_left c_le Δt_pos.le).trans
      (mul_le_mul_of_nonneg_right Δt_le C_pos.le)
    rwa [mul_right_comm, inv_mul_cancel₀ C_pos.ne', one_mul] at this
  have B_nonneg := abs_nonneg B
  have parts : 0 ≤ (|B| + 1) * ρ⁻¹ ∧ 0 ≤ 2 * M₁ ^ 2 ∧ 0 ≤ 2 / e := ⟨by positivity, by positivity,
    by positivity⟩
  refine ⟨min C⁻¹ (e / 2), by positivity, ?_⟩
  filter_upwards [moves, rates, joints, within] with alike moves rates joints within
  intro s φ z' δ d Δt s_le φ_le Δt_pos Δt_le d_le δ_nonneg δ_le order holds step
  have d_nonneg := δ_nonneg.trans δ_le
  have Δt_le := Δt_le.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) d_nonneg)
  have d_le := d_le.trans (min_le_right _ _)
  have e_le : e ≤ 1 := min_le_right _ _
  have who_eq : (fun i : start.alive => (start.cell i).mark.who) =
      fun i => (alike.state.cell i).mark.who := (funext alike.who_eq).symm
  rw [who_eq] at finds
  refine isAdvanced_of_bounds (start := alike.state) (pushes := pushes) (M := M) (B := |B|)
    (M₁ := M₁) (ρ := ρ) (e := e) step order ((norm_snd_le s).trans s_le) (holds pushes)
    (fun z z' h z_le h_le past sub => ?_) (fun z z_le => ?_) (fun z z_le close => ?_)
    (fun z h h_pos g z_le unit h_le past solves => ?_) e_le d_nonneg d_le δ_le ?_ M₁_nonneg ?_ ?_
      ?_ ?_
  · exact moves s φ z z' d h (by linarith) (by linarith) z_le d_nonneg
      ((d_le.trans (half_le_self e_pos.le)).trans (min_le_left _ _)) (h_le.trans (min_le_left _ _))
        (fun i => (past i).trans (min_le_left _ _)) sub
  · exact (rates (s, φ, z) (max_le (by linarith) (max_le (by linarith) z_le))).trans (le_abs_self B)
  · exact joints z s.2 z_le (by linarith [norm_snd_le s]) close
  · refine finds (nowOf (start := alike.state) s φ z) rfl (within s φ z (by linarith) (by linarith)
      z_le unit) h_pos h_le δ_nonneg (by linarith) (fun i => ?_) solves
    have places : (nowOf (start := alike.state) s φ z).place = placeOf (start := alike.state) z :=
      funext fun j => place_cellOf (start := alike.state) z j (unit j)
    rw [places]
    exact past i
  · have := fits Δt_pos Δt_le (c := 1) (by simp only [C]; nlinarith)
    linarith
  · exact (fits Δt_pos Δt_le (by simp only [C]; nlinarith)).trans (by linarith)
  · have := fits Δt_pos Δt_le (c := (|B| + 1) * ρ⁻¹) (by simp only [C]; nlinarith)
    rw [← mul_assoc, ← div_eq_mul_inv, div_le_iff₀ ρ_pos] at this
    exact this.trans (mul_le_of_le_one_left ρ_pos.le (by linarith))
  · exact (fits Δt_pos Δt_le (by simp only [C]; nlinarith)).trans (by linarith)
  · have := fits Δt_pos Δt_le (c := 2 * M₁ ^ 2) (by simp only [C]; nlinarith)
    linarith

end MicroSimulator.Model
