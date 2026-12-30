module

public import MicroSimulator.Coupling.Exchange.TestedSolve /- IsTested -/

/-!
# How fast a solved flow is on a grid

How short a step of a signal has to be depends on how fast the flow passes the sides of the sites.
This module bounds the velocities of a tested flow that loses no volume, on a given grid, by one
number for all drags, pushes, and statements of a size of at most `B`,
`Grip.exists_tested_velocity_le`. The bound grows as the grid is refined, which does no harm where a
step may be chosen after the grid.

A flow that loses no volume takes nothing from its own pressure. So what the walls, the gap, and
the cells take of its energy is what the ports and the cells put into it. The one is at least a
share of the squares of the velocities, by the walls between which a clinging fluid lies or by the
gap that resists a slipping one. The other is at most the velocities times the greatest force on a
face.
-/

@[expose] public section

open MeasureTheory Set Matrix

namespace MicroSimulator

variable {σ : Type*} {device : Device σ} {axis : σ → Fin 3} {T : Finset σ}

/-- What takes a share of the squares of some numbers and is fed by a force on each bounds them. -/
private theorem abs_le_of_sum_sq_le {φ : Type*} [Fintype φ] {U f : φ → ℝ} {C F : ℝ}
    (C_nonneg : 0 ≤ C) (F_nonneg : 0 ≤ F) (f_le : ∀ x, U x ≠ 0 → |f x| ≤ F)
    (sum_le : ∑ x, U x ^ 2 ≤ C * ∑ x, U x * f x) (x : φ) :
    |U x| ≤ Fintype.card φ * (C * F) := by
  have S_nonneg : 0 ≤ ∑ x, |U x| := Finset.sum_nonneg fun x _ => abs_nonneg _
  have work : ∑ x, U x * f x ≤ F * ∑ x, |U x| := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    by_cases none : U x = 0
    · simp [none]
    · refine (le_abs_self _).trans ?_
      rw [abs_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right (f_le x none) (abs_nonneg _)
  have cauchy : (∑ x, |U x|) ^ 2 ≤ Fintype.card φ * ∑ x, U x ^ 2 := by
    simpa using sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun x => |U x|)
  have total : ∑ x, |U x| ≤ Fintype.card φ * (C * F) := by
    rcases S_nonneg.eq_or_lt with none | some
    · rw [← none]
      positivity
    · have := mul_le_mul_of_nonneg_left (sum_le.trans (mul_le_mul_of_nonneg_left work C_nonneg))
        (Nat.cast_nonneg (α := ℝ) (Fintype.card φ))
      refine le_of_mul_le_mul_right ?_ some
      calc _ = (∑ x, |U x|) ^ 2 := (sq _).symm
        _ ≤ _ := cauchy.trans this
        _ = _ := by ring
  exact (Finset.single_le_sum (f := fun x => |U x|) (fun x _ => abs_nonneg _)
    (Finset.mem_univ x)).trans total

/-- **The velocities of a tested flow have a bound on each fine grid**, if the flow loses no volume.
The bound serves for all drags, pushes, and statements of a size of at most `B`. -/
theorem Grip.exists_tested_velocity_le [DecidableEq σ] {grip : Grip}
    (suits : grip.Suits device axis)
    (few : {i | (device.port i).Nonempty}.Finite) (closed : ∀ i, IsCompact (device.port i))
    (bounded : Bornology.IsBounded device.Ω)
    (apart : ∀ i k, i ≠ k → Disjoint (device.port i) (device.port k))
    (lies : device.LiesAcross axis)
    (through : ∀ i ∈ T, ∃ V ∈ grip.motions device,
      ∀ k ∈ T, device.entering k V.fst = (Pi.single i 1 : σ → ℝ) k) {H B : ℝ} (H_pos : 0 < H)
    (B_nonneg : 0 ≤ B) :
    ∃ δ₀ > 0, ∀ {g : FluidGrid ℝ}, ∑ a, g.h a ≤ δ₀ → (∀ a, 0 < g.h a) →
      (grip = .clings → ∃ a, g.IsSheltered a ∧ (g.shape.dim a + 1) * g.h a ≤ H) →
        ∃ Y ≥ 0, ∀ {o : ℝ³} {stated asked P : σ → ℝ} {held U : g.shape.Face → ℝ}
          {drag Q : g.shape.Sites → ℝ} {push : Fin 3 → g.shape.Sites → ℝ} {δ : ℝ}, 0 ≤ δ → δ ≤ δ₀ →
            g.IsLaidOver o device axis P held → (∀ t, g.fluid t → drag t ∈ Icc 0 B) →
            (∀ a t, g.fluid t → |push a t| ≤ B) → (∀ i, |stated i| ≤ B) → (∀ i, |asked i| ≤ B) →
            g.IsTested grip o device T stated asked drag push held δ P U Q → g.D *ᵥ U = 0 →
              ∀ x, |U x| ≤ Y := by
  obtain ⟨L, L_ge, δ₀, δ₀_pos, pressures⟩ := grip.exists_tested_pressures_le suits few closed
    bounded apart lies through H_pos B_nonneg
  -- the force on a face
  let F (g : FluidGrid ℝ) : ℝ := 2 * (L + B + 1) * ∑ a, 1 / g.h a + B + L
  have F_nonneg {g : FluidGrid ℝ} (h_pos : ∀ a, 0 < g.h a) : 0 ≤ F g := by
    have : 0 ≤ ∑ a, 1 / g.h a := Finset.sum_nonneg fun a _ => (one_div_pos.mpr (h_pos a)).le
    positivity
  have pushed {g : FluidGrid ℝ} {o : ℝ³} {stated P : σ → ℝ} {held : g.shape.Face → ℝ} {δ s : ℝ}
      (h_pos : ∀ a, 0 < g.h a) (laid : g.IsLaidOver o device axis P held) (δ_le : δ ≤ 1)
      (sum_le : 1 + ∑ i ∈ T, |P i| ≤ L) (stated_le : ∀ i, |stated i| ≤ B)
      (holds : ∀ i ∉ T, |P i - stated i| ≤ δ) {x : g.shape.Face} (carries : g.carries x)
      (s_le : |s| ≤ B) {y : ℝ} (law : |y - (g.force 0 held 0 x + s)| ≤ δ * (1 + ∑ i ∈ T, |P i|)) :
      |y| ≤ F g := by
    have P_le (i : σ) : |P i| ≤ L + B + 1 := by
      by_cases i_mem : i ∈ T
      · have := Finset.single_le_sum (f := fun i => |P i|) (fun i _ => abs_nonneg _) i_mem
        linarith
      · have := abs_sub_abs_le_abs_sub (P i) (stated i)
        linarith [holds i i_mem, stated_le i]
    have side (up : Bool) : |(if up then g.shape.upperSite x.1 x.2
        else g.shape.lowerSite x.1 x.2).elim (held x) (0 : g.shape.Sites → ℝ)| ≤ L + B + 1 := by
      cases there : (if up then g.shape.upperSite x.1 x.2 else g.shape.lowerSite x.1 x.2) with
      | none =>
        obtain ⟨i, same, -⟩ := laid.port x up carries there
        rw [Option.elim_none, same]
        exact P_le i
      | some t =>
        simp only [Option.elim_some, Pi.zero_apply, abs_zero]
        linarith
    have low := side false
    have high := side true
    simp only [Bool.false_eq_true, ↓reduceIte] at low high
    have none : g.meanBeside ((0 : Fin 3 → g.shape.Sites → ℝ) x.1) x = 0 := by
      unfold FluidGrid.meanBeside
      split <;> simp
    have force_le : |g.force 0 held 0 x| ≤ 2 * (L + B + 1) * ∑ a, 1 / g.h a := by
      rw [FluidGrid.force, ite_eq_left carries, none, add_zero, abs_div,
        abs_of_pos (h_pos x.1), div_eq_mul_one_div]
      refine mul_le_mul ((abs_sub _ _).trans (by linarith)) (Finset.single_le_sum
        (f := fun a => 1 / g.h a) (fun a _ => (one_div_pos.mpr (h_pos a)).le) (Finset.mem_univ x.1))
          (one_div_pos.mpr (h_pos x.1)).le (by linarith)
    have S_nonneg : 0 ≤ 1 + ∑ i ∈ T, |P i| :=
      add_nonneg zero_le_one (Finset.sum_nonneg fun i _ => abs_nonneg _)
    have rest : δ * (1 + ∑ i ∈ T, |P i|) ≤ L :=
      (mul_le_of_le_one_left S_nonneg δ_le).trans sum_le
    have one := abs_sub_abs_le_abs_sub y (g.force 0 held 0 x + s)
    have two := abs_add_le (g.force 0 held 0 x) s
    simp only [F]
    linarith
  -- the flow takes nothing from its pressure
  have still {g : FluidGrid ℝ} {U : g.shape.Face → ℝ} (Q : g.shape.Sites → ℝ)
      (kept : g.D *ᵥ U = 0) : ∑ x, U x * (g.G *ᵥ Q) x = 0 := by
    change U ⬝ᵥ g.G *ᵥ Q = 0
    rw [FluidGrid.G, neg_mulVec, mulVec_transpose, dotProduct_neg, dotProduct_comm,
      ← dotProduct_mulVec, kept, dotProduct_zero, neg_zero]
  cases grip with
  | clings =>
    refine ⟨min δ₀ 1, by positivity, fun {g} h_le h_pos sheltered =>
      ⟨Fintype.card g.shape.Face * (H ^ 2 * F g), mul_nonneg (Nat.cast_nonneg _)
        (mul_nonneg (sq_nonneg _) (F_nonneg h_pos)), fun {o stated asked P held U drag Q push δ}
          δ_nonneg δ_le laid drag_mem push_le stated_le asked_le tested kept => ?_⟩⟩
    have sum_le := pressures δ_nonneg (δ_le.trans (min_le_left _ _))
      (h_le.trans (min_le_left _ _)) h_pos laid sheltered drag_mem push_le stated_le asked_le tested
    obtain ⟨a, sheltered, height⟩ := sheltered rfl
    refine abs_le_of_sum_sq_le (f := fun x => (g.A (g.meanBeside drag) *ᵥ U + g.G *ᵥ Q) x)
      (sq_nonneg H) (F_nonneg h_pos) (fun x some => ?_) ?_
    · have carries : g.carries x := by
        by_contra none
        exact some (tested.idle x (by simpa using none))
      exact pushed h_pos laid (δ_le.trans (min_le_right _ _)) sum_le stated_le tested.holds carries
        (abs_le.mpr (g.onFaces_mem (neg_nonpos.mpr B_nonneg) B_nonneg
          (fun t fluid => abs_le.mp (push_le x.1 t fluid)) .clings x)) (tested.balance x carries)
    · have squares := FluidGrid.sum_sq_le sheltered (h_pos a)
        (fun x => (g.onFaces_mem le_rfl B_nonneg drag_mem .clings x).1) tested.idle
      have energy : U ⬝ᵥ g.A (g.meanBeside drag) *ᵥ U =
          ∑ x, U x * (g.A (g.meanBeside drag) *ᵥ U + g.G *ᵥ Q) x := by
        simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, still Q kept, add_zero]
        rfl
      have positive : 0 ≤ ∑ x, U x ^ 2 := Finset.sum_nonneg fun x _ => sq_nonneg _
      have wide : 0 < (g.shape.dim a + 1) * g.h a := by
        have := h_pos a
        positivity
      change ∑ x, U x ^ 2 ≤ H ^ 2 * ∑ x, U x * (g.A (g.meanBeside drag) *ᵥ U + g.G *ᵥ Q) x
      rw [← energy]
      refine squares.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ wide.le height 2) ?_)
      exact nonneg_of_mul_nonneg_right (positive.trans squares) (by positivity)
  | slips gap =>
    obtain ⟨-, -, least, most, least_pos, gap_mem⟩ := suits
    refine ⟨min δ₀ (min 1 (least / 2)), by positivity, fun {g} h_le h_pos sheltered =>
      ⟨Fintype.card g.shape.Face * (4 / least * F g), mul_nonneg (Nat.cast_nonneg _)
        (mul_nonneg (by positivity) (F_nonneg h_pos)), fun {o stated asked P held U drag Q push δ}
          δ_nonneg δ_le laid drag_mem push_le stated_le asked_le tested kept => ?_⟩⟩
    have sum_le := pressures δ_nonneg (δ_le.trans (min_le_left _ _))
      (h_le.trans (min_le_left _ _)) h_pos laid sheltered drag_mem push_le stated_le asked_le tested
    have δ_le_one : δ ≤ 1 := δ_le.trans ((min_le_right _ _).trans (min_le_left _ _))
    have δ_le_half : δ ≤ least / 2 := δ_le.trans ((min_le_right _ _).trans (min_le_right _ _))
    obtain ⟨γ, near, law⟩ := tested.balance
    have rough (t) (fluid : g.fluid t) : least / 2 ≤ (γ + drag) t := by
      obtain ⟨x, x_mem⟩ := closure_nonempty_iff.mp
        ⟨_, FluidGrid.placeIn_mem_closure_tile (o := o) h_pos t 0⟩
      have close := abs_le.mp (near t fluid x x_mem)
      have mem := gap_mem x (laid.inside t fluid x_mem)
      rw [Pi.add_apply]
      linarith [close.1, mem.1, (drag_mem t fluid).1]
    refine abs_le_of_sum_sq_le (f := fun x => g.halvesBeside (γ + drag) x * U x + (g.G *ᵥ Q) x)
      (by positivity) (F_nonneg h_pos) (fun x some => ?_) ?_
    · have carries : g.carries x := by
        by_contra none
        exact some (tested.idle x (by simpa using none))
      exact pushed h_pos laid δ_le_one sum_le stated_le tested.holds carries
        (abs_le.mpr (g.onFaces_mem (neg_nonpos.mpr B_nonneg) B_nonneg
          (fun t fluid => abs_le.mp (push_le x.1 t fluid)) (.slips gap) x)) (law x carries)
    · simp only [mul_add, Finset.sum_add_distrib, still Q kept, add_zero]
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun x _ => ?_
      by_cases carries : g.carries x
      · have half := FluidGrid.half_le_halvesBeside (fun a => one_pos.trans (laid.deep a))
          (laid.clear x carries)
        have side (s : Option g.shape.Sites) : least / 2 * (s.filter g.fluid).elim 0 1 ≤
            (s.filter g.fluid).elim 0 (γ + drag) := by
          cases s with
          | none => simp
          | some t =>
            by_cases fluid : g.fluid t
            · simpa [Option.filter, fluid] using rough t fluid
            · simp [Option.filter, fluid]
        have low := side (g.shape.lowerSite x.1 x.2)
        have high := side (g.shape.upperSite x.1 x.2)
        have resists : least / 4 ≤ g.halvesBeside (γ + drag) x := by
          unfold FluidGrid.halvesBeside at half ⊢
          nlinarith
        have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right resists (sq_nonneg (U x)))
          (by positivity : 0 ≤ 4 / least)
        calc U x ^ 2 = 4 / least * (least / 4 * U x ^ 2) := by field_simp
          _ ≤ _ := this
          _ = _ := by ring
      · simp [tested.idle x (by simpa using carries)]

end MicroSimulator
