module

public import MicroSimulator.Coupling.Corners.SignalError /- IsCarrying -/
public import MicroSimulator.Coupling.Exchange.Lag /- exists_layer_le -/
public import MicroSimulator.Transport.Scheme.Burst /- sum_sq_le_of_ports -/

/-!
# One step at the wrong levels

The level at a port jumps when its schedule does. A run learns of this at the end of a step, so in
one step the levels are off by as much as they jump. The error that this leaves is small by amount
where the grid is fine and the step is short, `FluidGrid.exists_burst_le`: it stays in a layer
around the ports whose width falls with the step.
-/

@[expose] public section

open MeasureTheory Set
open MicroSimulator.Lattice (Direction)

namespace MicroSimulator.FluidGrid

variable {σ : Type*} {device : Device σ}

/-- **A field that is one near the ports** and vanishes a little farther off. -/
private theorem exists_layer (ports : Set ℝ³) {ρ : ℝ} (ρ_pos : 0 < ρ) :
    ∃ χ : ℝ³ → ℝ, (∀ x, χ x ∈ Icc (0 : ℝ) 1) ∧ (∀ x, ∀ y ∈ ports, dist x y ≤ ρ → χ x = 1) ∧
      (∀ x, χ x ≠ 0 → x ∈ Metric.cthickening (2 * ρ) ports) ∧
        ∀ x y, |χ x - χ y| ≤ ρ⁻¹ * dist x y := by
  rcases ports.eq_empty_or_nonempty with rfl | some
  · exact ⟨0, fun _ => ⟨le_rfl, zero_le_one⟩, fun _ _ y_mem => absurd y_mem (notMem_empty _),
      fun _ ne => absurd rfl ne, fun x y => by simpa using by positivity⟩
  refine ⟨fun x => max 0 (min 1 (2 - ρ⁻¹ * Metric.infDist x ports)),
    fun x => ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩, fun x y y_mem near => ?_,
    fun x ne => ?_, fun x y => ?_⟩
  · have : ρ⁻¹ * Metric.infDist x ports ≤ 1 :=
      (mul_le_mul_of_nonneg_left ((Metric.infDist_le_dist_of_mem y_mem).trans near)
        (inv_nonneg.mpr ρ_pos.le)).trans_eq (inv_mul_cancel₀ ρ_pos.ne')
    beta_reduce
    rw [min_eq_left (by linarith), max_eq_right zero_le_one]
  · by_contra outside
    refine ne (max_eq_left ((min_le_right _ _).trans ?_))
    have far : 2 * ρ < Metric.infDist x ports := by
      by_contra near
      exact outside (Metric.mem_cthickening_iff.mpr ((ENNReal.le_ofReal_iff_toReal_le
        (Metric.infEDist_ne_top some) (by positivity)).mpr (not_lt.mp near)))
    have : 2 < ρ⁻¹ * Metric.infDist x ports := by
      rw [inv_mul_eq_div, lt_div_iff₀ ρ_pos]
      exact far
    linarith
  · beta_reduce
    rw [max_comm 0, max_comm 0]
    refine (abs_max_sub_max_le_abs _ _ _).trans ((abs_min_sub_min_le_max _ _ _ _).trans ?_)
    rw [sub_self, abs_zero, sub_sub_sub_cancel_left, ← mul_sub, abs_mul,
      abs_of_nonneg (inv_nonneg.mpr ρ_pos.le), abs_sub_comm, ← Real.dist_eq]
    refine max_le (by positivity) (mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr ρ_pos.le))
    simpa using (Metric.lipschitz_infDist_pt ports).dist_le_mul x y

/-- **What the sides of the sites carry** in the mean square, where the velocities are near the
means of a velocity of at most `A`. -/
theorem sum_sq_sideVelocity_le {g : FluidGrid ℝ} {o : ℝ³} (h_pos : ∀ a, 0 < g.h a)
    (bounded : Bornology.IsBounded device.Ω) (inside : ∀ t, g.fluid t → g.tile o t ⊆ device.Ω)
    {ψ : ℝ³ → ℝ³} {A : ℝ} (ψ_le : ∀ x, ‖ψ x‖ ≤ A) {U : g.shape.Face → ℝ} {Y : ℝ}
    (near : (∏ a, g.h a) * ∑ x, (U x - g.faceMean o (fun a x => ψ x a) x) ^ 2 ≤ Y) :
    (∏ a, g.h a) * ∑ i, ∑ d, g.sideVelocity U i d ^ 2 ≤
      4 * Y + 12 * A ^ 2 * volume.real device.Ω := by
  have V_nonneg : 0 ≤ ∏ a, g.h a := Finset.prod_nonneg fun a _ => (h_pos a).le
  have A_nonneg : 0 ≤ A := (norm_nonneg _).trans (ψ_le 0)
  have mean_le (x) : |g.faceMean o (fun a x => ψ x a) x| ≤ A := by
    unfold faceMean
    split_ifs
    · refine (norm_integral_le_of_norm_le_const (.of_forall fun θ =>
        (PiLp.norm_apply_le _ _).trans (ψ_le _))).trans_eq ?_
      simp
    · simpa using A_nonneg
  have each (i : g.FluidSite) (d : Direction) : g.sideVelocity U i d ^ 2 ≤
      2 * (U (g.sideFace i d) - g.faceMean o (fun a x => ψ x a) (g.sideFace i d)) ^ 2 +
        2 * A ^ 2 := by
    have sign : g.sideVelocity U i d ^ 2 = U (g.sideFace i d) ^ 2 := by
      rcases d with ⟨a, _ | _⟩ <;> simp [sideVelocity, Difference.sign]
    have small := sq_le_sq' (abs_le.mp (mean_le (g.sideFace i d))).1
      (abs_le.mp (mean_le (g.sideFace i d))).2
    rw [sign]
    nlinarith [sq_nonneg (U (g.sideFace i d) -
      2 * g.faceMean o (fun a x => ψ x a) (g.sideFace i d))]
  have sums := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) =>
    Finset.sum_le_sum fun d (_ : d ∈ Finset.univ) => each i d
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at sums
  have faces := sum_sideFace_le (g := g)
    (f := fun x => (U x - g.faceMean o (fun a x => ψ x a) x) ^ 2) fun x => sq_nonneg _
  have count := card_mul_le (o := o) h_pos bounded inside
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_bool] at sums
  have one := mul_le_mul_of_nonneg_left (sums.trans (add_le_add_left
    (mul_le_mul_of_nonneg_left faces zero_le_two) _)) V_nonneg
  have two := mul_le_mul_of_nonneg_left count (by positivity : 0 ≤ 12 * A ^ 2)
  push_cast at one
  linarith

/-- **One step at levels that are off changes the signals little by amount.** The velocities have a
mean square of at most `Y`, and the levels are off by at most `Λ`. The field `c` is what the step
makes of these levels alone. -/
theorem exists_burst_le (bounded : Bornology.IsBounded device.Ω)
    (few : {i | (device.port i).Nonempty}.Finite) (closed : ∀ i, IsCompact (device.port i))
    {α D₁ Λ Y : ℝ} (α_pos : 0 < α) (Λ_nonneg : 0 ≤ Λ) (Y_nonneg : 0 ≤ Y) {ν : ℝ} (ν_pos : 0 < ν) :
    ∃ d₀ > 0, ∀ {g : FluidGrid ℝ} {o : ℝ³}
      {behind : g.FluidSite → Direction → Behind g.FluidSite σ} {𝒟 : ℝ³ → ℝ} {γ Δt : ℝ}
      {grid : TransportGrid g.FluidSite} {D : g.FluidSite → Direction → ℝ} {U : g.shape.Face → ℝ}
      {lam c : g.FluidSite → ℝ} {ℓ : σ → ℝ}, (∀ a, 0 < g.h a) → ∑ a, g.h a ≤ d₀ →
        (∀ t, g.fluid t → g.tile o t ⊆ device.Ω) → g.Backs o device behind → 0 ≤ Δt → Δt ≤ d₀ →
          g.IsCarrying o behind 𝒟 α D₁ γ grid D U lam →
          (∏ a, g.h a) * ∑ i, ∑ d, g.sideVelocity U i d ^ 2 ≤ Y → (∀ p, |ℓ p| ≤ Λ) →
          grid.IsBackwardEuler Δt 0 (fun i => ∑ d, sideFeed (D i) g.h (g.sideVelocity U i) ℓ
            (behind i) d) c → (∏ a, g.h a) * ∑ i, |c i| ≤ ν := by
  classical
  let ports : Set ℝ³ := ⋃ i, device.port i
  set vol := volume.real device.Ω
  have vol_nonneg : 0 ≤ vol := measureReal_nonneg
  -- a thin layer, and then a step that is short for it
  let ε : ℝ := ν ^ 2 / (12 * (Λ ^ 2 + 1) * (vol + 1))
  have ε_pos : 0 < ε := by positivity
  obtain ⟨δ, δ_pos, thin⟩ := exists_layer_le bounded few closed ε_pos
  let ρ : ℝ := δ / 3
  have ρ_pos : 0 < ρ := by positivity
  obtain ⟨χ, χ_mem, χ_one, χ_far, χ_slow⟩ := exists_layer ports ρ_pos
  let K : ℝ := 4 * (12 * |D₁| * ρ⁻¹ ^ 2 * vol + 2 * Y / α)
  have K_nonneg : 0 ≤ K := by positivity
  refine ⟨min (min ρ (1 / 2)) (6 * ε / (K + 1)), by positivity, fun {g o behind 𝒟 γ Δt grid D U
    lam c ℓ} h_pos h_le inside backs Δt_nonneg Δt_le carries pace ℓ_le step => ?_⟩
  have h_small : ∑ a, g.h a ≤ ρ := h_le.trans ((min_le_left _ _).trans (min_le_left _ _))
  set V := ∏ a, g.h a
  have V_nonneg : 0 ≤ V := Finset.prod_nonneg fun a _ => (h_pos a).le
  have count := card_mul_le (o := o) h_pos bounded inside
  let center (i : g.FluidSite) : ℝ³ := g.centerOf o i.1
  have center_mem (i : g.FluidSite) : center i ∈ closure (g.tile o i.1) :=
    placeIn_mem_closure_tile h_pos i.1 _
  have squares := carries.laid.sum_sq_le_of_ports (s := ρ⁻¹) (χ := fun i => χ (center i))
    carries.lam_nonneg α_pos carries.least carries.most carries.conserves Δt_nonneg
    (Δt_le.trans ((min_le_left _ _).trans (min_le_right _ _))) (fun i => χ_mem _)
    (fun i d p there => χ_one _ (g.onFace o (g.sideFace i d) middle)
      (mem_iUnion.mpr ⟨p, backs.port i d p there middle⟩)
      ((dist_le_of_mem_closure_tile h_pos (center_mem i)
        (onFace_sideOf_mem h_pos i.1 d middle)).trans h_small))
    (fun i j d there => (χ_slow _ _).trans (mul_le_mul_of_nonneg_left (by
      have moved : center j = along (center i) d (g.h d.1) := backs.step i j d there middle
      rw [moved, dist_along, abs_of_pos (h_pos d.1)]) (inv_nonneg.mpr ρ_pos.le))) Λ_nonneg ℓ_le step
  -- the layer holds little
  let T : Finset g.FluidSite := Finset.univ.filter fun i => χ (center i) ≠ 0
  have layer : V * ∑ i, χ (center i) ^ 2 ≤ ε := by
    have few_sites := card_mul_le_of_subset h_pos bounded inside
      (A := Metric.cthickening δ ports) T fun i i_mem y y_mem => by
        have near := χ_far _ (Finset.mem_filter.mp i_mem).2
        have close := (dist_le_of_mem_closure_tile h_pos (subset_closure y_mem)
          (center_mem i)).trans h_small
        have := Metric.cthickening_cthickening_subset ρ_pos.le (by positivity : 0 ≤ 2 * ρ) ports
          (Metric.mem_cthickening_of_dist_le y (center i) _ _ near close)
        have same : ρ + 2 * ρ = δ := by simp only [ρ]; ring
        rwa [same] at this
    have sum_le : ∑ i, χ (center i) ^ 2 ≤ T.card := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => χ (center i) ≠ 0)]
      have rest : ∑ i with ¬χ (center i) ≠ 0, χ (center i) ^ 2 = 0 :=
        Finset.sum_eq_zero fun i i_mem => by
          rw [not_ne_iff.mp (Finset.mem_filter.mp i_mem).2]
          simp
      rw [rest, add_zero]
      refine (Finset.sum_le_card_nsmul _ _ 1 fun i _ =>
        pow_le_one₀ (χ_mem _).1 (χ_mem _).2).trans_eq (by simp [T])
    have := mul_le_mul_of_nonneg_left sum_le V_nonneg
    linarith [thin δ δ_pos le_rfl]
  have sides : V * ∑ i, ∑ d, (2 * D₁ * ρ⁻¹ ^ 2 + 2 * g.sideVelocity U i d ^ 2 / α) ≤ K / 4 := by
    simp only [Finset.sum_add_distrib, mul_div_right_comm, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, nsmul_eq_mul]
    have one := mul_le_mul_of_nonneg_left count (by positivity : 0 ≤ 12 * |D₁| * ρ⁻¹ ^ 2)
    have two := mul_le_mul_of_nonneg_left pace (by positivity : 0 ≤ 2 / α)
    have three : 0 ≤ (|D₁| - D₁) * (12 * ρ⁻¹ ^ 2 * (Fintype.card g.FluidSite * V)) :=
      mul_nonneg (sub_nonneg.mpr (le_abs_self _)) (by positivity)
    have four : K / 4 = 12 * |D₁| * ρ⁻¹ ^ 2 * vol + 2 / α * Y := by
      simp only [K]
      ring
    rw [four]
    push_cast
    linarith
  have total : V * ∑ i, c i ^ 2 ≤ ν ^ 2 / (vol + 1) := by
    have short : Δt * K ≤ 6 * ε := by
      have := mul_le_mul_of_nonneg_left (Δt_le.trans (min_le_right _ _))
        (by positivity : 0 ≤ K + 1)
      rw [mul_div_cancel₀ _ (by positivity)] at this
      linarith
    have first := mul_le_mul_of_nonneg_left squares V_nonneg
    have second := mul_le_mul_of_nonneg_left sides (by positivity : 0 ≤ 4 * Δt)
    have third : V * ∑ i, c i ^ 2 ≤ Λ ^ 2 * (12 * ε) := by
      refine first.trans ?_
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg Λ)
    refine third.trans ((mul_le_mul_of_nonneg_right (by linarith : Λ ^ 2 ≤ Λ ^ 2 + 1)
      (by positivity)).trans_eq ?_)
    simp only [ε]
    field_simp
  refine le_of_sq_le_sq ?_ ν_pos.le
  have cauchy := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i => |c i|)
  simp only [sq_abs, Finset.card_univ] at cauchy
  have sum_nonneg : 0 ≤ V * ∑ i, c i ^ 2 :=
    mul_nonneg V_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  calc (V * ∑ i, |c i|) ^ 2 = V ^ 2 * (∑ i, |c i|) ^ 2 := mul_pow _ _ _
    _ ≤ V ^ 2 * (Fintype.card g.FluidSite * ∑ i, c i ^ 2) := by gcongr
    _ = Fintype.card g.FluidSite * V * (V * ∑ i, c i ^ 2) := by ring
    _ ≤ vol * (ν ^ 2 / (vol + 1)) := mul_le_mul count total sum_nonneg vol_nonneg
    _ ≤ ν ^ 2 := by
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]
      nlinarith [sq_nonneg ν]

end MicroSimulator.FluidGrid
