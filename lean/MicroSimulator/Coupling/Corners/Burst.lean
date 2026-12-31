module

public import MicroSimulator.Coupling.Corners.SignalError /- IsCarrying -/
public import MicroSimulator.Coupling.Exchange.Lag /- exists_layer_le -/
public import MicroSimulator.Transport.Scheme.Burst /- sum_sq_le_of_ports -/

/-!
# One step at the wrong levels

The level at a port jumps when its schedule does. A run learns of this at the end of a step, so in
one step the levels are off by as much as they jump. The error that this leaves is small by amount
where the grid is fine and the step is short, `FluidGrid.exists_burst_le`: it stays in a layer
around the ports whose width falls with the step. The ports onto reservoirs lie farther off, so
little of it gets into these.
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

/-- The mean of a velocity over a face is no greater than the velocity. -/
private theorem abs_faceMean_le {g : FluidGrid ℝ} {o : ℝ³} {ψ : ℝ³ → ℝ³} {A : ℝ}
    (ψ_le : ∀ x, ‖ψ x‖ ≤ A) (x : g.shape.Face) : |g.faceMean o (fun a x => ψ x a) x| ≤ A := by
  unfold faceMean
  split_ifs
  · refine (norm_integral_le_of_norm_le_const (.of_forall fun θ =>
      (PiLp.norm_apply_le _ _).trans (ψ_le _))).trans_eq ?_
    simp
  · simpa using (norm_nonneg _).trans (ψ_le 0)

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
  have mean_le := abs_faceMean_le (g := g) (o := o) ψ_le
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

/-- **What the sides carry where the flow is fast** on the scale of the grid is no more, in the mean
square, than what the velocities are off by. This is for a flux `F` that vanishes elsewhere, and
that is there no more than what the velocities carry of a concentration `M`. -/
theorem sum_sq_slight_le {g : FluidGrid ℝ} {o : ℝ³} (h_pos : ∀ a, 0 < g.h a)
    {ψ : ℝ³ → ℝ³} {A : ℝ} (ψ_le : ∀ x, ‖ψ x‖ ≤ A) (fine : ∑ a, g.h a ≤ 1 / (4 * A ^ 2 + 1))
    {U : g.shape.Face → ℝ} {F : g.FluidSite → Direction → ℝ} {M Y : ℝ}
    (slight : ∀ i d, F i d = 0 ∨ 1 ≤ g.sideVelocity U i d ^ 2 * g.h d.1 ∧
      |F i d| ≤ M * |g.sideVelocity U i d|)
    (near : (∏ a, g.h a) * ∑ x, (U x - g.faceMean o (fun a x => ψ x a) x) ^ 2 ≤ Y) :
    (∏ a, g.h a) * ∑ i, ∑ d, F i d ^ 2 ≤ 8 * M ^ 2 * Y := by
  have V_nonneg : 0 ≤ ∏ a, g.h a := Finset.prod_nonneg fun a _ => (h_pos a).le
  have A_nonneg : 0 ≤ A := (norm_nonneg _).trans (ψ_le 0)
  have each (i : g.FluidSite) (d : Direction) : F i d ^ 2 ≤ 4 * M ^ 2 *
      (U (g.sideFace i d) - g.faceMean o (fun a x => ψ x a) (g.sideFace i d)) ^ 2 := by
    rcases slight i d with none | ⟨fast, le⟩
    · rw [none, zero_pow two_ne_zero]
      positivity
    have sign : |g.sideVelocity U i d| = |U (g.sideFace i d)| := by
      rcases d with ⟨a, _ | _⟩ <;> simp [sideVelocity, Difference.sign]
    rw [← sq_abs (g.sideVelocity U i d), sign] at fast
    rw [sign] at le
    set u := U (g.sideFace i d)
    set m := g.faceMean o (fun a x => ψ x a) (g.sideFace i d)
    have m_le : |m| ≤ A := abs_faceMean_le ψ_le _
    -- the velocity is at least twice the mean
    have twice : 2 * A ≤ |u| := by
      refine abs_le_of_sq_le_sq' ?_ (abs_nonneg u) |>.2
      refine le_of_mul_le_mul_right ?_ (h_pos d.1)
      have side := mul_le_mul_of_nonneg_left ((Finset.single_le_sum (fun a _ => (h_pos a).le)
        (Finset.mem_univ d.1)).trans fine) (by positivity : 0 ≤ 4 * A ^ 2 + 1)
      rw [mul_one_div_cancel (by positivity)] at side
      linarith [h_pos d.1]
    have most : |u| ≤ 2 * |u - m| := by linarith [abs_sub_abs_le_abs_sub u m]
    calc F i d ^ 2 = |F i d| ^ 2 := (sq_abs _).symm
      _ ≤ (M * |u|) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) le 2
      _ = M ^ 2 * |u| ^ 2 := by ring
      _ ≤ M ^ 2 * (2 * |u - m|) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) most 2) (sq_nonneg M)
      _ = 4 * M ^ 2 * (u - m) ^ 2 := by rw [mul_pow, sq_abs]; ring
  have sums := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) =>
    Finset.sum_le_sum fun d (_ : d ∈ Finset.univ) => each i d
  simp only [← Finset.mul_sum] at sums
  have faces := sum_sideFace_le (g := g)
    (f := fun x => (U x - g.faceMean o (fun a x => ψ x a) x) ^ 2) fun x => sq_nonneg _
  have one := mul_le_mul_of_nonneg_left (sums.trans
    (mul_le_mul_of_nonneg_left faces (by positivity : 0 ≤ 4 * M ^ 2))) V_nonneg
  have two := mul_le_mul_of_nonneg_left near (by positivity : 0 ≤ 8 * M ^ 2)
  linarith

/-- What the sites give to the reservoirs, by the squares of the concentrations beside them. -/
private theorem sum_tanks_le {ι : Type*} [Fintype ι] {onto : σ → Option ℕ}
    {behind : ι → Direction → Behind ι σ} {held : Finset ℕ}
    (onto_mem : ∀ p j, onto p = some j → j ∈ held) {size kept : ℕ → ℝ} {V C₀ Δt : ℝ}
    {D w : ι → Direction → ℝ} {h : Fin 3 → ℝ}
    (spared : IsSpared onto behind held size V C₀ D h w Δt kept) (V_nonneg : 0 ≤ V)
    (Δt_nonneg : 0 ≤ Δt) (Δt_le : Δt ≤ 1) (C₀_nonneg : 0 ≤ C₀) (D_nonneg : ∀ i d, 0 ≤ D i d)
    (h_pos : ∀ a, 0 < h a) (c : ι → ℝ) :
    (∑ j ∈ held, size j * |kept j * (0 - Δt * takenFrom onto behind size V D h w c 0 j)|) ^ 2 ≤
      (∑ j ∈ held, size j) * (1 + C₀) *
        (V * (Δt * ∑ i, (∑ d, IsLaid.tankLoss onto (D i) h (w i) (behind i) d) * c i ^ 2)) := by
  let outward (t : ι × Direction) : ℝ := D t.1 t.2 / h t.2.1 ^ 2 + max (w t.1 t.2) 0 / h t.2.1
  have outward_nonneg (t) : 0 ≤ outward t := by
    have := D_nonneg t.1 t.2
    have := h_pos t.2.1
    positivity
  have squares : ∑ i, (∑ d, IsLaid.tankLoss onto (D i) h (w i) (behind i) d) * c i ^ 2 =
      ∑ j ∈ held, ∑ t ∈ sidesOnto onto behind j, outward t * c t.1 ^ 2 := by
    rw [sum_sidesOnto onto_mem fun t _ => outward t * c t.1 ^ 2]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun d _ => ?_
    unfold IsLaid.tankLoss ofReservoir
    rcases behind i d with k | p | _
    · simp
    · rcases opens : onto p with _ | j <;> simp [opens, outward]
    · simp
  have loses (j) (j_mem : j ∈ held) :
      Δt * (V * ∑ t ∈ sidesOnto onto behind j, outward t) ≤ size j * (1 + C₀) := by
    have size_pos := spared.size_pos j j_mem
    have gap : V * ∑ t ∈ sidesOnto onto behind j, outward t - V * ∑ t ∈ sidesOnto onto behind j,
        (D t.1 t.2 / h t.2.1 ^ 2 + max (-w t.1 t.2) 0 / h t.2.1) ≤ C₀ * size j := by
      refine le_trans (le_of_eq ?_) ((le_abs_self _).trans (spared.drawn j j_mem))
      rw [← mul_sub, ← Finset.sum_sub_distrib]
      refine congrArg _ (Finset.sum_congr rfl fun t _ => ?_)
      have := max_zero_sub_max_neg_zero_eq_self (w t.1 t.2)
      simp only [outward]
      linear_combination this / h t.2.1
    have := mul_le_mul_of_nonneg_left gap Δt_nonneg
    have := mul_le_mul_of_nonneg_right Δt_le (mul_nonneg C₀_nonneg size_pos.le)
    have := spared.takes j j_mem
    linarith
  have each (j) (j_mem : j ∈ held) :
      size j * |kept j * (0 - Δt * takenFrom onto behind size V D h w c 0 j)| ≤
        ∑ t ∈ sidesOnto onto behind j, Δt * V * outward t * |c t.1| := by
    have size_pos := spared.size_pos j j_mem
    obtain ⟨kept_nonneg, kept_le⟩ := spared.kept_mem j j_mem
    have same : size j * (0 - Δt * takenFrom onto behind size V D h w c 0 j) =
        ∑ t ∈ sidesOnto onto behind j, Δt * V * outward t * c t.1 := by
      simp only [takenFrom, sideRate, outward, Pi.zero_apply, Finset.mul_sum, Finset.sum_div,
        zero_sub, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun t _ => ?_
      field_simp
      ring
    rw [abs_mul, abs_of_nonneg kept_nonneg]
    refine (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (abs_nonneg _) kept_le)
      size_pos.le).trans ?_
    rw [← abs_of_pos size_pos, ← abs_mul, same]
    refine (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun t _ => ?_)
    rw [abs_mul, abs_of_nonneg (mul_nonneg (mul_nonneg Δt_nonneg V_nonneg) (outward_nonneg t))]
  have own (j) (j_mem : j ∈ held) :
      (∑ t ∈ sidesOnto onto behind j, Δt * V * outward t * |c t.1|) ^ 2 ≤
        size j * (1 + C₀) * ∑ t ∈ sidesOnto onto behind j, Δt * V * (outward t * c t.1 ^ 2) := by
    have weight_nonneg (t) : 0 ≤ Δt * V * outward t :=
      mul_nonneg (mul_nonneg Δt_nonneg V_nonneg) (outward_nonneg t)
    refine (Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul (sidesOnto onto behind j)
      (f := fun t => Δt * V * outward t) (g := fun t => Δt * V * (outward t * c t.1 ^ 2))
        (fun t _ => weight_nonneg t) (fun t _ => ?_) fun t _ => ?_).trans ?_
    · have := mul_nonneg (weight_nonneg t) (sq_nonneg (c t.1))
      linarith
    · rw [mul_pow, sq_abs]
      exact le_of_eq (by ring)
    · refine mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun t _ => ?_)
      · rw [← Finset.mul_sum, mul_assoc]
        exact loses j j_mem
      · have := mul_nonneg (weight_nonneg t) (sq_nonneg (c t.1))
        linarith
  have sums_nonneg (j) (_ : j ∈ held) :
      0 ≤ ∑ t ∈ sidesOnto onto behind j, Δt * V * (outward t * c t.1 ^ 2) :=
    Finset.sum_nonneg fun t _ => mul_nonneg (mul_nonneg Δt_nonneg V_nonneg)
      (mul_nonneg (outward_nonneg t) (sq_nonneg _))
  refine (pow_le_pow_left₀ (Finset.sum_nonneg fun j j_mem => mul_nonneg
    (spared.size_pos j j_mem).le (abs_nonneg _)) (Finset.sum_le_sum each) 2).trans ?_
  refine (Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul held
    (f := fun j => size j * (1 + C₀)) (g := fun j => ∑ t ∈ sidesOnto onto behind j,
      Δt * V * (outward t * c t.1 ^ 2)) (fun j j_mem => mul_nonneg
        (spared.size_pos j j_mem).le (by linarith)) sums_nonneg own).trans_eq ?_
  rw [← Finset.sum_mul, squares]
  simp only [← Finset.mul_sum]
  ring

/-- **One step at levels that are off changes the signals little by amount**, at the sites and in
the reservoirs. The velocities have a mean square of at most `Y`, and the levels that are stated
are off by at most `Λ`. The field `c` is what the step makes of these levels alone. -/
theorem exists_burst_le (bounded : Bornology.IsBounded device.Ω)
    (apart : device.reservoirs.AreApart) (few : {i | (device.port i).Nonempty}.Finite)
    (closed : ∀ i, IsCompact (device.port i)) {α D₁ C₀ Λ Y : ℝ} (α_pos : 0 < α)
    (C₀_nonneg : 0 ≤ C₀) (Λ_nonneg : 0 ≤ Λ) (Y_nonneg : 0 ≤ Y) {ν : ℝ} (ν_pos : 0 < ν) :
    ∃ d₀ > 0, ∀ {g : FluidGrid ℝ} {o : ℝ³}
      {behind : g.FluidSite → Direction → Behind g.FluidSite σ} {𝒟 : ℝ³ → ℝ} {γ Δt : ℝ}
      {grid : TransportGrid g.FluidSite} {D : g.FluidSite → Direction → ℝ} {U : g.shape.Face → ℝ}
      {lam c : g.FluidSite → ℝ} {ℓ : σ → ℝ} {kept : ℕ → ℝ}, (∀ a, 0 < g.h a) →
        ∑ a, g.h a ≤ d₀ → (∀ t, g.fluid t → g.tile o t ⊆ device.Ω) → g.Backs o device behind →
          0 ≤ Δt → Δt ≤ d₀ → g.IsCarrying o behind 𝒟 α D₁ γ grid D U lam →
          IsSpared device.reservoirs.behind behind device.reservoirs.held
            (fun j => device.reservoirs.size j) (∏ a, g.h a) C₀ D g.h (g.sideVelocity U) Δt kept →
          (∏ a, g.h a) * ∑ i, ∑ d, g.sideVelocity U i d ^ 2 ≤ Y →
          (∀ p, device.reservoirs.behind p = none → |ℓ p| ≤ Λ) →
          grid.IsBackwardEuler Δt 0 (fun i => ∑ d, sideFeed (D i) g.h (g.sideVelocity U i)
            (portLevel device.reservoirs.behind ℓ 0) (behind i) d) c →
          g.amount device c (fun j => kept j * (0 - Δt * takenFrom device.reservoirs.behind behind
            (fun j => device.reservoirs.size j) (∏ a, g.h a) D g.h (g.sideVelocity U) c 0 j)) ≤
              ν := by
  classical
  let stated : Set ℝ³ := ⋃ i ∈ {i | device.reservoirs.behind i = none}, device.port i
  let ports : Set ℝ³ := ⋃ i, device.port i
  have stated_subset : stated ⊆ ports := iUnion₂_subset fun i _ => subset_iUnion device.port i
  set vol := volume.real device.Ω
  have vol_nonneg : 0 ≤ vol := measureReal_nonneg
  let S : ℝ := ∑ j ∈ device.reservoirs.held, (device.reservoirs.size j : ℝ)
  have S_nonneg : 0 ≤ S := by positivity
  let Q : ℝ := vol + 1 + S * (1 + C₀)
  have Q_pos : 0 < Q := by positivity
  -- a thin layer, and then a step that is short for it
  let ε : ℝ := ν ^ 2 / (60 * (Λ ^ 2 + 1) * Q)
  have ε_pos : 0 < ε := by positivity
  obtain ⟨δ, δ_pos, thin⟩ := exists_layer_le bounded few closed ε_pos
  obtain ⟨_, -, _, -, ρ₀, ρ₀_pos, plugs⟩ := Device.exists_isPlug apart few closed
  let ρ : ℝ := min (δ / 3) (ρ₀ / 3)
  have ρ_pos : 0 < ρ := by positivity
  have ρ_le : 3 * ρ ≤ δ := by linarith [min_le_left (δ / 3) (ρ₀ / 3)]
  have ρ_le' : 3 * ρ ≤ ρ₀ := by linarith [min_le_right (δ / 3) (ρ₀ / 3)]
  obtain ⟨χ, χ_mem, χ_one, χ_far, χ_slow⟩ := exists_layer stated ρ_pos
  let K : ℝ := 4 * (12 * |D₁| * ρ⁻¹ ^ 2 * vol + 2 * Y / α)
  have K_nonneg : 0 ≤ K := by positivity
  refine ⟨min (min ρ (1 / 2)) (6 * ε / (K + 1)), by positivity, fun {g o behind 𝒟 γ Δt grid D U
    lam c ℓ kept} h_pos h_le inside backs Δt_nonneg Δt_le carries spared pace ℓ_le step => ?_⟩
  have h_small : ∑ a, g.h a ≤ ρ := h_le.trans ((min_le_left _ _).trans (min_le_left _ _))
  have Δt_half : Δt ≤ 1 / 2 := Δt_le.trans ((min_le_left _ _).trans (min_le_right _ _))
  set V := ∏ a, g.h a
  have V_nonneg : 0 ≤ V := Finset.prod_nonneg fun a _ => (h_pos a).le
  have count := card_mul_le (o := o) h_pos bounded inside
  let center (i : g.FluidSite) : ℝ³ := g.centerOf o i.1
  have center_mem (i : g.FluidSite) : center i ∈ closure (g.tile o i.1) :=
    placeIn_mem_closure_tile h_pos i.1 _
  have beside (i d p) (there : behind i d = .port p) :
      g.onFace o (g.sideFace i d) middle ∈ device.port p ∧
        dist (center i) (g.onFace o (g.sideFace i d) middle) ≤ ρ :=
    ⟨backs.port i d p there middle, (dist_le_of_mem_closure_tile h_pos (center_mem i)
      (onFace_sideOf_mem h_pos i.1 d middle)).trans h_small⟩
  have squares := carries.laid.sum_sq_le_of_ports (s := ρ⁻¹) (χ := fun i => χ (center i))
    (onto := device.reservoirs.behind)
    carries.lam_nonneg α_pos carries.least carries.most carries.conserves Δt_nonneg
    Δt_half (fun i => χ_mem _)
    (fun i d p there none => χ_one _ _ (mem_iUnion₂.mpr ⟨p, none, (beside i d p there).1⟩)
      (beside i d p there).2)
    (fun i d p there some => by
      -- one place is not near the ports of a reservoir and near another port
      obtain ⟨j, opens⟩ := Option.ne_none_iff_exists'.mp some
      obtain ⟨χ', -, -, -, -, stands⟩ := plugs j (apart.1 p j opens)
      obtain ⟨here, close⟩ := beside i d p there
      by_contra ne
      have near := Metric.cthickening_subset_thickening' (by positivity : 0 < 3 * ρ)
        (by linarith : 2 * ρ < 3 * ρ) stated (χ_far _ ne)
      obtain ⟨y, y_mem, y_near⟩ := Metric.mem_thickening_iff.mp near
      obtain ⟨p', none, y_mem⟩ := mem_iUnion₂.mp y_mem
      have one := stands p _ here (center i) (by linarith)
      have zero := stands p' y y_mem (center i) (by linarith)
      rw [opens, ite_eq_left rfl] at one
      rw [show device.reservoirs.behind p' = Option.none from none] at zero
      simp [one] at zero)
    (fun i j d there => (χ_slow _ _).trans (mul_le_mul_of_nonneg_left (by
      have moved : center j = along (center i) d (g.h d.1) := backs.step i j d there middle
      rw [moved, dist_along, abs_of_pos (h_pos d.1)]) (inv_nonneg.mpr ρ_pos.le))) Λ_nonneg
    (fun p none => by simpa [portLevel, none] using ℓ_le p none)
    (fun p some => by
      obtain ⟨j, opens⟩ := Option.ne_none_iff_exists'.mp some
      simp [portLevel, opens]) step
  -- the layer holds little
  let T : Finset g.FluidSite := Finset.univ.filter fun i => χ (center i) ≠ 0
  have layer : V * ∑ i, χ (center i) ^ 2 ≤ ε := by
    have few_sites := card_mul_le_of_subset h_pos bounded inside
      (A := Metric.cthickening δ ports) T fun i i_mem y y_mem => by
        have near := Metric.cthickening_subset_of_subset _ stated_subset
          (χ_far _ (Finset.mem_filter.mp i_mem).2)
        have close := (dist_le_of_mem_closure_tile h_pos (subset_closure y_mem)
          (center_mem i)).trans h_small
        exact Metric.cthickening_mono (by linarith : ρ + 2 * ρ ≤ δ) _
          (Metric.cthickening_cthickening_subset ρ_pos.le (by positivity : 0 ≤ 2 * ρ) ports
            (Metric.mem_cthickening_of_dist_le y (center i) _ _ near close))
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
  set X := ∑ i, c i ^ 2
  set R := Δt * ∑ i, (∑ d, IsLaid.tankLoss device.reservoirs.behind (D i) g.h
    (g.sideVelocity U i) (behind i) d) * c i ^ 2
  have total : V * (X + R) ≤ ν ^ 2 / (4 * Q) := by
    have short : Δt * K ≤ 6 * ε := by
      have := mul_le_mul_of_nonneg_left (Δt_le.trans (min_le_right _ _))
        (by positivity : 0 ≤ K + 1)
      rw [mul_div_cancel₀ _ (by positivity)] at this
      linarith
    have first := mul_le_mul_of_nonneg_left squares V_nonneg
    have second := mul_le_mul_of_nonneg_left sides (by positivity : 0 ≤ 5 * Δt)
    have third : V * (X + R) ≤ Λ ^ 2 * (15 * ε) := by
      refine first.trans ?_
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg Λ)
    refine third.trans ((mul_le_mul_of_nonneg_right (by linarith : Λ ^ 2 ≤ Λ ^ 2 + 1)
      (by positivity)).trans_eq ?_)
    simp only [ε]
    field_simp
    norm_num
  have X_nonneg : 0 ≤ V * X :=
    mul_nonneg V_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have R_nonneg : 0 ≤ V * R := by
    refine mul_nonneg V_nonneg (mul_nonneg Δt_nonneg (Finset.sum_nonneg fun i _ =>
      mul_nonneg (Finset.sum_nonneg fun d _ => ?_) (sq_nonneg _)))
    have := carries.laid.D_nonneg i d
    have := h_pos d.1
    unfold IsLaid.tankLoss ofReservoir
    rcases behind i d with j | p | _
    · exact le_rfl
    · rcases opens : device.reservoirs.behind p with _ | j <;> simp only [opens, Option.elim_none,
        Option.elim_some, le_refl]
      positivity
    · exact le_rfl
  rw [mul_add] at total
  have share {x y z : ℝ} (z_nonneg : 0 ≤ z) (z_le : z ≤ Q) (y_nonneg : 0 ≤ y)
      (y_le : y ≤ ν ^ 2 / (4 * Q)) (x_sq : x ^ 2 ≤ z * y) : x ≤ ν / 2 := by
    refine le_of_sq_le_sq (x_sq.trans ((mul_le_mul z_le y_le y_nonneg Q_pos.le).trans_eq ?_))
      (by positivity)
    field_simp
    norm_num
  have fluid : V * ∑ i, |c i| ≤ ν / 2 := by
    refine share vol_nonneg (by simp only [Q]; nlinarith [mul_nonneg S_nonneg C₀_nonneg]) X_nonneg
      (by linarith) ?_
    have cauchy := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i => |c i|)
    simp only [sq_abs, Finset.card_univ] at cauchy
    calc (V * ∑ i, |c i|) ^ 2 = V ^ 2 * (∑ i, |c i|) ^ 2 := mul_pow _ _ _
      _ ≤ V ^ 2 * (Fintype.card g.FluidSite * X) := by gcongr
      _ = Fintype.card g.FluidSite * V * (V * X) := by ring
      _ ≤ vol * (V * X) := mul_le_mul_of_nonneg_right count X_nonneg
  have tanks := share (mul_nonneg S_nonneg (by linarith : 0 ≤ 1 + C₀))
    (by simp only [Q]; linarith) R_nonneg (by linarith) (sum_tanks_le apart.1 spared V_nonneg
      Δt_nonneg (by linarith) C₀_nonneg carries.laid.D_nonneg h_pos c)
  unfold amount
  linarith

end MicroSimulator.FluidGrid
