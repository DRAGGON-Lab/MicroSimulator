module

public import MicroSimulator.Coupling.Corners.CourseStep /- fluxOver, passesOnto -/

/-!
# A course in the reservoirs

The value of a smooth course at the mouth of a reservoir changes at a bounded rate,
`exists_value_sub_le`. What its mean flux over a step brings into a reservoir is nearly the same on
a grid as in the model, by one constant for all steps, `exists_passes_sub_le`. So both are small in
the squares on a grid that is fine and over steps that are short, `exists_steady_mouths`.
-/

@[expose] public section

open MeasureTheory Set
open MicroSimulator.Lattice (Direction)
open scoped ContDiff Gradient NNReal RealInnerProductSpace

namespace MicroSimulator.Device.SmoothCourse

variable {σ ι κ : Type*} [Fintype ι] [Fintype κ] {device : Device σ}
  (course : device.SmoothCourse ι κ)

omit [Fintype κ] in
/-- **The value of a course changes at a bounded rate**, by one bound for all places. -/
theorem exists_value_sub_le : ∃ L ≥ 0, ∀ t t' x,
    |course.value t x - course.value t' x| ≤ L * |t - t'| := by
  obtain ⟨L, lipschitz⟩ := course.lipschitz
  choose M M_le using fun a => (course.test a).compact.exists_bound_of_continuous
    (course.test a).smooth.continuous
  refine ⟨∑ a, L * |M a|, Finset.sum_nonneg fun a _ => by positivity, fun t t' x => ?_⟩
  simp only [value, ← Finset.sum_sub_distrib, Finset.sum_mul, ← sub_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => ?_)
  have change := (lipschitz a).dist_le_mul t t'
  rw [Real.dist_eq, Real.dist_eq] at change
  rw [abs_mul, mul_right_comm]
  exact mul_le_mul change ((M_le a x).trans (le_abs_self _)) (abs_nonneg _) (by positivity)

omit [Fintype ι] in
/-- The divergence of the mean flux is the mean of the divergences. -/
private theorem div_fluxOver (t₀ t₁ : ℝ) (x : ℝ³) : div (course.fluxOver t₀ t₁) x =
    ∑ b, ((∫ t in t₀..t₁, course.share b t) / (t₁ - t₀)) * div (course.flux b) x := by
  have each (b : κ) :=
    ((course.testFlux b).smooth.differentiable (by simp) x).hasFDerivAt.const_smul
      ((∫ t in t₀..t₁, course.share b t) / (t₁ - t₀))
  have whole : HasFDerivAt (course.fluxOver t₀ t₁) _ x :=
    HasFDerivAt.sum fun b (_ : b ∈ Finset.univ) => each b
  unfold div
  rw [whole.fderiv]
  simp only [sum_apply, smul_apply, PiLp.smul_apply,
    WithLp.ofLp_sum, Finset.sum_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_comm

omit [Fintype ι] [Fintype κ] in
/-- The share of a flux in a step is at most one. -/
theorem abs_mean_share_le {t₀ t₁ : ℝ} (later : t₀ < t₁) (b : κ) :
    |(∫ t in t₀..t₁, course.share b t) / (t₁ - t₀)| ≤ 1 := by
  rw [abs_div, abs_of_pos (sub_pos.mpr later), div_le_one (sub_pos.mpr later)]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (f := course.share b) (C := 1)
    fun t _ => ?_).trans_eq ?_
  · rw [Real.norm_of_nonneg (course.share_mem b t).1]
    exact (course.share_mem b t).2
  · rw [one_mul, abs_of_pos (sub_pos.mpr later)]

omit [Fintype ι] in
/-- **The mean flux passes the reservoirs on a grid** as it does in the model, up to a multiple of
what the sites leave out. -/
theorem exists_passes_sub_le (apart : device.reservoirs.AreApart)
    (bounded : Bornology.IsBounded device.Ω) : ∃ K ≥ 0, ∃ δ > 0,
      ∀ {axis : σ → Fin 3} {g : FluidGrid ℝ} {o : ℝ³} {P : σ → ℝ} {held : g.shape.Face → ℝ}
      {behind : g.FluidSite → Direction → Behind g.FluidSite σ}, g.IsLaidOver o device axis P held →
        (∀ a, 0 < g.h a) → ∑ a, g.h a ≤ δ → g.Backs o device behind →
          (∀ i j d, behind i d = .site j → behind j (d.1, !d.2) = .site i) → ∀ t₀ t₁, t₀ < t₁ →
            ∀ j ∈ device.reservoirs.held, |device.passes j (course.fluxOver t₀ t₁) -
              g.passesOnto device.reservoirs.behind behind
                (g.faceMean o fun a x => course.fluxOver t₀ t₁ x a) j| ≤
                  K * MeasureTheory.volume.real (device.Ω \ g.filled o) := by
  classical
  choose χ test pair near using fun j : device.reservoirs.held => exists_plug apart j.2
  have plug (j) : device.IsPlug j.1 (χ j) := ⟨test j, pair j, near j⟩
  choose M M_le using fun (j : device.reservoirs.held) (b : κ) =>
    ((plug j).isTestFlux (course.testFlux b)).compact_div.exists_bound_of_continuous
      ((plug j).isTestFlux (course.testFlux b)).continuous_div
  obtain ⟨δ, δ_pos, still⟩ := course.exists_isStillBeside_fluxOver
  refine ⟨∑ j, ∑ b, |M j b|, Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    abs_nonneg _, δ, δ_pos, fun {axis g o P held behind} laid h_pos h_le backs back t₀ t₁ later j
      j_mem => ?_⟩
  refine (course.isTestFlux_fluxOver t₀ t₁).abs_passes_sub_le (still g h_le t₀ t₁) bounded laid
    h_pos backs back (plug ⟨j, j_mem⟩) fun x _ => ?_
  let θ (b : κ) : ℝ := (∫ t in t₀..t₁, course.share b t) / (t₁ - t₀)
  let χ' := χ ⟨j, j_mem⟩
  have split : χ' x * div (course.fluxOver t₀ t₁) x + ⟪∇ χ' x, course.fluxOver t₀ t₁ x⟫ =
      ∑ b, θ b * div (fun x => χ' x • course.flux b x) x := by
    have value : course.fluxOver t₀ t₁ x = ∑ b, θ b • course.flux b x := by
      simp [fluxOver, θ, Finset.sum_apply]
    rw [div_fluxOver, value, inner_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [div_smul_field ((test ⟨j, j_mem⟩).smooth.differentiable (by simp) x)
      ((course.testFlux b).smooth.differentiable (by simp) x), inner_smul_right]
    ring
  change |χ' x * _ + ⟪∇ χ' x, _⟫| ≤ _
  rw [split]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (le_trans (Finset.sum_le_sum fun b _ => ?_)
    (Finset.single_le_sum (f := fun j => ∑ b, |M j b|) (fun _ _ => Finset.sum_nonneg fun _ _ =>
      abs_nonneg _) (Finset.mem_univ (⟨j, j_mem⟩ : device.reservoirs.held))))
  rw [abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (course.abs_mean_share_le later b)).trans
    ((M_le ⟨j, j_mem⟩ b x).trans (le_abs_self _))

/-- **The course is steady in the reservoirs** on every grid that leaves out little, and over every
step that is short. -/
theorem exists_steady_mouths (apart : device.reservoirs.AreApart)
    (bounded : Bornology.IsBounded device.Ω) {s : ℝ} (s_pos : 0 < s) :
    ∃ d > 0, ∀ {axis : σ → Fin 3} {g : FluidGrid ℝ} {o : ℝ³} {P : σ → ℝ}
      {held : g.shape.Face → ℝ} {behind : g.FluidSite → Direction → Behind g.FluidSite σ},
      g.IsLaidOver o device axis P held → (∀ a, 0 < g.h a) → ∑ a, g.h a ≤ d →
        g.Backs o device behind →
        (∀ i j d, behind i d = .site j → behind j (d.1, !d.2) = .site i) →
          MeasureTheory.volume.real (device.Ω \ g.filled o) ≤ d → ∀ t₀ t₁, t₀ < t₁ →
            t₁ - t₀ ≤ d → ∑ j ∈ device.reservoirs.held, (device.reservoirs.size j : ℝ) *
              ((device.reservoirs.size j : ℝ)⁻¹ * (device.passes j (course.fluxOver t₀ t₁) -
                g.passesOnto device.reservoirs.behind behind
                  (g.faceMean o fun a x => course.fluxOver t₀ t₁ x a) j)) ^ 2 ≤ s ∧
              ∑ j ∈ device.reservoirs.held, (device.reservoirs.size j : ℝ) *
                (course.value t₁ (device.reservoirs.mouth j) -
                  course.value t₀ (device.reservoirs.mouth j)) ^ 2 ≤ s * (t₁ - t₀) := by
  obtain ⟨L, L_nonneg, steady⟩ := course.exists_value_sub_le
  obtain ⟨K, K_nonneg, δ, δ_pos, passing⟩ := course.exists_passes_sub_le apart bounded
  set sizes := ∑ j ∈ device.reservoirs.held, (device.reservoirs.size j : ℝ)
  set shares := ∑ j ∈ device.reservoirs.held, (device.reservoirs.size j : ℝ)⁻¹
  have sizes_nonneg : 0 ≤ sizes := by positivity
  have shares_nonneg : 0 ≤ shares := by positivity
  refine ⟨min (min (s / (sizes * L ^ 2 + 1)) (min 1 (s / (shares * K ^ 2 + 1)))) δ, by positivity,
    fun {axis g o P held behind} laid h_pos h_le backs back rest_le t₀ t₁ later short => ⟨?_, ?_⟩⟩
  · replace rest_le := rest_le.trans (min_le_left _ _)
    set rest := MeasureTheory.volume.real (device.Ω \ g.filled o)
    have rest_nonneg : 0 ≤ rest := measureReal_nonneg
    have few : shares * (K * rest) ^ 2 ≤ s := by
      have small := rest_le.trans ((min_le_right _ _).trans (min_le_right _ _))
      rw [le_div_iff₀ (by positivity)] at small
      have less := rest_le.trans ((min_le_right _ _).trans (min_le_left _ _))
      have := mul_le_mul_of_nonneg_left less (by positivity : 0 ≤ shares * K ^ 2 * rest)
      linarith
    refine le_trans ?_ few
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun j j_mem => ?_
    have size_pos := NNReal.coe_pos.mpr (device.reservoirs.size_pos j j_mem)
    have squared := pow_le_pow_left₀ (abs_nonneg _)
      (passing laid h_pos (h_le.trans (min_le_right _ _)) backs back _ _ later j j_mem) 2
    rw [sq_abs] at squared
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left squared (inv_nonneg.mpr size_pos.le))
    field_simp
  · have positive := sub_pos.mpr later
    have few : sizes * L ^ 2 * (t₁ - t₀) ≤ s := by
      have := short.trans ((min_le_left _ _).trans (min_le_left _ _))
      rw [le_div_iff₀ (by positivity)] at this
      linarith
    refine le_trans ?_ (mul_le_mul_of_nonneg_right few positive.le)
    rw [show sizes * L ^ 2 * (t₁ - t₀) * (t₁ - t₀) = sizes * (L * (t₁ - t₀)) ^ 2 by ring,
      Finset.sum_mul]
    refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (NNReal.coe_nonneg _)
    have near := steady t₁ t₀ (device.reservoirs.mouth j)
    rw [abs_of_pos positive] at near
    have squared := pow_le_pow_left₀ (abs_nonneg _) near 2
    rwa [sq_abs] at squared

end MicroSimulator.Device.SmoothCourse
