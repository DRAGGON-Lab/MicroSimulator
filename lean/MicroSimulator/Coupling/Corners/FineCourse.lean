module

public import MicroSimulator.Coupling.Corners.CoursePassing /- abs_mean_share_le, IsFineFor -/
public import MicroSimulator.Flow.Stokes.Blend /- IsTestFamily, Blend -/

/-!
# A grid that is fine for a smooth course

A smooth course is made of finitely many fields and fluxes, whose weights have a bound over the time
of a run. One spacing is therefore fine for it at every time, and for every velocity of a family
that shares its bounds, `exists_isFineFor`.
-/

@[expose] public section

open MeasureTheory Set Topology
open scoped ContDiff Gradient RealInnerProductSpace

namespace MicroSimulator.Device.SmoothCourse

variable {σ ι κ : Type*} [Fintype ι] [Fintype κ] {device : Device σ}
  (course : device.SmoothCourse ι κ)

/-- **Blends with bounded shares** change little over one short distance, and have one bound. -/
private theorem exists_steady {ι F : Type*} [Fintype ι] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ι → ℝ³ → F} (smooth : ∀ a, ContDiff ℝ 1 (f a)) (compact : ∀ a, HasCompactSupport (f a))
    {C : ℝ} (C_pos : 0 < C) :
    ∃ M ≥ 0, (∀ θ : ι → ℝ, (∀ a, |θ a| ≤ C) → ∀ x, ‖∑ a, θ a • f a x‖ ≤ M) ∧
      ∀ η > 0, ∃ δ > 0, ∀ θ : ι → ℝ, (∀ a, |θ a| ≤ C) → ∀ x y, dist x y ≤ δ →
        ‖∑ a, θ a • f a x - ∑ a, θ a • f a y‖ ≤ η := by
  choose M M_le using fun a => (compact a).exists_bound_of_continuous (smooth a).continuous
  refine ⟨∑ a, C * |M a|, Finset.sum_nonneg fun a _ => by positivity, fun θ θ_le x => ?_,
    fun η η_pos => ?_⟩
  · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)
    rw [norm_smul]
    exact mul_le_mul (θ_le a) ((M_le a x).trans (le_abs_self _)) (norm_nonneg _) C_pos.le
  · obtain ⟨δ, δ_pos, near⟩ := Blend.exists_norm_sub_le (φ := (0 : ℝ³ → F)) contDiff_const smooth
      .zero compact (div_pos η_pos C_pos)
    refine ⟨δ, δ_pos, fun θ θ_le x y close => ?_⟩
    have shares : ‖fun a => θ a / C‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun a => by
      rw [Real.norm_eq_abs, abs_div, abs_of_pos C_pos]
      exact (div_le_one C_pos).mpr (θ_le a)
    have scaled (x : ℝ³) : ∑ a, θ a • f a x =
        C • MicroSimulator.blend 0 f (fun a => θ a / C) x := by
      rw [Blend.blend_apply, Pi.zero_apply, zero_add, Finset.smul_sum]
      exact Finset.sum_congr rfl fun a _ => by
        rw [smul_smul, mul_div_cancel₀ _ C_pos.ne']
    rw [scaled, scaled, ← smul_sub, norm_smul, Real.norm_of_nonneg C_pos.le]
    exact (mul_le_mul_of_nonneg_left (near _ shares x y close) C_pos.le).trans_eq
      (mul_div_cancel₀ _ C_pos.ne')

omit [Fintype κ] in
/-- The slope of the course is blended of those of its fields. -/
theorem gradient_value (t : ℝ) (x : ℝ³) :
    ∇ (course.value t) x = ∑ a, course.weight a t • ∇ (course.field a) x := by
  have each (a : ι) : HasFDerivAt (fun x => course.weight a t * course.field a x)
      (course.weight a t • fderiv ℝ (course.field a) x) x :=
    (((course.test a).smooth.differentiable (by simp) x).hasFDerivAt).const_mul _
  have whole := HasFDerivAt.fun_sum fun a (_ : a ∈ Finset.univ) => each a
  change (InnerProductSpace.toDual ℝ ℝ³).symm (fderiv ℝ (course.value t) x) = _
  rw [show fderiv ℝ (course.value t) x = _ from whole.fderiv, map_sum]
  exact Finset.sum_congr rfl fun a _ => map_smul _ _ _

omit [Fintype κ] in
/-- **Near a port the course stands at its level**, or at that of the reservoir behind it, within
one distance at all times. -/
theorem exists_eq_level (apart : device.reservoirs.AreApart)
    (few : {i | (device.port i).Nonempty}.Finite) (closed : ∀ i, IsCompact (device.port i)) :
    ∃ ρ > 0, ∀ t p, ∀ x ∈ device.port p, ∀ y, dist y x < ρ →
      course.value t y = portLevel device.reservoirs.behind
        (∑ a, course.weight a t • course.stand a)
          (fun j => course.value t (device.reservoirs.mouth j)) p := by
  obtain ⟨ρ, ρ_pos, near⟩ := exists_near_port few closed
    (Q := fun p y => ∀ a, course.field a y = portLevel device.reservoirs.behind (course.stand a)
      (fun j => course.field a (device.reservoirs.mouth j)) p) fun p x x_mem =>
      Filter.eventually_all.mpr fun a => by
        obtain ⟨ρ, at_port⟩ := (course.test a).at_port
        filter_upwards [(at_port p).filter_mono (nhds_le_nhdsSet x_mem)] with y there
        rw [there, portLevel]
        rcases onto : device.reservoirs.behind p with _ | j
        · rfl
        · exact (eq_at_mouth apart at_port (apart.1 p j onto)).self_of_nhds.symm
  refine ⟨ρ, ρ_pos, fun t p x x_mem y close => ?_⟩
  simp only [value, near p x x_mem y close, portLevel]
  cases device.reservoirs.behind p <;> simp [Finset.sum_apply]

/-- The squares of two vectors that are at most `N` and differ by at most `τ`. -/
private theorem abs_sq_sub_sq_le {F : Type*} [NormedAddCommGroup F] {a b : F} {N τ : ℝ}
    (a_le : ‖a‖ ≤ N) (b_le : ‖b‖ ≤ N) (near : ‖a - b‖ ≤ τ) : |‖a‖ ^ 2 - ‖b‖ ^ 2| ≤ 2 * N * τ := by
  have gap := (abs_norm_sub_norm_le a b).trans near
  have τ_nonneg := (norm_nonneg _).trans near
  rw [sq_sub_sq, abs_mul, abs_of_nonneg (by positivity)]
  exact mul_le_mul (by linarith) gap (abs_nonneg _) (by linarith [norm_nonneg a])

/-- **One spacing is fine for the course at all times**, with every velocity of a family, every
mean flux, and the diffusivity of every time of a run. -/
theorem exists_isFineFor (apart : device.reservoirs.AreApart)
    (bounded : Bornology.IsBounded device.Ω)
    (few : {i | (device.port i).Nonempty}.Finite) (closed : ∀ i, IsCompact (device.port i))
    {T B A : ℝ} (value_le : ∀ t ∈ Icc 0 T, ∀ x, |course.value t x| ≤ B) {Φ : Set (ℝ³ → ℝ³)}
    (family : device.IsTestFamily Φ) (A_nonneg : 0 ≤ A) (pace_le : ∀ ψ ∈ Φ, ∀ x, ‖ψ x‖ ≤ A)
    {𝒟 : ℝ → ℝ³ → ℝ}
    (continuous : ContinuousOn (fun z : ℝ × ℝ³ => 𝒟 z.1 z.2) (Icc 0 T ×ˢ closure device.Ω))
    {τ η : ℝ} (τ_pos : 0 < τ) (η_pos : 0 < η) :
    ∃ δ > 0, ∀ {g : FluidGrid ℝ}, (∀ a, 0 < g.h a) → ∑ a, g.h a ≤ δ → ∀ s ∈ Icc 0 T,
      ∀ t ∈ Icc 0 T, ∀ t₀ t₁, t₀ < t₁ → ∀ ψ ∈ Φ, g.IsFineFor device
        (portLevel device.reservoirs.behind (∑ a, course.weight a t • course.stand a)
          fun j => course.value t (device.reservoirs.mouth j)) (𝒟 s) (course.value t) ψ
            (course.fluxOver t₀ t₁) B A τ η := by
  rcases (Icc 0 T).eq_empty_or_nonempty with none | ⟨t', t'_mem⟩
  · exact ⟨1, one_pos, fun _ _ s s_mem => by simp [none] at s_mem⟩
  have B_nonneg : 0 ≤ B := (abs_nonneg _).trans (value_le t' t'_mem 0)
  obtain ⟨L, lipschitz⟩ := course.lipschitz
  -- the weights have a bound
  obtain ⟨C, C_le⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T)).exists_bound_of_continuousOn
    (continuous_pi fun a => (lipschitz a).continuous).continuousOn
  let C' := max C 1
  have C'_pos : 0 < C' := lt_max_of_lt_right one_pos
  have weight_le {t : ℝ} (t_mem : t ∈ Icc 0 T) (a : ι) : |course.weight a t| ≤ C' :=
    (norm_le_pi_norm (fun a => course.weight a t) a).trans ((C_le t t_mem).trans (le_max_left _ _))
  have smooth (a : ι) : ContDiff ℝ 1 (course.field a) := (course.test a).smooth.of_le (by simp)
  obtain ⟨-, -, -, field_steady⟩ :=
    exists_steady smooth (fun a => (course.test a).compact) C'_pos
  obtain ⟨M₁, M₁_nonneg, slope_le, slope_steady⟩ := exists_steady (f := fun a => ∇ (course.field a))
    (fun a => (contDiff_gradient (course.test a).smooth).of_le (by simp))
    (fun a => ((course.test a).compact.fderiv (𝕜 := ℝ)).comp_left
      (g := (InnerProductSpace.toDual ℝ ℝ³).symm) (map_zero _)) C'_pos
  obtain ⟨M₂, M₂_nonneg, flux_le, flux_steady⟩ := exists_steady (f := course.flux)
    (fun b => (course.testFlux b).smooth.of_le (by simp))
    (fun b => (course.testFlux b).compact) one_pos
  -- so has the diffusivity
  have compact : IsCompact (Icc 0 T ×ˢ closure device.Ω) := isCompact_Icc.prod
    bounded.isCompact_closure
  obtain ⟨D₀, D₀_le⟩ := compact.exists_bound_of_continuousOn continuous
  let N : ℝ := 1 + |D₀| + M₁ + B + A + M₂
  have N_ge : 1 ≤ N := by
    have := abs_nonneg D₀
    simp only [N]
    linarith
  have N_pos : 0 < N := one_pos.trans_le N_ge
  let ν : ℝ := min τ (η / (2 * N ^ 3))
  have ν_pos : 0 < ν := by positivity
  have ν_small : 2 * N ^ 3 * ν ≤ η :=
    (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)).trans_eq
      (mul_div_cancel₀ _ (by positivity))
  obtain ⟨δ₁, δ₁_pos, near₁⟩ := field_steady ν ν_pos
  obtain ⟨δ₂, δ₂_pos, near₂⟩ := slope_steady ν ν_pos
  obtain ⟨δ₃, δ₃_pos, near₃⟩ := flux_steady ν ν_pos
  obtain ⟨δ₄, δ₄_pos, near₄⟩ := family.steady ν ν_pos
  obtain ⟨δ₅, δ₅_pos, near₅⟩ := Metric.uniformContinuousOn_iff_le.mp
    (compact.uniformContinuousOn_of_continuous continuous) ν ν_pos
  obtain ⟨ρ, ρ_pos, stands⟩ := course.exists_eq_level apart few closed
  let δ : ℝ := min (min δ₁ δ₂) (min (min δ₃ δ₄) (min δ₅ (ρ / 2)))
  refine ⟨δ, by positivity, fun {g} h_pos h_le s s_mem t t_mem t₀ t₁ later ψ ψ_mem => ?_⟩
  have le₁ : ∑ a, g.h a ≤ δ₁ := h_le.trans ((min_le_left _ _).trans (min_le_left _ _))
  have le₂ : ∑ a, g.h a ≤ δ₂ := h_le.trans ((min_le_left _ _).trans (min_le_right _ _))
  have le₃ : ∑ a, g.h a ≤ δ₃ :=
    h_le.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
  have le₄ : ∑ a, g.h a ≤ δ₄ :=
    h_le.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
  have le₅ : ∑ a, g.h a ≤ δ₅ :=
    h_le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have le₆ : ∑ a, g.h a < ρ := (h_le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
    (min_le_right _ _)))).trans_lt (half_lt_self ρ_pos)
  have share_le := course.abs_mean_share_le later
  have Q_eq (x : ℝ³) : course.fluxOver t₀ t₁ x =
      ∑ b, ((∫ t in t₀..t₁, course.share b t) / (t₁ - t₀)) • course.flux b x := by
    simp [fluxOver, Finset.sum_apply]
  have value_near (x y : ℝ³) (close : dist x y ≤ ∑ a, g.h a) :
      |course.value t x - course.value t y| ≤ ν :=
    near₁ _ (weight_le t_mem) x y (close.trans le₁)
  have slope_near (x y : ℝ³) (close : dist x y ≤ ∑ a, g.h a) :
      ‖∇ (course.value t) x - ∇ (course.value t) y‖ ≤ ν := by
    rw [gradient_value, gradient_value]
    exact near₂ _ (weight_le t_mem) x y (close.trans le₂)
  have slope_le (x : ℝ³) : ‖∇ (course.value t) x‖ ≤ M₁ := by
    rw [gradient_value]
    exact slope_le _ (weight_le t_mem) x
  have flux_near (x y : ℝ³) (close : dist x y ≤ ∑ a, g.h a) :
      ‖course.fluxOver t₀ t₁ x - course.fluxOver t₀ t₁ y‖ ≤ ν := by
    rw [Q_eq, Q_eq]
    exact near₃ _ share_le x y (close.trans le₃)
  have flux_le (x : ℝ³) : ‖course.fluxOver t₀ t₁ x‖ ≤ M₂ := by
    rw [Q_eq]
    exact flux_le _ share_le x
  have pace_near (x y : ℝ³) (close : dist x y ≤ ∑ a, g.h a) : ‖ψ x - ψ y‖ ≤ ν :=
    near₄ ψ ψ_mem x y (close.trans le₄)
  have spreads {x : ℝ³} (x_mem : x ∈ closure device.Ω) : |𝒟 s x| ≤ |D₀| :=
    (D₀_le (s, x) ⟨s_mem, x_mem⟩).trans (le_abs_self _)
  have spreads_near {x y : ℝ³} (x_mem : x ∈ closure device.Ω) (y_mem : y ∈ closure device.Ω)
      (close : dist x y ≤ ∑ a, g.h a) : |𝒟 s x - 𝒟 s y| ≤ ν := by
    have := near₅ (s, x) ⟨s_mem, x_mem⟩ (s, y) ⟨s_mem, y_mem⟩
      (by simpa [Prod.dist_eq, δ₅_pos.le] using close.trans le₅)
    rwa [Real.dist_eq] at this
  have N_pow : N ≤ N ^ 3 := le_self_pow₀ N_ge (by norm_num)
  refine ⟨η_pos.le, value_le t t_mem, pace_le ψ ψ_mem,
    fun x y close => (value_near x y close).trans (min_le_left _ _), fun x y z y_near z_near => ?_,
    fun x y close => (pace_near x y close).trans (min_le_left _ _),
    fun x y close => (flux_near x y close).trans (min_le_left _ _),
    fun p x x_mem y close => stands t p x x_mem y (close.trans_lt le₆), fun p x x_mem => ?_,
    fun x _ y _ close => ?_, fun x x_mem y y_mem close => ?_⟩
  · have smooth_t : ContDiff ℝ 1 (course.value t) :=
      (course.exists_test_value t).choose.smooth.of_le (by simp)
    have slopes (w : ℝ³) (w_mem : w ∈ Metric.closedBall x (∑ a, g.h a)) :
        ‖fderiv ℝ (course.value t) w - fderiv ℝ (course.value t) x‖ ≤ τ := by
      rw [← (InnerProductSpace.toDual ℝ ℝ³).symm.norm_map, map_sub]
      exact (slope_near w x w_mem).trans (min_le_left _ _)
    have line := Convex.norm_image_sub_le_of_norm_fderiv_le' (𝕜 := ℝ)
      (fun w _ => smooth_t.differentiable one_ne_zero w) slopes (convex_closedBall x _) y_near
        z_near
    rwa [← InnerProductSpace.toDual_symm_apply] at line
  · have flat : course.value t =ᶠ[𝓝 x]
        fun _ => portLevel device.reservoirs.behind (∑ a, course.weight a t • course.stand a)
          (fun j => course.value t (device.reservoirs.mouth j)) p := by
      filter_upwards [Metric.ball_mem_nhds x ρ_pos] with y close
      exact stands t p x x_mem y close
    change (InnerProductSpace.toDual ℝ ℝ³).symm (fderiv ℝ (course.value t) x) = 0
    rw [flat.fderiv_eq]
    simp
  · have M₁_le : M₁ ≤ N := by
      have := abs_nonneg D₀
      simp only [N]
      linarith
    refine (abs_sq_sub_sq_le ((slope_le x).trans M₁_le) ((slope_le y).trans M₁_le)
      (slope_near x y close)).trans (le_trans ?_ ν_small)
    gcongr
  · have D₀_nonneg := abs_nonneg D₀
    have size {x : ℝ³} (x_mem : x ∈ closure device.Ω) :
        ‖FluidGrid.mismatch (𝒟 s) (course.value t) ψ (course.fluxOver t₀ t₁) x‖ ≤ N ^ 2 := by
      have one : ‖𝒟 s x • ∇ (course.value t) x‖ ≤ |D₀| * M₁ := by
        rw [norm_smul]
        exact mul_le_mul (spreads x_mem) (slope_le x) (norm_nonneg _) D₀_nonneg
      have two : ‖course.value t x • ψ x‖ ≤ B * A := by
        rw [norm_smul]
        exact mul_le_mul (value_le t t_mem x) (pace_le ψ ψ_mem x) (norm_nonneg _) B_nonneg
      refine (norm_add_le _ _).trans ((add_le_add ((norm_sub_le _ _).trans (add_le_add one two))
        (flux_le x)).trans ?_)
      simp only [N]
      nlinarith [mul_nonneg D₀_nonneg M₁_nonneg, mul_nonneg B_nonneg A_nonneg,
        mul_nonneg D₀_nonneg B_nonneg, mul_nonneg D₀_nonneg A_nonneg,
        mul_nonneg D₀_nonneg M₂_nonneg, mul_nonneg M₁_nonneg B_nonneg,
        mul_nonneg M₁_nonneg A_nonneg, mul_nonneg M₁_nonneg M₂_nonneg,
        mul_nonneg B_nonneg M₂_nonneg, mul_nonneg A_nonneg M₂_nonneg]
    have change : ‖FluidGrid.mismatch (𝒟 s) (course.value t) ψ (course.fluxOver t₀ t₁) x -
        FluidGrid.mismatch (𝒟 s) (course.value t) ψ (course.fluxOver t₀ t₁) y‖ ≤ N * ν := by
      have split : FluidGrid.mismatch (𝒟 s) (course.value t) ψ (course.fluxOver t₀ t₁) x -
          FluidGrid.mismatch (𝒟 s) (course.value t) ψ (course.fluxOver t₀ t₁) y =
            𝒟 s x • (∇ (course.value t) x - ∇ (course.value t) y) +
              (𝒟 s x - 𝒟 s y) • ∇ (course.value t) y - course.value t x • (ψ x - ψ y) -
                (course.value t x - course.value t y) • ψ y +
                  (course.fluxOver t₀ t₁ x - course.fluxOver t₀ t₁ y) := by
        simp only [FluidGrid.mismatch]
        module
      rw [split]
      have one : ‖𝒟 s x • (∇ (course.value t) x - ∇ (course.value t) y)‖ ≤ |D₀| * ν := by
        rw [norm_smul]
        exact mul_le_mul (spreads x_mem) (slope_near x y close) (norm_nonneg _) D₀_nonneg
      have two : ‖(𝒟 s x - 𝒟 s y) • ∇ (course.value t) y‖ ≤ ν * M₁ := by
        rw [norm_smul]
        exact mul_le_mul (spreads_near x_mem y_mem close) (slope_le y) (norm_nonneg _) ν_pos.le
      have three : ‖course.value t x • (ψ x - ψ y)‖ ≤ B * ν := by
        rw [norm_smul]
        exact mul_le_mul (value_le t t_mem x) (pace_near x y close) (norm_nonneg _) B_nonneg
      have four : ‖(course.value t x - course.value t y) • ψ y‖ ≤ ν * A := by
        rw [norm_smul]
        exact mul_le_mul (value_near x y close) (pace_le ψ ψ_mem y) (norm_nonneg _) ν_pos.le
      refine (norm_add_le _ _).trans ((add_le_add ((norm_sub_le _ _).trans (add_le_add
        ((norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add one two)) three))
          four)) (flux_near x y close)).trans ?_)
      have : 0 ≤ M₂ * ν := by positivity
      simp only [N]
      linarith
    refine (abs_sq_sub_sq_le (size x_mem) (size y_mem) change).trans (le_trans (le_of_eq ?_)
      ν_small)
    ring

end MicroSimulator.Device.SmoothCourse
