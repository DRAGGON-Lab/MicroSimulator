module

public import MicroSimulator.Coupling.Corners.DrawnIn /- DrawsIn -/

/-!
# Fields with a weak gradient are limits of test fields

The differences of the concentrations of a device are by definition limits of smooth fields that
vanish near the ports. A calculation on a grid yields something else in the limit: a field `e` with
a gradient `g` in the sense of integrals, which is zero in the ports in the same sense,

  `∫ e div Q + ⟪g, Q⟫ = 0`   for each smooth `Q` that vanishes near the walls, `VanishesWeakly`.

A device is *tight* if each such field is a limit of test fields. It is tight if its fluid can be
drawn off the walls, `isTight_of_drawsIn`. Continue the field by nothing, which adds no slope at the
ports, where it is zero. Read a little into the fluid it is off the walls, so it can be smeared
there, and the slope of the smeared field is the smeared slope. Near the ports nothing is read.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal Gradient RealInnerProductSpace

namespace MicroSimulator.Device

variable {σ : Type*} (device : Device σ)

/-- **Test fluxes.** Smooth fields that vanish near the walls, and cross the ports as they like. -/
structure IsTestFlux (Q : ℝ³ → ℝ³) : Prop where
  /-- the field is smooth -/
  smooth : ContDiff ℝ ∞ Q
  /-- it vanishes far away -/
  compact : HasCompactSupport Q
  /-- it vanishes near the walls -/
  sealed : Disjoint (tsupport Q) (closure device.wall)

/-- **A field with the weak gradient `g`** that is weakly zero in the ports. -/
def VanishesWeakly (e : ℝ³ → ℝ) (g : ℝ³ → ℝ³) : Prop :=
  ∀ Q, device.IsTestFlux Q → ∫ x in device.Ω, e x * div Q x + ⟪g x, Q x⟫ = 0

/-- **Tight devices**: each field with a weak gradient that is weakly zero in the ports is a limit
of test fields, with its gradient. The test fields vanish near all ports, whatever reservoirs are
behind them, and they are no larger than the field. -/
def IsTight : Prop :=
  ∀ (e : ℝ³ → ℝ) (g : ℝ³ → ℝ³), MemLp e 2 (MeasureTheory.volume.restrict device.Ω) →
    MemLp g 2 (MeasureTheory.volume.restrict device.Ω) → device.VanishesWeakly e g →
      ∀ κ : ℝ≥0∞, κ ≠ 0 → ∃ φ, device.untied.IsTestSolute 0 φ ∧
        eLpNorm (fun x => φ x - e x) 2 (MeasureTheory.volume.restrict device.Ω) ≤ κ ∧
          eLpNorm (fun x => ∇ φ x - g x) 2 (MeasureTheory.volume.restrict device.Ω) ≤ κ ∧
            ∀ M ≥ 0, (∀ᵐ x ∂MeasureTheory.volume.restrict device.Ω, |e x| ≤ M) → ∀ x, |φ x| ≤ M

variable {device}

/-- The weight about a place off the walls, along one axis, is a test flux. -/
private theorem isTestFlux_source {r η : ℝ} (r_pos : 0 < r) (r_η : 2 * r < η) {z : ℝ³}
    (clear : ∀ w ∈ closure device.wall, η ≤ dist z w) (j : Fin 3) :
    device.IsTestFlux fun y => source r z y • EuclideanSpace.single j (1 : ℝ) where
  smooth := (contDiff_source z).smul contDiff_const
  compact := (hasCompactSupport_source r_pos z).smul_right
  sealed := by
    have within : tsupport (fun y => source r z y • EuclideanSpace.single j (1 : ℝ)) ⊆
        Metric.closedBall z (2 * r) := by
      refine closure_minimal (fun y some => ?_) Metric.isClosed_closedBall
      rw [Metric.mem_closedBall, dist_eq_norm]
      by_contra far
      exact some (by simp [source_eq_zero_of_lt r_pos (not_le.mp far)])
    refine disjoint_left.mpr fun w w_mem w_wall => ?_
    have near := Metric.mem_closedBall'.mp (within w_mem)
    linarith [clear w w_wall]

/-- The size of a field with three components. -/
private theorem eLpNorm_le_three {μ : Measure ℝ³} {f : ℝ³ → ℝ³} (measurable :
    AEStronglyMeasurable f μ) {κ : ℝ≥0∞} (each : ∀ a, eLpNorm (fun x => f x a) 2 μ ≤ κ) :
    eLpNorm f 2 μ ≤ 3 * κ := by
  refine (eLpNorm_mono_real (g := ∑ a, fun x => ‖f x a‖) measurable fun x => ?_).trans ?_
  · rw [Finset.sum_apply, EuclideanSpace.norm_eq, Real.sqrt_le_left (by positivity)]
    simp only [Fin.sum_univ_three]
    nlinarith [norm_nonneg (f x 0), norm_nonneg (f x 1), norm_nonneg (f x 2),
      mul_nonneg (norm_nonneg (f x 0)) (norm_nonneg (f x 1)),
      mul_nonneg (norm_nonneg (f x 0)) (norm_nonneg (f x 2)),
      mul_nonneg (norm_nonneg (f x 1)) (norm_nonneg (f x 2))]
  · refine (eLpNorm_sum_le one_le_two).trans ?_
    refine (Finset.sum_le_sum fun a _ => (eLpNorm_norm _
      ((PiLp.continuous_apply 2 _ a).comp_aestronglyMeasurable measurable)).trans_le
        (each a)).trans_eq ?_
    simp

/-- **A device is tight** if its fluid can be drawn off the walls. -/
theorem isTight_of_drawsIn {μ : ℝ³ → ℝ³} (draws : device.DrawsIn μ)
    (bounded : Bornology.IsBounded device.Ω) (closed : IsClosed (⋃ i, device.port i)) :
    device.IsTight := by
  intro e g e_mem g_mem vanishes κ κ_ne
  have measurable : MeasurableSet device.Ω := device.open_Ω.measurableSet
  let f : ℝ³ → ℝ := device.Ω.indicator e
  let G (j : Fin 3) : ℝ³ → ℝ := device.Ω.indicator fun x => g x j
  have f_mem : MemLp f 2 := (memLp_indicator_iff_restrict measurable.nullMeasurableSet).mpr e_mem
  have g_part (j : Fin 3) : MemLp (fun x => g x j) 2 (MeasureTheory.volume.restrict device.Ω) :=
    (EuclideanSpace.proj j : ℝ³ →L[ℝ] ℝ).comp_memLp' g_mem
  have G_mem (j : Fin 3) : MemLp (G j) 2 :=
    (memLp_indicator_iff_restrict measurable.nullMeasurableSet).mpr (g_part j)
  have f_loc := f_mem.locallyIntegrable one_le_two
  -- it is enough to come within some positive number
  obtain ⟨k, k_pos, k_le⟩ : ∃ k > 0, 6 * ENNReal.ofReal k ≤ κ := by
    obtain ⟨k, k_pos, small⟩ := ENNReal.exists_nnreal_pos_mul_lt (a := 6) (by norm_num) κ_ne
    refine ⟨k, k_pos, ?_⟩
    rw [ENNReal.ofReal_coe_nnreal, mul_comm]
    exact small.le
  have k_ne : ENNReal.ofReal k ≠ 0 := by simpa using k_pos
  obtain ⟨δ₀, δ₀_pos, near₀⟩ := exists_eLpNorm_smear_sub_le f_mem k_ne
  choose δ₁ δ₁_pos near₁ using fun j => exists_eLpNorm_smear_sub_le (G_mem j) k_ne
  obtain ⟨m, m_le⟩ := Finite.exists_min δ₁
  let δ : ℝ := min δ₀ (δ₁ m)
  have δ_pos : 0 < δ := lt_min δ₀_pos (δ₁_pos m)
  have to_δ₁ (j) : δ ≤ δ₁ j := (min_le_right _ _).trans (m_le j)
  obtain ⟨M, M_le⟩ := draws.compact.exists_bound_of_continuous draws.smooth.continuous
  have M_nonneg : 0 ≤ M := (norm_nonneg _).trans (M_le 0)
  obtain ⟨K, K_le⟩ := (draws.compact.fderiv (𝕜 := ℝ)).exists_bound_of_continuous
    (draws.smooth.continuous_fderiv (by simp))
  have K_nonneg : 0 ≤ K := (norm_nonneg _).trans (K_le 0)
  have steep (c a : Fin 3) (x : ℝ³) : |stretch μ c a x| ≤ K := by
    refine (PiLp.norm_apply_le (p := 2) (fderiv ℝ μ x (EuclideanSpace.single a 1)) c).trans ?_
    refine ((fderiv ℝ μ x).le_opNorm _).trans ?_
    simpa using K_le x
  let N : ℝ := k + ∑ j, (eLpNorm (G j) 2).toReal
  have N_pos : 0 < N := by positivity
  have to_N (j : Fin 3) : ENNReal.ofReal k + eLpNorm (G j) 2 ≤ ENNReal.ofReal N := by
    rw [← ENNReal.ofReal_toReal (G_mem j).eLpNorm_ne_top,
      ← ENNReal.ofReal_add k_pos.le ENNReal.toReal_nonneg]
    refine ENNReal.ofReal_le_ofReal (add_le_add le_rfl ?_)
    exact Finset.single_le_sum (f := fun j => (eLpNorm (G j) 2).toReal)
      (fun _ _ => ENNReal.toReal_nonneg) (Finset.mem_univ j)
  obtain ⟨T₁, T₁_pos, enters⟩ := draws.enters
  obtain ⟨T₂, T₂_pos, exits⟩ := draws.exits
  obtain ⟨T₃, T₃_pos, spreads⟩ := exists_nudge_spreads draws.smooth draws.compact
  -- how far the fluid is drawn
  let t : ℝ := min (min T₁ T₂) (min T₃ (min (δ / (M + 1)) (k / (3 * (K + 1) * N))))
  have t_pos : 0 < t := by positivity
  have t_T₁ : t ≤ T₁ := (min_le_left _ _).trans (min_le_left _ _)
  have t_T₂ : t ≤ T₂ := (min_le_left _ _).trans (min_le_right _ _)
  have t_T₃ : t ≤ T₃ := (min_le_right _ _).trans (min_le_left _ _)
  have t_M : t * (M + 1) ≤ δ := (le_div_iff₀ (by positivity)).mp
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have t_K : t * (3 * (K + 1) * N) ≤ k := (le_div_iff₀ (by positivity)).mp
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  let Φ : ℝ³ → ℝ³ := nudge μ t
  have Φ_smooth : ContDiff ℝ ∞ Φ := contDiff_nudge draws.smooth t
  have Φ_diff : Differentiable ℝ Φ := Φ_smooth.differentiable (by simp)
  obtain ⟨injective, spread⟩ := spreads t ⟨t_pos.le, t_T₃⟩
  have moved (x : ℝ³) : ‖Φ x - x‖ ≤ δ := by
    simp only [Φ, nudge, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg t_pos.le]
    nlinarith [M_le x]
  -- the fluid is some way off the walls
  have fluid_compact : IsCompact (Φ '' closure device.Ω) :=
    bounded.isCompact_closure.image Φ_smooth.continuous
  have off : Disjoint (Φ '' closure device.Ω) (closure device.wall) := by
    refine disjoint_left.mpr ?_
    rintro _ ⟨x, x_mem, rfl⟩
    exact enters t ⟨t_pos, t_T₁⟩ x x_mem
  obtain ⟨η₁, η₁_pos, clear₁⟩ := off.exists_thickenings fluid_compact isClosed_closure
  have wall_far {x : ℝ³} (x_mem : x ∈ closure device.Ω) :
      ∀ w ∈ closure device.wall, η₁ ≤ dist (Φ x) w := by
    intro w w_mem
    by_contra near
    exact disjoint_left.mp clear₁
      (Metric.mem_thickening_iff.mpr ⟨Φ x, mem_image_of_mem _ x_mem,
        (dist_comm _ _).trans_lt (not_le.mp near)⟩) (Metric.self_subset_thickening η₁_pos _ w_mem)
  -- the ports are some way out of the device
  have ports_compact : IsCompact (⋃ i, device.port i) :=
    bounded.isCompact_closure.of_isClosed_subset closed
      (iUnion_subset fun i => (device.port_subset i).trans frontier_subset_closure)
  have out : Disjoint (Φ '' ⋃ i, device.port i) (closure device.Ω) := by
    refine disjoint_left.mpr ?_
    rintro _ ⟨x, x_mem, rfl⟩
    obtain ⟨i, x_mem⟩ := mem_iUnion.mp x_mem
    exact exits t ⟨t_pos, t_T₂⟩ i x x_mem
  obtain ⟨η₂, η₂_pos, clear₂⟩ :=
    out.exists_thickenings (ports_compact.image Φ_smooth.continuous) isClosed_closure
  -- the width of the cube
  let r : ℝ := min (δ / 2) (min (η₁ / 4) (η₂ / 4))
  have r_pos : 0 < r := by positivity
  have r_δ : r < δ := (min_le_left _ _).trans_lt (by linarith)
  have r_η₁ : 2 * r < η₁ := by
    have : r ≤ η₁ / 4 := (min_le_right _ _).trans (min_le_left _ _)
    linarith
  have r_η₂ : 2 * r < η₂ := by
    have : r ≤ η₂ / 4 := (min_le_right _ _).trans (min_le_right _ _)
    linarith
  have f_smooth : ContDiff ℝ ∞ (smear r f) := contDiff_smear r_pos f_loc
  let φ (x : ℝ³) : ℝ := smear r f (Φ x)
  have φ_smooth : ContDiff ℝ ∞ φ := f_smooth.comp Φ_smooth
  -- nothing is read far from the device
  have blank {z : ℝ³} (far : ∀ y ∈ device.Ω, 2 * r < dist z y) : smear r f z = 0 := by
    refine integral_eq_zero_of_ae (.of_forall fun y => ?_)
    by_cases y_mem : y ∈ device.Ω
    · have : source r z y = 0 := source_eq_zero_of_lt r_pos (by
        rw [← dist_eq_norm, dist_comm]
        exact far y y_mem)
      simp [this]
    · simp [f, y_mem]
  have test : device.untied.IsTestSolute 0 φ := by
    refine .of_const φ_smooth ?_ fun i => ?_
    · obtain ⟨R, inside⟩ := bounded.subset_ball 0
      refine HasCompactSupport.of_support_subset_isCompact
        (isCompact_closedBall (0 : ℝ³) (R + δ + 2 * r)) fun x some => ?_
      by_contra x_far
      refine some (blank fun y y_mem => ?_)
      have one : R + δ + 2 * r < dist x 0 := by simpa using x_far
      have two : dist y 0 < R := inside y_mem
      have three : dist x (Φ x) ≤ δ := by rw [dist_comm, dist_eq_norm]; exact moved x
      linarith [dist_triangle4 x (Φ x) y 0]
    · refine eventually_nhdsSet_iff_forall.mpr fun x x_mem => ?_
      have near : ∀ᶠ x' in 𝓝 x, dist (Φ x') (Φ x) < η₂ - 2 * r :=
        Φ_smooth.continuous.continuousAt.eventually
          (Metric.ball_mem_nhds (Φ x) (by linarith : 0 < η₂ - 2 * r))
      filter_upwards [near] with x' x'_near
      refine blank fun y y_mem => ?_
      by_contra close
      refine disjoint_left.mp clear₂ (Metric.mem_thickening_iff.mpr
        ⟨Φ x, mem_image_of_mem _ (mem_iUnion.mpr ⟨i, x_mem⟩), ?_⟩)
        (Metric.self_subset_thickening η₂_pos _ (subset_closure y_mem))
      have := dist_triangle_left y (Φ x) (Φ x')
      linarith [not_lt.mp close]
  -- in the fluid, the slope of the smeared field is the smeared slope
  have smeared {x : ℝ³} (x_mem : x ∈ closure device.Ω) (j : Fin 3) :
      fderiv ℝ (smear r f) (Φ x) (EuclideanSpace.single j 1) = smear r (G j) (Φ x) := by
    have law := vanishes _ (isTestFlux_source r_pos r_η₁ (wall_far x_mem) j)
    have slope (y : ℝ³) : div (fun y => source r (Φ x) y • EuclideanSpace.single j (1 : ℝ)) y =
        fderiv ℝ (source r (Φ x)) y (EuclideanSpace.single j 1) := by
      have whole := ((contDiff_source (r := r) (Φ x)).differentiable (by simp) y).hasFDerivAt
        |>.smul_const (EuclideanSpace.single j (1 : ℝ))
      simp [div, whole.fderiv, PiLp.single_apply]
    have first : IntegrableOn (fun y => e y * fderiv ℝ (source r (Φ x)) y
        (EuclideanSpace.single j 1)) device.Ω := by
      have bump : MemLp (fun y => fderiv ℝ (source r (Φ x)) y (EuclideanSpace.single j 1)) 2
          (MeasureTheory.volume.restrict device.Ω) :=
        (((contDiff_source (r := r) (Φ x)).continuous_fderiv (by simp)).clm_apply
          continuous_const).memLp_of_hasCompactSupport
            ((hasCompactSupport_source r_pos (Φ x)).fderiv_apply (𝕜 := ℝ) _)
      exact e_mem.integrable_mul bump
    have second : IntegrableOn (fun y => g y j * source r (Φ x) y) device.Ω :=
      (g_part j).integrable_mul (q := 2) ((contDiff_source (r := r)
        (Φ x)).continuous.memLp_of_hasCompactSupport (hasCompactSupport_source r_pos (Φ x)))
    have cut (u w : ℝ³ → ℝ) : ∫ y, device.Ω.indicator u y * w y = ∫ y in device.Ω, u y * w y := by
      rw [← integral_indicator measurable]
      exact integral_congr_ae (.of_forall fun y => by
        by_cases y_mem : y ∈ device.Ω <;> simp [y_mem])
    have same : (fun y => e y *
        div (fun y => source r (Φ x) y • EuclideanSpace.single j (1 : ℝ)) y +
        ⟪g y, source r (Φ x) y • EuclideanSpace.single j (1 : ℝ)⟫) = fun y =>
          e y * fderiv ℝ (source r (Φ x)) y (EuclideanSpace.single j 1) +
            g y j * source r (Φ x) y := by
      funext y
      rw [slope, inner_smul_right, EuclideanSpace.inner_single_right]
      simp [mul_comm]
    rw [same, integral_add first second] at law
    rw [fderiv_smear r_pos f_loc, smear, cut, cut]
    linarith
  have partial_eq {x : ℝ³} (x_mem : x ∈ device.Ω) (a : Fin 3) : ∇ φ x a - g x a =
      (smear r (G a) (Φ x) - G a x) + ∑ j, t * stretch μ j a x * smear r (G j) (Φ x) := by
    have chain : HasFDerivAt φ ((fderiv ℝ (smear r f) (Φ x)).comp (fderiv ℝ Φ x)) x :=
      (f_smooth.differentiable (by simp) (Φ x)).hasFDerivAt.comp x (Φ_diff x).hasFDerivAt
    have split : fderiv ℝ Φ x (EuclideanSpace.single a 1) =
        ∑ j, stretch Φ j a x • EuclideanSpace.single j (1 : ℝ) := by
      ext i
      fin_cases i <;> simp [stretch, Fin.sum_univ_three]
    have value : ∇ φ x a = fderiv ℝ φ x (EuclideanSpace.single a 1) := by
      rw [gradient, ← InnerProductSpace.toDual_symm_apply (𝕜 := ℝ),
        EuclideanSpace.inner_single_right]
      simp
    rw [value, chain.fderiv, ContinuousLinearMap.comp_apply, split, map_sum]
    simp only [map_smul, smul_eq_mul, smeared (subset_closure x_mem)]
    have here : G a x = g x a := indicator_of_mem x_mem _
    have each (j : Fin 3) : stretch Φ j a x * smear r (G j) (Φ x) =
        (if j = a then smear r (G j) (Φ x) else 0) +
          t * stretch μ j a x * smear r (G j) (Φ x) := by
      rw [stretch_nudge draws.smooth]
      split_ifs <;> ring
    simp only [each, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true, here]
    ring
  have near_f := near₀ r ⟨r_pos, r_δ.trans_le (min_le_left _ _)⟩ Φ Φ_diff injective spread
    fun x => (moved x).trans (min_le_left _ _)
  have near_G (j) := near₁ j r ⟨r_pos, r_δ.trans_le (to_δ₁ j)⟩ Φ Φ_diff injective spread
    fun x => (moved x).trans (to_δ₁ j)
  have fine (j) : AEStronglyMeasurable (fun x => smear r (G j) (Φ x)) :=
    ((contDiff_smear r_pos ((G_mem j).locallyIntegrable one_le_two)).continuous.comp
      Φ_smooth.continuous).aestronglyMeasurable
  have size_G (j) : eLpNorm (fun x => smear r (G j) (Φ x)) 2 ≤ ENNReal.ofReal N := by
    have split : (fun x => smear r (G j) (Φ x)) =
        (fun x => smear r (G j) (Φ x) - G j x) + G j := by
      funext x
      simp
    rw [split]
    exact (eLpNorm_add_le one_le_two).trans ((add_le_add (near_G j) le_rfl).trans (to_N j))
  refine ⟨φ, test, ?_, ?_, fun M M_nonneg e_le x => ?_⟩
  rotate_left 2
  · -- a mean is no larger than what it is of
    have f_le : ∀ᵐ y, |f y| ≤ M := by
      filter_upwards [(ae_restrict_iff' measurable).mp e_le] with y y_le
      by_cases y_mem : y ∈ device.Ω
      · simpa [f, y_mem] using y_le y_mem
      · simpa [f, y_mem] using M_nonneg
    have weight := (contDiff_source (r := r) (Φ x)).continuous.integrable_of_hasCompactSupport
      (μ := MeasureTheory.volume) (hasCompactSupport_source r_pos (Φ x))
    change ‖∫ y, f y * source r (Φ x) y‖ ≤ M
    refine (norm_integral_le_of_norm_le (weight.const_mul M) ?_).trans_eq ?_
    · filter_upwards [f_le] with y y_le
      rw [norm_mul, Real.norm_of_nonneg (source_nonneg r_pos _ _)]
      exact mul_le_mul_of_nonneg_right y_le (source_nonneg r_pos _ _)
    · rw [integral_const_mul, integral_source r_pos, mul_one]
  · refine le_trans (le_of_eq_of_le ?_ (eLpNorm_restrict_le _ 2 _ device.Ω)) (near_f.trans ?_)
    · refine eLpNorm_congr_ae ?_
      filter_upwards [ae_restrict_mem measurable] with x x_mem
      simp [φ, f, x_mem]
    · refine le_trans ?_ k_le
      exact le_mul_of_one_le_left' (by norm_num)
  · have whole : AEStronglyMeasurable (fun x => ∇ φ x - g x)
        (MeasureTheory.volume.restrict device.Ω) :=
      (contDiff_gradient φ_smooth).continuous.aestronglyMeasurable.sub g_mem.aestronglyMeasurable
    refine (eLpNorm_le_three whole (κ := 2 * ENNReal.ofReal k) fun a => ?_).trans (by
      rw [← mul_assoc]
      norm_num
      exact k_le)
    have same : (fun x => (∇ φ x - g x) a) =ᵐ[MeasureTheory.volume.restrict device.Ω]
        (fun x => smear r (G a) (Φ x) - G a x) +
          ∑ j, fun x => t * stretch μ j a x * smear r (G j) (Φ x) := by
      filter_upwards [ae_restrict_mem measurable] with x x_mem
      simp only [PiLp.sub_apply, partial_eq x_mem, Pi.add_apply, Finset.sum_apply]
    have rough (j) : Continuous (stretch μ j a) := (contDiff_stretch draws.smooth j a).continuous
    have term (j : Fin 3) : eLpNorm (fun x => t * stretch μ j a x * smear r (G j) (Φ x)) 2 ≤
        ENNReal.ofReal (k / 3) := by
      have bound : eLpNorm (fun x => t * stretch μ j a x * smear r (G j) (Φ x)) 2 ≤
          ENNReal.ofReal (t * K) * eLpNorm (fun x => smear r (G j) (Φ x)) 2 := by
        refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul
          ((continuous_const.mul (rough j)).aestronglyMeasurable.mul (fine j))
            (.of_forall fun x => ?_) 2
        change ‖t * stretch μ j a x * smear r (G j) (Φ x)‖ ≤ _
        rw [norm_mul, norm_mul, Real.norm_of_nonneg t_pos.le]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (steep j a x) t_pos.le)
          (norm_nonneg _)
      refine bound.trans ((mul_le_mul_right (size_G j) _).trans ?_)
      rw [← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have : 0 ≤ t * N := by positivity
      nlinarith
    rw [eLpNorm_congr_ae same]
    refine (eLpNorm_restrict_le _ 2 _ device.Ω).trans ((eLpNorm_add_le one_le_two).trans ?_)
    rw [two_mul]
    refine add_le_add (near_G a) ((eLpNorm_sum_le one_le_two).trans
        ((Finset.sum_le_sum fun j _ => term j).trans_eq ?_))
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    push_cast
    ring

end MicroSimulator.Device
