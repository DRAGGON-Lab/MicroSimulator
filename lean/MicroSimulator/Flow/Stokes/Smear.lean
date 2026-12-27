module

public import Mathlib.Analysis.Calculus.ContDiff.Convolution /- smoothness of a convolution -/
public import Mathlib.MeasureTheory.Function.ContinuousMapDense /- continuous fields are dense -/
public import Mathlib.MeasureTheory.Function.Jacobian /- change of variables -/
public import Mathlib.MeasureTheory.Integral.MeanInequalities /- the Cauchy-Schwarz inequality -/
public import MicroSimulator.Flow.Stokes.Tube /- source, pulse -/

/-!
# Smearing a field

A field that is only square-integrable becomes smooth if each of its values is smeared over a small
cube, `smear`. This module proves what is needed of that to find smooth motions near a given one.

* The smeared field is smooth, `contDiff_smear`, and its slope at a place is the integral of the
  field against the slope of a smooth weight about that place, `fderiv_smear`. So what integrals
  against smooth weights tell of a field holds of the smeared field at every place.
* The smeared field, read at places that are a little displaced, is near the field in the mean
  square, `exists_eLpNorm_smear_sub_le`. The displacement lets a field that is nothing outside of a
  device be drawn away from the walls.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal NNReal

namespace MicroSimulator

variable {r : ℝ}

/-! ### The weight of a cube -/

/-- A rise never falls. -/
theorem pulse_nonneg (r_pos : 0 < r) (t : ℝ) : 0 ≤ pulse r t := by
  refine Monotone.deriv_nonneg fun a b le => ?_
  exact Real.smoothTransition.monotone (by gcongr)

/-- **A pulse is the same on both sides.** -/
theorem pulse_neg (t : ℝ) : pulse r (-t) = pulse r t := by
  have turned (s : ℝ) : rise r (-s) = 1 - rise r s := by
    have split : (-s / r + 1) / 2 = 1 - (s / r + 1) / 2 := by ring
    unfold rise Real.smoothTransition
    have share {a b : ℝ} (some : a + b ≠ 0) : b / (b + a) = 1 - a / (a + b) := by
      rw [add_comm b a]
      field_simp
      ring
    rw [split, sub_sub_cancel]
    exact share (Real.smoothTransition.pos_denom _).ne'
  have first : HasDerivAt (fun s => rise r (-s)) (-pulse r (-t)) t := by
    have whole := (hasDerivAt_rise (r := r) (-t)).comp t (hasDerivAt_neg t)
    rwa [mul_neg_one] at whole
  have second : HasDerivAt (fun s => rise r (-s)) (-pulse r t) t := by
    rw [funext turned]
    simpa using (hasDerivAt_rise (r := r) t).const_sub 1
  exact neg_injective (first.unique second)

/-- A source is not negative. -/
theorem source_nonneg (r_pos : 0 < r) (p x : ℝ³) : 0 ≤ source r p x :=
  Finset.prod_nonneg fun _ _ => pulse_nonneg r_pos _

/-- **A source is as strong at a second place as one there is at the first.** -/
theorem source_comm (p x : ℝ³) : source r p x = source r x p :=
  Finset.prod_congr rfl fun i _ => by rw [← pulse_neg, neg_sub]

/-- It vanishes farther away than its cube reaches. -/
theorem source_eq_zero_of_lt (r_pos : 0 < r) {p x : ℝ³} (far : 2 * r < ‖x - p‖) :
    source r p x = 0 := by
  refine source_eq_zero r_pos fun near => far.not_ge ?_
  have each (i : Fin 3) : (x i - p i) ^ 2 ≤ r ^ 2 := by
    have := near i
    rw [min_self, max_self] at this
    exact sq_le_sq' (by linarith) (by linarith)
  rw [EuclideanSpace.norm_eq, Real.sqrt_le_left (by positivity)]
  simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs, Fin.sum_univ_three]
  nlinarith [each 0, each 1, each 2]

/-- It has a compact support. -/
theorem hasCompactSupport_source (r_pos : 0 < r) (p : ℝ³) : HasCompactSupport (source r p) :=
  .of_support_subset_isCompact (isCompact_sleeve r p p) fun _ some => by
    by_contra outside
    exact some (source_eq_zero r_pos outside)

/-! ### The smeared field -/

/-- **A field smeared** over cubes of the half width `r`. -/
noncomputable def smear (r : ℝ) (f : ℝ³ → ℝ) (z : ℝ³) : ℝ := ∫ y, f y * source r z y

/-- The weight depends on the distance alone. -/
private theorem source_eq_sub (z y : ℝ³) : source r z y = source r 0 (z - y) := by
  rw [source_comm]
  simp [source]

/-- It is a convolution. -/
theorem smear_eq_convolution (f : ℝ³ → ℝ) :
    smear r f = convolution f (source r 0) (ContinuousLinearMap.mul ℝ ℝ) volume := by
  funext z
  refine integral_congr_ae (.of_forall fun y => ?_)
  exact congrArg (f y * ·) (source_eq_sub z y)

/-- **It is smooth.** -/
theorem contDiff_smear (r_pos : 0 < r) {f : ℝ³ → ℝ} (integrable : LocallyIntegrable f) :
    ContDiff ℝ ∞ (smear r f) := by
  rw [smear_eq_convolution]
  exact (hasCompactSupport_source r_pos 0).contDiff_convolution_right _ integrable
    (contDiff_source 0)

/-- **Its slope** is the integral of the field against the slope of the weight. -/
theorem fderiv_smear (r_pos : 0 < r) {f : ℝ³ → ℝ} (integrable : LocallyIntegrable f)
    (z v : ℝ³) : fderiv ℝ (smear r f) z v = -∫ y, f y * fderiv ℝ (source r z) y v := by
  have slope := (hasCompactSupport_source r_pos 0).hasFDerivAt_convolution_right
    (ContinuousLinearMap.mul ℝ ℝ) integrable ((contDiff_source (r := r) 0).of_le (by simp)) z
  have exists_at := (hasCompactSupport_source r_pos 0).fderiv (𝕜 := ℝ)
    |>.convolutionExists_right ((ContinuousLinearMap.mul ℝ ℝ).precompR ℝ³) integrable
      ((contDiff_source (r := r) 0).continuous_fderiv (by simp)) z
  rw [smear_eq_convolution, slope.fderiv, ← integral_neg]
  refine (ContinuousLinearMap.integral_apply exists_at v).trans
    (integral_congr_ae (.of_forall fun y => ?_))
  have turned : HasFDerivAt (source r z) (-fderiv ℝ (source r 0) (z - y)) y := by
    have whole := (((contDiff_source (r := r) 0).differentiable (by simp) (z - y)).hasFDerivAt).comp
      y ((hasFDerivAt_id y).const_sub z)
    rw [funext (source_eq_sub (r := r) z)]
    refine whole.congr_fderiv ?_
    ext v
    simp
  change f y * fderiv ℝ (source r 0) (z - y) v = -(f y * fderiv ℝ (source r z) y v)
  rw [turned.fderiv, neg_apply, mul_neg, neg_neg]

/-- A field and a weight have a finite product. -/
theorem integrable_mul_source (r_pos : 0 < r) {f : ℝ³ → ℝ} (integrable : LocallyIntegrable f)
    (z : ℝ³) : Integrable fun y => f y * source r z y := by
  have whole := integrable.integrable_smul_left_of_hasCompactSupport
    (contDiff_source (r := r) z).continuous (hasCompactSupport_source r_pos z)
  exact whole.congr (.of_forall fun y => mul_comm _ _)

/-- Differences are smeared as the two fields are. -/
theorem smear_sub (r_pos : 0 < r) {f g : ℝ³ → ℝ} (f_integrable : LocallyIntegrable f)
    (g_integrable : LocallyIntegrable g) (z : ℝ³) :
    smear r (f - g) z = smear r f z - smear r g z := by
  rw [smear, smear, smear, ← integral_sub (integrable_mul_source r_pos f_integrable z)
    (integrable_mul_source r_pos g_integrable z)]
  exact integral_congr_ae (.of_forall fun y => sub_mul _ _ _)

/-! ### A smeared field is near the field -/

/-- A weight adds up to one. -/
private theorem lintegral_source (r_pos : 0 < r) (z : ℝ³) :
    ∫⁻ y, ENNReal.ofReal (source r z y) = 1 := by
  have integrable : Integrable (source r z) :=
    (contDiff_source z).continuous.integrable_of_hasCompactSupport
      (hasCompactSupport_source r_pos z)
  rw [← ofReal_integral_eq_lintegral_ofReal integrable (.of_forall (source_nonneg r_pos z)),
    integral_source r_pos, ENNReal.ofReal_one]

/-- The square of the size of a field is its energy. -/
private theorem eLpNorm_two_sq {μ : Measure ℝ³} {f : ℝ³ → ℝ}
    (measurable : AEStronglyMeasurable f μ) : eLpNorm f 2 μ ^ 2 = ∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ := by
  have whole := eLpNorm_nnreal_pow_eq_lintegral (p := 2) two_ne_zero measurable
  have two : ((2 : ℝ≥0) : ℝ) = (2 : ℕ) := by norm_num
  rw [two] at whole
  simp only [ENNReal.rpow_natCast] at whole
  exact_mod_cast whole

/-- **The square of a mean** is at most the mean of the squares. -/
private theorem enorm_smear_sq_le (r_pos : 0 < r) {f : ℝ³ → ℝ}
    (measurable : AEStronglyMeasurable f) (z : ℝ³) :
    ‖smear r f z‖ₑ ^ 2 ≤ ∫⁻ y, ‖f y‖ₑ ^ 2 * ENNReal.ofReal (source r z y) := by
  have weight : Measurable fun y => ENNReal.ofReal (source r z y) :=
    (contDiff_source z).continuous.measurable.ennreal_ofReal
  let μ := (volume : Measure ℝ³).withDensity fun y => ENNReal.ofReal (source r z y)
  have below : μ ≪ volume := withDensity_absolutelyContinuous _ _
  have one : IsProbabilityMeasure μ :=
    ⟨by rw [withDensity_apply _ .univ, Measure.restrict_univ, lintegral_source r_pos]⟩
  have means := eLpNorm_le_eLpNorm_of_exponent_le (μ := μ) (f := f) (one_le_two : (1 : ℝ≥0∞) ≤ 2)
  have first : ‖smear r f z‖ₑ ≤ eLpNorm f 1 μ := by
    rw [eLpNorm_one_eq_lintegral_enorm (measurable.mono_ac below),
      lintegral_withDensity_eq_lintegral_mul₀ weight.aemeasurable measurable.enorm]
    refine (enorm_integral_le_lintegral_enorm _).trans (lintegral_mono fun y => ?_)
    rw [enorm_mul, mul_comm, Real.enorm_of_nonneg (source_nonneg r_pos z y)]
    rfl
  have second : eLpNorm f 2 μ ^ 2 = ∫⁻ y, ‖f y‖ₑ ^ 2 * ENNReal.ofReal (source r z y) := by
    rw [eLpNorm_two_sq (measurable.mono_ac below),
      lintegral_withDensity_eq_lintegral_mul₀ weight.aemeasurable
        (measurable.enorm.pow_const 2)]
    exact lintegral_congr fun y => mul_comm (ENNReal.ofReal (source r z y)) _
  exact (pow_le_pow_left' (first.trans means) 2).trans_eq second

/-- **Smearing a field and reading it at displaced places** does not raise its energy much, if the
places do not crowd together. -/
private theorem lintegral_smear_comp_le (r_pos : 0 < r) {f : ℝ³ → ℝ}
    (measurable : AEStronglyMeasurable f) {Φ : ℝ³ → ℝ³} (smooth : Differentiable ℝ Φ)
    (injective : Function.Injective Φ) (spread : ∀ x, 1 / 8 ≤ |(fderiv ℝ Φ x).det|) :
    ∫⁻ x, ‖smear r f (Φ x)‖ₑ ^ 2 ≤ 8 * ∫⁻ y, ‖f y‖ₑ ^ 2 := by
  have weight : Continuous fun p : ℝ³ × ℝ³ => source r (Φ p.1) p.2 := by
    unfold source
    refine continuous_finsetProd _ fun i _ => contDiff_pulse.continuous.comp ?_
    exact ((PiLp.continuous_apply 2 _ i).comp continuous_snd).sub
      ((PiLp.continuous_apply 2 _ i).comp (smooth.continuous.comp continuous_fst))
  refine (lintegral_mono fun x => enorm_smear_sq_le r_pos measurable (Φ x)).trans ?_
  rw [lintegral_lintegral_swap ((measurable.comp_snd.enorm.pow_const 2).mul
    weight.measurable.ennreal_ofReal.aemeasurable), ← lintegral_const_mul'' _
      (measurable.enorm.pow_const 2)]
  refine lintegral_mono fun y => ?_
  rw [lintegral_const_mul _ (show Measurable fun x => ENNReal.ofReal (source r (Φ x) y) from
    (weight.comp (.prodMk_left y)).measurable.ennreal_ofReal), mul_comm]
  refine mul_le_mul_left ?_ _
  -- the places take up at least an eighth of the room that they come from
  have change := lintegral_image_eq_lintegral_abs_det_fderiv_mul volume MeasurableSet.univ
    (fun x _ => (smooth x).hasFDerivAt.hasFDerivWithinAt) injective.injOn
    fun z => ENNReal.ofReal (source r z y)
  have whole : ∫⁻ z in Φ '' univ, ENNReal.ofReal (source r z y) ≤ 1 := by
    refine (setLIntegral_le_lintegral _ _).trans_eq ?_
    simp only [source_comm _ y]
    exact lintegral_source r_pos y
  rw [change, setLIntegral_univ] at whole
  calc ∫⁻ x, ENNReal.ofReal (source r (Φ x) y)
      ≤ ∫⁻ x, 8 * (ENNReal.ofReal |(fderiv ℝ Φ x).det| * ENNReal.ofReal (source r (Φ x) y)) := by
        refine lintegral_mono fun x => ?_
        rw [← mul_assoc]
        refine le_mul_of_one_le_left' ?_
        rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num), ENNReal.one_le_ofReal]
        linarith [spread x]
    _ ≤ 8 := by
        rw [lintegral_const_mul' _ _ (by norm_num)]
        exact (mul_le_mul_right whole _).trans_eq (mul_one _)

/-- **A smeared field is near the field** in the mean square, also where it is read at places that
are a little displaced. -/
theorem exists_eLpNorm_smear_sub_le {f : ℝ³ → ℝ} (mem : MemLp f 2) {κ : ℝ≥0∞} (κ_pos : κ ≠ 0) :
    ∃ δ > 0, ∀ r ∈ Ioo 0 δ, ∀ Φ : ℝ³ → ℝ³, Differentiable ℝ Φ → Function.Injective Φ →
      (∀ x, 1 / 8 ≤ |(fderiv ℝ Φ x).det|) → (∀ x, ‖Φ x - x‖ ≤ δ) →
        eLpNorm (fun x => smear r f (Φ x) - f x) 2 ≤ κ := by
  have part_pos : κ / 5 ≠ 0 := by simp [κ_pos]
  obtain ⟨g, compact, near, continuous, g_mem⟩ :=
    mem.exists_hasCompactSupport_eLpNorm_sub_le (by norm_num) part_pos
  -- the continuous field changes little over a small distance, and only near its support
  let K := Metric.cthickening 1 (tsupport g)
  have K_compact : IsCompact K := compact.cthickening
  obtain ⟨η, η_pos, small⟩ : ∃ η : ℝ≥0, 0 < η ∧ volume K ^ (1 / 2 : ℝ) * η ≤ κ / 5 := by
    obtain ⟨η, η_pos, small⟩ := ENNReal.exists_nnreal_pos_mul_lt
      (ENNReal.rpow_ne_top_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (K_compact.measure_lt_top (μ := volume)).ne) part_pos
    exact ⟨η, η_pos, (mul_comm _ _).trans_le small.le⟩
  obtain ⟨δ, δ_pos, slow⟩ := Metric.uniformContinuous_iff.mp
    (compact.uniformContinuous_of_continuous continuous) η η_pos
  refine ⟨min (δ / 4) (1 / 4), by positivity, fun r r_mem Φ smooth injective spread moved => ?_⟩
  have r_pos : 0 < r := r_mem.1
  have r_δ : r < δ / 4 := r_mem.2.trans_le (min_le_left _ _)
  have r_one : r < 1 / 4 := r_mem.2.trans_le (min_le_right _ _)
  have f_loc : LocallyIntegrable f := mem.locallyIntegrable one_le_two
  have g_loc : LocallyIntegrable g := continuous.locallyIntegrable
  have fine (f : ℝ³ → ℝ) (loc : LocallyIntegrable f) :
      AEStronglyMeasurable fun x => smear r f (Φ x) :=
    ((contDiff_smear r_pos loc).continuous.comp smooth.continuous).aestronglyMeasurable
  have split : (fun x => smear r f (Φ x) - f x) = (fun x => smear r (f - g) (Φ x)) +
      ((fun x => smear r g (Φ x) - g x) - (f - g)) := by
    funext x
    simp only [Pi.add_apply, Pi.sub_apply, smear_sub r_pos f_loc g_loc]
    ring
  have apart : MemLp (f - g) 2 := mem.sub g_mem
  have first : eLpNorm (fun x => smear r (f - g) (Φ x)) 2 ≤ 3 * (κ / 5) := by
    have energy := lintegral_smear_comp_le r_pos apart.aestronglyMeasurable smooth injective spread
    rw [← eLpNorm_two_sq (fine _ (f_loc.sub g_loc)), ← eLpNorm_two_sq apart.aestronglyMeasurable]
      at energy
    refine (ENNReal.pow_right_strictMono two_ne_zero).le_iff_le.mp (energy.trans ?_)
    rw [mul_pow]
    gcongr
    norm_num
  have second : eLpNorm (fun x => smear r g (Φ x) - g x) 2 ≤ κ / 5 := by
    have pointwise (x : ℝ³) : ‖smear r g (Φ x) - g x‖ ≤ K.indicator (fun _ => (η : ℝ)) x := by
      have value : smear r g (Φ x) - g x = ∫ y, (g y - g x) * source r (Φ x) y := by
        simp only [sub_mul]
        rw [integral_sub (integrable_mul_source r_pos g_loc _)
          (((contDiff_source _).continuous.integrable_of_hasCompactSupport
            (hasCompactSupport_source r_pos _)).const_mul _), integral_const_mul,
          integral_source r_pos, mul_one]
        rfl
      have close {y : ℝ³} (some : source r (Φ x) y ≠ 0) : dist y x < min δ 1 := by
        have within : ‖y - Φ x‖ ≤ 2 * r :=
          not_lt.mp fun far => some (source_eq_zero_of_lt r_pos far)
        have total := norm_add_le (y - Φ x) (Φ x - x)
        rw [sub_add_sub_cancel] at total
        rw [dist_eq_norm, lt_min_iff]
        have := moved x
        have := min_le_left (δ / 4) (1 / 4 : ℝ)
        have := min_le_right (δ / 4) (1 / 4 : ℝ)
        constructor <;> linarith
      rw [value]
      by_cases x_mem : x ∈ K
      · rw [indicator_of_mem x_mem]
        refine (norm_integral_le_of_norm_le (g := fun y => η * source r (Φ x) y)
          (((contDiff_source _).continuous.integrable_of_hasCompactSupport
            (hasCompactSupport_source r_pos _)).const_mul _) (.of_forall fun y => ?_)).trans_eq ?_
        · by_cases some : source r (Φ x) y = 0
          · simp [some]
          rw [norm_mul, Real.norm_of_nonneg (source_nonneg r_pos _ _)]
          refine mul_le_mul_of_nonneg_right ?_ (source_nonneg r_pos _ _)
          rw [← dist_eq_norm]
          exact (slow ((close some).trans_le (min_le_left _ _))).le
        · rw [integral_const_mul, integral_source r_pos, mul_one]
      · rw [indicator_of_notMem x_mem]
        refine le_of_eq (norm_eq_zero.mpr (integral_eq_zero_of_ae (.of_forall fun y => ?_)))
        by_cases some : source r (Φ x) y = 0
        · simp [some]
        have none {z : ℝ³} (z_near : dist z x ≤ 1) : g z = 0 :=
          image_eq_zero_of_notMem_tsupport fun z_mem => x_mem
            (Metric.mem_cthickening_of_dist_le x z 1 _ z_mem (by rwa [dist_comm]))
        change (g y - g x) * _ = 0
        rw [none ((close some).le.trans (min_le_right _ _)), none (by simp), sub_zero, zero_mul]
    refine (eLpNorm_mono_real ((fine _ g_loc).sub continuous.aestronglyMeasurable)
      pointwise).trans ((eLpNorm_indicator_const_le _ 2
        K_compact.measurableSet.nullMeasurableSet).trans ?_)
    rw [mul_comm]
    simpa using small
  rw [split]
  refine (eLpNorm_add_le (by norm_num)).trans ((add_le_add first
    ((eLpNorm_sub_le (by norm_num)).trans (add_le_add second near))).trans_eq ?_)
  have five : 3 * (κ / 5) + (κ / 5 + κ / 5) = 5 * (κ / 5) := by ring
  rw [five]
  exact ENNReal.mul_div_cancel (by norm_num) (by norm_num)

end MicroSimulator
