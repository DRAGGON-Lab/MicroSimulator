module

public import Mathlib.Analysis.Calculus.Deriv.CompMul /- deriv_comp_mul_left -/
public import MicroSimulator.Transport.Amounts /- toAmount -/
public import MicroSimulator.Transport.Reacting /- intervalIntegrable_norm_sub -/
public import MicroSimulator.Transport.Carried /- IsCarried -/
public import MicroSimulator.Transport.Cut /- IsCut -/

/-!
# No signal appears from nowhere

The amount by which a signal is positive, `∫ max(c, 0)`, is at most what it was at the start and
what was made since, `Device.IsCarried.excess_le`, as long as the signal is not positive in the
ports. Diffusion and a flow move a signal and make none of it. The difference of two signals is such
a signal, so signals that start near each other, in amount, and of which nearly the same is made,
stay near. And a signal that starts nowhere negative, of which nothing is taken, is never negative.

The proof tests the equation with a cut of the signal, which is one where the signal is larger than
`ε` and zero where it is not positive. Diffusion lowers what this measures, by `D β'(c) |∇c|²`. A
flow may raise it, but only where the cut has a slope, and there the signal is at most `ε`. Half of
what diffusion takes pays for it, up to a term that is proportional to `ε`.
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ContDiff Gradient RealInnerProductSpace

namespace MicroSimulator

/-! ### Cuts that are nearly a jump -/

/-- **Cuts at the height `ε`**, which are one at every number larger than `ε`. -/
theorem exists_cuts : ∃ K₀ : ℝ, 0 ≤ K₀ ∧ ∀ ε > 0, ∃ β : ℝ → ℝ, IsCut β (K₀ / ε) ∧ Monotone β ∧
    (∀ y, β y ≤ 1) ∧ (∀ y, ε ≤ y → β y = 1) ∧ ∀ y, deriv β y * y ^ 2 ≤ K₀ * ε := by
  have smooth : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  have slope_continuous : Continuous (deriv Real.smoothTransition) :=
    smooth.continuous_deriv (by simp)
  obtain ⟨K₀, K₀_le⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    slope_continuous.continuousOn
  have outside (y : ℝ) (y_out : y ∉ Icc (0 : ℝ) 1) : deriv Real.smoothTransition y = 0 := by
    rcases not_and_or.mp y_out with below | above
    · have : Real.smoothTransition =ᶠ[𝓝 y] fun _ => 0 := by
        filter_upwards [Iio_mem_nhds (not_le.mp below)] with x x_lt
        exact Real.smoothTransition.zero_of_nonpos x_lt.le
      rw [this.deriv_eq, deriv_const]
    · have : Real.smoothTransition =ᶠ[𝓝 y] fun _ => 1 := by
        filter_upwards [Ioi_mem_nhds (not_le.mp above)] with x x_gt
        exact Real.smoothTransition.one_of_one_le x_gt.le
      rw [this.deriv_eq, deriv_const]
  have K₀_nonneg : 0 ≤ K₀ := (norm_nonneg _).trans (K₀_le 0 ⟨le_rfl, zero_le_one⟩)
  have slope_le (y : ℝ) : |deriv Real.smoothTransition y| ≤ K₀ := by
    by_cases y_mem : y ∈ Icc (0 : ℝ) 1
    · exact K₀_le y y_mem
    · rwa [outside y y_mem, abs_zero]
  refine ⟨K₀, K₀_nonneg, fun ε ε_pos => ⟨fun y => Real.smoothTransition (ε⁻¹ * y), ?_⟩⟩
  have slope (y : ℝ) : deriv (fun y => Real.smoothTransition (ε⁻¹ * y)) y =
      ε⁻¹ * deriv Real.smoothTransition (ε⁻¹ * y) := by
    exact deriv_comp_mul_left _ _ _
  refine ⟨⟨smooth.comp (contDiff_const.mul contDiff_id), fun y y_le => ?_, fun y => ?_⟩, ?_, ?_, ?_,
    ?_⟩
  · exact Real.smoothTransition.zero_of_nonpos
      (mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr ε_pos.le) y_le)
  · rw [slope, abs_mul, abs_of_pos (inv_pos.mpr ε_pos), div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left (slope_le _) (inv_nonneg.mpr ε_pos.le)
  · exact fun x y le => Real.smoothTransition.monotone
      (mul_le_mul_of_nonneg_left le (inv_nonneg.mpr ε_pos.le))
  · exact fun y => Real.smoothTransition.le_one _
  · intro y y_ge
    refine Real.smoothTransition.one_of_one_le ?_
    rwa [← div_eq_inv_mul, one_le_div ε_pos]
  · intro y
    rw [slope]
    by_cases y_mem : ε⁻¹ * y ∈ Icc (0 : ℝ) 1
    · have y_eq : y = ε * (ε⁻¹ * y) := by field_simp
      have square : (ε⁻¹ * y) ^ 2 ≤ 1 := pow_le_one₀ y_mem.1 y_mem.2
      calc ε⁻¹ * deriv Real.smoothTransition (ε⁻¹ * y) * y ^ 2
          = ε * (deriv Real.smoothTransition (ε⁻¹ * y) * (ε⁻¹ * y) ^ 2) := by field_simp
        _ ≤ ε * (K₀ * 1) := mul_le_mul_of_nonneg_left (mul_le_mul
            ((le_abs_self _).trans (slope_le _)) square (sq_nonneg _) K₀_nonneg) ε_pos.le
        _ = K₀ * ε := by ring
    · rw [outside _ y_mem, mul_zero, zero_mul]
      positivity

/-! ### What a cut measures -/

/-- **By how much a field is positive**, `∫ max(f, 0)`. -/
def excess {μ : Measure ℝ³} (f : Lp ℝ 2 μ) : ℝ := ∫ x, max (f x) 0 ∂μ

variable {μ : Measure ℝ³} [IsFiniteMeasure μ]

/-- A square-integrable field can be integrated. -/
theorem integrable_field (f : Lp ℝ 2 μ) : Integrable f μ :=
  (Lp.memLp f).integrable one_le_two

omit [IsFiniteMeasure μ] in
/-- An excess is not negative. -/
theorem excess_nonneg (f : Lp ℝ 2 μ) : 0 ≤ excess f :=
  integral_nonneg fun _ => le_max_right _ _

/-- It is at most the amount. -/
theorem excess_le_norm (f : Lp ℝ 2 μ) : excess f ≤ ‖toAmount μ f‖ := by
  rw [norm_toAmount]
  exact integral_mono (integrable_field f).pos_part (integrable_field f).abs
    fun x => max_le (le_abs_self _) (abs_nonneg _)

/-- It varies continuously with the field. -/
theorem continuous_excess : Continuous (excess : Lp ℝ 2 μ → ℝ) := by
  refine (LipschitzWith.of_dist_le_mul (K := ‖toAmount μ‖₊) fun f f' => ?_).continuous
  rw [Real.dist_eq, dist_eq_norm, excess, excess, ← integral_sub (integrable_field f).pos_part
    (integrable_field f').pos_part]
  refine le_trans ?_ ((toAmount μ).le_opNorm (f - f'))
  rw [norm_toAmount, ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le (integrable_field (f - f')).abs ?_
  filter_upwards [Lp.coeFn_sub f f'] with x same
  rw [same]
  simpa using abs_max_sub_max_le_abs (f x) (f' x) 0

/-- The area under a cut, `∫₀ʸ β`. -/
def areaUnder (β : ℝ → ℝ) (y : ℝ) : ℝ := ∫ s in 0..y, β s

namespace IsCut

variable {β : ℝ → ℝ} {K ε : ℝ} (cut : IsCut β K) (mono : Monotone β)
include cut mono

/-- The area grows by at most the cut. -/
theorem area_sub_le (x y : ℝ) : areaUnder β x - areaUnder β y ≤ β x * (x - y) := by
  have integrable (a b : ℝ) : IntervalIntegrable β volume a b :=
    cut.smooth.continuous.intervalIntegrable a b
  have change : areaUnder β x - areaUnder β y = ∫ s in y..x, β s :=
    intervalIntegral.integral_interval_sub_left (integrable 0 x) (integrable 0 y)
  rw [change]
  rcases le_total y x with le | le
  · have := intervalIntegral.integral_mono_on le (integrable y x)
      (intervalIntegrable_const (c := β x)) fun s s_mem => mono s_mem.2
    rwa [intervalIntegral.integral_const, smul_eq_mul, mul_comm] at this
  · have := intervalIntegral.integral_mono_on le (intervalIntegrable_const (c := β x))
      (integrable x y) fun s s_mem => mono s_mem.1
    rw [intervalIntegral.integral_const, smul_eq_mul] at this
    rw [intervalIntegral.integral_symm]
    linarith

/-- A cut is not negative. -/
theorem nonneg_apply (y : ℝ) : 0 ≤ β y := by
  rcases le_total y 0 with le | le
  · exact (cut.zero y le).ge
  · exact (cut.zero 0 le_rfl).ge.trans (mono le)

variable (le_one : ∀ y, β y ≤ 1)
include le_one

/-- The area is at most the positive part. -/
theorem area_le (y : ℝ) : areaUnder β y ≤ max y 0 := by
  have := cut.area_sub_le mono y 0
  rw [areaUnder, areaUnder, intervalIntegral.integral_same, sub_zero, sub_zero] at this
  refine this.trans ?_
  rcases le_total y 0 with le | le
  · rw [cut.zero y le, zero_mul]
    exact le_max_right _ _
  · exact (mul_le_of_le_one_left le (le_one y)).trans (le_max_left _ _)

/-- The area changes no faster than its argument. -/
theorem abs_area_sub_le (x y : ℝ) : |areaUnder β x - areaUnder β y| ≤ |x - y| := by
  have bound (x y : ℝ) : areaUnder β x - areaUnder β y ≤ |x - y| :=
    (cut.area_sub_le mono x y).trans ((le_abs_self _).trans (by
      rw [abs_mul, abs_of_nonneg (cut.nonneg_apply mono x)]
      exact mul_le_of_le_one_left (abs_nonneg _) (le_one x)))
  exact abs_sub_le_iff.mpr ⟨bound x y, abs_sub_comm x y ▸ bound y x⟩

omit le_one in
/-- It is nearly the positive part. -/
theorem le_area (ε_pos : 0 < ε) (one : ∀ y, ε ≤ y → β y = 1) (y : ℝ) :
    max y 0 - ε ≤ areaUnder β y := by
  have zero : areaUnder β 0 = 0 := intervalIntegral.integral_same
  have above := cut.area_sub_le mono 0 y
  rw [zero, cut.zero 0 le_rfl, zero_mul] at above
  rcases le_total y ε with le | le
  · linarith [max_le le ε_pos.le]
  · have := cut.area_sub_le mono ε y
    have start := cut.area_sub_le mono 0 ε
    rw [zero, cut.zero 0 le_rfl, zero_mul] at start
    rw [one ε le_rfl] at this
    rw [max_eq_left (ε_pos.le.trans le)]
    linarith

/-- The area of a field can be integrated. -/
theorem integrable_area (f : Lp ℝ 2 μ) : Integrable (fun x => areaUnder β (f x)) μ := by
  have continuous : Continuous (areaUnder β) := (LipschitzWith.of_dist_le_mul (K := 1) fun x y => by
    simpa [Real.dist_eq] using cut.abs_area_sub_le mono le_one x y).continuous
  refine (integrable_field f).norm.mono'
    (continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable f)) (.of_forall fun x => ?_)
  have := cut.abs_area_sub_le mono le_one (f x) 0
  rwa [areaUnder, areaUnder, intervalIntegral.integral_same, sub_zero, sub_zero] at this

/-- **What a cut measures of a field** is continuous. -/
theorem continuous_integral_area : Continuous fun f : Lp ℝ 2 μ => ∫ x, areaUnder β (f x) ∂μ := by
  refine (LipschitzWith.of_dist_le_mul (K := ‖toAmount μ‖₊) fun f f' => ?_).continuous
  rw [Real.dist_eq, dist_eq_norm, ← integral_sub (cut.integrable_area mono le_one f)
    (cut.integrable_area mono le_one f')]
  refine le_trans ?_ ((toAmount μ).le_opNorm (f - f'))
  rw [norm_toAmount, ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le (integrable_field (f - f')).abs ?_
  filter_upwards [Lp.coeFn_sub f f'] with x same
  rw [same]
  exact cut.abs_area_sub_le mono le_one _ _

/-- **It is convex**, and its slope is the cut. -/
theorem integral_area_sub_le (f f' : Lp ℝ 2 μ) :
    (∫ x, areaUnder β (f x) ∂μ) - ∫ x, areaUnder β (f' x) ∂μ ≤
      ⟪cut.lipschitz.compLp (cut.zero 0 le_rfl) f, f - f'⟫ := by
  rw [← integral_sub (cut.integrable_area mono le_one f) (cut.integrable_area mono le_one f'),
    L2.inner_def]
  refine integral_mono_ae ((cut.integrable_area mono le_one f).sub
    (cut.integrable_area mono le_one f')) (L2.integrable_inner _ _) ?_
  filter_upwards [Lp.coeFn_sub f f', cut.lipschitz.coeFn_compLp (cut.zero 0 le_rfl) f]
    with x difference value
  rw [difference, value]
  exact (cut.area_sub_le mono (f x) (f' x)).trans_eq (mul_comm _ _)

end IsCut

/-! ### The inequality -/

namespace Device

variable {σ : Type*} {device : Device σ} {level level' : ℝ → σ → ℝ} {D v U T K K₀ ε : ℝ} {β : ℝ → ℝ}

/-- **What the equation makes of a cut of a signal** is at most what is made of the signal where it
is positive, and a term that is small with `ε`. -/
theorem rate_field_le [IsFiniteMeasure device.volume] (D_pos : 0 < D) (v_nonneg : 0 ≤ v)
    (cut : IsCut β K) (mono : Monotone β) (le_one : ∀ y, β y ≤ 1)
    (thin : ∀ y, deriv β y * y ^ 2 ≤ K₀ * ε) {u : device.Flow} (u_le : ‖u‖ ≤ U)
    (g : Lp ℝ 2 device.volume) (q : device.SoluteField) {w : device.differences}
    (w_eq : w.1 = cut.field q) :
    device.gift g w - device.fall D v u q w ≤
      excess g + K₀ * ε * U ^ 2 / (4 * D) * device.volume.real univ := by
  have made : ⟪g, w.1.fst⟫ ≤ excess g := by
    rw [w_eq, L2.inner_def]
    refine integral_mono_ae (L2.integrable_inner _ _) (integrable_field g).pos_part ?_
    filter_upwards [cut.lipschitz.coeFn_compLp (cut.zero 0 le_rfl) q.fst] with x value
    refine (congrArg (fun y : ℝ => ⟪g x, y⟫) value).trans_le ?_
    change β (q.fst x) * g x ≤ max (g x) 0
    have := cut.nonneg_apply mono (q.fst x)
    exact (mul_le_mul_of_nonneg_left (le_max_left _ 0) this).trans
      (mul_le_of_le_one_left (le_max_right _ _) (le_one _))
  have lost : 0 ≤ ⟪q.fst, w.1.fst⟫ := by
    rw [w_eq, L2.inner_def]
    refine integral_nonneg_of_ae ?_
    filter_upwards [cut.lipschitz.coeFn_compLp (cut.zero 0 le_rfl) q.fst] with x value
    refine le_of_le_of_eq ?_ (congrArg (fun y : ℝ => ⟪q.fst x, y⟫) value).symm
    change 0 ≤ β (q.fst x) * q.fst x
    rcases le_total (q.fst x) 0 with le | le
    · rw [cut.zero _ le, zero_mul]
    · exact mul_nonneg (cut.nonneg_apply mono _) le
  have moved : ⟪device.carry u q.fst - D • q.snd, w.1.snd⟫ ≤
      K₀ * ε * U ^ 2 / (4 * D) * device.volume.real univ := by
    rw [w_eq, L2.inner_def, mul_comm _ (device.volume.real univ), ← smul_eq_mul,
      ← integral_const]
    refine integral_mono_ae (L2.integrable_inner _ _) (integrable_const _) ?_
    have most : ∀ᵐ x ∂device.volume, ‖u x‖ ≤ ‖u‖ := ae_norm_le u
    filter_upwards [(memLp_comp_smul cut.continuous_deriv cut.slope q.fst q.snd).coeFn_toLp,
      device.coeFn_carry u q.fst, Lp.coeFn_sub (device.carry u q.fst) (D • q.snd),
      Lp.coeFn_smul D q.snd, most] with x slope carried difference scaled speed
    refine (congrArg (fun y : ℝ³ => ⟪(device.carry u q.fst - D • q.snd : Lp ℝ³ 2 device.volume) x,
      y⟫) slope).trans_le ?_
    rw [difference, Pi.sub_apply, carried, scaled, Pi.smul_apply, real_inner_smul_right,
      inner_sub_left, real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
    have b_nonneg : 0 ≤ deriv β (q.fst x) := mono.deriv_nonneg
    have along : q.fst x * ⟪u x, q.snd x⟫ ≤ |q.fst x| * (U * ‖q.snd x‖) := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_right (speed.trans u_le) (norm_nonneg _))) (abs_nonneg _)
    have young : |q.fst x| * (U * ‖q.snd x‖) - D * ‖q.snd x‖ ^ 2 ≤
        q.fst x ^ 2 * U ^ 2 / (4 * D) := by
      rw [le_div_iff₀ (by positivity), ← sq_abs (q.fst x)]
      nlinarith [sq_nonneg (|q.fst x| * U - 2 * D * ‖q.snd x‖)]
    calc deriv β (q.fst x) * (q.fst x * ⟪u x, q.snd x⟫ - D * ‖q.snd x‖ ^ 2)
        ≤ deriv β (q.fst x) * (q.fst x ^ 2 * U ^ 2 / (4 * D)) :=
          mul_le_mul_of_nonneg_left (by linarith) b_nonneg
      _ = deriv β (q.fst x) * q.fst x ^ 2 * (U ^ 2 / (4 * D)) := by ring
      _ ≤ K₀ * ε * (U ^ 2 / (4 * D)) := mul_le_mul_of_nonneg_right (thin _) (by positivity)
      _ = K₀ * ε * U ^ 2 / (4 * D) := by ring
  rw [inner_sub_left, real_inner_smul_left] at moved
  change ⟪g, w.1.fst⟫ - (D * ⟪q.snd, w.1.snd⟫ + v * ⟪q.fst, w.1.fst⟫ -
    ⟪device.carry u q.fst, w.1.snd⟫) ≤ _
  linarith [mul_nonneg v_nonneg lost]

/-- **No signal appears from nowhere.** A signal that is not positive in the ports is positive by at
most what it was at the start and what was made since. -/
theorem excess_le_of_isWeakLaw [IsFiniteMeasure device.volume] (D_pos : 0 < D) (v_nonneg : 0 ≤ v)
    {u : ℝ → device.Flow} (u_le : ∀ t, ‖u t‖ ≤ U) {p : ℝ → device.SoluteField}
    {g : ℝ → Lp ℝ 2 device.volume}
    (law : IsWeakLaw device.value T (fun t => (p t).fst) (device.rate D v u p g))
    (square : MemLp p 2 (MeasureTheory.volume.restrict (Icc 0 T)))
    (mem : ∀ᵐ t, t ∈ Icc 0 T → p t ∈ device.solutes (level t))
    (level_le : ∀ t i, level t i ≤ 0)
    (g_square : MemLp g 2 (MeasureTheory.volume.restrict (Icc 0 T))) {t : ℝ} (t_mem : t ∈ Icc 0 T) :
    excess (p t).fst ≤ excess (p 0).fst + ∫ s in 0..t, excess (g s) := by
  obtain ⟨K₀, K₀_nonneg, cuts⟩ := exists_cuts
  have T_nonneg : 0 ≤ T := t_mem.1.trans t_mem.2
  let volume₀ : ℝ := device.volume.real univ
  have volume_nonneg : 0 ≤ volume₀ := measureReal_nonneg
  have made : IntervalIntegrable (fun s => excess (g s)) MeasureTheory.volume 0 t := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le t_mem.1]
    refine IntegrableOn.mono_set (t := Icc 0 T) ?_ (Icc_subset_Icc_right t_mem.2)
    refine (((toAmount device.volume).comp_memLp' g_square).integrable one_le_two).norm.mono'
      (continuous_excess.comp_aestronglyMeasurable g_square.aestronglyMeasurable)
      (.of_forall fun s => ?_)
    rw [Real.norm_of_nonneg (excess_nonneg _)]
    exact excess_le_norm (g s)
  let C : ℝ := volume₀ + T * (K₀ * U ^ 2 / (4 * D) * volume₀)
  have C_nonneg : 0 ≤ C := by positivity
  -- the inequality with a cut at the height `ε`
  have near (ε : ℝ) (ε_pos : 0 < ε) :
      excess (p t).fst ≤ excess (p 0).fst + (∫ s in 0..t, excess (g s)) + ε * C := by
    obtain ⟨β, cut, mono, le_one, one, thin⟩ := cuts ε ε_pos
    let w (s : ℝ) : device.differences :=
      device.differences.orthogonalProjectionOnto (cut.field (p s))
    have field_square : MemLp (fun s => cut.field (p s)) 2
        (MeasureTheory.volume.restrict (Icc 0 T)) :=
      square.of_le_mul (cut.continuous_field.comp_aestronglyMeasurable square.aestronglyMeasurable)
        (.of_forall fun s => cut.norm_field_le (p s))
    have w_square : MemLp w 2 (MeasureTheory.volume.restrict (Icc 0 T)) :=
      device.differences.orthogonalProjectionOnto.comp_memLp' field_square
    have w_eq : ∀ᵐ s, s ∈ Icc 0 T → (w s).1 = cut.field (p s) := by
      filter_upwards [mem] with s s_mem s_in
      exact congrArg Subtype.val (Submodule.orthogonalProjectionOnto_mem_subspace_eq_self
        (K := device.differences) ⟨_, cut.field_mem (level_le s) (s_mem s_in)⟩)
    have rise := law.le_integral (cut.continuous_integral_area mono le_one)
      (cut.integral_area_sub_le mono le_one) w_square (by
        filter_upwards [w_eq] with s s_eq s_in
        exact congrArg WithLp.fst (s_eq s_in)) le_rfl t_mem.1 t_mem.2
    have rate_le : ∫ s in 0..t, device.rate D v u p g s (w s) ≤
        ∫ s in 0..t, (excess (g s) + K₀ * ε * U ^ 2 / (4 * D) * volume₀) := by
      refine intervalIntegral.integral_mono_ae_restrict t_mem.1 ?_
        (made.add intervalIntegrable_const) ?_
      · have whole := law.intervalIntegrable_rate w_square T_nonneg
        exact whole.mono_set (uIcc_subset_uIcc_left (by rwa [uIcc_of_le T_nonneg]))
      refine (ae_restrict_iff' measurableSet_Icc).mpr ?_
      filter_upwards [w_eq] with s s_eq s_mem
      exact rate_field_le D_pos v_nonneg cut mono le_one thin (u_le s) (g s) (p s)
        (s_eq ⟨s_mem.1, s_mem.2.trans t_mem.2⟩)
    rw [intervalIntegral.integral_add made intervalIntegrable_const,
      intervalIntegral.integral_const, sub_zero, smul_eq_mul] at rate_le
    have below : excess (p t).fst - ε * volume₀ ≤
        ∫ x, areaUnder β ((p t).fst x) ∂device.volume := by
      have constant : ∫ _, ε ∂device.volume = ε * volume₀ := by
        rw [integral_const, smul_eq_mul, mul_comm]
      rw [excess, ← constant, ← integral_sub (integrable_field _).pos_part (integrable_const _)]
      exact integral_mono ((integrable_field _).pos_part.sub (integrable_const _))
        (cut.integrable_area mono le_one _) fun x => cut.le_area mono ε_pos one _
    have above : ∫ x, areaUnder β ((p 0).fst x) ∂device.volume ≤ excess (p 0).fst :=
      integral_mono (cut.integrable_area mono le_one _) (integrable_field _).pos_part
        fun x => cut.area_le mono le_one _
    have small : t * (K₀ * ε * U ^ 2 / (4 * D) * volume₀) ≤
        ε * (T * (K₀ * U ^ 2 / (4 * D) * volume₀)) := by
      have := mul_le_mul_of_nonneg_right t_mem.2
        (by positivity : 0 ≤ K₀ * ε * U ^ 2 / (4 * D) * volume₀)
      refine this.trans_eq (by ring)
    have split : ε * C = ε * volume₀ + ε * (T * (K₀ * U ^ 2 / (4 * D) * volume₀)) := mul_add _ _ _
    linarith
  refine le_of_forall_pos_le_add fun δ δ_pos => (near (δ / (C + 1)) (by positivity)).trans ?_
  refine add_le_add_right ?_ _
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  nlinarith

variable {u : ℝ → device.Flow} {p p' : ℝ → device.SoluteField} {g g' : ℝ → Lp ℝ 2 device.volume}

/-- **The difference of two signals** in one flow is a weak law. -/
theorem IsCarried.sub (signal : device.IsCarried level D v u T p g)
    (signal' : device.IsCarried level' D v u T p' g') (T_nonneg : 0 ≤ T) (D_nonneg : 0 ≤ D)
    (v_nonneg : 0 ≤ v)
    (measurable : AEStronglyMeasurable u (MeasureTheory.volume.restrict (Icc 0 T)))
    (u_le : ∀ t, ‖u t‖ ≤ U) (g_square : MemLp g 2 (MeasureTheory.volume.restrict (Icc 0 T)))
    (g'_square : MemLp g' 2 (MeasureTheory.volume.restrict (Icc 0 T))) :
    IsWeakLaw device.value T (fun t => (p t - p' t).fst)
      (device.rate D v u (fun t => p t - p' t) fun t => g t - g' t) := by
  have law := (signal.isWeakLaw T_nonneg D_nonneg v_nonneg measurable u_le g_square).sub
    (signal'.isWeakLaw T_nonneg D_nonneg v_nonneg measurable u_le g'_square)
  refine (funext fun t => ?_ : (fun t => device.rate D v u p g t - device.rate D v u p' g' t) =
    device.rate D v u (fun t => p t - p' t) fun t => g t - g' t) ▸ law
  have made : device.gift (g t - g' t) = device.gift (g t) - device.gift (g' t) := map_sub _ _ _
  have fallen : device.fall D v (u t) (p t - p' t) =
      device.fall D v (u t) (p t) - device.fall D v (u t) (p' t) := map_sub _ _ _
  rw [rate, rate, rate, made, fallen]
  exact sub_sub_sub_comm _ _ _ _

/-- **Signals keep their order**, but for what they differ by at the start and what more is made of
the one that is smaller in the ports. -/
theorem IsCarried.excess_sub_le [IsFiniteMeasure device.volume]
    (signal : device.IsCarried level D v u T p g)
    (signal' : device.IsCarried level' D v u T p' g') (D_pos : 0 < D) (v_nonneg : 0 ≤ v)
    (measurable : AEStronglyMeasurable u (MeasureTheory.volume.restrict (Icc 0 T)))
    (u_le : ∀ t, ‖u t‖ ≤ U) (level_le : ∀ t i, level t i ≤ level' t i)
    (g_square : MemLp g 2 (MeasureTheory.volume.restrict (Icc 0 T)))
    (g'_square : MemLp g' 2 (MeasureTheory.volume.restrict (Icc 0 T))) {t : ℝ}
    (t_mem : t ∈ Icc 0 T) :
    excess ((p t).fst - (p' t).fst) ≤
      excess ((p 0).fst - (p' 0).fst) + ∫ s in 0..t, excess (g s - g' s) := by
  refine excess_le_of_isWeakLaw (level := fun t => level t - level' t) D_pos v_nonneg u_le
    (signal.sub signal' (t_mem.1.trans t_mem.2) D_pos.le v_nonneg measurable u_le g_square
      g'_square) (signal.square_integrable.sub signal'.square_integrable) ?_
      (fun t i => sub_nonpos.mpr (level_le t i)) (g_square.sub g'_square) t_mem
  filter_upwards [signal.mem, signal'.mem] with s first second s_mem
  exact sub_mem (first s_mem) (second s_mem)

/-- The amount of a field is that of its positive part and that of its negative part. -/
theorem _root_.MicroSimulator.norm_toAmount_eq {μ : Measure ℝ³} [IsFiniteMeasure μ]
    (f : Lp ℝ 2 μ) : ‖toAmount μ f‖ = excess f + excess (-f) := by
  have negative : excess (-f) = ∫ x, max (-f x) 0 ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_neg f] with x same
    rw [same, Pi.neg_apply]
  have parts := integral_add (integrable_field f).pos_part (integrable_field f).neg.pos_part
  rw [norm_toAmount, negative, excess]
  refine Eq.trans ?_ parts
  refine integral_congr_ae (.of_forall fun x => ?_)
  exact (max_zero_add_max_neg_zero_eq_abs_self (f x)).symm

/-- **Two signals are no farther apart in amount** than they were at the start and what was made of
them differently since. -/
theorem IsCarried.norm_toAmount_sub_le [IsFiniteMeasure device.volume]
    (signal : device.IsCarried level D v u T p g)
    (signal' : device.IsCarried level D v u T p' g') (D_pos : 0 < D) (v_nonneg : 0 ≤ v)
    (measurable : AEStronglyMeasurable u (MeasureTheory.volume.restrict (Icc 0 T)))
    (u_le : ∀ t, ‖u t‖ ≤ U) (g_square : MemLp g 2 (MeasureTheory.volume.restrict (Icc 0 T)))
    (g'_square : MemLp g' 2 (MeasureTheory.volume.restrict (Icc 0 T))) {t : ℝ}
    (t_mem : t ∈ Icc 0 T) :
    ‖toAmount _ (p t).fst - toAmount _ (p' t).fst‖ ≤
      ‖toAmount _ (p 0).fst - toAmount _ (p' 0).fst‖ +
        ∫ s in 0..t, ‖toAmount _ (g s) - toAmount _ (g' s)‖ := by
  have above := signal.excess_sub_le signal' D_pos v_nonneg measurable u_le (fun _ _ => le_rfl)
    g_square g'_square t_mem
  have below := signal'.excess_sub_le signal D_pos v_nonneg measurable u_le (fun _ _ => le_rfl)
    g'_square g_square t_mem
  have less : MeasureTheory.volume.restrict (Icc 0 t) ≤ MeasureTheory.volume.restrict (Icc 0 T) :=
    Measure.restrict_mono (Icc_subset_Icc_right t_mem.2) le_rfl
  have part {h h' : ℝ → Lp ℝ 2 device.volume}
      (h_square : MemLp h 2 (MeasureTheory.volume.restrict (Icc 0 T)))
      (h'_square : MemLp h' 2 (MeasureTheory.volume.restrict (Icc 0 T))) :
      IntervalIntegrable (fun s => excess (h s - h' s)) MeasureTheory.volume 0 t := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le t_mem.1]
    have square := (h_square.sub h'_square).mono_measure less
    refine (((toAmount device.volume).comp_memLp' square).integrable one_le_two).norm.mono'
      (continuous_excess.comp_aestronglyMeasurable square.aestronglyMeasurable)
      (.of_forall fun s => ?_)
    rw [Real.norm_of_nonneg (excess_nonneg _)]
    exact excess_le_norm (h s - h' s)
  have sum : ∫ s in 0..t, ‖toAmount _ (g s) - toAmount _ (g' s)‖ =
      (∫ s in 0..t, excess (g s - g' s)) + ∫ s in 0..t, excess (g' s - g s) := by
    rw [← intervalIntegral.integral_add (part g_square g'_square) (part g'_square g_square)]
    refine intervalIntegral.integral_congr fun s _ => ?_
    beta_reduce
    rw [← map_sub, norm_toAmount_eq, neg_sub]
  rw [sum, ← map_sub, ← map_sub, norm_toAmount_eq, norm_toAmount_eq, neg_sub, neg_sub]
  linarith

/-- **A signal does not become negative** but for what it was at the start and what is taken from
it, where no level is negative. -/
theorem IsCarried.excess_neg_le [IsFiniteMeasure device.volume]
    (signal : device.IsCarried level D v u T p g) (D_pos : 0 < D) (v_nonneg : 0 ≤ v)
    (measurable : AEStronglyMeasurable u (MeasureTheory.volume.restrict (Icc 0 T)))
    (u_le : ∀ t, ‖u t‖ ≤ U) (level_nonneg : ∀ t i, 0 ≤ level t i)
    (g_square : MemLp g 2 (MeasureTheory.volume.restrict (Icc 0 T))) {t : ℝ}
    (t_mem : t ∈ Icc 0 T) :
    excess (-(p t).fst) ≤ excess (-(p 0).fst) + ∫ s in 0..t, excess (-g s) := by
  have none : device.IsCarried (fun _ => 0) D v u T (fun _ => 0) fun _ => 0 := by
    refine isCarried_of_isWeakLaw ?_ MemLp.zero' (.of_forall fun t _ =>
      (device.differences).zero_mem)
    have rate_zero (t : ℝ) : device.rate D v u (fun _ => 0) (fun _ => 0) t = 0 := by
      rw [rate, map_zero, map_zero]
      exact sub_zero _
    refine ⟨continuousOn_const, ?_, fun φ => ?_⟩
    · rw [funext rate_zero]
      exact MemLp.zero'
    · simp only [rate_zero]
      simpa using integrates_const T (0 : ℝ)
  have := none.excess_sub_le signal D_pos v_nonneg measurable u_le level_nonneg MemLp.zero'
    g_square t_mem
  simpa using this

/-- **Near starts and near rates give near signals**, for square-integrable fields. -/
theorem exists_norm_sub_le (D_pos : 0 < D) (v_nonneg : 0 ≤ v) (T₀ : ℝ)
    (measurable : AEStronglyMeasurable u MeasureTheory.volume) (u_le : ∀ t, ‖u t‖ ≤ U) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ (T : ℝ) (p p' : ℝ → device.SoluteField) (g g' : ℝ → Lp ℝ 2 device.volume),
      T ∈ Icc 0 T₀ → device.IsCarried level D v u T p g → device.IsCarried level D v u T p' g' →
      MemLp g 2 (MeasureTheory.volume.restrict (Icc 0 T)) →
      MemLp g' 2 (MeasureTheory.volume.restrict (Icc 0 T)) → ∀ t ∈ Icc 0 T,
        ‖(p t).fst - (p' t).fst‖ ≤
          A * (‖(p 0).fst - (p' 0).fst‖ + ∫ s in 0..t, ‖g s - g' s‖) := by
  set κ := U ^ 2 / (2 * D) + D / 2
  have κ_nonneg : 0 ≤ κ := by positivity
  refine ⟨2 * Real.exp (2 * κ * max T₀ 0), ?_, ?_⟩
  · linarith [Real.one_le_exp (by positivity : 0 ≤ 2 * κ * max T₀ 0)]
  intro T p p' g g' T_mem signal signal' g_square g'_square t t_mem
  have form := isWeakForm_fall (T := T) D_pos v_nonneg measurable.restrict u_le
  -- their difference is zero in the ports
  let w (s : ℝ) : device.differences :=
    device.differences.orthogonalProjectionOnto (p s - p' s)
  have w_square : MemLp w 2 (MeasureTheory.volume.restrict (Icc 0 T)) :=
    device.differences.orthogonalProjectionOnto.comp_memLp'
      (signal.square_integrable.sub signal'.square_integrable)
  have w_eq : ∀ᵐ s, s ∈ Icc 0 T → (w s).1 = p s - p' s := by
    filter_upwards [signal.mem, signal'.mem] with s first second s_mem
    have inside := sub_mem (first s_mem) (second s_mem)
    rw [sub_self] at inside
    exact congrArg Subtype.val (Submodule.orthogonalProjectionOnto_mem_subspace_eq_self
      (K := device.differences) ⟨_, inside⟩)
  have law := signal.sub signal' T_mem.1 D_pos.le v_nonneg measurable.restrict u_le g_square
    g'_square
  have law' : IsWeakLaw device.value T (fun t => (p t - p' t).fst) fun s =>
      device.gift (g s - g' s) -
        ((device.fall D v (u s)).comp device.differences.subtypeL) (w s) := by
    have := law.add_const T_mem.1 0 (ℓ' := fun s => device.gift (g s - g' s) -
      ((device.fall D v (u s)).comp device.differences.subtypeL) (w s)) (by
        filter_upwards [w_eq] with s s_eq s_mem
        exact congrArg (fun q => device.gift (g s - g' s) - device.fall D v (u s) q)
          (s_eq s_mem).symm)
    simpa only [add_zero] using this
  have bound := form.norm_le law' w_square (by
    filter_upwards [w_eq] with s s_eq s_mem
    exact congrArg WithLp.fst (s_eq s_mem)) (b := fun s => ‖g s - g' s‖) (fun _ => norm_nonneg _)
    (intervalIntegrable_norm_sub g_square g'_square ⟨T_mem.1, le_rfl⟩)
    (fun s w => (real_inner_le_norm (g s - g' s) (device.value w) :)) t t_mem
  refine bound.trans (mul_le_mul_of_nonneg_right ?_ (add_nonneg (norm_nonneg _)
    (intervalIntegral.integral_nonneg t_mem.1 fun _ _ => norm_nonneg _)))
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) zero_le_two
  exact mul_le_mul_of_nonneg_left (T_mem.2.trans (le_max_left _ _)) (by positivity)

end Device

end MicroSimulator
