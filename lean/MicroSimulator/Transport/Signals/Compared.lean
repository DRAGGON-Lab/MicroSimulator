module

public import Mathlib.Analysis.Calculus.Deriv.CompMul /- deriv_comp_mul_left -/
public import MicroSimulator.Transport.Signals.Amounts /- toAmount -/
public import MicroSimulator.Transport.Evolution.Reacting /- intervalIntegrable_norm_sub -/
public import MicroSimulator.Transport.Evolution.WeakExistence /- IsWeakForm -/
public import MicroSimulator.Transport.Signals.Carried /- IsCarried -/
public import MicroSimulator.Transport.Signals.Cut /- IsCut -/

/-!
# No signal appears from nowhere

The amount by which a signal is positive, `∫ max(c, 0)`, is at most what it was at the start and
what was made since, `Device.IsCarried.excess_le`, as long as the signal is not positive in the
ports. Diffusion and a flow move a signal and make none of it. The difference of two signals is such
a signal, so signals that start near each other, in amount, and of which nearly the same is made,
stay near. And a signal that starts nowhere negative, of which nothing is taken, is never negative.

The proof tests the equation with a cut of the signal, which is one where the signal is larger than
`ε` and zero where it is not positive. Diffusion lowers what this measures, by `D β'(c) |∇c|²`,
wherever `D` is not negative. The flow does nothing to it, because the flux of a signal is
orthogonal to the gradient of a cut of it.

In the square mean two signals stay near as well, with a constant that knows the diffusion and the
time but not the flow, `IsCarried.norm_sub_le`. There two signals may also diffuse differently, as
they do among cells that stand differently, `IsCarried.sq_norm_sub_le`: what one diffusivity moves
and the other does not is a flux, no larger than their difference times a gradient.
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ContDiff Gradient RealInnerProductSpace

namespace MicroSimulator

/-! ### Cuts that are nearly a jump -/

/-- **Cuts at the height `ε`**, which are one at every number larger than `ε`. -/
theorem exists_cuts : ∃ K₀ : ℝ, 0 ≤ K₀ ∧ ∀ ε > 0, ∃ β : ℝ → ℝ, IsCut β (K₀ / ε) ∧ Monotone β ∧
    (∀ y, β y ≤ 1) ∧ (∀ y, ε ≤ y → β y = 1) ∧ ∀ y, |y * deriv β y| ≤ K₀ := by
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
    · have same : y * (ε⁻¹ * deriv Real.smoothTransition (ε⁻¹ * y)) =
          ε⁻¹ * y * deriv Real.smoothTransition (ε⁻¹ * y) := by ring
      rw [same, abs_mul, abs_of_nonneg y_mem.1]
      exact (mul_le_of_le_one_left (abs_nonneg _) y_mem.2).trans (slope_le _)
    · rw [outside _ y_mem, mul_zero, mul_zero, abs_zero]
      exact K₀_nonneg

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

/-- Where a field exceeds another by no more than `m`, so does its excess, but for the volume. -/
theorem excess_le_add {f f' : Lp ℝ 2 μ} {m : ℝ} (m_nonneg : 0 ≤ m)
    (le : ∀ᵐ x ∂μ, f x ≤ f' x + m) : excess f ≤ excess f' + m * μ.real univ := by
  have constant : ∫ _, m ∂μ = m * μ.real univ := by rw [integral_const, smul_eq_mul, mul_comm]
  rw [excess, excess, ← constant, ← integral_add (integrable_field f').pos_part
    (integrable_const m)]
  refine integral_mono_ae (integrable_field f).pos_part
    ((integrable_field f').pos_part.add (integrable_const m)) ?_
  filter_upwards [le] with x le
  exact max_le (le.trans (add_le_add_left (le_max_left _ _) m))
    (add_nonneg (le_max_right _ _) m_nonneg)

/-- A greater field has a greater excess. -/
theorem excess_mono {f f' : Lp ℝ 2 μ} (le : f ≤ f') : excess f ≤ excess f' := by
  have places : ∀ᵐ x ∂μ, f x ≤ f' x + 0 :=
    ((Lp.coeFn_le _ _).mpr le).mono fun _ le => le.trans_eq (add_zero _).symm
  simpa using excess_le_add le_rfl places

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

namespace IsCut

variable {β : ℝ → ℝ} {K ε : ℝ} (cut : IsCut β K) (mono : Monotone β)
include cut mono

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

variable {σ : Type*} {device : Device σ} {level level' : ℝ → σ → ℝ}
  {D D' : ℝ → Lp ℝ ⊤ device.volume} {v T α B K : ℝ} {β : ℝ → ℝ} {u : ℝ → device.Flow}
    {p p' : ℝ → device.SoluteField} {g g' : ℝ → Lp ℝ 2 device.volume}
  {F : ℝ → device.SoluteField}

/-- **What the equation makes of a cut of a signal** is at most what is made of the signal where it
is positive, and what a flux moves along it. -/
theorem rate_field_le [IsFiniteMeasure device.volume] {t : ℝ}
    (D_nonneg : ∀ᵐ x ∂device.volume, 0 ≤ D t x) (v_nonneg : 0 ≤ v)
    (cut : IsCut β K) (mono : Monotone β) (le_one : ∀ y, β y ≤ 1) {w : device.differences}
    (w_eq : w.1 = cut.field (p t)) :
    device.rate D v p g F t w ≤ excess (g t) + ⟪F t, w.1⟫ := by
  have made : ⟪g t, w.1.fst⟫ ≤ excess (g t) := by
    rw [w_eq, L2.inner_def]
    refine integral_mono_ae (L2.integrable_inner _ _) (integrable_field _).pos_part ?_
    filter_upwards [cut.lipschitz.coeFn_compLp (cut.zero 0 le_rfl) (p t).fst] with x value
    refine (congrArg (fun y : ℝ => ⟪g t x, y⟫) value).trans_le ?_
    change β ((p t).fst x) * g t x ≤ max (g t x) 0
    have := cut.nonneg_apply mono ((p t).fst x)
    exact (mul_le_mul_of_nonneg_left (le_max_left _ 0) this).trans
      (mul_le_of_le_one_left (le_max_right _ _) (le_one _))
  have lost : 0 ≤ ⟪(p t).fst, w.1.fst⟫ := by
    rw [w_eq, L2.inner_def]
    refine integral_nonneg_of_ae ?_
    filter_upwards [cut.lipschitz.coeFn_compLp (cut.zero 0 le_rfl) (p t).fst] with x value
    refine le_of_le_of_eq ?_ (congrArg (fun y : ℝ => ⟪(p t).fst x, y⟫) value).symm
    change 0 ≤ β ((p t).fst x) * (p t).fst x
    rcases le_total ((p t).fst x) 0 with le | le
    · rw [cut.zero _ le, zero_mul]
    · exact mul_nonneg (cut.nonneg_apply mono _) le
  have spreads : 0 ≤ ⟪device.dim (D t) (p t).snd, w.1.snd⟫ := by
    rw [w_eq, L2.inner_def]
    refine integral_nonneg_of_ae ?_
    filter_upwards [(memLp_comp_smul cut.continuous_deriv cut.slope (p t).fst
      (p t).snd).coeFn_toLp, coeFn_dim (D t) (p t).snd, D_nonneg] with x slope slowed nonneg
    refine le_of_le_of_eq ?_ (congrArg (fun y : ℝ³ => ⟪device.dim (D t) (p t).snd x, y⟫) slope).symm
    rw [Pi.zero_apply, slowed, real_inner_smul_left, real_inner_smul_right]
    exact mul_nonneg nonneg (mul_nonneg mono.deriv_nonneg real_inner_self_nonneg)
  change ⟪g t, w.1.fst⟫ - (⟪device.dim (D t) (p t).snd, w.1.snd⟫ + v * ⟪(p t).fst, w.1.fst⟫) +
    ⟪F t, w.1⟫ ≤ _
  linarith [mul_nonneg v_nonneg lost, spreads]

/-- What is made of a signal, where it is positive, can be integrated in time. -/
theorem intervalIntegrable_excess [IsFiniteMeasure device.volume]
    (g_square : MemLp g 2 (MeasureTheory.volume.restrict (Icc 0 T))) {t : ℝ} (t_mem : t ∈ Icc 0 T) :
    IntervalIntegrable (fun s => excess (g s)) MeasureTheory.volume 0 t := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le t_mem.1]
  refine IntegrableOn.mono_set (t := Icc 0 T) ?_ (Icc_subset_Icc_right t_mem.2)
  refine (((toAmount device.volume).comp_memLp' g_square).integrable one_le_two).norm.mono'
    (continuous_excess.comp_aestronglyMeasurable g_square.aestronglyMeasurable)
    (.of_forall fun s => ?_)
  rw [Real.norm_of_nonneg (excess_nonneg _)]
  exact excess_le_norm (g s)

/-- **What a signal can gain.** A signal that is not positive in the ports is positive by at most
what it was at the start, what was made since, and what a flux `F` moves along the cuts of it, if
that is at most `h`. -/
theorem excess_le_of_moved [IsFiniteMeasure device.volume]
    (diffuses : device.Diffuses (Icc 0 T) D α B) (v_nonneg : 0 ≤ v)
    (law : IsWeakLaw device.value T (fun t => (p t).fst) (device.rate D v p g F))
    (square : MemLp p 2 (MeasureTheory.volume.restrict (Icc 0 T)))
    (mem : ∀ᵐ t, t ∈ Icc 0 T → ∃ now, p t ∈ device.solutes now ∧ ∀ i, now i ≤ 0)
    (g_square : MemLp g 2 (MeasureTheory.volume.restrict (Icc 0 T))) {h : ℝ → ℝ}
    (h_integrable : IntervalIntegrable h MeasureTheory.volume 0 T)
    (moved : ∀ᵐ t, t ∈ Icc 0 T → ∀ {β : ℝ → ℝ} {K K₀ : ℝ} (cut : IsCut β K), Monotone β →
      (∀ y, β y ≤ 1) → (∀ y, |y * deriv β y| ≤ K₀) → ⟪F t, cut.field (p t)⟫ ≤ h t)
    {t : ℝ} (t_mem : t ∈ Icc 0 T) :
    excess (p t).fst ≤ excess (p 0).fst + ∫ s in 0..t, (excess (g s) + h s) := by
  obtain ⟨K₀, -, cuts⟩ := exists_cuts
  have T_nonneg : 0 ≤ T := t_mem.1.trans t_mem.2
  have volume_nonneg : 0 ≤ device.volume.real univ := measureReal_nonneg
  -- the inequality with a cut at the height `ε`
  have near (ε : ℝ) (ε_pos : 0 < ε) : excess (p t).fst ≤
      excess (p 0).fst + (∫ s in 0..t, (excess (g s) + h s)) + ε * device.volume.real univ := by
    obtain ⟨β, cut, mono, le_one, one, slope_le⟩ := cuts ε ε_pos
    have field_square : MemLp (fun s => cut.field (p s)) 2
        (MeasureTheory.volume.restrict (Icc 0 T)) :=
      square.of_le_mul (cut.continuous_field.comp_aestronglyMeasurable square.aestronglyMeasurable)
        (.of_forall fun s => cut.norm_field_le (p s))
    obtain ⟨w, w_square, w_eq⟩ := exists_differences field_square (by
      filter_upwards [mem] with s s_mem s_in
      obtain ⟨now, inside, now_le⟩ := s_mem s_in
      exact cut.field_mem now_le inside)
    have rise := law.le_integral (cut.continuous_integral_area mono le_one)
      (cut.integral_area_sub_le mono le_one) w_square (by
        filter_upwards [w_eq] with s s_eq s_in
        exact congrArg WithLp.fst (s_eq s_in)) le_rfl t_mem.1 t_mem.2
    have part : uIcc 0 t ⊆ uIcc 0 T := uIcc_subset_uIcc_left (by rwa [uIcc_of_le T_nonneg])
    have rate_le : ∫ s in 0..t, device.rate D v p g F s (w s) ≤
        ∫ s in 0..t, (excess (g s) + h s) := by
      refine intervalIntegral.integral_mono_ae_restrict t_mem.1
        ((law.intervalIntegrable_rate w_square T_nonneg).mono_set part)
        ((intervalIntegrable_excess g_square t_mem).add (h_integrable.mono_set part)) ?_
      refine (ae_restrict_iff' measurableSet_Icc).mpr ?_
      filter_upwards [w_eq, moved] with s s_eq s_moved s_in
      have inside : s ∈ Icc 0 T := ⟨s_in.1, s_in.2.trans t_mem.2⟩
      refine (rate_field_le (diffuses.nonneg inside) v_nonneg cut mono le_one
        (s_eq inside)).trans ?_
      rw [s_eq inside]
      exact add_le_add_right (s_moved inside cut mono le_one slope_le) _
    have below : excess (p t).fst - ε * device.volume.real univ ≤
        ∫ x, areaUnder β ((p t).fst x) ∂device.volume := by
      have constant : ∫ _, ε ∂device.volume = ε * device.volume.real univ := by
        rw [integral_const, smul_eq_mul, mul_comm]
      rw [excess, ← constant, ← integral_sub (integrable_field _).pos_part (integrable_const _)]
      exact integral_mono ((integrable_field _).pos_part.sub (integrable_const _))
        (cut.integrable_area mono le_one _) fun x => cut.le_area mono ε_pos one _
    have above : ∫ x, areaUnder β ((p 0).fst x) ∂device.volume ≤ excess (p 0).fst :=
      integral_mono (cut.integrable_area mono le_one _) (integrable_field _).pos_part
        fun x => cut.area_le mono le_one _
    linarith
  refine le_of_forall_pos_le_add fun δ δ_pos =>
    (near (δ / (device.volume.real univ + 1)) (by positivity)).trans ?_
  refine add_le_add_right ?_ _
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  nlinarith

/-- **No signal appears from nowhere.** A signal that is not positive in the ports is positive by at
most what it was at the start and what was made since. -/
theorem excess_le_of_isWeakLaw [IsFiniteMeasure device.volume]
    (diffuses : device.Diffuses (Icc 0 T) D α B) (v_nonneg : 0 ≤ v)
    (law : IsWeakLaw device.value T (fun t => (p t).fst) (device.rate D v p g F))
    (flux : IsFlux T u p F) (supplies : ∀ t ∈ Icc 0 T, device.Supplies (u t).1)
    (square : MemLp p 2 (MeasureTheory.volume.restrict (Icc 0 T)))
    (mem : ∀ᵐ t, t ∈ Icc 0 T → ∃ now, p t ∈ device.solutes now ∧ ∀ i, now i ≤ 0)
    (g_square : MemLp g 2 (MeasureTheory.volume.restrict (Icc 0 T))) {t : ℝ} (t_mem : t ∈ Icc 0 T) :
    excess (p t).fst ≤ excess (p 0).fst + ∫ s in 0..t, excess (g s) := by
  refine (excess_le_of_moved diffuses v_nonneg law square mem g_square (h := fun _ => 0)
    intervalIntegrable_const ?_ t_mem).trans_eq (by simp only [add_zero])
  filter_upwards [mem, flux.eq] with s s_mem s_flux inside β K K₀ cut mono _ slope_le
  obtain ⟨now, now_mem, now_le⟩ := s_mem inside
  exact (s_flux inside).inner_cut_le (supplies s inside) cut mono slope_le now_le now_mem

/-- **Signals keep their order**, but for what they differ by at the start and what more is made of
the one that is smaller in the ports. -/
theorem IsCarried.excess_sub_le [IsFiniteMeasure device.volume]
    (signal : device.IsCarried level D v u T p g)
    (signal' : device.IsCarried level' D v u T p' g') (diffuses : device.Diffuses (Icc 0 T) D α B)
    (v_nonneg : 0 ≤ v) (u_square : MemLp u 2 (MeasureTheory.volume.restrict (Icc 0 T)))
    (level_le : ∀ t i, level t i ≤ level' t i)
    (g_square : MemLp g 2 (MeasureTheory.volume.restrict (Icc 0 T)))
    (g'_square : MemLp g' 2 (MeasureTheory.volume.restrict (Icc 0 T))) {t : ℝ}
    (t_mem : t ∈ Icc 0 T) :
    excess ((p t).fst - (p' t).fst) ≤
      excess ((p 0).fst - (p' 0).fst) + ∫ s in 0..t, excess (g s - g' s) := by
  have T_nonneg : 0 ≤ T := t_mem.1.trans t_mem.2
  obtain ⟨F, flux⟩ := signal.exists_isFlux u_square
  obtain ⟨F', flux'⟩ := signal'.exists_isFlux u_square
  refine excess_le_of_isWeakLaw diffuses v_nonneg
    (isWeakLaw_sub (signal.isWeakLaw T_nonneg diffuses flux g_square)
      (signal'.isWeakLaw T_nonneg diffuses flux' g'_square)) (flux.sub flux')
      signal.supplies (signal.square_integrable.sub signal'.square_integrable) ?_
        (g_square.sub g'_square) t_mem
  filter_upwards [signal.mem, signal'.mem] with s first second s_mem
  exact ⟨_, Device.sub_mem (first s_mem) (second s_mem), fun i => sub_nonpos.mpr (level_le s i)⟩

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
    (signal' : device.IsCarried level D v u T p' g') (diffuses : device.Diffuses (Icc 0 T) D α B)
    (v_nonneg : 0 ≤ v) (u_square : MemLp u 2 (MeasureTheory.volume.restrict (Icc 0 T)))
    (g_square : MemLp g 2 (MeasureTheory.volume.restrict (Icc 0 T)))
    (g'_square : MemLp g' 2 (MeasureTheory.volume.restrict (Icc 0 T))) {t : ℝ}
    (t_mem : t ∈ Icc 0 T) :
    ‖toAmount _ (p t).fst - toAmount _ (p' t).fst‖ ≤
      ‖toAmount _ (p 0).fst - toAmount _ (p' 0).fst‖ +
        ∫ s in 0..t, ‖toAmount _ (g s) - toAmount _ (g' s)‖ := by
  have above := signal.excess_sub_le signal' diffuses v_nonneg u_square (fun _ _ => le_rfl)
    g_square g'_square t_mem
  have below := signal'.excess_sub_le signal diffuses v_nonneg u_square (fun _ _ => le_rfl)
    g'_square g_square t_mem
  have sum : ∫ s in 0..t, ‖toAmount _ (g s) - toAmount _ (g' s)‖ =
      (∫ s in 0..t, excess (g s - g' s)) + ∫ s in 0..t, excess (g' s - g s) := by
    refine Eq.trans ?_ (intervalIntegral.integral_add
      (intervalIntegrable_excess (g_square.sub g'_square) t_mem)
      (intervalIntegrable_excess (g'_square.sub g_square) t_mem))
    refine intervalIntegral.integral_congr fun s _ => ?_
    beta_reduce
    rw [← map_sub, norm_toAmount_eq, neg_sub]
  rw [sum, ← map_sub, ← map_sub, norm_toAmount_eq, norm_toAmount_eq, neg_sub, neg_sub]
  linarith

/-- Where there is no signal there is none later. -/
theorem isCarried_none (supplies : ∀ t ∈ Icc 0 T, device.Supplies (u t).1) :
    device.IsCarried (fun _ => 0) D v u T (fun _ => 0) fun _ => 0 := by
  have zero : ∀ᵐ x ∂device.volume, (0 : device.SoluteField).fst x = 0 := Lp.coeFn_zero ℝ 2 _
  have slope : ∀ᵐ x ∂device.volume, (0 : device.SoluteField).snd x = 0 := Lp.coeFn_zero ℝ³ 2 _
  refine ⟨continuousOn_const, ⟨0, fun _ _ => ?_⟩, MemLp.zero',
    .of_forall fun _ _ => device.differences.zero_mem, supplies, fun φ _ => ?_⟩
  · filter_upwards [zero] with x none
    rw [none, abs_zero]
  · have nothing : ∫ x, (0 : device.SoluteField).fst x * φ x ∂device.volume = 0 :=
      integral_eq_zero_of_ae (by
        filter_upwards [zero] with x none
        rw [none, zero_mul, Pi.zero_apply])
    have made : ∫ x, (0 : Lp ℝ 2 device.volume) x * φ x ∂device.volume = 0 := nothing
    have moved (t : ℝ) : ∫ x, ⟪(0 : device.SoluteField).fst x • (u t).1 x -
        D t x • (0 : device.SoluteField).snd x, ∇ φ x⟫ ∂device.volume = 0 :=
      integral_eq_zero_of_ae (by
        filter_upwards [zero, slope] with x none flat
        rw [none, flat, zero_smul, smul_zero, sub_zero, inner_zero_left, Pi.zero_apply])
    have lost (t : ℝ) : ∫ x, device.overflow (u t).1 x *
        ((0 : device.SoluteField).fst x * φ x) ∂device.volume = 0 := integral_eq_zero_of_ae (by
      filter_upwards [zero] with x none
      rw [none, zero_mul, mul_zero, Pi.zero_apply])
    simp only [nothing, made, moved, lost, mul_zero, sub_zero, add_zero]
    exact integrates_const T 0

/-- **A signal does not become negative** but for what it was at the start and what is taken from
it, where no level is negative. -/
theorem IsCarried.excess_neg_le [IsFiniteMeasure device.volume]
    (signal : device.IsCarried level D v u T p g) (diffuses : device.Diffuses (Icc 0 T) D α B)
    (v_nonneg : 0 ≤ v) (u_square : MemLp u 2 (MeasureTheory.volume.restrict (Icc 0 T)))
    (level_nonneg : ∀ t i, 0 ≤ level t i)
    (g_square : MemLp g 2 (MeasureTheory.volume.restrict (Icc 0 T))) {t : ℝ}
    (t_mem : t ∈ Icc 0 T) :
    excess (-(p t).fst) ≤ excess (-(p 0).fst) + ∫ s in 0..t, excess (-g s) := by
  have := (isCarried_none signal.supplies).excess_sub_le signal diffuses v_nonneg u_square
    level_nonneg MemLp.zero' g_square t_mem
  simpa using this

/-! ### In the square mean -/

variable (device) in
/-- **How fast a field that is zero in the ports falls**, tested with such fields. -/
def spreadForm (D : ℝ → Lp ℝ ⊤ device.volume) (v t : ℝ) :
    device.differences →L[ℝ] device.differences →L[ℝ] ℝ :=
  (device.spread (D t) v).comp device.differences.subtypeL

/-- **Diffusion controls the gradient** of a signal. -/
theorem isWeakForm_spread (diffuses : device.Diffuses (Icc 0 T) D α B) (v_nonneg : 0 ≤ v) :
    IsWeakForm device.value T (device.spreadForm D v) (B + v) α α where
  measurable := (((continuous_spread v).clm_comp continuous_const).comp_aestronglyMeasurable
    diffuses.measurable)
  bound t t_mem := by
    refine ContinuousLinearMap.opNorm_le_bound _
      (add_nonneg ((norm_nonneg _).trans (diffuses.le t t_mem)) v_nonneg) fun w => ?_
    refine ((device.spread (D t) v).le_opNorm w.1).trans
      (mul_le_mul_of_nonneg_right ?_ (norm_nonneg w.1))
    exact diffuses.norm_spread_le v_nonneg t_mem
  positive := diffuses.pos
  nonneg := diffuses.pos.le
  coercive t t_mem w := by
    have parts := WithLp.prod_norm_sq_eq_of_L2 w.1
    change α * ‖w.1‖ ^ 2 ≤ ⟪device.dim (D t) w.1.snd, w.1.snd⟫ + v * ⟪w.1.fst, w.1.fst⟫ +
      α * ‖w.1.fst‖ ^ 2
    rw [parts, real_inner_self_eq_norm_sq]
    linarith [mul_nonneg v_nonneg (sq_nonneg ‖w.1.fst‖), le_inner_dim (diffuses.ge t t_mem) w.1.snd]

/-- **The law of a field that is zero in the ports**, with what is made of it and its flux apart
from its fall. -/
theorem isWeakLaw_differences (T_nonneg : 0 ≤ T)
    (law : IsWeakLaw device.value T (fun t => (p t).fst) (device.rate D v p g F))
    {w : ℝ → device.differences} (w_eq : ∀ᵐ t, t ∈ Icc 0 T → (w t).1 = p t) :
    IsWeakLaw device.value T (fun t => (p t).fst) fun t =>
      (device.gift (g t) + device.push (F t)) - device.spreadForm D v t (w t) := by
  refine law.congr_rate T_nonneg ?_
  filter_upwards [w_eq] with t t_eq t_mem
  have same : device.spreadForm D v t (w t) = device.spread (D t) v (p t) :=
    congrArg (device.spread (D t) v) (t_eq t_mem)
  rw [same, rate]
  abel

variable (device) in
/-- **What two diffusivities move differently** of a signal, as a flux. -/
def unevenly (D D' : ℝ → Lp ℝ ⊤ device.volume) (p : ℝ → device.SoluteField) (t : ℝ) :
    device.SoluteField :=
  WithLp.toLp 2 (0, device.dim (D t - D' t) (p t).snd)

/-- A signal that diffuses at `D'` is one that diffuses at `D`, with another flux. -/
theorem rate_eq_unevenly :
    device.rate D' v p g F = device.rate D v p g fun t => F t + device.unevenly D D' p t := by
  funext t
  refine ContinuousLinearMap.ext fun w => ?_
  have parts : device.dim (D t - D' t) (p t).snd =
      device.dim (D t) (p t).snd - device.dim (D' t) (p t).snd := by
    rw [map_sub, sub_apply]
  change ⟪g t, w.1.fst⟫ - (⟪device.dim (D' t) (p t).snd, w.1.snd⟫ + v * ⟪(p t).fst, w.1.fst⟫) +
      ⟪F t, w.1⟫ = ⟪g t, w.1.fst⟫ - (⟪device.dim (D t) (p t).snd, w.1.snd⟫ +
      v * ⟪(p t).fst, w.1.fst⟫) + ⟪F t + device.unevenly D D' p t, w.1⟫
  have moved : ⟪device.unevenly D D' p t, w.1⟫ = ⟪device.dim (D t) (p t).snd, w.1.snd⟫ -
      ⟪device.dim (D' t) (p t).snd, w.1.snd⟫ := by
    change ⟪(0 : Lp ℝ 2 device.volume), w.1.fst⟫ + ⟪device.dim (D t - D' t) (p t).snd, w.1.snd⟫ = _
    rw [inner_zero_left, zero_add, parts, inner_sub_left]
  rw [inner_add_left, moved]
  ring

/-- **Near starts and near rates give near signals** in the square mean, in one flow. The constant
depends on the least diffusivity and the time, and not on the flow. -/
theorem IsCarried.norm_sub_le (signal : device.IsCarried level D v u T p g)
    (signal' : device.IsCarried level D v u T p' g') (diffuses : device.Diffuses (Icc 0 T) D α B)
    (v_nonneg : 0 ≤ v) (u_square : MemLp u 2 (MeasureTheory.volume.restrict (Icc 0 T)))
    (g_square : MemLp g 2 (MeasureTheory.volume.restrict (Icc 0 T)))
    (g'_square : MemLp g' 2 (MeasureTheory.volume.restrict (Icc 0 T))) {t : ℝ}
    (t_mem : t ∈ Icc 0 T) :
    ‖(p t).fst - (p' t).fst‖ ≤ 2 * Real.exp (2 * α * T) *
      (‖(p 0).fst - (p' 0).fst‖ + ∫ s in 0..t, ‖g s - g' s‖) := by
  have T_nonneg : 0 ≤ T := t_mem.1.trans t_mem.2
  obtain ⟨F, flux⟩ := signal.exists_isFlux u_square
  obtain ⟨F', flux'⟩ := signal'.exists_isFlux u_square
  obtain ⟨M, le⟩ := signal.bounded
  obtain ⟨M', le'⟩ := signal'.bounded
  obtain ⟨w, w_square, w_eq⟩ := exists_differences
    (signal.square_integrable.sub signal'.square_integrable) (signal.sub_mem signal')
  have law := isWeakLaw_differences T_nonneg (isWeakLaw_sub
    (signal.isWeakLaw T_nonneg diffuses flux g_square)
    (signal'.isWeakLaw T_nonneg diffuses flux' g'_square)) w_eq
  refine (isWeakForm_spread diffuses v_nonneg).norm_le law w_square (by
    filter_upwards [w_eq] with s s_eq s_mem
    exact congrArg WithLp.fst (s_eq s_mem)) (b := fun s => ‖g s - g' s‖) (fun _ => norm_nonneg _)
    (intervalIntegrable_norm_sub g_square g'_square ⟨T_nonneg, le_rfl⟩) ?_ t t_mem
  filter_upwards [w_eq, (flux.sub flux').eq] with s s_eq s_flux s_mem
  have still : ⟪F s - F' s, (w s).1⟫ ≤ 0 := by
    refine IsMoved.inner_self_le (signal.supplies s s_mem) (M := M + M') ?_ (by
      rw [s_eq s_mem]
      exact s_flux s_mem)
    rw [s_eq s_mem]
    filter_upwards [le s s_mem, le' s s_mem, Lp.coeFn_sub (p s).fst (p' s).fst]
      with x first second difference
    have difference : (p s - p' s).fst x = (p s).fst x - (p' s).fst x := difference
    refine (congrArg abs difference).trans_le ?_
    exact (abs_sub _ _).trans (add_le_add first second)
  change ⟪g s - g' s, (w s).1.fst⟫ + ⟪F s - F' s, (w s).1⟫ ≤ _
  refine (add_le_of_nonpos_right still).trans ?_
  rw [s_eq s_mem]
  exact real_inner_le_norm _ _

/-- That flux is no larger than the difference of the diffusivities times the gradient. -/
theorem norm_unevenly_le (t : ℝ) :
    ‖device.unevenly D D' p t‖ ≤ ‖D t - D' t‖ * ‖(p t).snd‖ := by
  refine le_trans (le_of_eq ?_) (norm_dim_le (D t - D' t) (p t).snd)
  exact WithLp.norm_toLp_snd ..

/-- What two diffusivities differ by times a gradient is square-integrable in time. -/
theorem Diffuses.memLp_uneven {α' B' : ℝ} (diffuses : device.Diffuses (Icc 0 T) D α B)
    (diffuses' : device.Diffuses (Icc 0 T) D' α' B')
    (p_square : MemLp p 2 (MeasureTheory.volume.restrict (Icc 0 T))) :
    MemLp (fun s => ‖D s - D' s‖ * ‖(p s).snd‖) 2 (MeasureTheory.volume.restrict (Icc 0 T)) :=
  (device.fieldSlope.comp_memLp' p_square).norm.of_le_mul (c := B + B')
    ((diffuses.measurable.sub diffuses'.measurable).norm.mul
      (device.fieldSlope.comp_memLp' p_square).norm.aestronglyMeasurable)
    ((ae_restrict_iff' measurableSet_Icc).mpr (.of_forall fun s s_mem => by
      rw [norm_mul, norm_norm]
      exact mul_le_mul_of_nonneg_right ((_root_.norm_sub_le _ _).trans
        (add_le_add (diffuses.le s s_mem) (diffuses'.le s s_mem))) (norm_nonneg _)))

/-- **Near flows carry signals to near places.** Two signals that two flows carry differ in the
square mean by at most what they differ by at the start, what is made of them differently, `M` times
what the flows differ by, where `M` is above one of the signals, and what the diffusivities differ
by times the gradient of that signal. So do their gradients, over the time. -/
theorem IsCarried.sq_norm_sub_le {u' : ℝ → device.Flow}
    (signal : device.IsCarried level D v u T p g) (signal' : device.IsCarried level D' v u' T p' g')
    (diffuses : device.Diffuses (Icc 0 T) D α B) {α' B' : ℝ}
    (diffuses' : device.Diffuses (Icc 0 T) D' α' B') (v_nonneg : 0 ≤ v)
    (u_square : MemLp u 2 (MeasureTheory.volume.restrict (Icc 0 T)))
    (u'_square : MemLp u' 2 (MeasureTheory.volume.restrict (Icc 0 T)))
    (g_square : MemLp g 2 (MeasureTheory.volume.restrict (Icc 0 T)))
    (g'_square : MemLp g' 2 (MeasureTheory.volume.restrict (Icc 0 T))) {M : ℝ} (M_nonneg : 0 ≤ M)
    (p'_le : ∀ t ∈ Icc 0 T, ∀ᵐ x ∂device.volume, |(p' t).fst x| ≤ M) :
    ∀ t ∈ Icc 0 T, ‖(p t).fst - (p' t).fst‖ ^ 2 + α * ∫ s in 0..t, ‖p s - p' s‖ ^ 2 ≤
      (‖(p 0).fst - (p' 0).fst‖ ^ 2 +
        (∫ s in Icc 0 T, (‖g s - g' s‖ + M * (‖device.stir‖ * ‖u s - u' s‖) +
          ‖D s - D' s‖ * ‖(p' s).snd‖) ^ 2) / α) * Real.exp (2 * α * t) := by
  intro t t_mem
  have T_nonneg : 0 ≤ T := t_mem.1.trans t_mem.2
  obtain ⟨F, flux⟩ := signal.exists_isFlux u_square
  obtain ⟨F', flux'⟩ := signal'.exists_isFlux u'_square
  obtain ⟨N, le⟩ := signal.bounded
  obtain ⟨w, w_square, w_eq⟩ := exists_differences
    (signal.square_integrable.sub signal'.square_integrable) (signal.sub_mem signal')
  have law' := signal'.isWeakLaw T_nonneg diffuses' flux' g'_square
  rw [rate_eq_unevenly (D := D)] at law'
  have law := isWeakLaw_differences T_nonneg (isWeakLaw_sub
    (signal.isWeakLaw T_nonneg diffuses flux g_square) law') w_eq
  have uneven := diffuses.memLp_uneven diffuses' signal'.square_integrable
  have bound := (isWeakForm_spread diffuses v_nonneg).norm_sq_le law w_square (by
    filter_upwards [w_eq] with s s_eq s_mem
    exact congrArg WithLp.fst (s_eq s_mem))
    (b := fun s => ‖g s - g' s‖ + M * (‖device.stir‖ * ‖u s - u' s‖) +
      ‖D s - D' s‖ * ‖(p' s).snd‖)
    (((g_square.sub g'_square).norm.add
      (((u_square.sub u'_square).norm.const_mul ‖device.stir‖).const_mul M)).add uneven) (by
      filter_upwards [w_eq, flux.eq, flux'.eq] with s s_eq moved moved' s_mem
      change ⟪g s - g' s, (w s).1.fst⟫ +
        ⟪F s - (F' s + device.unevenly D D' p' s), (w s).1⟫ ≤ _
      have slowed : -⟪device.unevenly D D' p' s, (w s).1⟫ ≤
          ‖D s - D' s‖ * ‖(p' s).snd‖ * ‖(w s).1‖ :=
        (neg_le_abs _).trans ((abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right
          (norm_unevenly_le s) (norm_nonneg _)))
      have split : ⟪F s - (F' s + device.unevenly D D' p' s), (w s).1⟫ =
          ⟪F s - F' s, (w s).1⟫ + -⟪device.unevenly D D' p' s, (w s).1⟫ := by
        rw [← sub_sub, inner_sub_left, sub_eq_add_neg]
      rw [split, add_mul, add_mul, ← add_assoc]
      refine add_le_add ?_ slowed
      exact add_le_add ((real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
        (WithLp.norm_fst_le _ (w s).1) (norm_nonneg _))) ((moved s_mem).inner_sub_le
          (signal.supplies s s_mem) (s_eq s_mem) M_nonneg (le s s_mem) (p'_le s s_mem)
            (moved' s_mem))) t t_mem
  refine le_of_eq_of_le (congrArg (_ + α * ·) (intervalIntegral.integral_congr_ae ?_)) bound
  filter_upwards [w_eq] with s s_eq s_mem
  rw [uIoc_of_le t_mem.1] at s_mem
  have same : (w s).1 = p s - p' s := s_eq ⟨s_mem.1.le, s_mem.2.trans t_mem.2⟩
  rw [← same]
  rfl

end Device

end MicroSimulator
