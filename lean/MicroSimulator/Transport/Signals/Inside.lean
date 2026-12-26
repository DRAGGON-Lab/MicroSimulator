module

public import Mathlib.Analysis.Calculus.Rademacher /- integral_lineDeriv_mul_eq -/
public import MicroSimulator.Cells.Reading /- integral_norm_le_sqrt_mul -/
public import MicroSimulator.Transport.Signals.Overflow /- overflow, coeFn_sum_spot -/

/-!
# Signals seen through fields inside the fluid

The concentration at one place may change as fast as one likes, since diffusion evens out a steep
signal at once. Its mean against a smooth field `φ` changes slowly. If `φ` vanishes near the walls
and the ports, all slopes can be moved from the signal onto the field,

  `∫ ⟪∇c, F⟫ = - ∫ c div F`   for   `F = a ∇φ`,

which is `integral_inner_eq_gathered`, and what is left of the signal is how much of it there is.
Here `a` is the share of its diffusivity that the signal keeps among the cells. It has kinks, so
`F` has a slope only at almost every place. That is enough, since `F` has no jumps. Such fields do
not see the ports, and what runs over from a reservoir is nothing to them.

There are enough of them. Any weights in the fluid that are square-integrable are near one of them
in the mean, `exists_isInside_near`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ContDiff Gradient NNReal RealInnerProductSpace

namespace MicroSimulator.Device

variable {σ : Type*} {device : Device σ} {φ ψ : ℝ³ → ℝ}

variable (device) in
/-- **Fields inside the fluid**: smooth, and zero near the walls and the ports. -/
structure IsInside (φ : ℝ³ → ℝ) : Prop where
  /-- the field is smooth -/
  smooth : ContDiff ℝ ∞ φ
  /-- the field vanishes far away -/
  compact : HasCompactSupport φ
  /-- the field vanishes near all that is not fluid -/
  inside : tsupport φ ⊆ device.Ω

namespace IsInside

variable (field : device.IsInside φ)
include field

/-- It is zero outside the fluid. -/
theorem eq_zero {x : ℝ³} (outside : x ∉ device.Ω) : φ x = 0 :=
  image_eq_zero_of_notMem_tsupport fun x_in => outside (field.inside x_in)

/-- It is zero near each place outside the fluid. -/
theorem eventually_eq_zero {x : ℝ³} (outside : x ∉ device.Ω) : φ =ᶠ[𝓝 x] 0 :=
  notMem_tsupport_iff_eventuallyEq.mp fun x_in => outside (field.inside x_in)

omit field in
/-- No place of a port lies in the fluid. -/
theorem notMem_of_port {i : σ} {x : ℝ³} (x_mem : x ∈ device.port i) : x ∉ device.Ω := fun x_in =>
  (disjoint_interior_frontier (s := device.Ω)).ne_of_mem
    (device.open_Ω.interior_eq.symm ▸ x_in) (device.port_subset i x_mem) rfl

/-- It is zero at the mouth of each reservoir. -/
theorem mouth_eq_zero {j : ℕ} (j_mem : j ∈ device.reservoirs.held) :
    φ (device.reservoirs.mouth j) = 0 := by
  obtain ⟨_, mem⟩ := device.reservoirs.mouth_mem j j_mem
  exact field.eq_zero (notMem_of_port mem)

/-- It is a test field. -/
theorem isTestSolute : device.IsTestSolute 0 φ :=
  .of_const field.smooth field.compact fun _ => eventually_nhdsSet_iff_forall.mpr fun _ x_mem =>
    field.eventually_eq_zero (notMem_of_port x_mem)

/-- Its slopes vanish far away. -/
theorem compact_gradient : HasCompactSupport (∇ φ) :=
  (field.compact.fderiv (𝕜 := ℝ)).comp_left
    (g := (InnerProductSpace.toDual ℝ ℝ³).symm) (map_zero _)

/-- It is bounded and so are its slopes, which follow the place. -/
theorem exists_le :
    ∃ A : ℝ≥0, (∀ x, |φ x| ≤ A) ∧ (∀ x, ‖∇ φ x‖ ≤ A) ∧ LipschitzWith A (∇ φ) := by
  obtain ⟨A, A_le⟩ := field.compact.exists_bound_of_continuous field.smooth.continuous
  obtain ⟨B, B_le⟩ := field.compact_gradient.exists_bound_of_continuous
    (contDiff_gradient field.smooth).continuous
  obtain ⟨C, follows⟩ := ContDiff.lipschitzWith_of_hasCompactSupport field.compact_gradient
    (contDiff_gradient field.smooth) (by simp)
  refine ⟨‖A‖₊ + ‖B‖₊ + C, fun x => ?_, fun x => ?_, follows.weaken le_add_self⟩
  · push_cast
    linarith [(A_le x).trans (le_abs_self A), Real.norm_eq_abs (φ x), Real.norm_eq_abs A,
      norm_nonneg B, C.coe_nonneg]
  · push_cast
    linarith [(B_le x).trans (le_abs_self B), Real.norm_eq_abs B, norm_nonneg A, C.coe_nonneg]

/-- Its slopes vanish near each place outside the fluid. -/
theorem gradient_eventually_eq_zero {x : ℝ³} (outside : x ∉ device.Ω) : ∇ φ =ᶠ[𝓝 x] 0 := by
  filter_upwards [(field.eventually_eq_zero outside).eventually_nhds] with y near
  exact (Filter.EventuallyEq.gradient_eq near).trans (gradient_const y 0)

/-- **What runs over from the reservoirs is nothing** to such a field. -/
theorem integral_overflow_eq_zero (u : Lp ℝ³ 2 device.volume) (c : ℝ³ → ℝ) :
    ∫ x, device.overflow u x * (c x * φ x) ∂device.volume = 0 := by
  have over : device.overflow u = ∑ j ∈ device.reservoirs.held,
      ((device.reservoirs.renewal j : ℝ) - drawnFrom u j) • device.spot j := by
    rw [overflow, renewal, draw_eq, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => (sub_smul _ _ _).symm
  refine integral_eq_zero_of_ae ?_
  rw [over]
  filter_upwards [coeFn_sum_spot (device := device)
    fun j => (device.reservoirs.renewal j : ℝ) - drawnFrom u j] with x same
  rw [same, Pi.zero_apply, atMouths, Finset.sum_mul]
  refine Finset.sum_eq_zero fun j j_mem => ?_
  by_cases here : x = device.reservoirs.mouth j
  · rw [here, field.mouth_eq_zero j_mem, mul_zero, mul_zero]
  · rw [indicator_of_notMem (mem_singleton_iff.not.mpr here), mul_zero, zero_mul]

/-- **A share of its slopes has no jumps**, if the share has none in the fluid. -/
theorem lipschitzWith_share {A K : ℝ≥0} (slope_le : ∀ x, ‖∇ φ x‖ ≤ A)
    (follows : LipschitzWith A (∇ φ)) {a : ℝ³ → ℝ} (a_le : ∀ x, |a x| ≤ 1)
    (share : LipschitzOnWith K a device.Ω) :
    LipschitzWith (A * (1 + K)) fun x => a x • ∇ φ x := by
  have slope_zero {x : ℝ³} (outside : x ∉ device.Ω) : ∇ φ x = 0 :=
    (field.gradient_eventually_eq_zero outside).eq_of_nhds
  -- where one of two places is outside, only the slope at the other counts
  have alone {x y : ℝ³} (outside : y ∉ device.Ω) : ‖a x • ∇ φ x‖ ≤ A * (1 + K) * dist x y := by
    have near := follows.dist_le_mul x y
    rw [dist_eq_norm, slope_zero outside, sub_zero] at near
    rw [norm_smul]
    refine ((mul_le_of_le_one_left (norm_nonneg _) (a_le x)).trans near).trans ?_
    have := mul_nonneg (mul_nonneg A.coe_nonneg K.coe_nonneg) (dist_nonneg (x := x) (y := y))
    linarith
  refine .of_dist_le_mul fun x y => ?_
  push_cast
  rw [dist_eq_norm]
  by_cases y_mem : y ∈ device.Ω
  · by_cases x_mem : x ∈ device.Ω
    · have split : a x • ∇ φ x - a y • ∇ φ y = a x • (∇ φ x - ∇ φ y) + (a x - a y) • ∇ φ y := by
        rw [smul_sub, sub_smul]
        abel
      have near := follows.dist_le_mul x y
      have near' := share.dist_le_mul x x_mem y y_mem
      rw [dist_eq_norm] at near
      rw [Real.dist_eq] at near'
      rw [split]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
      calc _ ≤ 1 * (A * dist x y) + K * dist x y * A := by
            gcongr
            exacts [a_le x, slope_le y]
        _ = _ := by ring
    · rw [slope_zero x_mem, smul_zero, zero_sub, norm_neg, dist_comm]
      exact alone x_mem
  · rw [slope_zero y_mem, smul_zero, sub_zero]
    exact alone y_mem

end IsInside

/-! ### Moving slopes -/

/-- **What a field of directions gathers** at a place, `- div F`. It has a value also where the
field has a kink. -/
noncomputable def gathered (F : ℝ³ → ℝ³) (x : ℝ³) : ℝ :=
  ∑ i, lineDeriv ℝ (fun y => F y i) x (-EuclideanSpace.single i 1)

section Moving

variable {F : ℝ³ → ℝ³} {C : ℝ≥0} (follows : LipschitzWith C F)
include follows

/-- Each component of a field without jumps has none. -/
theorem lipschitzWith_component (i : Fin 3) : LipschitzWith C fun x => F x i :=
  .of_dist_le_mul fun x y => (Real.dist_eq _ _).trans_le <|
    (PiLp.norm_apply_le (F x - F y) i).trans ((dist_eq_norm _ _).symm.trans_le
      (follows.dist_le_mul x y))

/-- What it gathers is bounded. -/
theorem abs_gathered_le (x : ℝ³) : |gathered F x| ≤ 3 * C := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (g := fun _ => (C : ℝ))
    fun i _ => ?_).trans_eq (by simp))
  have := norm_lineDeriv_le_of_lipschitz ℝ (lipschitzWith_component follows i) (x₀ := x)
    (v := -EuclideanSpace.single i 1)
  simpa using this

/-- It can be measured. -/
theorem aestronglyMeasurable_gathered (μ : Measure ℝ³) : AEStronglyMeasurable (gathered F) μ :=
  Finset.aestronglyMeasurable_fun_sum _ fun i _ =>
    aestronglyMeasurable_lineDeriv (lipschitzWith_component follows i).continuous μ

/-- **The slopes of a smooth field are moved** onto a field without jumps. -/
private theorem integral_inner_gradient_smooth (compact' : HasCompactSupport F)
    (smooth : ContDiff ℝ ∞ ψ) (compact : HasCompactSupport ψ) :
    ∫ x, ⟪∇ ψ x, F x⟫ = ∫ x, ψ x * gathered F x := by
  obtain ⟨D, ψ_follows⟩ := ContDiff.lipschitzWith_of_hasCompactSupport compact smooth (by simp)
  have slope (i : Fin 3) (x : ℝ³) :
      lineDeriv ℝ ψ x (EuclideanSpace.single i 1) = ∇ ψ x i := by
    rw [(smooth.differentiable (by simp) x).lineDeriv_eq_fderiv, gradient_apply (f := ψ) x i]
  have component := lipschitzWith_component follows
  have left (i : Fin 3) : Integrable fun x => ∇ ψ x i * F x i :=
    (((EuclideanSpace.proj i : ℝ³ →L[ℝ] ℝ).continuous.comp
      (contDiff_gradient smooth).continuous).mul (component i).continuous)
        |>.integrable_of_hasCompactSupport
          (compact'.comp_left (g := fun y : ℝ³ => y i) rfl).mul_left
  have right (i : Fin 3) : Integrable fun x =>
      ψ x * lineDeriv ℝ (fun y => F y i) x (-EuclideanSpace.single i 1) :=
    (smooth.continuous.integrable_of_hasCompactSupport compact).mul_bdd (c := C)
      (aestronglyMeasurable_lineDeriv (component i).continuous _) (.of_forall fun x => by
        simpa using norm_lineDeriv_le_of_lipschitz ℝ (component i) (x₀ := x)
          (v := -EuclideanSpace.single i 1))
  simp only [PiLp.inner_apply, gathered, Finset.mul_sum]
  rw [integral_finsetSum _ fun i _ => by simpa [mul_comm] using left i,
    integral_finsetSum _ fun i _ => right i]
  refine Finset.sum_congr rfl fun i _ => ?_
  have parts := ψ_follows.integral_lineDeriv_mul_eq (μ := MeasureTheory.volume) (component i)
    (compact'.comp_left (g := fun y : ℝ³ => y i) rfl) (EuclideanSpace.single i 1)
  simp only [slope] at parts
  simpa [mul_comm] using parts

/-- **The slopes of a signal are moved** onto a field without jumps that vanishes near all that is
not fluid, `∫ ⟪∇c, F⟫ = - ∫ c div F`. -/
theorem integral_inner_eq_gathered [IsFiniteMeasure device.volume] (compact : HasCompactSupport F)
    (inside : ∀ x ∉ device.Ω, F =ᶠ[𝓝 x] 0) {level : σ → ℝ} {p : device.SoluteField}
    (p_mem : p ∈ device.solutes level) :
    ∫ x, ⟪p.snd x, F x⟫ ∂device.volume = ∫ x, p.fst x * gathered F x ∂device.volume := by
  have slope : MemLp F 2 device.volume := follows.continuous.memLp_of_hasCompactSupport compact
  have turn : MemLp (gathered F) 2 device.volume :=
    .of_bound (aestronglyMeasurable_gathered follows _) (3 * C)
      (.of_forall fun x => abs_gathered_le follows x)
  have still {x : ℝ³} (outside : x ∉ device.Ω) : gathered F x = 0 :=
    Finset.sum_eq_zero fun i _ => by
      have zero : (fun y => F y i) =ᶠ[𝓝 x] fun _ => 0 := by
        filter_upwards [inside x outside] with y y_eq
        rw [y_eq]
        rfl
      rw [zero.lineDeriv_eq]
      simp [lineDeriv]
  have first (q : device.SoluteField) :
      ⟪slope.toLp, q.snd⟫ = ∫ x, ⟪q.snd x, F x⟫ ∂device.volume := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [slope.coeFn_toLp] with x same
    rw [same, real_inner_comm]
  have second (q : device.SoluteField) :
      ⟪turn.toLp, q.fst⟫ = ∫ x, q.fst x * gathered F x ∂device.volume := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [turn.coeFn_toLp] with x same
    rw [same]
    rfl
  rw [← first, ← second]
  have closed : IsClosed {q : device.SoluteField | ⟪slope.toLp, q.snd⟫ = ⟪turn.toLp, q.fst⟫} :=
    isClosed_eq (continuous_const.inner (WithLp.continuous_snd 2 _ _))
      (continuous_const.inner (WithLp.continuous_fst 2 _ _))
  refine closure_minimal ?_ closed p_mem
  rintro q ⟨ψ, test, value, slopes⟩
  change _ = _
  have flat {x : ℝ³} (outside : x ∉ device.Ω) : ⟪∇ ψ x, F x⟫ = 0 := by
    rw [(inside x outside).eq_of_nhds, Pi.zero_apply, inner_zero_right]
  have flat' {x : ℝ³} (outside : x ∉ device.Ω) : ψ x * gathered F x = 0 := by
    rw [still outside, mul_zero]
  rw [first, second, integral_congr_ae (value.mono fun x same => congrArg (· * _) same),
    integral_congr_ae (slopes.mono fun x same => congrArg (⟪·, F x⟫) same),
    device.integral_volume fun x => flat, device.integral_volume fun x => flat',
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x => flat,
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x => flat']
  exact integral_inner_gradient_smooth follows compact test.smooth test.compact

/-- **What the slopes of a bounded signal do to such a field** is bounded, however steep the signal
is. -/
theorem integrable_inner [IsFiniteMeasure device.volume] (compact : HasCompactSupport F)
    (inside : ∀ x ∉ device.Ω, F =ᶠ[𝓝 x] 0) {level : σ → ℝ} {p : device.SoluteField}
    (p_mem : p ∈ device.solutes level) {most : ℝ} (most_nonneg : 0 ≤ most)
    (p_le : ∀ᵐ x ∂device.volume, |p.fst x| ≤ most) :
    Integrable (fun x => ⟪p.snd x, F x⟫) device.volume ∧
      |∫ x, ⟪p.snd x, F x⟫ ∂device.volume| ≤ most * (3 * C) * device.volume.real univ := by
  have slope : MemLp F 2 device.volume := follows.continuous.memLp_of_hasCompactSupport compact
  refine ⟨(L2.integrable_inner (𝕜 := ℝ) p.snd slope.toLp).congr ?_, ?_⟩
  · filter_upwards [slope.coeFn_toLp] with x same
    rw [same]
  rw [integral_inner_eq_gathered follows compact inside p_mem, ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le_const ?_
  filter_upwards [p_le] with x x_le
  rw [norm_mul]
  exact mul_le_mul x_le (abs_gathered_le follows x) (norm_nonneg _) most_nonneg

end Moving

/-- What flows and what spreads are seen apart. -/
private theorem integral_flux_eq {μ : Measure ℝ³} {c a : ℝ³ → ℝ} {u s F g : ℝ³ → ℝ³}
    (carries : Integrable (fun x => ⟪c x • u x, g x⟫) μ)
    (spreads : Integrable (fun x => ⟪s x, F x⟫) μ)
    (F_eq : ∀ x, F x = a x • g x) (D : ℝ) :
    ∫ x, ⟪c x • u x - (D * a x) • s x, g x⟫ ∂μ =
      ∫ x, ⟪c x • u x, g x⟫ ∂μ - D * ∫ x, ⟪s x, F x⟫ ∂μ := by
  rw [← integral_const_mul, ← integral_sub carries (spreads.const_mul D)]
  refine integral_congr_ae (.of_forall fun x => ?_)
  beta_reduce
  rw [F_eq, inner_sub_left, real_inner_smul_left (s x), real_inner_smul_right, mul_assoc]

namespace IsInside

variable (field : device.IsInside φ)
include field

/-- **What a flow does to a bounded signal**, seen through a field inside the fluid, is at most a
multiple of the size of the flow. -/
theorem integrable_carried [IsFiniteMeasure device.volume] {A most : ℝ}
    (slope_le : ∀ x, ‖∇ φ x‖ ≤ A) (most_nonneg : 0 ≤ most) {c : Lp ℝ 2 device.volume}
    (c_le : ∀ᵐ x ∂device.volume, |c x| ≤ most) (u : Lp ℝ³ 2 device.volume) :
    Integrable (fun x => ⟪c x • u x, ∇ φ x⟫) device.volume ∧
      |∫ x, ⟪c x • u x, ∇ φ x⟫ ∂device.volume| ≤
        most * A * (√(device.volume.real univ) * ‖u‖) := by
  have A_nonneg : 0 ≤ A := (norm_nonneg _).trans (slope_le 0)
  have small : ∀ᵐ x ∂device.volume, ‖⟪c x • u x, ∇ φ x⟫‖ ≤ most * A * ‖u x‖ := by
    filter_upwards [c_le] with x x_le
    have size : ‖c x • u x‖ ≤ most * ‖u x‖ := by
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_right x_le (norm_nonneg _)
    exact ((norm_inner_le_norm _ _).trans (mul_le_mul size (slope_le x) (norm_nonneg _)
      (mul_nonneg most_nonneg (norm_nonneg _)))).trans_eq (by ring)
  have bound : Integrable (fun x => most * A * ‖u x‖) device.volume :=
    ((Lp.memLp u).integrable one_le_two).norm.const_mul (most * A)
  have moved : AEStronglyMeasurable (fun x => c x • u x) device.volume :=
    (Lp.aestronglyMeasurable c).smul (Lp.aestronglyMeasurable u)
  have measurable : AEStronglyMeasurable (fun x => ⟪c x • u x, ∇ φ x⟫) device.volume :=
    moved.inner (contDiff_gradient field.smooth).continuous.aestronglyMeasurable
  refine ⟨bound.mono' measurable small, ?_⟩
  have whole := norm_integral_le_of_norm_le bound small
  rw [integral_const_mul, Real.norm_eq_abs] at whole
  exact whole.trans (mul_le_mul_of_nonneg_left (integral_norm_le_sqrt_mul u)
    (mul_nonneg most_nonneg A_nonneg))

/-- **What flow and diffusion do to a bounded signal**, seen through a field inside the fluid, is
bounded. The slopes of the signal do not enter. -/
theorem abs_integral_flux_le [IsFiniteMeasure device.volume] {A K : ℝ≥0} {most : ℝ}
    (slope_le : ∀ x, ‖∇ φ x‖ ≤ A) (follows : LipschitzWith A (∇ φ)) (most_nonneg : 0 ≤ most)
    {level : σ → ℝ} {p : device.SoluteField} (p_mem : p ∈ device.solutes level)
    (p_le : ∀ᵐ x ∂device.volume, |p.fst x| ≤ most) (u : Lp ℝ³ 2 device.volume)
    {a : ℝ³ → ℝ} (a_le : ∀ x, |a x| ≤ 1) (share : LipschitzOnWith K a device.Ω)
    {D : ℝ} (D_nonneg : 0 ≤ D) :
    |∫ x, ⟪p.fst x • u x - (D * a x) • p.snd x, ∇ φ x⟫ ∂device.volume| ≤
      A * ((√(device.volume.real univ) * ‖u‖ +
        3 * (1 + K) * D * device.volume.real univ) * most) := by
  obtain ⟨carries, carried⟩ := field.integrable_carried slope_le most_nonneg p_le u
  obtain ⟨F, F_eq⟩ : ∃ F : ℝ³ → ℝ³, ∀ x, F x = a x • ∇ φ x := ⟨_, fun _ => rfl⟩
  have shared : LipschitzWith (A * (1 + K)) F :=
    funext F_eq ▸ field.lipschitzWith_share slope_le follows a_le share
  have compact : HasCompactSupport F := field.compact_gradient.mono fun x some none =>
    some (by rw [F_eq, none, smul_zero])
  have none (x : ℝ³) (outside : x ∉ device.Ω) : F =ᶠ[𝓝 x] 0 := by
    filter_upwards [field.gradient_eventually_eq_zero outside] with y y_eq
    rw [F_eq, y_eq, Pi.zero_apply, smul_zero]
  obtain ⟨spreads, spread⟩ := integrable_inner shared compact none p_mem most_nonneg p_le
  rw [integral_flux_eq carries spreads F_eq D]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_of_nonneg D_nonneg]
  refine (add_le_add carried (mul_le_mul_of_nonneg_left spread D_nonneg)).trans_eq ?_
  push_cast
  ring

end IsInside

/-- **Weights in the fluid are near fields inside the fluid** in the mean, if they are
square-integrable. -/
theorem exists_isInside_near [IsFiniteMeasure device.volume] {w : ℝ³ → ℝ}
    (square : MemLp w 2 (MeasureTheory.volume.restrict device.Ω)) {ε : ℝ} (ε_pos : 0 < ε) :
    ∃ φ, device.IsInside φ ∧ ∫ x in device.Ω, |w x - φ x| ≤ ε := by
  have finite : IsFiniteMeasure (MeasureTheory.volume.restrict device.Ω) :=
    isFiniteMeasure_of_le device.volume (Measure.le_add_right le_rfl)
  let μ := MeasureTheory.volume.restrict device.Ω
  let fields : Submodule ℝ (Lp ℝ 2 μ) :=
    { carrier := {f | ∃ φ, device.IsInside φ ∧ f =ᵐ[μ] φ}
      zero_mem' := ⟨0, ⟨contDiff_const, .zero, by simp⟩, Lp.coeFn_zero ℝ 2 μ⟩
      add_mem' := by
        rintro f g ⟨φ, first, same⟩ ⟨ψ, second, same'⟩
        exact ⟨φ + ψ, ⟨first.smooth.add second.smooth, first.compact.add second.compact,
          (tsupport_add φ ψ).trans (union_subset first.inside second.inside)⟩,
          (Lp.coeFn_add f g).trans (same.add same')⟩
      smul_mem' := by
        rintro a f ⟨φ, field, same⟩
        exact ⟨a • φ, ⟨contDiff_const.smul field.smooth, field.compact.smul_left (f := fun _ => a),
          (tsupport_smul_subset_right (fun _ => a) φ).trans field.inside⟩,
          (Lp.coeFn_smul a f).trans (same.const_smul a)⟩ }
  have trivial : fieldsᗮ = ⊥ := by
    refine (Submodule.eq_bot_iff _).mpr fun f f_mem => (Lp.eq_zero_iff_ae_eq_zero).mpr ?_
    refine (ae_restrict_iff' device.open_Ω.measurableSet).mpr ?_
    refine device.open_Ω.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (locallyIntegrableOn_of_locallyIntegrable_restrict
        ((Lp.memLp f).locallyIntegrable one_le_two)) fun φ smooth compact inside => ?_
    have φ_square : MemLp φ 2 μ := smooth.continuous.memLp_of_hasCompactSupport compact
    have none : ⟪φ_square.toLp, f⟫ = 0 := (Submodule.mem_orthogonal _ f).mp f_mem _
      ⟨φ, ⟨smooth, compact, inside⟩, φ_square.coeFn_toLp⟩
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := device.Ω) fun x outside => by
      rw [image_eq_zero_of_notMem_tsupport fun x_in => outside (inside x_in), zero_smul], ← none,
      L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [φ_square.coeFn_toLp] with x value
    exact (mul_comm _ _).trans (congrArg (f x * ·) value.symm)
  have dense := Submodule.topologicalClosure_eq_top_iff.mpr trivial
  have root : 0 < √(μ.real univ) + 1 := by positivity
  obtain ⟨f, ⟨φ, field, same⟩, near⟩ := Metric.mem_closure_iff.mp
    (show square.toLp ∈ closure (fields : Set (Lp ℝ 2 μ)) from
      (Submodule.eq_top_iff'.mp dense) square.toLp) _ (div_pos ε_pos root)
  refine ⟨φ, field, ?_⟩
  have size := integral_norm_le_sqrt_mul (square.toLp - f)
  rw [dist_eq_norm] at near
  refine (integral_congr_ae ?_).trans_le (size.trans ?_)
  · filter_upwards [Lp.coeFn_sub square.toLp f, same, square.coeFn_toLp] with x less value first
    rw [less, Pi.sub_apply, value, first, Real.norm_eq_abs]
  · calc _ ≤ (√(μ.real univ) + 1) * (ε / (√(μ.real univ) + 1)) :=
          mul_le_mul (by linarith) near.le (norm_nonneg _) root.le
      _ = ε := by field_simp

end MicroSimulator.Device
