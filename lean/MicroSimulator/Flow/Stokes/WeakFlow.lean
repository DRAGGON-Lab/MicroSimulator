module

public import MicroSimulator.Flow.Steady.AmongBodies /- FlowLaw.resisted -/
public import MicroSimulator.Flow.Steady.Balance /- inner_slope_eq -/
public import MicroSimulator.Flow.Stokes.Viscous /- clinging, viscous -/

/-!
# The weak law of a viscous flow, by integrals

`FlowLaw.resisted` states the law of a flow among cells by the work of its forces, for any device
and any resistance. Where viscosity resists the flow, and the cells act by a drag `d` and a force
`s` at each place, the law is one between integrals over the fluid,

  `∫ ⟪∇u, ∇w⟫ + d ⟪u, w⟫ + ⟪∇ψ, w⟫ - ⟪s, w⟫ = 0`

for each motion `w` that clings to the walls, where `ψ` is a smooth field that stands at the
pressures of the ports, `Device.IsWeakFlow`. All forces are over the viscosity. A comparison with a
grid is one between integrals, so it starts from this form. A velocity that solves the law of the
model solves this one, `IsWeakFlow.of_solves`.
-/

@[expose] public section

open MeasureTheory Set
open scoped Gradient RealInnerProductSpace

namespace MicroSimulator.Device

variable {σ : Type*} {device : Device σ}

variable (device) in
/-- **A weak flow** of a viscous fluid in a device whose ports hold the pressures `P`, with the drag
`d` and the force `s`. All forces are over the viscosity. -/
structure IsWeakFlow (P : σ → ℝ) (d : ℝ³ → ℝ) (s : ℝ³ → ℝ³) (U : device.VelocityField) : Prop where
  /-- the device admits the motion -/
  clings : U ∈ device.clinging
  /-- the forces balance along every motion that it admits -/
  balance : ∃ ψ, device.untied.IsTestSolute P ψ ∧ ∀ W ∈ device.clinging,
    ∫ x in device.Ω, ⟪U.snd x, W.snd x⟫ + d x * ⟪U.fst x, W.fst x⟫ + ⟪∇ ψ x, W.fst x⟫ -
      ⟪s x, W.fst x⟫ = 0

/-- What two fields do to each other within the fluid is an integral over it. -/
private theorem inner_indicator {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (A B : Lp F 2 device.volume) :
    ⟪((Lp.memLp A).indicator device.open_Ω.measurableSet.nullMeasurableSet).toLp, B⟫ =
      ∫ x in device.Ω, ⟪A x, B x⟫ := by
  rw [L2.inner_def]
  have same : (fun x => ⟪((Lp.memLp A).indicator
      device.open_Ω.measurableSet.nullMeasurableSet).toLp _ x, B x⟫) =ᵐ[device.volume]
        device.Ω.indicator fun x => ⟪A x, B x⟫ := by
    filter_upwards [((Lp.memLp A).indicator
      device.open_Ω.measurableSet.nullMeasurableSet).coeFn_toLp] with x x_eq
    rw [x_eq]
    by_cases x_mem : x ∈ device.Ω <;> simp [x_mem]
  rw [integral_congr_ae same,
    device.integral_volume fun x x_notMem => indicator_of_notMem x_notMem _]
  exact setIntegral_congr_fun device.open_Ω.measurableSet fun x x_mem => indicator_of_mem x_mem _

/-- Against a field that is nothing outside the fluid, no more is needed. -/
private theorem inner_eq_of_indicator {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (A : Lp F 2 device.volume) {B : Lp F 2 device.volume} {f : ℝ³ → F}
    (same : B =ᵐ[device.volume] device.Ω.indicator f) :
    ⟪A, B⟫ = ⟪((Lp.memLp A).indicator device.open_Ω.measurableSet.nullMeasurableSet).toLp, B⟫ := by
  rw [L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [same, ((Lp.memLp A).indicator
    device.open_Ω.measurableSet.nullMeasurableSet).coeFn_toLp] with x x_eq x_eq'
  rw [x_eq, x_eq']
  by_cases x_mem : x ∈ device.Ω <;> simp [x_mem]

/-- **The gradient of a motion does its work in the fluid.** The liquid in a reservoir is still. -/
theorem inner_snd_of_mem_clinging (A : Lp VelocityGradient 2 device.volume)
    {W : device.VelocityField} (W_mem : W ∈ device.clinging) :
    ⟪A, W.snd⟫ = ∫ x in device.Ω, ⟪A x, W.snd x⟫ := by
  rw [← inner_indicator]
  have slope : Continuous fun W : device.VelocityField => W.snd := WithLp.continuous_snd 2 _ _
  refine clinging_induction (P := fun W => ⟪A, W.snd⟫ = ⟪_, W.snd⟫)
    (isClosed_eq (continuous_const.inner slope) (continuous_const.inner slope))
    (fun φ test => ?_) W_mem
  exact inner_eq_of_indicator A test.coeFn_snd

/-- So does its velocity. -/
theorem inner_fst_of_mem_clinging (A : Lp ℝ³ 2 device.volume)
    {W : device.VelocityField} (W_mem : W ∈ device.clinging) :
    ⟪A, W.fst⟫ = ∫ x in device.Ω, ⟪A x, W.fst x⟫ := by
  rw [← inner_indicator]
  refine clinging_induction (P := fun W => ⟪A, W.fst⟫ = ⟪_, W.fst⟫)
    (isClosed_eq (continuous_const.inner pace.continuous)
      (continuous_const.inner pace.continuous)) (fun φ test => ?_) W_mem
  exact inner_eq_of_indicator A test.coeFn_fst

/-- **The flow of the model is a weak flow.** The device resists by its viscosity `μ`, its ports
hold the pressures `P`, and the bodies act through a kernel that weighs no place by more than
`W`. -/
theorem IsWeakFlow.of_solves [IsFiniteMeasure device.volume] {μ : ℝ} (μ_pos : 0 < μ) {a b : ℝ}
    (between : device.Between a b) {P : σ → ℝ} {ψ : ℝ³ → ℝ}
    (stands : device.untied.IsTestSolute P ψ) {q : device.SoluteField}
    (q_mem : q ∈ device.untied.solutes P) {v : ℝ → device.VelocityField}
    {f : ℝ → Lp ℝ³ 2 device.volume} {t : ℝ} (still : v t = 0) (drives : f t = -q.snd)
    {kernel : Kernel device} {ι : Type} [Fintype ι] {body : ι → Body} {W : ι → ℝ}
    (le : ∀ k x, kernel.w (body k).rod x ≤ W k) {u : Lp ℝ³ 2 device.volume}
    (solves : (FlowLaw.resisted (.viscous μ_pos between) device.clinging v f kernel).Solves
      t body u) {d : ℝ³ → ℝ} {s : ℝ³ → ℝ³}
    (drag : ∀ x ∈ device.Ω, d x = μ⁻¹ * ∑ k, (body k).ζ * kernel.w (body k).rod x)
    (force : ∀ x ∈ device.Ω, s x = μ⁻¹ • ∑ k, kernel.w (body k).rod x • (body k).F) :
    ∃ U : device.VelocityField, U.fst = u ∧ device.IsWeakFlow (μ⁻¹ • P) d s U := by
  obtain ⟨U, U_eq, free, balance⟩ := solves
  rw [still, sub_zero] at free
  have scaled : device.untied.IsTestSolute (μ⁻¹ • P) (μ⁻¹ • ψ) := by
    simpa only [zero_smul, add_zero] using stands.combine stands μ⁻¹ 0
  refine ⟨U, U_eq, free, _, scaled, fun Φ Φ_mem => ?_⟩
  have law := balance Φ Φ_mem
  rw [Resistance.inner_viscous, inner_snd_of_mem_clinging U.snd Φ_mem, drives, inner_neg_left,
    inner_slope_eq q_mem stands.pair_mem ⟨Φ.fst, fst_mem_flow_of_mem_clinging Φ_mem⟩] at law
  have within {p : ℝ³ → Prop} (holds : ∀ᵐ x ∂device.volume, p x) :
      ∀ᵐ x ∂MeasureTheory.volume.restrict device.Ω, p x := by
    rw [← device.restrict_volume]
    exact ae_restrict_of_ae holds
  have summable {g : ℝ³ → ℝ} (whole : Integrable g device.volume) : IntegrableOn g device.Ω := by
    rw [IntegrableOn, ← device.restrict_volume]
    exact whole.restrict
  have slope : stands.pair.snd =ᵐ[device.volume] ∇ ψ := stands.memLp_gradient.coeFn_toLp
  have pressed : ⟪stands.pair.snd, Φ.fst⟫ = ∫ x in device.Ω, ⟪∇ ψ x, Φ.fst x⟫ := by
    refine (inner_fst_of_mem_clinging _ Φ_mem).trans (integral_congr_ae ?_)
    filter_upwards [within slope] with x x_eq
    exact congrArg (⟪·, Φ.fst x⟫) x_eq
  -- each of the integrals exists
  have first := summable (L2.integrable_inner (𝕜 := ℝ) U.snd Φ.snd)
  have second : IntegrableOn (fun x => ⟪∇ ψ x, Φ.fst x⟫) device.Ω :=
    (summable (L2.integrable_inner (𝕜 := ℝ) stands.pair.snd Φ.fst)).congr
      ((within slope).mono fun x x_eq => congrArg (⟪·, Φ.fst x⟫) x_eq)
  have bounded (k : ι) (x : ℝ³) : ‖kernel.w (body k).rod x‖ ≤ W k :=
    (Real.norm_of_nonneg (kernel.nonneg _ x)).trans_le (le k x)
  have slowed (k : ι) : IntegrableOn
      (fun x => kernel.w (body k).rod x * ⟪U.fst x, Φ.fst x⟫) device.Ω :=
    summable ((L2.integrable_inner (𝕜 := ℝ) U.fst Φ.fst).bdd_mul
      (kernel.aestronglyMeasurable _) (.of_forall (bounded k)))
  have read (k : ι) : Integrable (fun x => kernel.w (body k).rod x • Φ.fst x)
      (MeasureTheory.volume.restrict device.Ω) := by
    rw [← device.restrict_volume]
    exact (((Lp.memLp Φ.fst).integrable one_le_two).bdd_smul (W k)
      (kernel.aestronglyMeasurable _) (.of_forall (bounded k))).restrict
  have pushed (k : ι) := (read k).const_inner (𝕜 := ℝ) (body k).F
  have each (k : ι) : IntegrableOn (fun x =>
      (body k).ζ * (kernel.w (body k).rod x * ⟪U.fst x, Φ.fst x⟫) -
        ⟪(body k).F, kernel.w (body k).rod x • Φ.fst x⟫) device.Ω :=
    ((slowed k).const_mul (body k).ζ).sub (pushed k)
  have forces : IntegrableOn (fun x => ⟪∇ ψ x, Φ.fst x⟫ + ∑ k, ((body k).ζ *
      (kernel.w (body k).rod x * ⟪U.fst x, Φ.fst x⟫) -
        ⟪(body k).F, kernel.w (body k).rod x • Φ.fst x⟫)) device.Ω :=
    second.add (integrable_finsetSum _ fun k _ => each k)
  have split : ∀ x ∈ device.Ω, ⟪U.snd x, Φ.snd x⟫ + d x * ⟪U.fst x, Φ.fst x⟫ +
      ⟪∇ (μ⁻¹ • ψ) x, Φ.fst x⟫ - ⟪s x, Φ.fst x⟫ = ⟪U.snd x, Φ.snd x⟫ + μ⁻¹ * (⟪∇ ψ x, Φ.fst x⟫ +
        ∑ k, ((body k).ζ * (kernel.w (body k).rod x * ⟪U.fst x, Φ.fst x⟫) -
          ⟪(body k).F, kernel.w (body k).rod x • Φ.fst x⟫)) := by
    intro x x_mem
    have rise : ∇ (μ⁻¹ • ψ) x = μ⁻¹ • ∇ ψ x := by
      simp only [gradient, fderiv_const_smul (stands.smooth.differentiable (by simp) x), map_smul]
    rw [drag x x_mem, force x x_mem, rise, real_inner_smul_left, real_inner_smul_left, sum_inner,
      Finset.sum_sub_distrib, mul_assoc, Finset.sum_mul]
    simp only [real_inner_smul_left, real_inner_smul_right, mul_assoc]
    ring
  rw [setIntegral_congr_fun device.open_Ω.measurableSet split,
    integral_add first (forces.const_mul _),
    integral_const_mul, integral_add second (integrable_finsetSum _ fun k _ => each k),
    integral_finsetSum _ fun k _ => each k]
  have sums (k : ι) : ∫ x in device.Ω, ((body k).ζ * (kernel.w (body k).rod x *
      ⟪U.fst x, Φ.fst x⟫) - ⟪(body k).F, kernel.w (body k).rod x • Φ.fst x⟫) =
        (body k).ζ * (∫ x in device.Ω, kernel.w (body k).rod x * ⟪u x, Φ.fst x⟫) -
          ⟪(body k).F, kernel.read (body k).rod Φ.fst⟫ := by
    rw [integral_sub ((slowed k).const_mul _) (pushed k), integral_const_mul,
      integral_inner (read k), U_eq]
    rfl
  rw [Finset.sum_congr rfl fun k _ => sums k, ← pressed]
  field_simp
  linarith

end MicroSimulator.Device
