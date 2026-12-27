module

public import MicroSimulator.Flow.Steady.AmongBodies /- FlowLaw.resisted -/
public import MicroSimulator.Flow.Steady.Balance /- inner_slope_eq -/
public import MicroSimulator.Flow.Steady.Driven /- entering -/
public import MicroSimulator.Flow.Steady.InFluid /- inFluid -/

/-!
# The weak law of a shallow flow, by integrals

In a shallow device the floor and the ceiling resist the fluid by `r₀ = 12 μ / H²` at each place,
and cells resist it by a drag besides and push it by a force `s`. The velocity `u`, averaged over
the depth, is a flow through the device, and for each other flow `w`

  `∫ r ⟪u, w⟫ + ⟪∇ψ, w⟫ - ⟪s, w⟫ = 0`,

where `r` is the resistance of the gap and of the cells together and `ψ` is a smooth field that
stands at the pressures of the ports, `Device.IsShallowFlow`. Where a port states a speed its
pressure is not known, and the law speaks of those flows `w` alone that bring in nothing there. No
gradient of the velocity enters, so the fluid slips along the walls, and where the depth steps the
velocity jumps.

The flow of the model solves this law, `IsShallowFlow.of_balance`. It is told of flows that move
nothing in the reservoirs, since the velocities that a grid has found move nothing there.
-/

@[expose] public section

open MeasureTheory Set
open scoped Gradient RealInnerProductSpace

namespace MicroSimulator.Device

variable {σ : Type*} {device : Device σ}

variable (device) in
/-- **A weak shallow flow** through a device whose ports hold the pressures `P`, but for those in
`T`, which state a speed. The fluid is resisted by `r` at each place and pushed by `s`. -/
structure IsShallowFlow [DecidableEq σ] (T : Finset σ) (P : σ → ℝ) (r : ℝ³ → ℝ) (s : ℝ³ → ℝ³)
    (u : Lp ℝ³ 2 device.volume) : Prop where
  /-- the velocity is a flow through the device -/
  flows : u ∈ device.boundedFlows.topologicalClosure
  /-- the forces balance along every flow that leaves the speeds alone and the reservoirs still -/
  balance : ∃ ψ, device.untied.IsTestSolute P ψ ∧ ∀ w ∈ device.boundedFlows.topologicalClosure,
    (∀ i ∈ T, device.entering i w = 0) → (∀ᵐ x ∂device.volume, x ∉ device.Ω → w x = 0) →
      ∫ x in device.Ω, r x * ⟪u x, w x⟫ + ⟪∇ ψ x, w x⟫ - ⟪s x, w x⟫ = 0

/-- **Only the velocity in the fluid counts**, and not that in the reservoirs. -/
theorem IsShallowFlow.inFluid [DecidableEq σ] {T : Finset σ} {P : σ → ℝ} {r : ℝ³ → ℝ}
    {s : ℝ³ → ℝ³} {u : Lp ℝ³ 2 device.volume} (flow : device.IsShallowFlow T P r s u) :
    device.IsShallowFlow T P r s (device.inFluid u) := by
  obtain ⟨ψ, stands, law⟩ := flow.balance
  refine ⟨inFluid_mem_flows flow.flows, ψ, stands, fun w w_mem leaves still => ?_⟩
  refine Eq.trans (integral_congr_ae ?_) (law w w_mem leaves still)
  filter_upwards [inFluid_ae_eq u] with x same
  rw [same]

/-- **The same flow balances all forces over one number**, such as the viscosity. -/
theorem IsShallowFlow.scale [DecidableEq σ] {T : Finset σ} {P : σ → ℝ} {r r' : ℝ³ → ℝ}
    {s s' : ℝ³ → ℝ³} {u : Lp ℝ³ 2 device.volume} (flow : device.IsShallowFlow T P r s u) (k : ℝ)
    (resists : ∀ x ∈ device.Ω, r' x = k * r x) (pushes : ∀ x ∈ device.Ω, s' x = k • s x) :
    device.IsShallowFlow T (k • P) r' s' u := by
  obtain ⟨ψ, stands, law⟩ := flow.balance
  have scaled : device.untied.IsTestSolute (k • P) (k • ψ) := by
    simpa only [zero_smul, add_zero] using stands.combine stands k 0
  refine ⟨flow.flows, _, scaled, fun w w_mem leaves still => ?_⟩
  have split : ∀ x ∈ device.Ω, r' x * ⟪u x, w x⟫ + ⟪∇ (k • ψ) x, w x⟫ - ⟪s' x, w x⟫ =
      k * (r x * ⟪u x, w x⟫ + ⟪∇ ψ x, w x⟫ - ⟪s x, w x⟫) := by
    intro x x_mem
    have rise : ∇ (k • ψ) x = k • ∇ ψ x := by
      simp only [gradient, fderiv_const_smul (stands.smooth.differentiable (by simp) x), map_smul]
    rw [resists x x_mem, pushes x x_mem, rise, real_inner_smul_left, real_inner_smul_left]
    ring
  rw [setIntegral_congr_fun device.open_Ω.measurableSet split, integral_const_mul,
    law w w_mem leaves still, mul_zero]

/-- **The flow of the model in a shallow device is one.** The gap resists by `r₀`, its ports hold
the pressures `P` or state a speed, and the bodies act through a kernel that weighs no place by more
than `W`. -/
theorem IsShallowFlow.of_balance [DecidableEq σ] [IsFiniteMeasure device.volume] {T : Finset σ}
    {r₀ : ℝ³ → ℝ} (measurable : Measurable r₀)
    (bounds : ∃ least most, 0 < least ∧ ∀ x, r₀ x ∈ Set.Icc least most) {P : σ → ℝ} {ψ : ℝ³ → ℝ}
    (stands : device.untied.IsTestSolute P ψ) {q : device.SoluteField}
    (q_mem : q ∈ device.untied.solutes P) {kernel : Kernel device} {ι : Type} [Fintype ι]
    {body : ι → Body} {W : ι → ℝ} (le : ∀ k x, kernel.w (body k).rod x ≤ W k)
    {U : device.VelocityField} (free : U ∈ (Resistance.byPlace (device := device) r₀ measurable
      bounds).free)
    (balance : ∀ Φ ∈ (Resistance.byPlace (device := device) r₀ measurable bounds).free,
      (∀ i ∈ T, device.entering i Φ.fst = 0) →
        ⟪(Resistance.byPlace r₀ measurable bounds).op U, Φ⟫ = ⟪-q.snd, Φ.fst⟫ -
          ∑ k, ((body k).ζ * (∫ x in device.Ω, kernel.w (body k).rod x * ⟪U.fst x, Φ.fst x⟫) -
            ⟪(body k).F, kernel.read (body k).rod Φ.fst⟫)) {r : ℝ³ → ℝ} {s : ℝ³ → ℝ³}
    (resists : ∀ x ∈ device.Ω, r x = r₀ x + ∑ k, (body k).ζ * kernel.w (body k).rod x)
    (force : ∀ x ∈ device.Ω, s x = ∑ k, kernel.w (body k).rod x • (body k).F) :
    device.IsShallowFlow T P r s U.fst := by
  refine ⟨free.1, ψ, stands, fun w w_mem leaves still => ?_⟩
  have law := balance (bare w) ⟨w_mem, rfl⟩ leaves
  obtain ⟨least, most, least_pos, mem⟩ := bounds
  have bounded : MemLp r₀ ⊤ device.volume :=
    memLp_top_of_bound measurable.aestronglyMeasurable most (.of_forall fun x => by
      rw [Real.norm_of_nonneg (least_pos.le.trans (mem x).1)]
      exact (mem x).2)
  have op_eq : ⟪(Resistance.byPlace (device := device) r₀ measurable ⟨least, most, least_pos,
      mem⟩).op U, bare w⟫ = ∫ x, r₀ x * ⟪U.fst x, w x⟫ ∂device.volume := by
    change ⟪bare (weigh bounded.toLp U.fst), bare w⟫ = _
    rw [inner_bare]
    change ⟪weigh bounded.toLp U.fst, w⟫ = _
    rw [inner_weigh]
    refine integral_congr_ae ?_
    filter_upwards [bounded.coeFn_toLp] with x x_eq
    rw [x_eq]
  have inner_ψ : ⟪-q.snd, w⟫ = -∫ x, ⟪∇ ψ x, w x⟫ ∂device.volume := by
    rw [inner_neg_left, inner_slope_eq q_mem stands.pair_mem ⟨w, w_mem⟩, real_inner_comm,
      stands.inner_slope (device := device.untied)]
    exact congrArg Neg.neg (integral_congr_ae (.of_forall fun x => real_inner_comm _ _))
  -- nothing moves outside the fluid
  have within {f : ℝ³ → ℝ} (nothing : ∀ x, w x = 0 → f x = 0) :
      ∫ x, f x ∂device.volume = ∫ x in device.Ω, f x := by
    rw [← device.restrict_volume, ← integral_indicator device.open_Ω.measurableSet]
    refine integral_congr_ae ?_
    filter_upwards [still] with x x_still
    by_cases x_mem : x ∈ device.Ω
    · rw [indicator_of_mem x_mem]
    · rw [indicator_of_notMem x_mem, nothing x (x_still x_mem)]
  have within' {f : ℝ³ → ℝ} (whole : Integrable f device.volume) : IntegrableOn f device.Ω := by
    rw [IntegrableOn, ← device.restrict_volume]
    exact whole.restrict
  rw [op_eq] at law
  change _ = ⟪-q.snd, w⟫ - ∑ k, ((body k).ζ * (∫ x in device.Ω, kernel.w (body k).rod x *
    ⟪U.fst x, w x⟫) - ⟪(body k).F, kernel.read (body k).rod w⟫) at law
  rw [inner_ψ, within fun x zero => by simp [zero],
    within (f := fun x => ⟪∇ ψ x, w x⟫) fun x zero => by simp [zero]] at law
  have slope : stands.pair.snd =ᵐ[device.volume] ∇ ψ := stands.memLp_gradient.coeFn_toLp
  have first : IntegrableOn (fun x => r₀ x * ⟪U.fst x, w x⟫) device.Ω :=
    within' ((L2.integrable_inner (𝕜 := ℝ) U.fst w).bdd_mul measurable.aestronglyMeasurable
      (.of_forall fun x => (Real.norm_of_nonneg (least_pos.le.trans (mem x).1)).trans_le
        (mem x).2))
  have second : IntegrableOn (fun x => ⟪∇ ψ x, w x⟫) device.Ω :=
    within' ((L2.integrable_inner (𝕜 := ℝ) stands.pair.snd w).congr
      (slope.mono fun x x_eq => congrArg (⟪·, w x⟫) x_eq))
  have weighed (k : ι) (x : ℝ³) : ‖kernel.w (body k).rod x‖ ≤ W k :=
    (Real.norm_of_nonneg (kernel.nonneg _ x)).trans_le (le k x)
  have slowed (k : ι) : IntegrableOn (fun x => kernel.w (body k).rod x * ⟪U.fst x, w x⟫)
      device.Ω :=
    within' ((L2.integrable_inner (𝕜 := ℝ) U.fst w).bdd_mul (kernel.aestronglyMeasurable _)
      (.of_forall (weighed k)))
  have read (k : ι) : IntegrableOn (fun x => kernel.w (body k).rod x • w x) device.Ω := by
    rw [IntegrableOn, ← device.restrict_volume]
    exact (((Lp.memLp w).integrable one_le_two).bdd_smul (W k)
      (kernel.aestronglyMeasurable _) (.of_forall (weighed k))).restrict
  have each (k : ι) : IntegrableOn (fun x =>
      (body k).ζ * (kernel.w (body k).rod x * ⟪U.fst x, w x⟫) -
        ⟪(body k).F, kernel.w (body k).rod x • w x⟫) device.Ω :=
    ((slowed k).const_mul (body k).ζ).sub ((read k).const_inner (𝕜 := ℝ) (body k).F)
  have split : ∀ x ∈ device.Ω, r x * ⟪U.fst x, w x⟫ + ⟪∇ ψ x, w x⟫ - ⟪s x, w x⟫ =
      r₀ x * ⟪U.fst x, w x⟫ + ⟪∇ ψ x, w x⟫ +
        ∑ k, ((body k).ζ * (kernel.w (body k).rod x * ⟪U.fst x, w x⟫) -
          ⟪(body k).F, kernel.w (body k).rod x • w x⟫) := by
    intro x x_mem
    rw [resists x x_mem, force x x_mem, sum_inner, Finset.sum_sub_distrib, add_mul, Finset.sum_mul]
    simp only [real_inner_smul_left, real_inner_smul_right, mul_assoc]
    ring
  have sums (k : ι) : ∫ x in device.Ω, ((body k).ζ * (kernel.w (body k).rod x * ⟪U.fst x, w x⟫) -
      ⟪(body k).F, kernel.w (body k).rod x • w x⟫) =
        (body k).ζ * (∫ x in device.Ω, kernel.w (body k).rod x * ⟪U.fst x, w x⟫) -
          ⟪(body k).F, kernel.read (body k).rod w⟫ := by
    rw [integral_sub ((slowed k).const_mul _) ((read k).const_inner (𝕜 := ℝ) (body k).F),
      integral_const_mul, integral_inner (read k)]
    rfl
  have both : IntegrableOn (fun x => r₀ x * ⟪U.fst x, w x⟫ + ⟪∇ ψ x, w x⟫) device.Ω :=
    first.add second
  rw [setIntegral_congr_fun device.open_Ω.measurableSet split,
    integral_add both (integrable_finsetSum _ fun k _ => each k),
    integral_add first second, integral_finsetSum _ fun k _ => each k,
    Finset.sum_congr rfl fun k _ => sums k]
  linarith

end MicroSimulator.Device
