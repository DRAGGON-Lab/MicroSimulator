module

public import MicroSimulator.Device.Channel /- exists_ramps, isTestSolute_ramp -/
public import MicroSimulator.Device.Uniform /- uniformVelocity -/
public import MicroSimulator.Flow.Shallow.Steady /- IsShallow, flow -/

/-!
# The shallow flow between two ends

Where the ports of a device lie at its two ends, one pressure stands at each end. With no wall in
its way and at one height of the gap, the pressure would fall along a line from one end to the
other. This module proves that the fluid moves as if it did in any device: the steady shallow flow
is the one that an even force along the axis drives, `Device.isShallow_flow_uniformVelocity`.

The reason is that a flow carries the same amount through every cross-section. The work that a
pressure does on a flow is therefore the same however the pressure falls from one end to the other,
and it may as well fall along a line, `Device.inner_slope_of_ends`.

For the same reason one factor, `Device.gain`, turns the speed that a port states into the force
that makes the port carry it, `Device.inner_slope_flow_gain`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ContDiff Gradient RealInnerProductSpace

namespace MicroSimulator.Device

variable {σ : Type*} {device : Device σ} {axis : Fin 3} {a b : ℝ} {level : σ → ℝ} {low high : ℝ}

/-- **A field does to a flow what the straight slope between its ends does.** -/
theorem inner_slope_of_ends (bounded : Bornology.IsBounded device.Ω) (ordered : a < b)
    (within : ∀ x ∈ device.Ω, x axis ∈ Ioo a b) (sides : ∀ i, ∀ x ∈ device.port i,
      x axis = a ∧ level i = low ∨ x axis = b ∧ level i = high) {q : device.SoluteField}
    (q_mem : q ∈ device.solutes level) (w : device.Flow) :
    ⟪q.snd, w.1⟫ = (high - low) / (b - a) *
      ⟪device.uniformVelocity (EuclideanSpace.single axis 1), w.1⟫ := by
  have finite : IsFiniteMeasure device.volume := ⟨by simpa using bounded.measure_lt_top⟩
  obtain ⟨χ, χ_smooth, χ_compact, χ_one⟩ := exists_cutoff bounded.closure
  obtain ⟨h, C, smooth, at_low, at_high, slope_le, tends⟩ := exists_ramps ordered low high
  let e : ℝ³ := EuclideanSpace.single axis 1
  let s : ℝ := (high - low) / (b - a)
  have test (n) := isTestSolute_ramp sides χ_smooth χ_compact
    (fun i x x_mem => χ_one x (frontier_subset_closure (device.port_subset i x_mem)))
      (smooth n) (at_low n) (at_high n)
  -- inside the device the slope of a ramp is that of its height
  have slope (n) {x : ℝ³} (x_mem : x ∈ device.Ω) :
      ∇ (fun x => χ x * h n (x axis)) x = deriv (h n) (x axis) • e := by
    refine HasGradientAt.gradient ?_
    have outer := ((smooth n).differentiable (by simp) (x axis)).hasDerivAt.comp_hasFDerivAt x
      (EuclideanSpace.proj axis : ℝ³ →L[ℝ] ℝ).hasFDerivAt
    rw [hasGradientAt_iff_hasFDerivAt]
    refine (outer.congr_fderiv ?_).congr_of_eventuallyEq ?_
    · ext v
      simp [e, EuclideanSpace.inner_single_left]
    · filter_upwards [χ_one x (subset_closure x_mem)] with y one
      simp [one]
  have each (n) : ⟪q.snd, w.1⟫ = ∫ x in device.Ω, deriv (h n) (x axis) * ⟪w.1 x, e⟫ := by
    rw [inner_slope_eq q_mem (test n).pair_mem w, real_inner_comm, (test n).inner_slope]
    refine setIntegral_congr_fun device.open_Ω.measurableSet fun x x_mem => ?_
    simp only [slope n x_mem, real_inner_smul_right]
  have integrable : Integrable (fun x => ⟪w.1 x, e⟫) device.volume :=
    ((Lp.memLp w.1).integrable one_le_two).inner_const e
  have limit : Tendsto (fun n => ∫ x in device.Ω, deriv (h n) (x axis) * ⟪w.1 x, e⟫) atTop
      (𝓝 (∫ x in device.Ω, s * ⟪w.1 x, e⟫)) := by
    refine tendsto_integral_of_dominated_convergence (fun x => C * ‖⟪w.1 x, e⟫‖) (fun n => ?_)
      (integrable.norm.const_mul C) (fun n => .of_forall fun x => ?_) ?_
    · exact ((((smooth n).continuous_deriv (by simp)).comp
        (contDiff_coordinate axis).continuous).aestronglyMeasurable).mul integrable.1
    · rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (slope_le n _) (norm_nonneg _)
    · filter_upwards [ae_restrict_mem device.open_Ω.measurableSet] with x x_mem
      exact (tends _ (within x x_mem)).mul_const _
  rw [tendsto_nhds_unique (tendsto_const_nhds.congr each) limit, integral_const_mul, L2.inner_def]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [device.coeFn_uniformVelocity e] with x same
  rw [same, real_inner_comm]

/-- A uniform velocity along an axis is a multiple of that of speed one. -/
theorem uniformVelocity_single [IsFiniteMeasure device.volume] (s : ℝ) :
    device.uniformVelocity (EuclideanSpace.single axis s) =
      s • device.uniformVelocity (EuclideanSpace.single axis 1) := by
  have scaled : EuclideanSpace.single axis s = s • (EuclideanSpace.single axis 1 : ℝ³) := by
    ext i
    by_cases i_eq : i = axis <;> simp [i_eq]
  rw [scaled, uniformVelocity_eq, uniformVelocity_eq, map_smul]

/-- **An even force drives the flow between two ends.** The steady shallow flow is the one that the
force `(low - high) / (b - a)` along the axis drives, the same at every place. -/
theorem isShallow_flow_uniformVelocity (R : Resistance device)
    (bounded : Bornology.IsBounded device.Ω) (ordered : a < b)
    (within : ∀ x ∈ device.Ω, x axis ∈ Ioo a b) (sides : ∀ i, ∀ x ∈ device.port i,
      x axis = a ∧ level i = low ∨ x axis = b ∧ level i = high) :
    IsShallow R level (R.flow (device.uniformVelocity
      (EuclideanSpace.single axis ((low - high) / (b - a))))) := by
  have finite : IsFiniteMeasure device.volume := ⟨by simpa using bounded.measure_lt_top⟩
  obtain ⟨q, q_mem⟩ := device.nonempty_solutes_of_sides axis ordered low high sides bounded.closure
    fun i => (device.port_subset i).trans frontier_subset_closure
  refine ⟨q, q_mem, fun w => ?_⟩
  rw [Resistance.inner_flow, inner_slope_of_ends bounded ordered within sides q_mem,
    uniformVelocity_single, real_inner_smul_left]
  ring

variable (axis) in
/-- **What a stated speed is multiplied by** to be the force that drives it, for a port of the area
`A` at a distance `L` from the other: `A L` over the work that a force of one does on the flow that
it drives. -/
noncomputable def gain (R : Resistance device) (A L : ℝ) : ℝ :=
  let f := device.uniformVelocity (EuclideanSpace.single axis 1)
  A * L / ⟪f, (R.flow f).1⟫

/-- **So driven, the flow carries the stated speed through the port.** What a flow brings in through
the ports at one end is what it does to a field that falls by one from that end to the other. This
one brings in `s A`, if any fluid gets through. -/
theorem inner_slope_flow_gain (R : Resistance device) (bounded : Bornology.IsBounded device.Ω)
    (ordered : a < b) (within : ∀ x ∈ device.Ω, x axis ∈ Ioo a b)
    (sides : ∀ i, ∀ x ∈ device.port i,
      x axis = a ∧ level i = low ∨ x axis = b ∧ level i = high) {q : device.SoluteField}
    (q_mem : q ∈ device.solutes level)
    (through : R.flow (device.uniformVelocity (EuclideanSpace.single axis 1)) ≠ 0) (s A : ℝ) :
    -⟪q.snd, (R.flow (device.uniformVelocity
      (EuclideanSpace.single axis (gain axis R A (b - a) * s)))).1⟫ =
        (low - high) * (s * A) := by
  have finite : IsFiniteMeasure device.volume := ⟨by simpa using bounded.measure_lt_top⟩
  set f := device.uniformVelocity (EuclideanSpace.single axis 1) with f_eq
  have work : ⟪f, (R.flow f).1⟫ ≠ 0 := by
    rw [← Resistance.inner_flow]
    exact ((mul_pos R.least_pos (pow_pos (norm_pos_iff.mpr
      (Subtype.coe_ne_coe.mpr through)) 2)).trans_le (R.least_le _)).ne'
  have wide : b - a ≠ 0 := (sub_pos.mpr ordered).ne'
  rw [uniformVelocity_single, ← f_eq, map_smul, inner_slope_of_ends bounded ordered within sides
    q_mem, ← f_eq, Submodule.coe_smul, real_inner_smul_right, gain, ← f_eq]
  field_simp
  ring

end MicroSimulator.Device
