module

public import MicroSimulator.Device.Channel /- exists_ramps, isTestSolute_ramp -/
public import MicroSimulator.Device.Uniform /- uniformVelocity -/
public import MicroSimulator.Flow.Steady.Balance /- IsSteady, motion -/

/-!
# The steady flow between two ends

Where the ports of a device lie at its two ends, one pressure stands at each end. With no wall in
its way and at one height of the gap, the pressure would fall along a line from one end to the
other. This module proves that the fluid moves as if it did in any device: the steady motion is
the one that an even force along the axis drives, `Device.isSteady_motion_uniformVelocity`.

The reason is that a flow carries the same amount through every cross-section. The work that a
pressure does on a flow is therefore the same however the pressure falls from one end to the other,
and it may as well fall along a line, `Device.inner_slope_of_ends`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ContDiff Gradient RealInnerProductSpace

namespace MicroSimulator.Device

variable {σ : Type*} {device : Device σ} {axis : Fin 3} {a b : ℝ} {level : σ → ℝ} {low high : ℝ}

/-- **A field does to a flow what the straight slope between its ends does.** -/
theorem inner_slope_of_ends (alone : device.reservoirs = .none device.port)
    (bounded : Bornology.IsBounded device.Ω) (ordered : a < b)
    (within : ∀ x ∈ device.Ω, x axis ∈ Ioo a b) (sides : ∀ i, ∀ x ∈ device.port i,
      x axis = a ∧ level i = low ∨ x axis = b ∧ level i = high) {q : device.SoluteField}
    (q_mem : q ∈ device.untied.solutes level) (w : device.Flow) :
    ⟪q.snd, w.1⟫ = (high - low) / (b - a) *
      ⟪device.uniformVelocity (EuclideanSpace.single axis 1), w.1⟫ := by
  have finite : IsFiniteMeasure device.volume := device.isFiniteMeasure_volume bounded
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
  have each (n) : ⟪q.snd, w.1⟫ = ∫ x, deriv (h n) (x axis) * ⟪w.1 x, e⟫ ∂device.volume := by
    rw [inner_slope_eq q_mem (test n).pair_mem w, real_inner_comm, (test n).inner_slope]
    refine integral_congr_ae ?_
    filter_upwards [device.ae_mem_of_alone alone] with x x_mem
    simp only [slope n x_mem, real_inner_smul_right]
  have integrable : Integrable (fun x => ⟪w.1 x, e⟫) device.volume :=
    ((Lp.memLp w.1).integrable one_le_two).inner_const e
  have limit : Tendsto (fun n => ∫ x, deriv (h n) (x axis) * ⟪w.1 x, e⟫ ∂device.volume)
      atTop (𝓝 (∫ x, s * ⟪w.1 x, e⟫ ∂device.volume)) := by
    refine tendsto_integral_of_dominated_convergence (fun x => C * ‖⟪w.1 x, e⟫‖) (fun n => ?_)
      (integrable.norm.const_mul C) (fun n => .of_forall fun x => ?_) ?_
    · exact ((((smooth n).continuous_deriv (by simp)).comp
        (contDiff_coordinate axis).continuous).aestronglyMeasurable).mul integrable.1
    · rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (slope_le n _) (norm_nonneg _)
    · filter_upwards [device.ae_mem_of_alone alone] with x x_mem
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

/-- **An even force drives the flow between two ends.** The steady motion is the one that the
force `(low - high) / (b - a)` along the axis drives, the same at every place. -/
theorem isSteady_motion_uniformVelocity (R : Resistance device)
    (alone : device.reservoirs = .none device.port) (bounded : Bornology.IsBounded device.Ω)
    (ordered : a < b) (within : ∀ x ∈ device.Ω, x axis ∈ Ioo a b) (sides : ∀ i, ∀ x ∈ device.port i,
      x axis = a ∧ level i = low ∨ x axis = b ∧ level i = high) :
    IsSteady R level (R.motion (device.uniformVelocity
      (EuclideanSpace.single axis ((low - high) / (b - a))))) := by
  have finite : IsFiniteMeasure device.volume := device.isFiniteMeasure_volume bounded
  obtain ⟨q, q_mem⟩ := device.nonempty_solutes_of_sides axis ordered low high sides
    bounded.closure fun i => (device.port_subset i).trans frontier_subset_closure
  refine ⟨q, q_mem, fun W => ?_⟩
  have work := inner_slope_of_ends alone bounded ordered within sides q_mem (R.velocity W)
  rw [Resistance.inner_motion, uniformVelocity_single, real_inner_smul_left]
  refine Eq.trans ?_ (congrArg Neg.neg work).symm
  change _ = -((high - low) / (b - a) *
    ⟪device.uniformVelocity (EuclideanSpace.single axis 1), W.1.fst⟫)
  ring

end MicroSimulator.Device
