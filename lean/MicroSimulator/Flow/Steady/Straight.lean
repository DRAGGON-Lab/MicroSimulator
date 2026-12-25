module

public import MicroSimulator.Flow.Steady.Slab /- inner_slope_of_slab, uniformVelocity -/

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
  have whole : device.slab axis a b = device.Ω := inter_eq_left.mpr within
  have all : device.volume.restrict device.Ω = device.volume :=
    Measure.restrict_eq_self_of_ae_mem (device.ae_mem_of_alone alone)
  rw [inner_slope_of_slab bounded ordered (fun i x x_mem => (sides i x x_mem).imp
    (And.imp_left Eq.le) (And.imp_left Eq.ge)) q_mem w, whole, all, L2.inner_def]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [device.coeFn_uniformVelocity (EuclideanSpace.single axis 1)] with x same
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
  obtain ⟨q, q_mem⟩ := device.nonempty_solutes_of_sides axis ordered low high
    (fun i x x_mem => (sides i x x_mem).imp (And.imp_left Eq.le) (And.imp_left Eq.ge))
    bounded.closure fun i => (device.port_subset i).trans frontier_subset_closure
  refine ⟨q, q_mem, fun W => ?_⟩
  have work := inner_slope_of_ends alone bounded ordered within sides q_mem (R.velocity W)
  rw [Resistance.inner_motion, uniformVelocity_single, real_inner_smul_left]
  refine Eq.trans ?_ (congrArg Neg.neg work).symm
  change _ = -((high - low) / (b - a) *
    ⟪device.uniformVelocity (EuclideanSpace.single axis 1), W.1.fst⟫)
  ring

end MicroSimulator.Device
