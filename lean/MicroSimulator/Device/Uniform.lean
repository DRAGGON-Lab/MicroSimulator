module

public import MicroSimulator.Device.Fields /- VelocityField -/

/-!
# Fluid that moves alike everywhere

A flow between two plates that is driven from one end of a straight channel to the other has one
velocity, averaged over the depth, all through the channel. `Device.uniform` is that velocity as a
bounded field, which is how the transport of a signal sees it, and `Device.uniformVelocity` as a
square-integrable field with its gradient, which is how a law of flow does. The gradient is zero, so
such a flow turns no cell.
-/

@[expose] public noncomputable section

open MeasureTheory

namespace MicroSimulator.Device

variable {σ : Type*} (device : Device σ)

/-- **One velocity everywhere**, as a bounded field. -/
def uniform : ℝ³ →ₗ[ℝ] Lp ℝ³ ⊤ device.volume where
  toFun w := (memLp_top_const w).toLp
  map_add' w w' := (MemLp.toLp_add (memLp_top_const w) (memLp_top_const w')).symm
  map_smul' a w := (MemLp.toLp_const_smul a (memLp_top_const w)).symm

/-- It is that velocity at almost every place. -/
theorem coeFn_uniform (w : ℝ³) : device.uniform w =ᵐ[device.volume] fun _ => w :=
  (memLp_top_const w).coeFn_toLp

/-- It is at most as fast. -/
theorem norm_uniform_le (w : ℝ³) : ‖device.uniform w‖ ≤ ‖w‖ := by
  refine (Lp.norm_toLp _ (memLp_top_const w)).trans_le ?_
  rw [eLpNorm_exponent_top aestronglyMeasurable_const]
  exact ENNReal.toReal_le_of_le_ofReal (norm_nonneg w)
    (eLpNormEssSup_le_of_ae_bound (.of_forall fun _ => le_rfl))

/-- It varies continuously with the velocity. -/
theorem continuous_uniform : Continuous device.uniform :=
  (device.uniform.mkContinuous 1 fun w => by
    rw [one_mul]
    exact device.norm_uniform_le w).continuous

open Classical in
/-- **One velocity everywhere, with its gradient**, which is zero. In a device without end, where
only fluid at rest is square-integrable, there is none. -/
def uniformVelocity (w : ℝ³) : device.VelocityField :=
  if finite : MemLp (fun _ : ℝ³ => w) 2 device.volume then WithLp.toLp 2 (finite.toLp, 0) else 0

/-- It has no gradient. -/
theorem snd_uniformVelocity (w : ℝ³) : (device.uniformVelocity w).snd = 0 := by
  unfold uniformVelocity
  split_ifs <;> rfl

/-- It is that velocity at almost every place of a device of finite volume. -/
theorem coeFn_uniformVelocity [IsFiniteMeasure device.volume] (w : ℝ³) :
    (device.uniformVelocity w).fst =ᵐ[device.volume] fun _ => w := by
  unfold uniformVelocity
  rw [dite_eq_left (memLp_const w)]
  exact (memLp_const w).coeFn_toLp

/-- Fluid at rest is at rest. -/
theorem coeFn_uniformVelocity_zero :
    (device.uniformVelocity 0).fst =ᵐ[device.volume] fun _ => 0 := by
  unfold uniformVelocity
  rw [dite_eq_left MemLp.zero']
  exact MemLp.zero'.coeFn_toLp

end MicroSimulator.Device
