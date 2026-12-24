module

public import MicroSimulator.Device.Fields /- VelocityField -/

/-!
# Fluid that moves alike everywhere

A flow between two plates that is driven from one end of a straight channel to the other has one
velocity, averaged over the depth, all through the channel. `Device.uniformVelocity` is that
velocity as a square-integrable field with its gradient. The gradient is zero, so such a flow turns
no cell.
-/

@[expose] public noncomputable section

open MeasureTheory

namespace MicroSimulator.Device

variable {σ : Type*} (device : Device σ)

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

/-- In a device of finite volume it varies continuously with the velocity. -/
theorem fst_uniformVelocity [IsFiniteMeasure device.volume] (w : ℝ³) :
    (device.uniformVelocity w).fst = Lp.constL 2 device.volume ℝ w :=
  Lp.ext ((device.coeFn_uniformVelocity w).trans (Lp.coeFn_const 2 device.volume w).symm)

end MicroSimulator.Device
