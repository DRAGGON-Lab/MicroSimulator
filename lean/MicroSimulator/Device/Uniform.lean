module

public import MicroSimulator.Device.Fields /- volume -/

/-!
# Fluid that moves alike everywhere

A flow between two plates that is driven from one end of a straight channel to the other has one
velocity, averaged over the depth, all through the channel. `Device.uniformVelocity` is that
velocity as a square-integrable field.
-/

@[expose] public noncomputable section

open MeasureTheory

namespace MicroSimulator.Device

variable {σ : Type*} (device : Device σ)

open Classical in
/-- **One velocity everywhere.** In a device without end, where only fluid at rest is
square-integrable, there is none. -/
def uniformVelocity (w : ℝ³) : Lp ℝ³ 2 device.volume :=
  if finite : MemLp (fun _ : ℝ³ => w) 2 device.volume then finite.toLp else 0

/-- It is that velocity at almost every place of a device of finite volume. -/
theorem coeFn_uniformVelocity [IsFiniteMeasure device.volume] (w : ℝ³) :
    device.uniformVelocity w =ᵐ[device.volume] fun _ => w := by
  unfold uniformVelocity
  rw [dite_eq_left (memLp_const w)]
  exact (memLp_const w).coeFn_toLp

/-- Fluid at rest is at rest. -/
theorem uniformVelocity_zero : device.uniformVelocity 0 = 0 := by
  unfold uniformVelocity
  rw [dite_eq_left MemLp.zero']
  exact MemLp.toLp_zero _

/-- In a device of infinite volume there is none but rest. -/
theorem uniformVelocity_eq_zero (endless : ¬ IsFiniteMeasure device.volume) (w : ℝ³) :
    device.uniformVelocity w = 0 := by
  by_cases rest : w = 0
  · rw [rest, uniformVelocity_zero]
  · refine dite_eq_right fun finite => endless ⟨?_⟩
    exact ((memLp_const_iff (by norm_num) (by norm_num)).mp finite).resolve_left rest

/-- In a device of finite volume it varies continuously with the velocity. -/
theorem uniformVelocity_eq [IsFiniteMeasure device.volume] (w : ℝ³) :
    device.uniformVelocity w = Lp.constL 2 device.volume ℝ w :=
  Lp.ext ((device.coeFn_uniformVelocity w).trans (Lp.coeFn_const 2 device.volume w).symm)

end MicroSimulator.Device
