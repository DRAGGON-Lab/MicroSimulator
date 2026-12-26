module

public import MicroSimulator.Cells.Rod /- Rod -/
public import MicroSimulator.Device.Basic /- Device -/
public import Mathlib.MeasureTheory.Integral.Bochner.Set /- integrals over the device -/

/-!
# The surroundings of a cell

A cell reads the fields around it, and acts on them, over a region and not at a point. A *kernel*
gives each point `x` the weight `w(x)` that a cell has there. The weights lie in the fluid, are not
negative, and sum to one for a cell whose center is in the device, so that what a cell spreads all
arrives and a uniform field reads as its own value,

  `read f = ∫_Ω w(x) f(x) dx`.

The weights follow the whole rod, and may follow the device as well, since those beside a wall leave
out what is behind it.
-/

@[expose] public section

open MeasureTheory

namespace MicroSimulator

/-- **Kernels.** The weight that a cell has at each point of a device. -/
structure Kernel {σ : Type*} (device : Device σ) where
  /-- `w`, the weight of a rod at a point -/
  w : Rod → ℝ³ → ℝ
  /-- a weight is not negative -/
  nonneg : ∀ rod x, 0 ≤ w rod x
  /-- the weights lie in the fluid -/
  supported : ∀ rod, ∀ x ∉ device.Ω, w rod x = 0
  /-- the weights can be summed -/
  integrable : ∀ rod, Integrable (w rod)
  /-- the weights of a cell in the device sum to one -/
  integral_eq_one : ∀ rod : Rod, rod.x ∈ device.Ω → ∫ x, w rod x = 1

/-- **What a cell reads** of a field `f`, `∫_Ω w f`. -/
noncomputable def Kernel.read {σ : Type*} {device : Device σ} (kernel : Kernel device)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (rod : Rod) (f : ℝ³ → E) : E :=
  ∫ x in device.Ω, kernel.w rod x • f x

end MicroSimulator
