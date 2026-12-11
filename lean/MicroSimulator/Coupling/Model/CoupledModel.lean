module

public import MicroSimulator.Cells.Rod /- Rod, B -/
public import MicroSimulator.Flow.Model.StokesBrinkman /- StokesBrinkmanFlow -/
public import MicroSimulator.Growth.Model.LoadResponse /- LoadResponse -/
public import MicroSimulator.Growth.Model.Monod /- monod -/
public import MicroSimulator.Transport.Model.Equation /- Transport -/
public import Mathlib.Analysis.Calculus.Deriv.Add /- deriv_add_const -/
public import Mathlib.Analysis.Calculus.Deriv.Mul /- deriv_const_mul_field -/

/-!
# The coupled model

The calculations of a device are joined by what each passes to the others.

1. *The flow carries the solute.* The velocity of transport is the velocity of the flow.
2. *The solute sets the nominal growth.* Each cell samples the concentration around it through a
   kernel `w` of fixed physical size, `c̄ = ∫ w c`, and its nominal rate is the Monod rate at
   `c̄`.
3. *The load sets the growth that happens.* The centerline elongates at the nominal rate times
   the load response at the cell's axial load,

     `dl/dt = g(c̄) · l · f(F)`.

4. *The growth that happens sets the uptake.* A cell removes solute, through the same kernel, at
   its rate of biomass gain over the yield `Y`:

     `s = -Σ_i w_i (dB_i/dt) / Y`.

5. *The cells drag on the flow.* Each cell spreads its mean drag `ζ` and the force it feels
   through its kernel, as the drag density and the source of the flow:

     `d = Σ_i ζ_i w_i / μ`,   `s = Σ_i (ζ_i u_i - F_i) w_i / μ`,

   where `u_i` is the fluid velocity the cell read and `F_i` the force the fluid exerts on it.

The kernel is the same for reading and for spreading, and it integrates to one, so what a cell
takes is what the fluid loses. Two consequences are proved here. The solute removed from the
device is the biomass gained over the yield, and a cell whose load stalls its growth removes
none.

The split of a cell's force in link 5 puts the drag on the fluid's own velocity, which keeps the
flow solve stable however hard the cells drag. It does not change the force: where the fluid's
velocity is the one the cell read, the drag term and the source together are `-F_i`, the opposite
of the force on the cell.
-/

@[expose] public section

open Real MeasureTheory

namespace MicroSimulator

open Numerics

/-- **The coupled model.** A device with its flow, the transport of one nutrient, and cells
indexed by `κ`, joined by the five links of the module docstring. -/
structure CoupledModel {σ : Type*} (device : Device σ) (κ : Type*) [Fintype κ] where
  /-- the flow at each time -/
  flow : ℝ → StokesBrinkmanFlow device
  /-- the transport of the nutrient -/
  transport : Transport device
  /-- the rod of each cell at each time -/
  rod : κ → ℝ → Rod
  /-- `w`, the kernel through which each cell reads and feeds the fluid -/
  w : κ → ℝ → ℝ³ → ℝ
  /-- `gMax`, the maximum growth rate -/
  gMax : ℝ
  /-- `K`, the half-saturation concentration -/
  K : ℝ
  /-- `Y`, the yield: biomass gained per amount of nutrient removed -/
  Y : ℝ
  /-- `f`, the load response -/
  f : LoadResponse
  /-- `F`, the axial load on each cell at each time -/
  F : κ → ℝ → ℝ
  /-- `ζ`, the mean drag of each cell at each time -/
  ζ : κ → ℝ → ℝ
  /-- the fluid velocity each cell read at each time -/
  read : κ → ℝ → ℝ³
  /-- the force the fluid exerts on each cell at each time -/
  fluidForce : κ → ℝ → ℝ³
  /-- the yield is positive -/
  Y_pos : 0 < Y
  /-- a kernel can be integrated -/
  integrable_w : ∀ i t, Integrable (w i t)
  /-- a kernel integrates to one -/
  integral_w : ∀ i t, ∫ x, w i t x = 1
  /-- cells keep their radius -/
  radius : ∀ i t, (rod i t).r = (rod i 0).r
  /-- the flow carries the solute -/
  carries : ∀ t, transport.u t = (flow t).u
  /-- the centerline elongates at the Monod rate of the sampled concentration, times the load
  response -/
  elongates : ∀ i t,
    deriv (fun τ => (rod i τ).l) t =
      monod gMax K (∫ x, w i t x * transport.c t x) * (rod i t).l * f (F i t)
  /-- cells remove the nutrient at their rate of biomass gain over the yield -/
  uptake : ∀ t x, transport.s t x = -∑ i, w i t x * (deriv (fun τ => (rod i τ).B) t / Y)
  /-- the cells' drag is the drag density of the flow -/
  drags : ∀ t x, (flow t).d x = ∑ i, ζ i t * w i t x / (flow t).μ
  /-- what the cells exert besides is the source of the flow -/
  pushes : ∀ t x,
    (flow t).s x = ∑ i, (w i t x / (flow t).μ) • (ζ i t • read i t - fluidForce i t)

namespace CoupledModel

variable {σ : Type*} {device : Device σ} {κ : Type*} [Fintype κ] (model : CoupledModel device κ)

/-- **Biomass grows with the centerline**, `dB/dt = πr² dl/dt`, at constant radius. -/
theorem deriv_B (i : κ) (t : ℝ) :
    deriv (fun τ => (model.rod i τ).B) t =
      π * (model.rod i 0).r ^ 2 * deriv (fun τ => (model.rod i τ).l) t := by
  have biomass : (fun τ => (model.rod i τ).B) =
      fun τ => π * (model.rod i 0).r ^ 2 * ((model.rod i τ).l + 2 * (model.rod i 0).r) := by
    funext τ
    unfold Rod.B
    rw [model.radius i τ]
  rw [biomass, deriv_const_mul_field, deriv_add_const]

/-- **A stalled cell removes no nutrient for growth.** Where the load response is zero, the
cell's biomass does not change. -/
theorem deriv_B_eq_zero_of_stalled (i : κ) (t : ℝ) (stalled : model.f (model.F i t) = 0) :
    deriv (fun τ => (model.rod i τ).B) t = 0 := by
  rw [model.deriv_B, model.elongates, stalled, mul_zero, mul_zero]

/-- **The nutrient removed is the biomass gained over the yield.** -/
theorem nutrient_balance (t : ℝ) :
    ∫ x, model.transport.s t x = -(∑ i, deriv (fun τ => (model.rod i τ).B) t) / model.Y := by
  have removed : (fun x => model.transport.s t x) =
      fun x => -∑ i, model.w i t x * (deriv (fun τ => (model.rod i τ).B) t / model.Y) := by
    funext x
    exact model.uptake t x
  rw [removed, integral_neg, integral_finsetSum]
  · simp only [integral_mul_const, model.integral_w, one_mul]
    rw [← Finset.sum_div, neg_div]
  · intro i _
    exact (model.integrable_w i t).mul_const _

end CoupledModel

/-- **The split of a cell's force is exact.** Where the fluid's velocity `u` is the velocity
`u_c` the cell read, the implicit drag `-ζ u` and the source `ζ u_c - F_c` together are `-F_c`,
the opposite of the force the fluid exerts on the cell. -/
theorem exchange_eq_neg_force {ζ : ℝ} {u u_c F_c : ℝ³} (settled : u = u_c) :
    -(ζ • u) + (ζ • u_c - F_c) = -F_c := by
  rw [settled]
  module

end MicroSimulator
