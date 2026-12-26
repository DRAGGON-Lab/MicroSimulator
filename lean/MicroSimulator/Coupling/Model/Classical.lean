module

public import MicroSimulator.Cells.Rod /- Rod, B -/
public import MicroSimulator.Flow.Drag /- DragBalance -/
public import MicroSimulator.Flow.Stokes.Equation /- StokesBrinkmanFlow -/
public import MicroSimulator.Growth.LoadResponse /- LoadResponse -/
public import MicroSimulator.Growth.Monod /- monod -/
public import MicroSimulator.Growth.YieldingLength /- yieldRate, yieldDelay -/
public import MicroSimulator.Transport.Equation /- Transport -/
public import Mathlib.Analysis.Calculus.Deriv.Add /- deriv_add_const -/
public import Mathlib.Analysis.Calculus.Deriv.Mul /- deriv_const_mul_field -/

/-!
# Classical solutions of the coupled model

`CoupledModel` states the laws of a model of any contents, weakly, and `Solution` what it is to
solve them. Here they are written for smooth fields as the differential equations that a paper would
give, for one nutrient, Monod growth, and cells that nothing holds in place or makes swim. In this
form the balances between the parts can be read off.

1. *The flow carries the solute.* The velocity of transport is the velocity of the flow.
2. *The solute sets the nominal growth.* Each cell samples the concentration around it through a
   kernel `w` of fixed physical size, `c̄ = ∫ w c`, and its nominal rate is the Monod rate at
   `c̄`.
3. *The load sets the growth that happens.* The contacts of cells with each other and with walls,
   and the links that hold cells to walls, are rows `j`, each with its force `g_j`, the direction
   `n_ij` in which it pushes cell `i`, and its lever `Λ_ij` on the cell's length, as in
   `Complementarity`. A contact only pushes; a link also pulls, and either can stretch a cell. The
   axial load of a cell is what presses it, `F_i = max(Σ_j Λ_ij g_j, 0)`. Its length at rest `R`
   grows at the nominal rate times the load response at that load, and its compression `C` follows
   the load with a delay `τ`, as in `YieldingLength`,

     `dR/dt = g(c̄) · (R + 2r) · f(F)`,   `l = R - C`,   `dC/dt = (l F / K_a - C) / τ`.

4. *The growth that happens sets the uptake.* The biomass `B_i` of a cell is that of its length at
   rest, so a load that shortens a cell takes none of it. A cell removes solute, through the same
   kernel, at its rate of biomass gain over the yield `Y`:

     `s = -Σ_i w_i (dB_i/dt) / Y`.

5. *The flow carries the cells.* A cell reads the fluid's velocity through its kernel,
   `u_i = ∫ w_i u`, and its center moves at the velocity `v_i` of `Drag`, at which the fluid's drag
   and the friction of the surfaces that press on it balance the force of its contacts and links,
   `Σ_j g_j n_ij`.
6. *The cells drag on the flow.* Each cell spreads its mean drag `ζ_i`, a third of the trace of
   its drag, and the force `F_i = Z_i (u_i - v_i)` it feels through its kernel, as the drag density
   and the source of the flow:

     `d = Σ_i ζ_i w_i / μ`,   `s = Σ_i (ζ_i u_i - F_i) w_i / μ`.

The kernel is the same for reading and for spreading, lies in the fluid, and integrates to one, so
what a cell takes is what the fluid loses. Three consequences are proved here. The solute removed
from the device is the biomass gained over the yield, `nutrient_balance`. A cell whose load stalls
its growth removes none, `deriv_B_eq_zero_of_stalled`. And the fluid receives the opposite of the
force it exerts on the cells, `momentum_exchange`.

The model says what the contacts and links do to the cells and not how their forces are found, which
is the problem `Complementarity` states. Its cells are free to move; a cell that is held in place is
a wall to the others.

The split of a cell's force in link 6 puts the drag on the fluid's own velocity, which keeps the
flow solve stable however hard the cells drag. It does not change the force: where the fluid's
velocity is the one the cell read, the drag term and the source together are `-F_i`, the opposite
of the force on the cell.
-/

@[expose] public section

open Real MeasureTheory

namespace MicroSimulator

/-- **Classical solutions.** A device with its flow, the transport of one nutrient, and cells
indexed by `κ` with contacts and links indexed by `ι`, joined as the module docstring lists. -/
structure ClassicalSolution {σ : Type*} (device : Device σ) (κ ι : Type*) [Fintype κ] [Fintype ι]
    where
  /-- the flow at each time -/
  flow : ℝ → StokesBrinkmanFlow device
  /-- the transport of the nutrient -/
  transport : Transport device
  /-- the rod of each cell at each time -/
  rod : κ → ℝ → Rod
  /-- the rod each cell would be at each time with no load on it, whose biomass is the cell's -/
  rest : κ → ℝ → Rod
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
  /-- `stiffness`, the axial stiffness of a cell -/
  stiffness : ℝ
  /-- `g`, the force of each contact, and of each link along each axis, at each time -/
  g : ι → ℝ → ℝ
  /-- `n`, the direction in which each force pushes each cell, zero for a cell it does not act
  on -/
  n : κ → ι → ℝ → ℝ³
  /-- `Λ`, the lever of each force on the length of each cell -/
  Λ : κ → ι → ℝ → ℝ
  /-- the balance of forces on each cell at each time: its drag, the friction on it, the fluid's
  velocity it reads, and the force of its contacts and links -/
  balance : κ → ℝ → DragBalance
  /-- the yield is positive -/
  Y_pos : 0 < Y
  /-- a kernel lies in the fluid -/
  supported : ∀ i t, ∀ x ∉ device.Ω, w i t x = 0
  /-- a kernel can be integrated -/
  integrable_w : ∀ i t, Integrable (w i t)
  /-- a kernel integrates to one -/
  integral_w : ∀ i t, ∫ x, w i t x = 1
  /-- the fluid's velocity can be read through a kernel -/
  integrable_read : ∀ i t, Integrable fun x => w i t x • (flow t).u x
  /-- cells keep their radius -/
  radius : ∀ i t, (rest i t).r = (rest i 0).r
  /-- a load takes nothing from the radius -/
  radius_under_load : ∀ i t, (rod i t).r = (rest i t).r
  /-- a load shortens a cell, against the drag of the fluid along its axis -/
  yields : ∀ i t, HasDerivAt (fun τ => (rest i τ).l - (rod i τ).l)
    (yieldRate (rod i t).l ((rest i t).l - (rod i t).l) (max (∑ j, Λ i j t * g j t) 0) stiffness
      (yieldDelay (balance i t).ζAlong (rod i t).L stiffness)) t
  /-- the flow carries the solute -/
  carries : ∀ t, transport.u t = (flow t).u
  /-- the full length at rest, and with it the biomass, grows at the Monod rate of the sampled
  concentration, times the load response -/
  elongates : ∀ i t,
    HasDerivAt (fun τ => (rest i τ).l)
      (monod gMax K (∫ x, w i t x * transport.c t x) * (rest i t).L *
        f (max (∑ j, Λ i j t * g j t) 0)) t
  /-- cells remove the nutrient at their rate of biomass gain over the yield -/
  uptake : ∀ t x, transport.s t x = -∑ i, w i t x * (deriv (fun τ => (rest i τ).B) t / Y)
  /-- the drag on a cell acts along its axis and across it -/
  axis : ∀ i t, (balance i t).p = (rod i t).p
  /-- a cell reads the fluid's velocity through its kernel -/
  reads : ∀ i t, (balance i t).u = ∫ x, w i t x • (flow t).u x
  /-- the contacts and links push on the cells -/
  pressed : ∀ i t, (balance i t).F = ∑ j, g j t • n i j t
  /-- a cell moves at the velocity that balances the forces on it -/
  moves : ∀ i t, HasDerivAt (fun τ => (rod i τ).x) (balance i t).v t
  /-- the cells' drag is the drag density of the flow -/
  drags : ∀ t x, (flow t).d x = ∑ i, (balance i t).meanDrag * w i t x / (flow t).μ
  /-- what the cells exert besides is the source of the flow -/
  pushes : ∀ t x,
    (flow t).s x = ∑ i, (w i t x / (flow t).μ) •
      ((balance i t).meanDrag • (balance i t).u - (balance i t).fluidForce)

namespace ClassicalSolution

variable {σ : Type*} {device : Device σ} {κ ι : Type*} [Fintype κ] [Fintype ι]
  (model : ClassicalSolution device κ ι)

/-- **The axial load** on a cell, `F_i = max(Σ_j Λ_ij g_j, 0)`. -/
noncomputable def load (i : κ) (t : ℝ) : ℝ :=
  max (∑ j, model.Λ i j t * model.g j t) 0

/-- **A load is never negative**, so it is one a load response is defined for. -/
theorem load_nonneg (i : κ) (t : ℝ) : 0 ≤ model.load i t :=
  le_max_right _ _

/-- **A cell is never longer than it is at rest**, if it is not at the start. -/
theorem l_le_rest (stiffness_pos : 0 < model.stiffness) (i : κ)
    (start : (model.rod i 0).l ≤ (model.rest i 0).l) {t : ℝ} (t_nonneg : 0 ≤ t) :
    (model.rod i t).l ≤ (model.rest i t).l :=
  sub_nonneg.mp <| compression_nonneg stiffness_pos (fun t _ => (model.rod i t).l_nonneg)
    (fun t _ => model.load_nonneg i t)
    (fun t _ => div_pos (mul_pos (model.balance i t).ζAlong_pos (model.rod i t).L_pos)
      (mul_pos (by norm_num) stiffness_pos))
    (fun t _ => model.yields i t) (sub_nonneg.mpr start) t_nonneg

/-- **Biomass grows with the length at rest**, `dB/dt = πr² dR/dt`, at constant radius. -/
theorem deriv_B (i : κ) (t : ℝ) :
    deriv (fun τ => (model.rest i τ).B) t =
      π * (model.rest i 0).r ^ 2 * deriv (fun τ => (model.rest i τ).l) t := by
  have biomass : (fun τ => (model.rest i τ).B) =
      fun τ => π * (model.rest i 0).r ^ 2 * ((model.rest i τ).l + 2 * (model.rest i 0).r) := by
    funext τ
    unfold Rod.B
    rw [model.radius i τ]
  rw [biomass, deriv_const_mul_field, deriv_add_const]

/-- **A stalled cell removes no nutrient for growth.** Where the load response is zero, the
cell's biomass does not change. -/
theorem deriv_B_eq_zero_of_stalled (i : κ) (t : ℝ) (stalled : model.f (model.load i t) = 0) :
    deriv (fun τ => (model.rest i τ).B) t = 0 := by
  have stops : model.f (max (∑ j, model.Λ i j t * model.g j t) 0) = 0 := stalled
  rw [model.deriv_B, (model.elongates i t).deriv, stops, mul_zero, mul_zero]

/-- **The nutrient removed is the biomass gained over the yield.** -/
theorem nutrient_balance (t : ℝ) :
    ∫ x, model.transport.s t x = -(∑ i, deriv (fun τ => (model.rest i τ).B) t) / model.Y := by
  have removed : (fun x => model.transport.s t x) =
      fun x => -∑ i, model.w i t x * (deriv (fun τ => (model.rest i τ).B) t / model.Y) := by
    funext x
    exact model.uptake t x
  rw [removed, integral_neg, integral_finsetSum]
  · simp only [integral_mul_const, model.integral_w, one_mul]
    rw [← Finset.sum_div, neg_div]
  · intro i _
    exact (model.integrable_w i t).mul_const _

/-- **The fluid receives the opposite of the force it exerts on the cells.** The force density that
the drag and the source of the cells add to the balance of the fluid, `μ (s - d u)`, comes over all
of space to `-Σ_i F_i`, the forces of the fluid on the cells with their signs turned: what each
cell's drag takes from the fluid is what its source returns, because it reads the fluid's velocity
through the kernel it spreads with. -/
theorem momentum_exchange (t : ℝ) :
    ∫ x, (model.flow t).μ •
        ((model.flow t).s x - (model.flow t).d x • (model.flow t).u x) =
      -∑ i, (model.balance i t).fluidForce := by
  have μ_ne_zero : (model.flow t).μ ≠ 0 := (model.flow t).μ_pos.ne'
  have density : (fun x => (model.flow t).μ •
        ((model.flow t).s x - (model.flow t).d x • (model.flow t).u x)) =
      fun x => ∑ i, (model.w i t x •
          ((model.balance i t).meanDrag • (model.balance i t).u - (model.balance i t).fluidForce) -
        (model.balance i t).meanDrag • (model.w i t x • (model.flow t).u x)) := by
    funext x
    rw [model.pushes, model.drags, smul_sub, Finset.smul_sum, Finset.sum_smul, Finset.smul_sum,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_smul, smul_smul, smul_smul, mul_div_cancel₀ _ μ_ne_zero, mul_div_cancel₀ _ μ_ne_zero]
  have spreads : ∀ i, Integrable fun x => model.w i t x •
      ((model.balance i t).meanDrag • (model.balance i t).u - (model.balance i t).fluidForce) :=
    fun i => (model.integrable_w i t).smul_const _
  have takes : ∀ i, Integrable fun x =>
      (model.balance i t).meanDrag • (model.w i t x • (model.flow t).u x) :=
    fun i => (model.integrable_read i t).smul (model.balance i t).meanDrag
  have differs : ∀ i, Integrable fun x => model.w i t x •
      ((model.balance i t).meanDrag • (model.balance i t).u - (model.balance i t).fluidForce) -
        (model.balance i t).meanDrag • (model.w i t x • (model.flow t).u x) :=
    fun i => (spreads i).sub (takes i)
  rw [density, integral_finsetSum _ fun i _ => differs i, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_sub (spreads i) (takes i), integral_smul_const, integral_smul, model.integral_w,
    ← model.reads, one_smul]
  abel

end ClassicalSolution

/-- **The split of a cell's force is exact.** Where the fluid's velocity `u` is the velocity
`u_c` the cell read, the implicit drag `-ζ u` and the source `ζ u_c - F_c` together are `-F_c`,
the opposite of the force the fluid exerts on the cell. -/
theorem exchange_eq_neg_force {ζ : ℝ} {u u_c F_c : ℝ³} (settled : u = u_c) :
    -(ζ • u) + (ζ • u_c - F_c) = -F_c := by
  rw [settled]
  module

end MicroSimulator
