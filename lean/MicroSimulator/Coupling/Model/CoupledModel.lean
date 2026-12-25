module

public import MicroSimulator.Coupling.Model.State /- Instant, Posture -/
public import MicroSimulator.Flow.Law /- FlowLaw, Body -/
public import MicroSimulator.Flow.Drift.Jeffery /- jefferyRate -/
public import MicroSimulator.Growth.LoadResponse /- LoadResponse -/
public import MicroSimulator.Growth.YieldingLength /- yieldRate, yieldDelay -/
public import MicroSimulator.Mechanics.Drag.Law /- DragLaw -/
public import MicroSimulator.Mechanics.Swimming /- swimming -/
public import MicroSimulator.Transport.Signals.Overflow /- overflow -/
public import Mathlib.MeasureTheory.Constructions.UnitInterval /- the uniform distribution -/
public import Mathlib.Probability.Distributions.Exponential /- expMeasure -/
public import Mathlib.Probability.ProductMeasure /- infinitePi -/

/-!
# The coupled model

A *model* is what its user chooses: the rules of the cells, the laws of contact, drag, and flow, the
kernels through which cells and fluid meet, how signals diffuse and what they stand at in the ports,
and the events that can happen. This file says what a model holds, and what its laws make of one
instant. `Solution` and `History` put instants together in time.

The calculations of a device are joined by what each passes to the others.

1. *The signals set the nominal growth.* A cell reads the concentrations around it through the
   *exchange kernel*, `c̄ = ∫ w c`, and its rules see them.
2. *The load sets the growth that happens.* The biomass of a cell grows at the rate `g f(F)`, for
   the nominal rate `g` and the response `f` to its load `F`. The radius stays, so the length at
   rest `R` takes all of it,

     `dR/dt = g (R + 2r) f(F)`.

   A coccus, whose `R` is zero, therefore grows. The load also shortens the cell, towards the length
   `R / (1 + F / K_a)` and with the delay of `YieldingLength`.
3. *The growth that happens sets the exchange.* What a cell gives to the fluid or takes from it may
   depend on `dB/dt = πr² dR/dt`. A release is spread by the exchange kernel. An uptake is taken in
   proportion to what is there as well, `w c / ∫ w c`, so that a place that holds nothing gives
   nothing.
4. *The flow carries the cells.* A cell reads the fluid's velocity through the *drag kernel*. It
   moves at the velocity at which its drag, the friction on it, its thrust if it swims, and the
   force of its contacts balance, and turns as `Jeffery` says, with the moment of its contacts
   besides. The gradient that turns it is a difference and not a derivative: what the cell reads one
   radius to one side of it, less what it reads one radius to the other, over the distance. At the
   corner of a wall the velocity of the fluid has no bound and its derivative no mean, while both
   of these readings are finite.
5. *The cells hold back the flow.* Each spreads the opposite of the fluid's force on it, `-F_c`,
   through the drag kernel. It is split in two, `-F_c = -ζ u + (ζ u - F_c)`, so that the drag `ζ`
   acts on the fluid's own velocity.
6. *The cells change what the signals meet.* A signal diffuses more slowly among cells, and the
   biomass of cells breaks it down, both by how much of the *crowd kernel* covers a place.
7. *The ports carry the signals into the reservoirs and out of them.* A reservoir is a place of its
   own in the volume of the device, and holds as much there as its volume. Fresh liquid is fed into
   it, and what the ports do not draw of that runs over, at the concentration of the reservoir.

## Events

Whatever happens at once happens to one cell, though others may feel it: a division, a tumble, a
reaction, a death, a change of strain, a link that binds, a joint that lets go. Four functions
describe the events of a model.

* The *hazard* of a cell is the rate at which its random events happen, one rate for each sort of
  them, such as tumbles. A random number, its *wait*, is drawn for each event from the exponential
  distribution, and the event happens when the integral of the hazard reaches it. Every sort has a
  clock of its own, so how often one happens is a matter of its own rate alone.
* The *margins* of a cell say how far past the boundary of each condition it is. A condition is of a
  *kind*, such as division or death, and its event happens as soon as its margin is zero. A cell
  that divides at the length `L` has the margin `l - L`.
* The *jump* is the state that an event on a condition leaves, and the *chance* that which a random
  event leaves. Each draws on more random numbers for what they decide: where a division falls, how
  far a daughter turns, which way a cell faces after a tumble.
* What an event leaves can jump with the state. A daughter that lies across its parent's axis, in a
  direction that is drawn, has no such direction where the one drawn is that axis, and near it the
  least turn of the parent decides which way she lies. A model says when an event is *on an edge*
  like this one.

The numbers for a random event are found by the name of the cell and how many events of its sort the
cell has had, and those for a division by the name alone, since a cell divides once. An event on a
condition that keeps its cell, such as a change of strain, draws no numbers. So what a cell draws
does not depend on what other cells do in the meantime, no number is used twice, and what a division
draws does not depend on how often the cell has tumbled or changed its strain.

## What a model does not hold yet

The level of a signal in a port is a function of the time. It can follow which way a given flow goes
through the port, but not a flow that answers the cells.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped Gradient NNReal RealInnerProductSpace

namespace MicroSimulator

/-- **Draws**: for each cell, each sort of random event, and each number `k`, what is drawn for the
event of that sort that comes after `k` others: a wait, and a sequence of numbers between zero and
one that decide what the event does. What is drawn for the division of the cell, which comes once
and does not wait, is that of `none`. -/
abbrev Draws (η : Type*) := Name × Option (η × ℕ) → ℝ × (ℕ → unitInterval)

/-- **The distribution of the draws.** All are independent. Each wait is exponential, of mean one,
and each other number is uniform. -/
noncomputable def Draws.law {η : Type*} : Measure (Draws η) :=
  Measure.infinitePi fun _ =>
    (expMeasure 1).prod (Measure.infinitePi fun _ => (volume : Measure unitInterval))

/-- **Events**: when they happen to each cell, and what they do. -/
structure Events {σ : Type*} (device : Device σ) (κ ξ η M : Type*) [DecidableEq η] where
  /-- the kinds of condition that end in an event -/
  Kind : Type
  /-- the rate of a cell's random events of each sort -/
  hazard : ∀ now : Posture device κ ξ η M, now.alive → η → ℝ
  /-- how far a cell is past the boundary of a condition of each kind, negative before it -/
  margin : ∀ now : Posture device κ ξ η M, now.alive → Kind → ℝ
  /-- the state that an event on a condition leaves, by the numbers drawn for it -/
  jump : ∀ now : Posture device κ ξ η M, now.alive → (ℕ → unitInterval) → State device κ ξ η M
  /-- the state that a random event of each sort leaves, by the numbers drawn for it -/
  chance : ∀ now : Posture device κ ξ η M, now.alive → η → (ℕ → unitInterval) →
    State device κ ξ η M
  /-- the numbers drawn for an event of some cause leave it on an edge, where the least change of
  the state changes much of what the event leaves -/
  OnEdge : ∀ now : Posture device κ ξ η M, now.alive → Kind ⊕ η → (ℕ → unitInterval) → Prop
  /-- a rate is not negative -/
  hazard_nonneg : ∀ now i sort, 0 ≤ hazard now i sort
  /-- numbers are drawn only for an event that ends the cell, since they are drawn once -/
  jump_eq : ∀ now i u u', now.IsFresh i → ↑i ∈ (jump now i u).alive →
    jump now i u' = jump now i u
  /-- an event on a condition is one of its cell -/
  after_jump : ∀ now i u, now.IsFresh i → (jump now i u).IsAfterEvent now.toState i
  /-- a random event is one of its cell -/
  after_chance : ∀ now i sort u, (chance now i sort u).IsAfterChance now.toState i sort

/-- **The coupled model.** What a model states of a colony in a device, with signals indexed by
`κ`, species by `ξ`, sorts of random event by `η`, and marks of type `M`. -/
structure CoupledModel {σ : Type*} (device : Device σ) (κ ξ η M : Type*) [DecidableEq η] where
  /-- the rules of the cells -/
  rules : CellRules κ ξ η M
  /-- a mark that holds a cell in place -/
  Fixed : M → Prop
  /-- the law of contact -/
  contact : ContactLaw M
  /-- the law of drag -/
  drag : DragLaw
  /-- the law of flow -/
  flow : FlowLaw device
  /-- the kernel through which a cell reads the flow and acts on it -/
  dragKernel : Kernel device
  /-- the kernels through which a cell reads the flow one radius from it, up or down each axis -/
  besideKernel : Fin 3 → Bool → Kernel device
  /-- the kernel through which a cell reads the signals and exchanges them -/
  exchangeKernel : Kernel device
  /-- the kernel by which a cell's biomass fills the space around it -/
  crowdKernel : Kernel device
  /-- `f`, the load response -/
  f : LoadResponse
  /-- `K_a`, the axial stiffness of a cell -/
  stiffness : ℝ
  /-- `D`, the diffusivity of each signal in the medium -/
  D : κ → ℝ
  /-- how much of its diffusivity a signal keeps at each place among the cells -/
  slowing : ∀ {ι : Type} [Fintype ι], (ι → Rod) → (ι → M) → ℝ³ → ℝ
  /-- the concentration of each signal at each time in each port -/
  level : κ → ℝ → σ → ℝ
  /-- the concentration of each signal in the fresh liquid that each reservoir is fed -/
  feed : κ → ℕ → ℝ≥0
  /-- the events -/
  events : Events device κ ξ η M
  /-- a cell resists its load -/
  stiffness_pos : 0 < stiffness
  /-- every signal diffuses -/
  D_pos : ∀ k, 0 < D k
  /-- cells slow diffusion and do not stop it -/
  slowing_pos : ∀ {ι : Type} [Fintype ι] (rod : ι → Rod) (mark : ι → M) x,
    0 < slowing rod mark x
  /-- cells never speed diffusion -/
  slowing_le_one : ∀ {ι : Type} [Fintype ι] (rod : ι → Rod) (mark : ι → M) x,
    slowing rod mark x ≤ 1
  /-- no concentration is negative in a port -/
  level_nonneg : ∀ k t i, 0 ≤ level k t i

namespace CoupledModel

variable {σ κ ξ η M : Type*} [DecidableEq η] {device : Device σ}
  (model : CoupledModel device κ ξ η M)
  (now : Instant device κ ξ η M) (i : now.alive)

/-- **What the rules of a cell see.** -/
noncomputable def reading : Reading κ ξ η M where
  t := now.t
  c k := model.exchangeKernel.read (now.rod i) (now.c k)
  cell := now.cell i
  rod := now.rod i

/-! ### Growth -/

/-- **How fast a cell lengthens**, `dR/dt = g (R + 2r) f(F)`. -/
noncomputable def elongation : ℝ :=
  model.rules.growth (model.reading now i) * (now.cell i).rest.L * model.f (now.g i).load

/-- **How fast a cell gains biomass**, `dB/dt = πr² dR/dt`. -/
noncomputable def gain : ℝ :=
  Real.pi * (now.cell i).rest.r ^ 2 * model.elongation now i

/-! ### Motion -/

/-- What resists a cell. -/
noncomputable def resistance : Resistance :=
  model.drag.resistance now.rod now.g i

/-- **How fast a load presses a cell shorter**, against the drag of the fluid along its axis. -/
noncomputable def yielding : ℝ :=
  yieldRate (now.rod i).l (now.cell i).C (now.g i).load model.stiffness
    (yieldDelay (model.resistance now i).ζAlong (now.rod i).L model.stiffness)

/-- **The balance of forces on a cell**, with its thrust. -/
noncomputable def balance : DragBalance :=
  ((model.resistance now i).balance (model.dragKernel.read (now.rod i) now.u)
    (now.g i).F).swimming (model.rules.swimming (model.reading now i))

open Classical in
/-- **The velocity of a cell**, zero for one that is held in place. -/
noncomputable def velocity : ℝ³ :=
  if model.Fixed (now.cell i).mark then 0 else (model.balance now i).v

/-- **The velocity gradient that a cell feels** in fluid of the velocity `u`: along each axis, the
difference of what it reads one radius to either side, over the distance between the two. -/
noncomputable def shear (rod : Rod) (u : ℝ³ → ℝ³) : ℝ³ →L[ℝ] ℝ³ :=
  ∑ axis, (EuclideanSpace.proj axis : ℝ³ →L[ℝ] ℝ).smulRight ((1 / (2 * rod.r)) •
    ((model.besideKernel axis true).read rod u - (model.besideKernel axis false).read rod u))

open Classical in
/-- **How fast the axis of a cell turns**, zero for one that is held in place: by the drag of the
fluid, which turns a free cell as Jeffery's equation does, and by the part of the moment of its
contacts that is across the axis. -/
noncomputable def turning : ℝ³ :=
  if model.Fixed (now.cell i).mark then 0 else
    (1 / (model.resistance now i).tumble) •
      ((model.resistance now i).ζTumble •
          jefferyRate (now.rod i).a (model.shear (now.rod i) now.u) (now.rod i).p +
        ((now.g i).Q - ⟪(now.rod i).p, (now.g i).Q⟫ • (now.rod i).p))

/-- **What a cell does to the fluid**: the drag `ζ u`, and besides it `ζ u - F_c`, for the force
`F_c = Z (u + w p - v)` of the fluid on a cell that swims at the speed `w` and moves at the
velocity `v`. -/
noncomputable def body : Body where
  rod := now.rod i
  ζ := (model.balance now i).meanDrag
  F := (model.balance now i).meanDrag • model.dragKernel.read (now.rod i) now.u -
    (model.balance now i).Z ((model.balance now i).u - model.velocity now i)

/-! ### Signals -/

/-- What a cell gives to the fluid of signal `k`, negative for what it takes. -/
noncomputable def exchange (k : κ) : ℝ :=
  model.rules.exchange (model.reading now i) (model.gain now i) k

/-- **How fast the biomass of the cells breaks signal `k` down** at the place `x`, per unit of the
signal there. -/
noncomputable def loss (k : κ) (x : ℝ³) : ℝ :=
  ∑ i, model.rules.degradation (model.reading now i) k * (now.cell i).rest.B *
    model.crowdKernel.w (now.rod i) x

/-- **How fast `∫ c φ` changes** for signal `k` and a test field `φ` that vanishes in the ports, or
stands at one value in all ports of a reservoir: by flow and diffusion, by what the cells break
down, by what runs over from the reservoirs and what they are fed, and by what each cell releases,
spread by its kernel, and takes up, spread by its kernel times what is there. -/
noncomputable def transport (k : κ) (φ : ℝ³ → ℝ) : ℝ :=
  (∫ x, ⟪now.c k x • now.u x - (model.D k *
      model.slowing now.rod (fun i => (now.cell i).mark) x) • now.dc k x, ∇ φ x⟫ ∂device.volume) -
    (∫ x, model.loss now k x * now.c k x * φ x ∂device.volume) -
    (∫ x, device.overflow now.u x * (now.c k x * φ x) ∂device.volume) +
    (∑ j ∈ device.reservoirs.held, device.reservoirs.size j *
      (device.reservoirs.renewal j * model.feed k j * φ (device.reservoirs.mouth j))) +
    ∑ i, (max (model.exchange now i k) 0 * model.exchangeKernel.read (now.rod i) φ -
      max (-model.exchange now i k) 0 *
        (model.exchangeKernel.read (now.rod i) (fun x => now.c k x * φ x) /
          model.exchangeKernel.read (now.rod i) (now.c k)))

end CoupledModel

end MicroSimulator
