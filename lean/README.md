# The mathematics of MicroSimulator in Lean

This directory states the mathematical model behind MicroSimulator in Lean 4, using [Mathlib](https://github.com/leanprover-community/mathlib4), and proves theorems about it. The model describes a colony of cells that grow, divide, and push on each other in a fluid that carries nutrients and signals between them. If you are new to Lean, start with [the introduction in the engine's documentation](../docs/engine/formalization.md).

## The model

The code below is quoted from the library, and `-- ...` marks lines left out.

### The state of a colony

A [`Cell`](MicroSimulator/Cells/Cell.lean) is a rod with rounded ends, together with the concentrations of the species inside it. The [`State`](MicroSimulator/Coupling/Model/State.lean) of a colony holds its living cells and the concentration of each signal in the fluid:

```lean
structure State {σ : Type*} (device : Device σ) (κ ξ η M : Type*) where
  /-- the time -/
  t : ℝ
  /-- the names of the cells that are alive -/
  alive : Finset Name
  /-- the cell of each name -/
  cell : alive → Cell ξ η M
  /-- `c`, the concentration of each signal -/
  c : κ → Lp ℝ 2 device.volume
```

The type parameters let one definition serve every model: `κ` indexes the signals, `ξ` the species, and `η` the kinds of random event, while `M` holds what only events can change, such as a cell's strain.

### Flow, signals, and contact

The fluid obeys the [Stokes-Brinkman equations](MicroSimulator/Flow/Stokes/Equation.lean), in which `μ` is the viscosity, `d` the density of the cells' drag, and `s` the force that they exert besides:

```lean
structure IsStokesBrinkman (Ω : Set ℝ³) (μ : ℝ) (d : ℝ³ → ℝ) (s u : ℝ³ → ℝ³) (p : ℝ³ → ℝ) :
    Prop where
  /-- the balance of momentum -/
  momentum : ∀ x ∈ Ω, μ • (Δ u x - d x • u x + s x) - ∇ p x = 0
  /-- the fluid is incompressible -/
  incompressible : ∀ x ∈ Ω, div u x = 0
```

Each signal obeys an [advection-diffusion-reaction equation](MicroSimulator/Transport/Equation.lean). It diffuses, is carried by the flow `u`, is made and lost at the rates `b` and `lam`, and is released or taken up by cells at the rate `s`:

```lean
  equation : ∀ t, ∀ x ∈ device.Ω,
    deriv (fun τ => c τ x) t =
      D * Δ (c t) x - div (fun y => c t y • u t y) x + b t x - lam t x * c t x + s t x
```

These equations need smooth fields, which a device with sharp corners may not have, so the coupled model uses their weak forms, [`FlowLaw.resisted`](MicroSimulator/Flow/Steady/AmongBodies.lean) and [`CoupledModel.transport`](MicroSimulator/Coupling/Model/CoupledModel.lean). The same weak form covers shallow flow, where the friction of the floor and ceiling takes the place of viscosity.

Two cells that overlap push each other apart [like springs](MicroSimulator/Mechanics/Contact/Force/PairForce.lean), and the load on a cell slows its growth.

### The coupled model

A [`CoupledModel`](MicroSimulator/Coupling/Model/CoupledModel.lean) puts the laws together:

```lean
structure CoupledModel {σ : Type*} (device : Device σ) (κ ξ η M : Type*) [DecidableEq η] where
  /-- the rules of the cells -/
  rules : CellRules κ ξ η M
  /-- the law of contact -/
  contact : ContactLaw M
  /-- the law of drag -/
  drag : DragLaw
  /-- the law of flow -/
  flow : FlowLaw device
  /-- `f`, the load response -/
  f : LoadResponse
  /-- the events -/
  events : Events device κ ξ η M
  -- ...
```

It also defines what the parts pass to each other. The signals around a cell and the load from its neighbors set how fast it grows, its growth can set what it takes from the fluid, and the drag of the cells changes the flow that carries the signals.

Between events such as divisions and tumbles, a colony moves continuously, and [`IsSolution`](MicroSimulator/Coupling/Model/Solution.lean) says what it means for its motion to obey every law. A [`History`](MicroSimulator/Coupling/History/History.lean) joins such motions at the events, which happen when a cell meets a condition, such as reaching the length at which it divides, or when a random waiting time has passed.

Users write a model as a document in the [model format](../spec/v1alpha1/model.md). The library defines documents as the type [`Model`](MicroSimulator/Document/Format/Model.lean), and [`Model.coupled`](MicroSimulator/Document/Meaning/Basic.lean) gives the `CoupledModel` that each one describes.

## Theorems and tests

The theorems about a quantity are in the same file as its definition, or close to it. Those about the model as a whole are in [`WellPosedness`](MicroSimulator/WellPosedness.lean), which asks whether a model has exactly one answer, and in [`Convergence`](MicroSimulator/Convergence.lean), which asks whether a run approaches it. [The well-posedness page](../docs/development/well-posedness.md) follows that work, and [ROADMAP.md](ROADMAP.md) lists open problems.

The theorems are about the mathematics and not about the engine's code. The code is tested against the library instead: some definitions can be evaluated exactly on small inputs, and the engine's tests compare its kernels with [these worked examples](../tests/conformance/README.md#worked-examples).

## Layout

Each directory of `MicroSimulator` imports only those above it in this list:

```text
MicroSimulator/
  Foundations/       general mathematics that the rest uses
  Grid/              the sites and faces of a grid
  Device/            the region that the fluid fills, and its boundary
  Cells/             the shape, division, swimming, and reactions of a cell
  Growth/            growth rates and their response to load
  Transport/         advection, diffusion, and reaction of signals
  Flow/              Stokes flow, shallow flow, and the drift of cells
  Mechanics/         drag, contact, and links to surfaces
  Coupling/          the coupled model, and the histories of a colony
  Document/          Model documents, the check, and what a document means
  WellPosedness/     the main theorem
  Convergence/       the runs of a document, and its solution
MicroSimulatorTest/  cases that satisfy the hypotheses of the main theorems
CheckModel.lean      the check_model command
WriteExamples.lean   the write_examples command
```

Beside each directory is a file of the same name, such as [`Flow.lean`](MicroSimulator/Flow.lean), that imports its modules and describes them. [`WellPosedness.lean`](MicroSimulator/WellPosedness.lean) outlines the proof of the main theorem.

## Building

```sh
cd lean
lake exe cache get                          # download Mathlib's build
lake build                                  # build the library
lake test
lake lint
lake exe write_examples ../tests/examples   # rewrite the worked examples
lake exe check_model <file>...              # check whether model files are well-posed
```

Building and testing the engine does not require Lean, because the worked examples are committed. [CONTRIBUTING.md](CONTRIBUTING.md) explains how to add a theorem or an example, and [STYLE.md](STYLE.md) how the Lean is written.

## Sources

- G. I. Bell, *Models for the specific adhesion of cells to cells*, 1978. The rate at which a link lets go under force.
- H. C. Brinkman, *A calculation of the viscous force exerted by a flowing fluid on a dense swarm of particles*, 1949. The drag term of the flow.
- D. A. Hammer and S. M. Apte, *Simulation of cell rolling and adhesion on surfaces in shear flow*, 1992. Links that bind and let go at random.
- G. B. Jeffery, *The motion of ellipsoidal particles immersed in a viscous fluid*, 1922. The rotation of a rod in a flow.
- S. Kim and S. J. Karrila, *Microhydrodynamics*, 1991. The drag of a spheroid.
- J. Monod, *The growth of bacterial cultures*, 1949. The nominal growth rate.
- T. M. Squires and S. R. Quake, *Microfluidics: fluid physics at the nanoliter scale*, 2005. Shallow flow.
- H. H. Tuson and colleagues, *Measuring the stiffness of bacterial cells from growth rates in hydrogels of tunable elasticity*, 2012. A length that yields to load.
- B. van Leer, *Towards the ultimate conservative difference scheme II*, 1974. The limiter.
- S. Weady, B. Palmer, A. Lamson, T. Kim, R. Farhadifar, and M. J. Shelley, *Mechanics and morphology of proliferating cell collectives with self-inhibiting growth*, 2024. Growth that responds to load.
- W. Yan, H. Zhang, and M. J. Shelley, *Computing collision stress in assemblies of active spherocylinders*, 2019. Contact as a complementarity problem.
