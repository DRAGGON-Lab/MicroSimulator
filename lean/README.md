# The mathematics of MicroSimulator in Lean

A Lean 4 library, built on [Mathlib](https://github.com/leanprover-community/mathlib4), of the mathematics that the engine rests on: what the quantities of the model are, what is true of them, and what they come to in small cases worked out exactly. Most of it is about flow. The rest covers transport, the growth and division of cells, and the contact and links between them.

Each quantity is defined once, in a file named for its topic, and the file holds everything the library says about it. [`Flow/Resolved/Momentum.lean`](MicroSimulator/Flow/Resolved/Momentum.lean) shows the pattern. It begins by explaining in prose how viscosity, walls, and drag act on the faces of a grid, and then defines the momentum operator as the sum of those three parts:

```lean
/-- **The momentum operator**, `A = L + diag(hold) + diag(drag)`. -/
def A (drag : g.shape.Face → K) : Matrix g.shape.Face g.shape.Face K :=
  WeightedGraph.laplacian g.w + diagonal g.hold + diagonal (g.dragOn drag)
```

The definition takes any field `K`. A theorem takes `K` to be the real numbers. The main one here is that the operator is positive definite when every face is joined to one that a wall or drag holds, which is why a flow has a single velocity:

```lean
theorem posDef_A (nonneg : ∀ x, 0 ≤ g.hold x + g.dragOn drag x) (held : g.IsHeld drag) :
    (g.A drag).PosDef
```

A *worked example* takes `K` to be the rational numbers, where the same definition can be evaluated without rounding. `momentumExamples`, at the end of the file, applies `A` to a velocity on three small grids. The answers are written to [`tests/examples/momentum.json`](../tests/examples/momentum.json), and the engine's tests run the kernels of each backend on the same inputs and compare.

## What this says about the engine

The library contains no copy of the engine's code and does not mention it. The proofs are about the equations, and nothing here proves anything about the C++, Metal, or CUDA source. What connects the two is the test: a kernel that computes a different quantity from the one the theorems are about gives a different answer on the worked examples, provided that the difference affects one of them. That is evidence from those inputs alone, and the examples are chosen to reach walls, obstacles, open edges, and layers one site deep, where mistakes are most likely.

This makes the examples a good tool for developing a kernel, since the test shows within seconds which values are wrong and what they should be. They are not a substitute for a proof. The library establishes the mathematics first, and we hope to verify the kernels against it in the future: its definitions are what such proofs would be stated against. [The decision record](../docs/development/decisions/0039-lean-mathematics.md#verifying-the-kernels) describes what that would take and the tools that exist for it.

The test's own file, [`worked_examples_test.cpp`](../tests/conformance/worked_examples_test.cpp), holds everything that belongs to the engine: which kernel computes which quantity, which argument is which input, and how much rounding to allow. [The conformance guide](../tests/conformance/README.md#worked-examples) describes it.

## Layout

```text
MicroSimulator/
  Foundations/         fields and their divergence, nearest points, integrals of rates, the Laplacian of a graph
  Example.lean         what a worked example holds
  Grid/                the sites and faces of a grid, and the grids of the examples
  Device/              a device, its boundary, and the divergence theorem
  Cells/               a rod, its division, its swimming, and the reactions and dealing of its molecules
  Growth/              the nominal rate, the response to load, a length that yields
  Transport/           the equation, diffusion among cells, reservoirs
    Scheme/              the fluxes between sites, the limiter, the time steps
    Evolution/           laws that hold weakly, and what spreads and reacts, for any space of states
    Signals/             the signals of a device, what enters through its ports, and what cells take up
  Flow/                Stokes/ Resolved/ Shallow/ Ports/ Drift/, and the drag on a cell
  Mechanics/           how a cell that is pushed moves, links to a surface, chains
    Drag/                the drag of open fluid and of a crowd
    Contact/             Geometry/ of rods and walls, the contact Problem/ and its solution, the Force/ law
  Coupling/            what the calculations pass to each other
    Exchange/            momentum and solute between cells and grid
    Model/               the state of a colony, the laws of the coupled model, and what solves them
    History/             motions joined by events
    Colony/              the course of a colony whose cells share signals
  Document/            documents that pass the check, and rules that no colony can follow
    Format/              what a document states
    Check/               the check, its reasons, and the proof that what it says of a rule is true
    Meaning/             the coupled model that a document describes, and where it starts
  WellPosedness/       what it means for a model to have one answer, and the theorem
    Equations/           between events a colony solves equations whose rates have no jumps
    Boundedness/         nothing runs away in finite time, and events do not pile up
    Uniqueness/          a start and its draws give exactly one history
    Continuity/          near starts lead to near states
    Measurability/       the state is a measurable function of the draws
MicroSimulatorTest/     cases that satisfy the hypotheses of the main theorems
WriteExamples.lean      writes the worked examples as JSON
```

The directories of `MicroSimulator` are listed in an order in which each imports only those before it, which [`scripts/check_layering.py`](scripts/check_layering.py) checks. Each has a root, such as [`MicroSimulator/Flow.lean`](MicroSimulator/Flow.lean), that imports its modules and says how they fit together.

## What is proved, and what is not

**Flow.** The discrete Stokes-Brinkman equations have exactly one velocity for every force, as long as a wall or drag holds the fluid. An answer whose residual passes the solver's stopping test is within a stated distance of that velocity. The flows driven by the ports of a device add up, and prescribed fluxes fix the pressures of the ports that drive them. Where a grid states the distances to its walls, the equation for continuity is weighted, and existence is proved only under a condition on the weights that the engine's weights are not shown to meet. Nothing is proved about the multigrid preconditioner or about how fast a solve converges.

**Transport.** The scheme conserves what the equation conserves, and it keeps concentrations from going negative under conditions on the time step. The backward Euler step exists, and the sweeps that compute it converge. All of this holds where cells slow diffusion by a different share at every site. That share is Maxwell's formula, which is taken as given and not derived from the equation around spheres. Convergence is not proved for the limited scheme. In the continuum, a signal of bounded concentration has one course in every flow of finite energy that lets out as much as it takes in, also where the fluid is as fast as is asked at a corner ([`Approached`](MicroSimulator/Transport/Signals/Approached.lean), [`Compared`](MicroSimulator/Transport/Signals/Compared.lean)). How near two courses stay does not depend on the flow. The diffusivity may vary from place to place and in time, without any smoothness, as long as it stays above some positive number, and near diffusivities give near courses ([`Slowed`](MicroSimulator/Transport/Signals/Slowed.lean)).

**Mechanics.** The force between two cells has no jump: it changes by at most a multiple of how far the cells move, whether they cross, turn parallel, or slide past each other's ends ([`PairForce`](MicroSimulator/Mechanics/Contact/Force/PairForce.lean)). Cells that hold on to each other pull across a gap with a force that fades to nothing where it ends, so that force has no jump either. A force vanishes where the centerlines of two cells meet, since a force of any chosen direction there gives them two motions. The same holds of the force on a cell from a chamber's flat and round walls, and from obstacles, whose edges it may slide or tip over ([`WallForce`](MicroSimulator/Mechanics/Contact/Force/WallForce.lean), [`Bodies`](MicroSimulator/Mechanics/Contact/Force/Bodies.lean)), and of the load that these put along a cell of any length ([`Load`](MicroSimulator/Mechanics/Contact/Force/Load.lean)). How near two cells are, from one where they touch to zero at a stated gap, has no jump either ([`Nearness`](MicroSimulator/Mechanics/Contact/Geometry/Nearness.lean)). The drag of open fluid on a cell has no jump either, down to the length of a sphere, and along the cell it is never below a multiple of its radius ([`OpenFluid`](MicroSimulator/Mechanics/Drag/OpenFluid.lean)). No load presses a cell to nothing ([`YieldingLength`](MicroSimulator/Growth/YieldingLength.lean)). A cell that reaches deep into a neighbour could have two lengths, each of which agrees with the load it gives ([`TwoLengths`](MicroSimulator/Mechanics/Contact/Force/TwoLengths.lean)), so its length is part of its state and follows the load, at a rate that has no jump. The contacts and links of a colony make a problem that, where each is a spring, has exactly one solution, the minimum of a convex energy. A contact pushes without limit and pulls no harder than its two cells hold on to each other, and a link group pulls in any direction up to its capacity. Particles of matrix are shed at the stated rate on average, each touching its cell. The tips of two daughters of a division coincide, so the joint that keeps them in a chain begins at rest, and each of a joint's rows pushes its two cells with opposite forces. The iteration that looks for it rests only at that solution. Nothing is proved about how fast it gets there, or about how far the point where it stops is from the solution.

**Coupling.** Cells and fluid exert opposite forces on each other, and spreading a quantity over the grid conserves it. The coupled model is stated for any number of signals and species and for whatever laws of contact, drag, and flow a model chooses: [`CoupledModel`](MicroSimulator/Coupling/Model/CoupledModel.lean) holds the laws, [`Solution`](MicroSimulator/Coupling/Model/Solution.lean) says what a motion must satisfy between events, and [`History`](MicroSimulator/Coupling/History/History.lean) joins such motions by divisions and other events. [`OneHistory`](MicroSimulator/Coupling/History/OneHistory.lean) proves that a model with one motion between events, and boundedly many of them, has one history. Division conserves the biomass of a colony.

**Well-posedness.** [`Statement`](MicroSimulator/WellPosedness/Statement.lean) says what it means for a model to have one answer: one history for the numbers that chance draws, and so one distribution, with continuous dependence on the start.

The aim is that every Model document that passes validation describes a well-posed model, and [`Goal`](MicroSimulator/WellPosedness/Goal.lean) states it as a proposition about all documents, which [`Theorem`](MicroSimulator/WellPosedness/Theorem.lean) proves for the features that the check covers. [`Model`](MicroSimulator/Document/Format/Model.lean) holds what a document can state, [`Valid`](MicroSimulator/Document/Check/Valid.lean) is the check, which a computer evaluates, and [`Meaning`](MicroSimulator/Document/Meaning/Basic.lean) is the coupled model that a document describes, once [`Resolved`](MicroSimulator/Document/Format/Resolved.lean) has written out the species that a rule holds at a value. The check covers colonies whose cells grow, play out reactions among whole counts of molecules, swim, tumble, push on each other and on walls, hold on to each other, exchange signals, divide, change their strain on a condition or on contact, shed particles of matrix, slow what diffuses among them, and die, in fluid that is at rest or flows between any number of ports, around walls, and answers the cells, except between two pressures where the cells swim by a signal and the media follow the direction of the flow. The library proves that what the check concludes of a rule is true: its value stays in the range, grows no faster than the check says, and varies continuously between events ([`Sound`](MicroSimulator/Document/Check/Sound.lean)). A colony of a sound document stays bounded on every finite time, in its signals, the species, counts, and lengths of its cells, and the number of its events ([`Bounds`](MicroSimulator/WellPosedness/Boundedness/Bounds.lean)). Between two events the laws of a valid document have one solution, with cells that push each other and are carried by the fluid, and signals that flow, diffuse, enter and leave through ports, and that cells release, take up, and break down ([`Between`](MicroSimulator/WellPosedness/Uniqueness/Between.lean)). Joined by its events they make one history for almost all draws, which is the first of the three demands of well-posedness ([`History`](MicroSimulator/WellPosedness/Uniqueness/History.lean)). The outcome depends continuously on the start wherever a history crosses its thresholds cleanly, which is the third ([`Dependence`](MicroSimulator/WellPosedness/Continuity/Dependence.lean)). The outcome is a measurable function of the draws, which is the second ([`Outcome`](MicroSimulator/WellPosedness/Measurability/Outcome.lean)). [`Accepted`](MicroSimulator/Document/Accepted.lean) holds seven documents that pass the check, among them a crowded box, a channel with cells that swim and tumble, and cells that read a gene one molecule at a time, and four that it refuses. It also proves that the founders of a sound document are a state its model may start from, and that two rates which the check refuses, one that runs away and one that switches, have no solution.

Someone who holds a model file can evaluate the check on it. [`Read`](MicroSimulator/Document/Check/Read.lean) takes the file to its document, [`Reasons`](MicroSimulator/Document/Check/Reasons.lean) says in words what keeps a document from passing, with a proof that there are no reasons exactly when it passes, and `lake exe check_model` prints the answer: proved, not yet proved, or refused. The engine needs no Lean: it applies the same conditions where it validates a model, in [`well_posed.cpp`](../cpp/core/well_posed.cpp), and its tests hold it to the verdicts of the library in [`verdicts.txt`](MicroSimulatorTest/verdicts.txt).

Every theorem is about real numbers, so none accounts for rounding. [ROADMAP.md](ROADMAP.md) lists open work, and [CONTRIBUTING.md](CONTRIBUTING.md) explains how to add to the library. The engine's chapters on [flow](../docs/engine/flow.md), [transport](../docs/engine/transport.md), [mechanics](../docs/engine/mechanics.md), and [growth](../docs/engine/growth.md) explain the same model without Lean, and [the Lean formalization](../docs/engine/formalization.md) is an introduction for readers new to it.

## Building

```console
cd lean
lake exe cache get                             # Mathlib's build
lake build                                     # the library
lake lint
lake test
lake exe write_examples ../tests/examples      # rewrite the worked examples
lake exe check_model <file>...                 # say whether a model file is proved well posed
```

The library is pinned to the Lean and Mathlib versions in [`lean-toolchain`](lean-toolchain) and [`lakefile.toml`](lakefile.toml). Building and testing the engine needs no Lean, because the worked examples are committed.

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
