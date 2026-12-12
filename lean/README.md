# The mathematics of MicroSimulator in Lean

A Lean 4 library, built on [Mathlib](https://github.com/leanprover-community/mathlib4), that states what the engine computes and proves what the engine relies on. Most of it is about flow: the resolved Stokes-Brinkman solver, the depth-averaged solver, inertia, ports, and the drift of cells in the flow. The rest covers transport, the growth and division of cells, and the contact and links between them.

The library does two things.

* **It proves the mathematics.** It states the continuum model and the discrete equations the engine solves, and proves the properties a simulation is trusted for: that a system has exactly one solution, that a scheme conserves what the model conserves, and that a solve that stops is close to the answer.
* **It specifies kernels.** Twenty-one kernels of the flow solvers have a definition that Lean can evaluate, following the kernel's own order of operations, and most have a proof that the definition is the operator those theorems are about. A program evaluates each definition exactly over `ℚ` on chosen inputs, and the engine's tests compare what a backend computes on those inputs with the results.

The two halves are joined by testing and not by proof. Nothing here is a proof about C++, Metal, or CUDA source. A backend that departs from a specification on a fixture's inputs fails its test, which is strong evidence that the theorems are about the code that runs, and it is evidence from those inputs alone. [Limits](#where-it-stands) says what is left out.

The engine's chapters on [flow](../docs/engine/flow.md), [transport](../docs/engine/transport.md), [mechanics](../docs/engine/mechanics.md), and [growth](../docs/engine/growth.md) explain the same model in prose.

## Three levels, and a kernel's three modules

Within each subsystem a module is at one of three levels.

* **Model** is the continuum: the Stokes-Brinkman equations over a device, the transport equation, a rod and its division, the contact problem. It knows nothing of a grid.
* **Scheme** is the discrete equations the engine solves, over `ℝ`: the momentum stencil of the staggered grid, the pressure system of the shallow solver, the step of a flow with inertia. Its theorems are the ones a simulation rests on. A Scheme definition is written for proof, not for evaluation.
* **Kernels** is what the code computes. Each kernel is a directory of three modules:
  * `Spec`, the kernel as a definition over any type `K` with the operations it uses, branch for branch in the kernel's order, so that it evaluates over `ℚ` and unfolds over `ℝ`;
  * `Bridge`, the proof that over `ℝ` the specification is the Scheme's object, so the Scheme's theorems hold of it, or, where no Scheme covers the kernel, of what the kernel is relied on for. The scatter of the depth-averaged solver and the wall shear have no bridge, and that of the drift takes the velocity it samples as given;
  * `Contract`, the binding to the backends: the function each one runs, its precision, its buffers in the kernel's order, and how many roundings each output takes.

The momentum operator of the resolved solver shows the path. `Flow.Scheme.Resolved.Stencil` proves that the operator `L + diag(e)` is positive definite where every face is joined to one with a wall, drag, or inertia, which is why the block system has one velocity. The kernel's specification reads the code's inputs:

```lean
/-- **The momentum operator at a face.** On a face that carries flow, the drag times the velocity,
less each direction's second difference in the kernels' order; zero on any other face. -/
def momentum (component : Fin 3) (i : grid.shape.Faces component) : K :=
  if active component i then
    directions.foldl (momentumStep grid input present component i)
      (faceDrag component i * input component i)
  else 0
```

The bridge proves it is the stencil, so the theorem of `Stencil` is a theorem about this definition:

```lean
theorem momentum_eq_stencil (vanishes : ∀ j, active component j = false → input component j = 0)
    (i : grid.shape.Faces component) :
    momentum grid input active present faceDrag component i =
      ((faceLattice valid component).pressureGrid.stencil (faceLattice valid component).e
        *ᵥ input component) i
```

The contract names the code that must agree with it:

```lean
def momentumContract : KernelContract where
  kernel := "resolved_flow_momentum"
  specification := ``MicroSimulator.Flow.Kernels.momentum
  sources := [
    ⟨"cpu", "cpp/core/flow_resolved_system.hpp", "apply_resolved_momentum", 53⟩,
    ⟨"metal", "cpp/metal/kernels/flow.metal", "resolved_flow_momentum", 24⟩,
    ⟨"cuda", "cpp/cuda/kernels/flow.cu", "resolved_flow_momentum", 24⟩]
  ...
  outputs := [⟨"output", .faces, 10⟩]
```

The oracle writes [`tests/spec/flow/resolved_flow_momentum.json`](../tests/spec/flow/resolved_flow_momentum.json): the inputs, and for every output its exact value and the bound `B`, the sum of the magnitudes of the terms that make it. The engine's [specification test](../tests/conformance/README.md) runs each backend's kernel on those inputs and requires `|computed − exact| ≤ γ_k · B`, where `k` is the output's count of roundings, 10 here, and `γ_k = k u / (1 − k u)` for the backend's unit roundoff `u` (Higham 2002). That is the standard bound on a sum of products computed in floating point, so an error beyond it is a different computation, and one within it is no larger than rounding can be. A solve's contract adds to each value an allowance, what its stopping test leaves, as its bridge proves. `scripts/check_engine_sources.py` checks that every engine file a docstring names exists and holds the function it names.

## Layout

```text
Numerics/                   mathematics that does not mention the engine
MicroSimulator/
  Engine/                   the buffers' layout, the grid a kernel is handed, the contract
  Device/                   a device, its boundary, and the divergence theorem
  Cells/                    a rod, and its division
  Growth/     Model/ Scheme/
  Transport/  Model/ Scheme/
  Flow/       Model/        Stokes-Brinkman, shallow flow, inertia, drag, Jeffery's equation
              Scheme/       Resolved/ Depth/ Inertial/ Ports/, the pressure grid, drift
              Kernels/      Resolved/ Depth/ Inertial/ Ports/ Drift/, a directory a kernel
  Mechanics/  Model/ Scheme/   contact, drag, links, growth under load
  Coupling/   Model/ Scheme/   what cells and fluid pass to each other
MicroSimulatorTest/         a test of every main theorem's statement
Oracle/                     the program that writes the fixtures
```

The library is code, and it is organized as code is. Its subsystems are the engine's, and each imports only those listed before it: `Flow` never depends on `Mechanics`, and `Coupling`, which is about two subsystems at once, depends on the others while nothing depends on it. `Numerics` sits below them all and imports only Mathlib: prefix scans, the van Leer limiter, descent methods, the closest points of two segments, and binary floating point. Its theorems would hold of any program that used them.

The levels are layered the same way. A Model imports no Scheme, and a Scheme no kernel. A `Spec` or `Contract` imports only `Engine`, binary floating point, and other specifications and contracts, so a kernel's specification reads on its own and the oracle builds without the theorems of any `Model` or `Scheme`. `Bridge` is the only module that joins a kernel to the theory. [`scripts/check_layering.py`](scripts/check_layering.py) fails on an import that breaks either order.

**The oracle is a library of its own and a program**, `lake exe oracle`, because it is not mathematics. It evaluates the specifications over `ℚ` and writes JSON. It depends on the contracts and nothing depends on it, so it is a client of `MicroSimulator`, as the tests are, and not a part of it.

Each subsystem's root, such as [`MicroSimulator/Flow.lean`](MicroSimulator/Flow.lean), imports its modules in reading order, and each module begins with a docstring that explains its mathematics. [`STYLE.md`](STYLE.md) says where a new module goes and how it is written.

## Where it stands

| | Model | Scheme | Scheme, as the engine assembles it | Solve, as the engine runs it |
| --- | --- | --- | --- | --- |
| Flow | Stated, with two exact solutions; existence of weak solutions open | One velocity for every forcing; stepped velocities stay bounded with no forcing and no momentum flux, at one step length and without walls between sites | Each kernel and the block system they make specified and contracted; walls between sites conditional | An answer at the stopping test is within its residual over a lower bound of the block matrix, on grids that state no wall distances; no rate, and nothing of the multigrid |
| Transport | Stated; the balance takes its regularity as hypotheses | Conserves; not negative under the step conditions | The lattice is an instance, with solid sites and periodic axes; the engine's checks around a step not stated | There is one backward Euler step and the sweeps converge to it; those of the limited scheme open |
| Contact | One solution, the minimizer of a convex energy | A projected step of fixed length contracts on a strongly convex energy within finite bounds, which is not applied to the engine's contacts | Rows and bodies make a contact problem with one solution | Step lengths and extrapolation not stated; no bound on the error at the stopping tolerance |
| Links | Bell's law, and a group as one bounded spring | Survivors of independent trials | The step as the engine draws it | No probability space |
| Coupling | The coupled model stated, and the fluid receives the opposite of its force on the cells; existence open | An exchange conserves and never expands an error | For one drag to a cell and weights on the unknowns, not on faces | An exchange that lags the cells contracts toward a coupled solution, for one drag to a cell; that there is one open |

Twenty-one flow kernels are contracted. The native test suite holds the CPU to their fixtures on every pull request, and Metal where it is run on an Apple GPU. CUDA's side of each contract is written and compiled. It is held to the fixtures only where the `CUDA conformance` workflow or the test itself is run on a machine with an NVIDIA GPU, which continuous integration does not have.

| Solver | Kernels |
| --- | --- |
| Resolved | momentum, gradient, divergence, block operator, the block system's forcing, the solve to its stopping test, the preconditioner's pressure operator, the host's assembly of masks, drag, and wall weights, convection, wall shear |
| Depth-averaged | operator, velocity, scatter |
| Inertial | step length, two-step time difference |
| Ports | schedule, combination of port flows, elimination of speed ports, superposition of port flows |
| Drift | rates, advance |

**What has no contract.** The multigrid preconditioner but for its finest operator, the Krylov iteration, the assembly of the depth-averaged system, the loop of an inertial advance, transport, growth, and contact are checked by the engine's other tests and not against this library.

**Limits.** Every theorem is proved, with no `sorry` and no axiom beyond Lean's own, and every theorem is about real numbers. The contracts hold the code to the specification within a rounding bound, and that the bound suffices is checked on fixtures, not proved. The existence and uniqueness of the discrete flow are proved where the gradient is the negative transpose of the divergence. With walls between sites the engine weights the divergence, and existence is then proved under a condition on the weights that the engine's weights are not shown to meet. The contact theorems are about the exact problem, and nothing bounds the distance from the multipliers the solve stops at to the solution. A device is shown to satisfy the divergence theorem when it is a box; a chamber with a round pillar is not covered.

[ROADMAP.md](ROADMAP.md) lists the work that remains, as packages. [CONTRIBUTING.md](CONTRIBUTING.md) says how to change a kernel that has a contract, and how to add a theorem or a contract.

## Building

```console
cd lean
lake exe cache get              # Mathlib's build
lake build                      # Numerics and MicroSimulator
lake lint
lake test
lake exe oracle ../tests/spec   # rewrite the fixtures
```

The library is pinned to the Lean and Mathlib versions in [`lean-toolchain`](lean-toolchain) and [`lakefile.toml`](lakefile.toml).

## Sources

- G. I. Bell, *Models for the specific adhesion of cells to cells*, 1978. The rate at which a link lets go under force.
- H. C. Brinkman, *A calculation of the viscous force exerted by a flowing fluid on a dense swarm of particles*, 1949. The drag term of the flow.
- D. A. Hammer and S. M. Apte, *Simulation of cell rolling and adhesion on surfaces in shear flow*, 1992. Links that bind and let go at random.
- N. J. Higham, *Accuracy and Stability of Numerical Algorithms*, second edition, 2002. The bound `γ_k`.
- G. B. Jeffery, *The motion of ellipsoidal particles immersed in a viscous fluid*, 1922. The rotation of a rod in a flow.
- S. Kim and S. J. Karrila, *Microhydrodynamics*, 1991. The drag of a spheroid.
- J. Monod, *The growth of bacterial cultures*, 1949. The nominal growth rate.
- T. M. Squires and S. R. Quake, *Microfluidics: fluid physics at the nanoliter scale*, 2005. Shallow flow.
- H. H. Tuson and colleagues, *Measuring the stiffness of bacterial cells from growth rates in hydrogels of tunable elasticity*, 2012. A length that yields to load.
- B. van Leer, *Towards the ultimate conservative difference scheme II*, 1974. The limiter.
- S. Weady, B. Palmer, A. Lamson, T. Kim, R. Farhadifar, and M. J. Shelley, *Mechanics and morphology of proliferating cell collectives with self-inhibiting growth*, 2024. Growth that responds to load.
- W. Yan, H. Zhang, and M. J. Shelley, *Computing collision stress in assemblies of active spherocylinders*, 2019. Contact as a complementarity problem.
