# The Lean formalization

The mathematical model behind MicroSimulator is written out in full in [Lean](https://lean-lang.org), a programming language for mathematics. Definitions and theorems in Lean are code, and its compiler accepts a theorem only if every step of its proof is valid. This page is a tour of the library. It begins with the laws of flow, transport, contact, and growth, shows how they are joined into one model of a colony, and ends with what can be proved about it.

## Flow

The fluid in a microfluidic device moves so slowly that its inertia can be neglected. Its velocity $u$ and pressure $p$ then satisfy the Stokes equations, with a term added by Brinkman for the drag of the cells in its way:

$$
\mu\,(\nabla^2 u - d\,u + s) = \nabla p, \qquad \nabla \cdot u = 0 .
$$

Here $\mu$ is the viscosity, $d$ measures how strongly the cells at a place hold the fluid back, and $s$ is any other force they exert, such as the thrust of a swimmer, per unit of viscosity. The first equation balances the forces on the fluid, and the second says that fluid is neither created nor lost. In Lean the two equations are the two fields of a [structure](../../lean/MicroSimulator/Flow/Stokes/Equation.lean):

```lean
structure IsStokesBrinkman (Ω : Set ℝ³) (μ : ℝ) (d : ℝ³ → ℝ)
    (s u : ℝ³ → ℝ³) (p : ℝ³ → ℝ) : Prop where
  /-- the balance of momentum -/
  momentum : ∀ x ∈ Ω, μ • (Δ u x - d x • u x + s x) - ∇ p x = 0
  /-- the fluid is incompressible -/
  incompressible : ∀ x ∈ Ω, div u x = 0
```

The first line says what kind of thing each symbol is. The region `Ω` that the fluid fills is a set of points in space, the velocity `u` gives a vector at each point, and the pressure `p` gives a number. The fields then state the equations at every point `x` of the region. `Δ` is the Laplacian $\nabla^2$, and `•` multiplies a vector by a number.

## Signals

The flow carries nutrients and signals with it. The concentration $c$ of each one also spreads by diffusion, and cells release it or take it up at a rate $s$. With a source $b$ and a loss rate $\lambda$ for reactions in the fluid,

$$
\frac{\partial c}{\partial t} = D\,\nabla^2 c - \nabla \cdot (c\,u) + b - \lambda c + s .
$$

The [Lean version](../../lean/MicroSimulator/Transport/Equation.lean) has the same terms in the same order:

```lean
equation : ∀ t, ∀ x ∈ device.Ω,
  deriv (fun τ => c τ x) t =
    D * Δ (c t) x - div (fun y => c t y • u t y) x
      + b t x - lam t x * c t x + s t x
```

These equations contain second derivatives, which may not exist at the sharp corner where a trap meets a channel. The model of a whole colony therefore uses the weak form of both laws. It multiplies each equation by a smooth test function and integrates over the device, which moves a derivative onto the test function. Where the solution is smooth, the two forms agree.

## Contact and growth

Cells are rods with round caps. When two of them overlap, they push each other apart like springs. If $v$ is the vector between the closest points of their center lines, and $r_1$ and $r_2$ are their radii, the overlap is $r_1 + r_2 - |v|$, and the force is that of a spring with stiffness $k$:

$$
k\,\max(0,\; r_1 + r_2 - |v|)\,\frac{v}{|v|} .
$$

This formula fails when the center lines cross, because $v$ is then zero and has no direction. The [definition in Lean](../../lean/MicroSimulator/Mechanics/Contact/Force/PairForce.lean) has to give an answer in that case too:

```lean
noncomputable def push (v : E) : E :=
  (law.k * max 0 (width q - ‖v‖) * (max ‖v‖ (fade q))⁻¹) • v
```

`width q` is $r_1 + r_2$. Instead of dividing by $|v|$, the definition divides by the larger of $|v|$ and a small distance, `fade q`, so the force falls continuously to zero as the center lines meet. The engine uses the same rule. Rods lying side by side touch in two places, and each has a force of this kind. The word `noncomputable` marks a definition about exact real numbers, which can be reasoned about but not run.

The pushes on a cell add up to a load $F$ along its axis, which slows its growth. A cell whose cylinder has length $R$ at rest and whose caps have radius $r$ elongates at the rate

$$
\frac{dR}{dt} = g(\bar c)\,(R + 2r)\,f(F) ,
$$

where $g$ depends on the signals $\bar c$ around the cell, and $f$ is a factor between zero and one that never rises with the load. This [definition](../../lean/MicroSimulator/Coupling/Model/CoupledModel.lean) is where biology, transport, and mechanics meet:

```lean
noncomputable def elongation : ℝ :=
  model.rules.growth (model.reading now i) *
    (now.cell i).rest.L * model.f (now.g i).load
```

## One model

Each law takes something from the others. Cells hold back the flow, the flow carries the signals, the signals set the growth, and growth presses the cells together. A solution of the model has to satisfy all the laws at once, and [`IsSolution`](../../lean/MicroSimulator/Coupling/Model/Solution.lean) says so, with one field for each. Four of them are

```lean
/-- the flow obeys its law among the cells -/
flow : ∀ᵐ t, t ∈ Icc 0 T → model.flow.Solves (start.t + t)
  (model.body (motion.instant start.t t)) (motion.u t)
/-- the forces on a cell move it -/
moves : ∀ i, Integrates T (fun t => (motion.cell t i).rest.x)
  fun t => model.velocity (motion.instant start.t t) i
/-- growth lengthens a cell -/
elongates : ∀ i, Integrates T (fun t => (motion.cell t i).rest.l)
  fun t => model.elongation (motion.instant start.t t) i
/-- the signals obey their law of transport -/
transports : ∀ k φ, device.IsTestSolute 0 φ →
  Integrates T
    (fun t => ∫ x, (motion.c t k).fst x * φ x ∂device.volume)
    fun t => model.transport (motion.instant start.t t) k φ
```

`Integrates` says that a quantity is the integral of its rate up to the time `T`. The third field, for example, says that a cell's length changes at the rate `elongation` defined above. The `φ` in the last one is the test function of the weak form.

This describes a colony until a cell divides, dies, or tumbles. The motion then stops and starts again from a new state, and a [`History`](../../lean/MicroSimulator/Coupling/History/History.lean) is a chain of such motions. Finally, [`Model.coupled`](../../lean/MicroSimulator/Document/Meaning/Basic.lean) translates a [Model document](../reference/model-documents.md) into these equations, so that a theorem can speak about every model a user might write.

## A proof

Once the laws are definitions, statements about them can be proved. A short example is that the flow in a device has only one velocity. On the grid of the [resolved flow solver](flow.md#resolved-flow), the Stokes-Brinkman equations become

$$
A u + G p = f, \qquad D u = 0 ,
$$

where $A$ stands for viscosity and drag, $G$ for the gradient, $D$ for the divergence, and $f$ for the applied force. Suppose there were two solutions, and let $w$ and $q$ be the differences of their velocities and pressures. Subtracting the equations gives $A w + G q = 0$ and $D w = 0$. On this grid $G = -D^{\mathsf T}$, so

$$
w \cdot A w = -\,w \cdot G q = (D w) \cdot q = 0 .
$$

The left side is the energy that the flow $w$ loses to friction. Any moving fluid loses some, provided that all of it is connected to a wall or to something else that holds it back, so $w$ must be zero. The [theorem in Lean](../../lean/MicroSimulator/Flow/Resolved/WeightedContinuity.lean) also proves that a solution exists, and `∃!` means "there is exactly one":

```lean
theorem existsUnique_velocity (f : φ → ℝ) :
    ∃! u, ∃ p, grid.IsFlow f u p
```

The main theorems of the library are about the whole model. Every valid model is [well-posed](well-posedness.md), so like this flow it has exactly one solution, and the numerical method [converges](convergence.md) to it if the events are crossed cleanly.

## The proofs and the engine

Lean does not check the code of the engine, which is a separate program in C++, Metal, and CUDA. Tests connect the two. For small grids, Lean works out quantities such as $A u$ exactly, and the engine has to reproduce them up to rounding on every backend. [Proving the kernels correct](../development/decisions/0039-lean-mathematics.md#verifying-the-kernels) remains a goal.

Lean is not needed to run a simulation. To read further, start with the [guide to the library](../../lean/README.md). Its [roadmap](../../lean/ROADMAP.md) lists the open problems, and the [contributing guide](../../lean/CONTRIBUTING.md) explains how to add a proof.
