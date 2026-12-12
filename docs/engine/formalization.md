# The Lean formalization

The Lean formalization is a library of definitions and proofs about the mathematics of MicroSimulator. It is written in [Lean](https://lean-lang.org), a programming language whose compiler checks that every step of a proof is valid. The library covers the three problems that make up the model: the Stokes-Brinkman equations for the fluid, advection-diffusion-reaction equations for the solutes, and a complementarity problem for the contact forces between cells. It also covers the growth of the cells and the terms that couple these problems to one another.

The three problems are coupled. The flow carries the solutes, and the concentration of a nutrient around a cell determines how fast the cell grows. Growing cells press on one another, which slows their growth, and they also obstruct the flow. The library defines these parts together, so that the velocity in the transport equation is the velocity of the flow, and the rate at which a cell consumes nutrient follows from the growth that the contact forces allow. Any assumption that a result depends on appears in Lean as a hypothesis.

Theorems then establish what follows from the definitions. Many are familiar results, such as the uniqueness of the flow or the conservation of a solute, proved here for the equations in exactly the form the model uses. They show which assumptions each result needs, and when the model changes, they show which results no longer hold. The rest of this page follows one of them from its definition to its proof: that the flow through a device has exactly one velocity.

## Defining a flow

The [resolved flow solver](flow.md#resolved-flow) stores velocities on the faces of the grid and pressures at its sites. Discretizing the Stokes-Brinkman equations gives two conditions on a velocity $u$ and a pressure $p$:

$$
A u + G p = f, \qquad D u = 0 .
$$

The first equation balances the forces on each face. The matrix $A$ represents viscosity and drag, the matrix $G$ takes the gradient of the pressure, and $f$ is the applied force. In the second equation, the matrix $D$ takes the divergence of the velocity, and setting it to zero means that as much fluid enters each site as leaves it. In Lean, a velocity and a pressure are defined to be a flow when both equations hold:

```lean
structure IsFlow (f u : φ → ℝ) (p : ι → ℝ) : Prop where
  /-- the balance of momentum on every face -/
  momentum : grid.A *ᵥ u + grid.G *ᵥ p = f
  /-- no site gains or loses volume -/
  incompressible : grid.D *ᵥ u = 0
```

Here `φ` is the set of faces, `ι` is the set of sites, and `*ᵥ` multiplies a vector by a matrix.

## Proving that it is unique

For a given force, these equations have exactly one solution for the velocity, provided that all the fluid is connected to a wall or to a region with drag. To see why there cannot be two, suppose that two flows are driven by the same force, and let $w$ be the difference between their velocities and $q$ the difference between their pressures. Subtracting one set of equations from the other leaves $A w + G q = 0$ and $D w = 0$. Taking the dot product of the first equation with $w$ gives

$$
w \cdot A w = -\, w \cdot G q = (D w) \cdot q = 0 ,
$$

because on this grid the discrete gradient is the negative transpose of the divergence, $G = -D^{\mathsf T}$. The quantity $w \cdot A w$ is the rate at which viscosity and drag would dissipate the energy of the flow $w$. Because all the fluid is connected to a wall or to drag, any motion dissipates energy, so $w$ must be zero and the two velocities are the same.

This argument shows that there is at most one velocity. The library also proves, with some further linear algebra, that there is at least one. The Lean theorem combines both statements, using the symbol `∃!` for "there is exactly one":

```lean
theorem existsUnique_velocity (f : φ → ℝ) :
    ∃! u, ∃ p, grid.IsFlow f u p
```

Read aloud, the theorem says that for every force `f` there is exactly one velocity `u` for which some pressure `p` makes the pair a flow. The definition of `grid` requires that $w \cdot A w$ be positive for every velocity $w$ other than zero, which holds when all the fluid is connected to a wall or to drag. Without this requirement the theorem would be false: in a periodic domain with no walls and no drag, a uniform stream could be added to any solution without changing the forces.

## Testing the code

The theorem is about the equations and not about the engine, whose code is written separately. The engine never builds the matrix $A$, which would be far too large. It has a function, called a kernel, that calculates the product $A u$ from the velocities of neighboring faces, and similar kernels for $G p$ and $D u$. Each one is written for the CPU in C++, for Apple GPUs in Metal, and for NVIDIA GPUs in CUDA.

On a small grid, Lean can build $A$ from its definition and calculate $A u$ exactly, using fractions. The engine's tests run each kernel on the same small grids and compare the results, allowing only for floating-point rounding. This is a quick and effective way to find mistakes while developing a kernel, but it is a test and not a proof: it covers only the grids that were tried, which are chosen to include walls, obstacles, and open boundaries.

## Toward verified kernels

The library establishes the mathematics first: what the quantities are, and what is true of them. Proving that the code computes those quantities is a separate and complementary task. A proof about a kernel would show that it applies the matrix $A$ correctly on every grid, but not that the equations containing $A$ have a solution. The theorems above show that the solution exists and is unique, but not that any code finds it. Together they would connect the equations to the numbers a simulation produces.

We hope to verify the kernels formally in the future. The definitions in the library are what such proofs would be stated against, and tools that can check compiled GPU code in Lean are beginning to appear, most of all for CUDA. The decision record on [the mathematics in Lean](../development/decisions/0039-lean-mathematics.md#verifying-the-kernels) describes these tools and what they do not yet cover. Until then, the worked examples are how the kernels are checked.

## Reading the library

The library is in the [`lean/`](../../lean/README.md) directory of the repository, and running a simulation does not require it. Each part begins with its argument in ordinary mathematical notation, so it can be followed without knowing Lean. The README describes what the library covers, the [roadmap](../../lean/ROADMAP.md) lists open problems, and the [contributing guide](../../lean/CONTRIBUTING.md) explains how to add a proof. For the language itself, [Mathematics in Lean](https://leanprover-community.github.io/mathematics_in_lean/) is a good introduction.
