# The Lean formalization

The Lean formalization is a library of definitions and proofs about the equations that MicroSimulator solves. It is written in [Lean](https://lean-lang.org), a programming language for mathematics whose compiler checks that every step of a proof is valid. The library is used in developing the engine, for two purposes: to prove that the equations have the properties a simulation relies on, and to test that the engine's code computes those equations correctly.

It works in three steps. The equations are first written as Lean definitions. Theorems about them are then proved, for example that the equations for the flow through a device determine a single velocity field. Finally, the calculations that the engine performs are also written in Lean, which evaluates them exactly, and the engine's tests compare the results with those of the CPU and GPU code. The rest of this page follows the flow equations through these steps.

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

The proof above shows that the flow equations have a single solution for the velocity. It does not show that the engine solves those equations correctly, because the engine's code is written separately from the Lean library and could contain a mistake. The final step is to compare the code with the equations.

In the equations, viscosity and drag are represented by the matrix $A$. For a grid with a million faces, $A$ would have a million rows and a million columns, nearly all of them filled with zeros, so the engine does not build the matrix in memory. Instead, it has a function that takes the velocity on every face and calculates the product $A u$ directly, using only the velocities of neighboring faces. Similar functions calculate the pressure gradient $G p$ and the divergence $D u$. These functions are called kernels, and each one is written three times: in C++ for the CPU, in Metal for Apple GPUs, and in CUDA for NVIDIA GPUs.

For each of these kernels, the Lean library contains a definition that performs the same arithmetic in the same order. A Lean proof shows that the definition gives the same result as multiplying by the matrix. Lean then evaluates the definition on a small example grid, using exact fractions so that nothing is rounded, and the results are saved in a file. When the engine's tests run, each version of the kernel is given the same example grid, and its output is compared with the saved results. The two may differ by the small amount that floating-point rounding can explain. A larger difference means that the kernel is not calculating what the equations say, for example because it treats a face beside a wall incorrectly.

The comparison with the saved results is a test and not a proof. It can find a mistake only if the mistake affects one of the example grids, which are therefore chosen to include walls, obstacles, and open boundaries.

## Reading the library

The library is in the [`lean/`](../../lean/README.md) directory of the repository, and running a simulation does not require it. Each part begins with its argument in ordinary mathematical notation, so it can be followed without knowing Lean. The README describes what the library covers, the [roadmap](../../lean/ROADMAP.md) lists open problems, and the [contributing guide](../../lean/CONTRIBUTING.md) explains how to add a proof. For the language itself, [Mathematics in Lean](https://leanprover-community.github.io/mathematics_in_lean/) is a good introduction.
