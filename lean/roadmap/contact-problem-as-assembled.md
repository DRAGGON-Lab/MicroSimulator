# The contact problem as the engine assembles it

**Kind:** correction. **Size:** large.

## Claim

`Model/Contact/Complementarity` proves that the contact problem has a solution, that with springs it has exactly one, and that solutions are the minimizers of a convex energy. It states the problem with a resistance matrix `M` that is positive definite and an operator `A = h Jᵀ M⁻¹ J`, and a gap made of that operator, the growth of the cells under their load, and the compliance.

`Scheme/Contact/Rows` states the rows the engine assembles, and they do not give such a problem, for two reasons.

1. **The engine holds a mobility, and it can vanish.** A fixed cell has no mobility at all, so what the engine applies is positive semidefinite and is the inverse of no `M`. `posDef_M` cannot be met.
2. **The gap has a yield term.** A cell's length changes at `ρ f(load) - elastic (load - held)`. The second part adds `h Λᵀ diag(elastic) Λ g` to the gap, and a constant. `ContactProblem.gap` has no such term.

Neither is an obstacle to the theorems. Their proofs use that `A` is symmetric and positive semidefinite, which `Rows` proves of the engine's operator (`sum_mul_separationRate_comm`, `sum_mul_separationRate_self_nonneg`), and the yield term is one more symmetric positive semidefinite operator when `elastic ≥ 0`. This package restates the problem so that the engine's rows give one, and carries the theorems over.

## What to deliver

1. `Model/Contact/Complementarity.lean`, changed so that a `ContactProblem` carries what the theorems use and no more: a symmetric positive semidefinite operator in place of `J`, `M`, and `posDef_M`, and a yield term, a non-negative `elastic` for each cell with the load it is held at. `gap`, `energy`, `IsSolution`, and `feasible` are restated to match. The energy gains the quadratic of the yield term.
2. Every theorem of the module, still stated and proved, under its present name: `isSolution_iff_classical`, `energy_tangent_le`, `IsSolution.energy_le`, `convexOn_energy`, `IsSolution.eq_of_springs`, `isSolution_iff_isMinOn`, `exists_isSolution`, `existsUnique_isSolution`, and the lemmas they rest on. The report gives every signature that changed, old and new, and why.
3. The construction the old statement was: from `J` and a positive definite `M`, the operator `h Jᵀ M⁻¹ J` is symmetric and positive semidefinite, so the problem of the engine's documentation is still an instance. Its name says what it is.
4. `Scheme/Contact/ProjectedStep.lean`, `Model/Contact/Examples/TwoWalls.lean`, and any other module that uses `ContactProblem`, changed only as far as the new statement requires. Find them with `grep -rn "ContactProblem" lean/` before starting, and list them in the report.
5. In a new module `Scheme/Contact/AssembledProblem.lean`: the `ContactProblem` of the engine's rows, built from `Rows` (the rows, the bodies, the load response, and the step length), with the proof that every hypothesis of the structure holds for rows and bodies that pass the engine's validation; that its gap is `contactRowGap`; and the corollary that the engine's problem has a solution, and exactly one, since every row has a positive compliance.
6. `MicroSimulatorTest/AssembledProblem.lean`, one `example` per theorem of the new module, and the existing examples in `MicroSimulatorTest/` that use `ContactProblem` changed with their statements.

## Engine source

The assembly is stated in `Scheme/Contact/Rows`, which names its kernels. For the yield term read `contact_respond_body`, in `cpp/cpu/kernels/contact_solve.hpp`, `cpp/cuda/kernels/contact_solve.cuh`, and `cpp/metal/kernels/contact_solve.metal`, and `docs/engine/mechanics.md` for what it is called there.

## Builds on

* `Scheme/Contact/Rows`: `ContactRow`, `ContactBody`, `contactRowGap`, `contactRowGap_eq`, `separationRate`, `sum_mul_separationRate`, `sum_mul_separationRate_comm`, `sum_mul_separationRate_self_nonneg`, `contactLoad`, and the validity predicates.
* `Model/Growth/LoadResponse`: the load response and its potential, which the energy integrates.
* `Model/Contact/Links`: `LinkGroup`.

## Owns

* `MicroSimulator/Model/Contact/Complementarity.lean`, `MicroSimulator/Scheme/Contact/ProjectedStep.lean`, `MicroSimulator/Model/Contact/Examples/TwoWalls.lean`: existing modules, changed as far as the new statement requires
* `MicroSimulator/Scheme/Contact/AssembledProblem.lean` and `MicroSimulatorTest/AssembledProblem.lean`: new
* the examples in `MicroSimulatorTest/` that use `ContactProblem`

`Rows` is not changed. A lemma about it that is missing goes in `AssembledProblem`.

## Risk

* The engine applies the load response only where the nominal rate is positive, and a cell with a nominal rate that is not positive contributes a constant. The structure requires `ρ ≥ 0`; such a cell is `ρ = 0` with its constant in `φ`. If that reading does not hold in the kernel, report it.
* The semidefiniteness of the engine's operator in `Rows` needs `‖axis‖ ≤ 1`, which the engine's validation does not check. It becomes a hypothesis of the assembled problem, stated as that, and the report says where the engine could violate it.
* Existence in the present module is proved by compactness of a sublevel set of the energy, using the springs or the bounds. With the yield term the energy only gains a term that is not negative, so the argument should stand. If existence fails to carry over, deliver the rest and report the exact step that breaks.
* This package changes a module that others build on. Nothing else is in flight on those modules while it runs.
