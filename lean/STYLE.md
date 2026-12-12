# Style

Conventions for every module in the library. The aim is that a statement in Lean reads as it does in the engine's documentation, and that a reader who knows the model can find their way around without knowing Mathlib.

## Layout

The library is three Lake libraries and a program, and every import goes down the layers below; `scripts/check_layering.py` fails on one that does not.

* `Numerics/` is mathematics that knows nothing of the engine: the notation of vector calculus, the order of a time difference, prefix sums, the limiter, the descent of linear solves, the closest points of two segments, and the numbers a binary format holds. It imports Mathlib only, and its namespace is `Numerics`.
* `MicroSimulator/` is the engine's mathematics, divided into the engine's subsystems, from the bottom: `Engine`, `Device`, `Cells`, `Growth`, `Transport`, `Flow`, `Mechanics`, and `Coupling`. A subsystem imports only those before it. `Engine` is the engine's representation of its own data, which every kernel shares: the layout of its buffers, the grid a kernel is handed, the buffers a contract reads, and the contract itself. `Device` and `Cells` state what the others are about. `Coupling` holds what passes between the others, and nothing imports it.
* `MicroSimulatorTest/` holds the tests, and `Oracle/` the program that writes the fixtures, `lake exe oracle`.

Within a subsystem a module is at one of three levels, each in a directory of its own:

* `Model/` states what is modeled: the continuum equations, the rods, and the contact problem. It imports only `Numerics` and other models.
* `Scheme/` states the discrete equations the engine solves, as functions over `ℝ` with the kernels' names and argument order, and proves the properties the engine relies on. It imports models and `Engine`, never `Kernels`.
* `Kernels/` holds what the engine's code computes, one directory for each kernel or host function, grouped by the engine's solver, `Kernels/Resolved/Momentum/`, with three modules:
  * `Spec` specifies the kernel as a definition that can be evaluated. A definition takes any type `K` with the operations it uses, `[Sub K] [Mul K] …`, never a bundled class, so that over `ℝ` it unfolds to Mathlib's own operations and over `ℚ` and `Float` it runs. It follows the kernel's order of operations, reads the kernel's inputs, and names no rounding. It imports `Engine`, `Numerics.FloatingPoint`, and other specifications only, so the oracle never builds a proof over the reals of a `Scheme`.
  * `Bridge` proves that the specification, taken over `ℝ`, is the object a `Scheme` module proves things about, so that those theorems hold of it. It is the only one of the three that imports a `Scheme`.
  * `Contract` binds the specification to the kernels of the three backends: where each computes it and in what precision, its arguments and outputs, the specification on flat buffers, and the bound its tolerance scales. The oracle writes a fixture from each contract into `tests/spec/` of the repository.

A subsystem with many modules at one level groups them by the engine's solver or part, with the engine's own names: `Flow/Scheme/Resolved/`, `Flow/Scheme/Depth/`, `Mechanics/Scheme/Contact/`.

A namespace follows the concept, not the path. `Model` and `Scheme` declarations are in `MicroSimulator`, or in the namespace of the structure they are about, `MicroSimulator.StaggeredGrid`. The three modules of the kernels of a subsystem share its namespace, `MicroSimulator.Flow.Kernels`, so that a specification `momentum`, its bridge `momentum_eq_stencil`, and its contract `momentumContract` read together. `Engine` declarations are in `MicroSimulator.Engine`.

## Modules

* One module per concept, named for the concept: `Cells/Rod.lean`, `Flow/Model/StokesBrinkman.lean`. Module names are CamelCase words, never numbers or abbreviations, so that imports need no `«…»`.
* A module corresponds to one section of the engine's documentation, so that a change to the engine is a change to one module.
* Every module is imported by its subsystem's root, `MicroSimulator/Flow.lean`, in reading order, and every subsystem's root by `MicroSimulator.lean`; a module of `Numerics` is imported by `Numerics.lean`. `scripts/check_root_imports.sh` fails on one that is not.
* A module begins with `module`, its imports, a module docstring, `@[expose] public section`, any `open`, and `namespace MicroSimulator`, or `namespace Numerics` in `Numerics`. It ends with the matching `end`. A module of the engine that imports `Numerics` opens it.

## Imports

* Imports are `public import`, one per line, library modules first and then Mathlib modules in alphabetical order.
* Each import is the narrowest Mathlib file that provides what is used, never `Mathlib` itself, and it carries a comment naming what it is used for:

  ```lean
  public import Mathlib.Analysis.InnerProductSpace.Adjoint /- G† -/
  ```

## Module docstrings

* The docstring is `/-! # Title` followed by an account of the mathematics: what the objects are, what the theorems say, and why the model is stated this way. It is the place for prose; declarations below it carry only short docstrings.
* Formulas are set in backticks on their own indented line:

  ```
    `B = πr²(l + 2r)`.
  ```

* Every definition and theorem taken from the literature cites it by author and year, in parentheses: `(Jeffery 1922)`, `(Yan, Zhang, and Shelley 2019)`. An equation or page number is given only where it has been checked against the source. A name is set in italics the first time it appears: *load response*.
* Where the library departs from a source, or chooses a Mathlib notion over the source's, the docstring says so and says why.
* Other modules are referred to by their last name component, `Complementarity`, not a path, and a kernel's modules by their path from the subsystem, `Flow.Kernels.Resolved.Momentum.Bridge`.

## Declarations

* Every declaration has a docstring. For a named object it begins with the name in bold, then the citation, then the statement: `/-- **Jeffery's equation** (Jeffery 1922). The rate at which the axis of a spheroid turns in a flow. -/`.
* Every field of a structure has a docstring that states it in words: `/-- the axis is a unit vector -/`.
* A definition is the documentation's formula where there is one, and a Mathlib predicate where the documentation gives a property.
* A property made of several conditions is a `structure ... : Prop` with one named field per condition, never a conjunction: `ContactProblem.IsSolution`. A proof then reaches each condition by name.
* Each structure has a namespace of the same name, and quantities that belong to it are defined there with a `variable`, so that they are used with dot notation: `rod.B`, `division.first`, `balance.v`.
* The data of a structure come first and its conditions after them.
* A `Scheme` definition names, in its docstring, the function that computes it and the files of the three backends that hold it.

## Names

* A quantity that is a letter in the engine's documentation keeps the letter: `l`, `r`, `B`, `μ`, `φ`, `J`, `Λ`. A letter with a subscript is written in camelCase, `gMax`, `ζAlong`. Otherwise definitions are camelCase words: `lowerTip`, `mixtureVelocity`.
* Predicates begin with `Is`: `IsSolution`.
* A theorem is named in Mathlib's style, for the shape of its statement: `B_first_add_B_second`, `inner_jefferyRate_self`.
* Hypotheses are named for what they say, as words joined by underscores, never with an `h` prefix: `same_sign`, `long_enough`, `x_in_Ω`.

## Notation

* Notation is declared once and is `scoped` to the `Numerics` namespace, in `Numerics/Notation.lean`. A module that uses it opens `Numerics`.
* A statement uses the notation of the documentation wherever it exists: `ℝ³`, `∇ p`, `Δ u`, `div u`, `⟪p, w⟫`.

## Statements and proofs

* Every theorem is proved. A statement whose proof is open is a row of [ROADMAP.md](ROADMAP.md) and not a `sorry`, which the checks refuse.
* A proof follows the argument of the module docstring step by step, with `have` naming each step, and ends with the tactic that combines them.
* Helpers used by a single proof are `private`.

## Formatting

* Lines are at most 100 characters, and the Mathlib linter set is on, so `lake build` reports style problems. `lake lint` runs the Batteries environment linters.
* Comments describe the library as it is. They do not describe how it used to be.
