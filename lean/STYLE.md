# Style

Conventions for every module in the library. The aim is that a statement in Lean reads as it does on paper, and that a reader who knows the model can find their way around without knowing Mathlib.

## Layout

Everything about a quantity is in one file: its definition, its theorems, and its worked examples, in that order. Files are grouped into directories by subject, `Flow/Resolved/`, `Mechanics/Contact/`, and the subjects are ordered so that each imports only those before it: `Grid`, `Device`, `Cells`, `Growth`, `Transport`, `Flow`, `Mechanics`, `Coupling`, `Document`, `WellPosedness`. The modules beside those directories, such as `Calculus` and `WeightedGraph`, come before them all. `scripts/check_layering.py` fails on an import that breaks the order.

Nothing in the library describes the engine's code. A docstring does not name a kernel, a source file, or a backend, and a definition is written the way that best shows what the quantity is, whatever order the engine computes it in.

A namespace follows the concept, not the path: declarations are in `MicroSimulator`, or in the namespace of the structure they are about, such as `MicroSimulator.FluidGrid`.

## Modules

* One module per concept, named for the concept: `Cells/Rod.lean`, `Flow/Resolved/Momentum.lean`. Module names are CamelCase words, never numbers or abbreviations, so that imports need no `«…»`.
* Every module is imported by its subsystem's root, `MicroSimulator/Flow.lean`, in reading order, and every subsystem's root by `MicroSimulator.lean`. `scripts/check_root_imports.sh` fails on one that is not.
* A module begins with `module`, its imports, a module docstring, `@[expose] public section`, any `open`, and `namespace MicroSimulator`. It ends with the matching `end`.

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
* Other modules are referred to by their last name component, `Complementarity`, or by their path from the library's root where that is ambiguous, `Flow.Resolved.System`.

## Declarations

* Every declaration has a docstring. For a named object it begins with the name in bold, then the citation, then the statement: `/-- **Jeffery's equation** (Jeffery 1922). The rate at which the axis of a spheroid turns in a flow. -/`.
* Every field of a structure has a docstring that states it in words: `/-- the axis is a unit vector -/`.
* A definition is the formula a paper would give, and a property is Mathlib's predicate for it where there is one.
* A definition that worked examples evaluate takes any field `K`, and the theorems about it state `K = ℝ`.
* A property made of several conditions is a `structure ... : Prop` with one named field per condition, never a conjunction: `ContactProblem.IsSolution`. A proof then reaches each condition by name.
* Each structure has a namespace of the same name, and quantities that belong to it are defined there with a `variable`, so that they are used with dot notation: `rod.B`, `division.first`, `balance.v`.
* The data of a structure come first and its conditions after them.

## Names

* A quantity that is a letter in the engine's documentation keeps the letter: `l`, `r`, `B`, `μ`, `φ`, `J`, `Λ`. A letter with a subscript is written in camelCase, `gMax`, `ζAlong`. Otherwise definitions are camelCase words: `lowerTip`, `mixtureVelocity`.
* Predicates begin with `Is`: `IsSolution`.
* A theorem is named in Mathlib's style, for the shape of its statement: `B_first_add_B_second`, `inner_jefferyRate_self`.
* Hypotheses are named for what they say, as words joined by underscores, never with an `h` prefix: `same_sign`, `long_enough`, `x_in_Ω`.

## Notation

* Notation is declared once, in `Calculus.lean`, and is `scoped` to the `MicroSimulator` namespace.
* A statement uses the notation of the documentation wherever it exists: `ℝ³`, `∇ p`, `Δ u`, `div u`, `⟪p, w⟫`.

## Statements and proofs

* Every theorem is proved. A statement whose proof is open is a row of [ROADMAP.md](ROADMAP.md) and not a `sorry`, which the checks refuse.
* A proof follows the argument of the module docstring step by step, with `have` naming each step, and ends with the tactic that combines them.
* Helpers used by a single proof are `private`.

## Formatting

* Lines are at most 100 characters, and the Mathlib linter set is on, so `lake build` reports style problems. `lake lint` runs the Batteries environment linters.
* Comments describe the library as it is. They do not describe how it used to be.
