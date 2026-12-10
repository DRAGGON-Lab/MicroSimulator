# Style

Conventions for every module in the library. The aim is that a statement in Lean reads as it does in the engine's documentation, and that a reader who knows the model can find their way around without knowing Mathlib.

## Layers

* `Model/` states what is modeled: the continuum fields, the rods, and the contact problem.
* `Scheme/` states what a kernel computes, as a function over `ℝ` with the kernel's name and argument order. Its theorems are the properties the kernel is relied on for.
* `Core/` states the layout of the engine's buffers: the lattice, its steps, and the flat index of a site and of a face.
* `Spec/` specifies a kernel as a definition that can be evaluated. A definition takes any type `K` with the operations it uses, `[Sub K] [Mul K] …`, never a bundled class, so that over `ℝ` it unfolds to Mathlib's own operations and over `ℚ` and `Float` it runs. It follows the kernel's order of operations, reads the kernel's inputs, and names no rounding.
* `Theory/` proves that a specification, taken over `ℝ`, is the object a `Scheme` module proves things about, so that those theorems hold of the specification.
* `Contract/` binds a specification to the kernels of the three backends, one module a kernel: where each computes it and in what precision, its arguments and outputs, the specification on flat buffers, and the bound its tolerance scales. The oracle, the library `Oracle/`, writes a fixture from each contract into `tests/spec/` of the repository.

## Modules

* One module per concept, named for the concept: `Model/Cells/Rod.lean`, `Model/Flow/StokesBrinkman.lean`. Module names are CamelCase words, never numbers or abbreviations, so that imports need no `«…»`.
* A module corresponds to one section of the engine's documentation, so that a change to the engine is a change to one module.
* Every module is added to the root `MicroSimulator.lean`, in reading order.
* A module begins with `module`, its imports, a module docstring, `@[expose] public section`, any `open`, and `namespace MicroSimulator`. It ends with `end MicroSimulator`.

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
* Other modules are referred to by their last name component: `Complementarity`, not a path.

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

* Notation is declared once and is `scoped` to the `MicroSimulator` namespace, in `Notation.lean`.
* A statement uses the notation of the documentation wherever it exists: `ℝ³`, `∇ p`, `Δ u`, `div u`, `⟪p, w⟫`.

## Statements and proofs

* A module may state a theorem whose proof is `sorry`. The statement is the deliverable until the proof is; it is complete, with every hypothesis the proof will need.
* A proof follows the argument of the module docstring step by step, with `have` naming each step, and ends with the tactic that combines them.
* Helpers used by a single proof are `private`.

## Formatting

* Lines are at most 100 characters, and the Mathlib linter set is on, so `lake build` reports style problems. `lake lint` runs the Batteries environment linters.
* Comments describe the library as it is. They do not describe how it used to be.
