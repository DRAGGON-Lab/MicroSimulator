module

/-!
# Kernel contracts

A *kernel contract* binds a definition of the specification to a kernel of the engine. It names
the kernel, the function of each backend that computes it, and the definition it must agree
with. It lists the kernel's arguments and outputs, in the kernel's order, with the buffer each is
and the type it holds. And it states how closely each output must agree: the number of roundings
on the longest path from the inputs to that output, and each backend's unit roundoff.

The contract is checked by fixtures. For each contract the oracle, `Oracle/Main.lean`, evaluates
the specification exactly over `ℚ` on a few inputs and writes, for every output, the exact value
and a bound `B` on the sum of the magnitudes of the terms that make it. The engine's test,
`tests/conformance/spec_conformance_test.cpp`, runs the kernel of each backend on the same inputs
and requires, at every output,

  `|computed - exact| ≤ γ_k B`,   `γ_k = k u / (1 - k u)`,

for the output's number of roundings `k` and the backend's unit roundoff `u = 2⁻ᵖ`: `p = 24` in
binary32 and `p = 53` in binary64. Where the oracle counts the roundings of each value's own path,
it writes that count with the value, and the test takes it for `k`; the output's `k` is the most of
any path, and the oracle refuses a count above it. A backend that computes in pairs of binary32
words states the precision its contract derives for them. This is the standard bound on a sum of
computed terms (Higham 2002, chapters 3 and 4). It holds whatever the order of the sum and whether
or not a multiply and an add are fused, so the backends are not required to agree with each other in
the last bit, only with the specification within the bound. An output whose bound is zero must be
exact. The library does not yet prove the bound for a kernel's own expression.

A contract of an iterative solve has outputs that no count of roundings bounds. A case gives each
value of such an output an *allowance* `a`, the bound its stopping test places on the error of the
answer, and the test requires `|computed - exact| ≤ γ_k B + a`.
-/

@[expose] public section

namespace MicroSimulator

namespace Engine

/-- **What a buffer is indexed by.** -/
inductive Domain where
  /-- one value a face, in the layout of `Layout` -/
  | faces
  /-- one value a site, in the layout of `Layout` -/
  | sites
  /-- one value a face and then one value a site, each in the layout of `Layout` -/
  | facesThenSites
  /-- one value -/
  | scalar
  /-- as many values as the case gives, such as the entries of a schedule or one value a port -/
  | list
  /-- one value an active site of a system that holds unknowns at some sites alone, in ascending
  order of the site -/
  | activeSites
  /-- six values an active site, one a slot: along `x`, `y`, and `z` in turn, down and then
  up -/
  | activeSlots
  /-- `width` values a cell, the cells in order -/
  | cells (width : Nat)
  /-- three values a site, one an axis: the value of every site along `x`, then along `y`, then
  along `z`, each in the layout of `Layout` -/
  | sitesByAxis
deriving DecidableEq, Repr

/-- **What a buffer holds.** -/
inductive Element where
  /-- binary32, which must hold each input exactly -/
  | f32
  /-- binary64, which must hold each input exactly -/
  | f64
  /-- a mask, zero or one -/
  | u8
  /-- an unsigned 32-bit index -/
  | u32
deriving DecidableEq, Repr

/-- **An argument of a kernel**: its name in the kernel, what it is indexed by, and what it
holds. -/
structure Argument where
  /-- the name of the argument in the kernel -/
  name : String
  /-- what the buffer is indexed by -/
  domain : Domain
  /-- what the buffer holds -/
  element : Element

/-- **An output of a kernel**: its name in the kernel, what it is indexed by, and the most
roundings on the path from the inputs to one of its values, which bounds the count a fixture may
give a value of its own. -/
structure Output where
  /-- the name of the output in the kernel -/
  name : String
  /-- what the buffer is indexed by -/
  domain : Domain
  /-- `k`, the most roundings on the path from the inputs to one value -/
  roundings : Nat

/-- **A backend and its function** that computes a kernel, with the precision it computes in. -/
structure Source where
  /-- `cpu`, `metal`, or `cuda` -/
  backend : String
  /-- the file, from the root of the repository -/
  file : String
  /-- the function in that file that computes the kernel -/
  function : String
  /-- `p`, for the unit roundoff `2⁻ᵖ` of the arithmetic the backend computes the kernel in -/
  precision : Nat

/-- **A kernel contract**: the kernel, where each backend computes it, the definition of the
specification it must agree with, its arguments and outputs in the kernel's order, and the
roundings each output's tolerance allows. -/
structure KernelContract where
  /-- the name of the kernel across the engine, by which each backend's probe runs it; each
  source names the backend's own function -/
  kernel : String
  /-- the definition of the specification, by its Lean name, which a contract writes as
  ` ``name ` so that it is resolved when the contract is built -/
  specification : Lean.Name
  /-- where each backend computes it -/
  sources : List Source
  /-- the arguments, in the kernel's order -/
  arguments : List Argument
  /-- the outputs, in the kernel's order -/
  outputs : List Output

end Engine

end MicroSimulator
