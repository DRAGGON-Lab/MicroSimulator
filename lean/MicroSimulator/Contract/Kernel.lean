module

/-!
# Kernel contracts

A *kernel contract* binds a definition of the specification to a kernel of the engine. It names
the kernel, the files of the three backends that hold it, and the definition it must agree with,
and it states how closely: the number of roundings on the longest path from the inputs to one
output.

The contract is checked by fixtures. For each contract the oracle, `Oracle/Main.lean`, evaluates
the specification exactly over `ℚ` on a few inputs and writes, for every output, the exact value
and a bound `B` on the sum of the magnitudes of the terms that make it. A test of the engine runs
the kernel of each backend on the same inputs and requires, at every output,

  `|computed - exact| ≤ γ_k B`,   `γ_k = k u / (1 - k u)`,

for the unit roundoff `u` of the backend's arithmetic, `2⁻²⁴` in binary32 and `2⁻⁵³` in binary64,
and `k` the contract's number of roundings. This is the standard bound on a sum of computed terms
(Higham 2002, chapters 3 and 4). It holds whatever the order of the sum and whether or
not a multiply and an add are fused, so the backends are not required to agree with each other in
the last bit, only with the specification within the bound. The library does not yet prove the
bound for a kernel's own expression.
-/

@[expose] public section

namespace MicroSimulator

namespace Contract

/-- **A backend and its file** that holds a kernel. -/
structure Source where
  /-- `cpu`, `metal`, or `cuda` -/
  backend : String
  /-- the file, from the root of the repository -/
  file : String
  /-- the function in that file that computes the kernel -/
  function : String

/-- **A kernel contract**: the kernel, where each backend computes it, the definition of the
specification it must agree with, and the number of roundings its tolerance allows. -/
structure KernelContract where
  /-- the name of the kernel, as the GPU backends name it -/
  kernel : String
  /-- the definition of the specification, by its Lean name -/
  specification : String
  /-- where each backend computes it -/
  sources : List Source
  /-- `k`, the most roundings on the path from the inputs to one output -/
  roundings : Nat

end Contract

end MicroSimulator
