module

public import MicroSimulator.Contract.Buffer /- faceBuffer -/
public import MicroSimulator.Contract.Kernel /- KernelContract -/
public import MicroSimulator.Spec.Flow.SolveContract /- channelVelocity -/
public import Mathlib.Algebra.Order.Ring.Rat /- |q| on ℚ -/

/-!
# The contract of the resolved solve

`resolved_flow_solve` is not a kernel but a solve: the system of flow along one axis, assembled
by `ResolvedFlowSystem` for the probe's grid, its fluid sites, and its drag, and solved by
`solve_refined` with the backend's own `solve_resolved_system` to the relative tolerance `τ` the
probe gives. Its outputs are what `solve_refined` returns: what every face carries, and the
correction to the linear pressure profile at every site. No count of roundings bounds an
iterate; what bounds the answer is the stopping test, which `solve_refined` computes on the host,
in binary64, from the residual of the binary64 sum of the backend's corrections. The contract is
therefore the same for every backend, whatever the precision of the backend's own solve.

*The tolerance of an output.* Each value is allowed `γ₁ B + a`: one binary32 rounding against
`B = |exact|`, and an *allowance* `a` that `Theory.Flow.SolveContract` gives from the residual.
For the exact answer `(u*, p*)` and a residual `R = √(|r|² + |c D u|²)` of the binary64 answer
`(u, p)`,

  `|u - u*| ≤ K R`,   `K = 1 / α + (1 + Λ / α) / (|c| β)`,
  `|p - p*| ≤ K' R`,  `K' = (1 + Λ K) / β`,

for constants `α`, `Λ`, and `β` of the case's operators, and each value's error is at most the
length of the whole error. The answer is rounded once to binary32, the velocity after a product
with a face's flux weight that is exact where the weight is one, so a value of the velocity is
within `|u - u*| + 2⁻²⁴ (|u*| + |u - u*|)`, and `a = K R (1 + 2⁻²⁴)` with `B = |u*|` and `k = 1`.
The pressure is the same with `K'`. A face that carries no flow is given no allowance: its value
must be zero exactly, which the theorem assumes of the answer.

*The residual the test measures.* `solve_refined` computes each entry of the residual in
binary64: at a face, `f - A u - G p`, from the momentum operator in ten roundings, the gradient
in two, and two subtractions, twelve on the longest path; at a site, `-c D u`, the divergence in
five and the scale one more, six. So the measured residual `r̂` is within `γ₁₂` of the bound of
its terms entry by entry, in binary64, and

  `|r - r̂| ≤ γ₁₂ (|f| + (a_A + a_D) |u| + a_G |p|)`,

where `a_A`, `a_G`, and `a_D` bound the matrices of the magnitudes of the terms of the momentum
operator, the gradient, and the scaled divergence: by the test of Schur each is at most the
larger of its largest row sum and its largest column sum,

  `a_A = max |drag| + Σ_a 6 / h_a²`,   `a_G = Σ_a 2 / h_a`,   `a_D = |c| Σ_a 2 / h_a`,

the first over the axes along which the grid is more than one site deep. The test squares and
sums the `N` entries, adds the two sums, divides by the sum of the squares of the forcing, whose
binary32 values square exactly in binary64, and takes a root; with every rounding counted at the
unit roundoff of binary64, a test that passes leaves `R̂ ≤ τ |f| (1 + γ_{2N+8})`. With
`|u| ≤ |u*| + K R` and `|p| ≤ |p*| + K' R`, the residual of the answer itself is at most

  `R ≤ (τ |f| (1 + γ_{2N+8}) + γ₁₂ (|f| + (a_A + a_D) |u*| + a_G |p*|)) /
    (1 - γ₁₂ ((a_A + a_D) K + a_G K'))`,

`residualBound`, where the denominator is positive.

The oracle states `α`, `Λ`, and `β` for each case and checks each by a factorization in exact
arithmetic that the matrix it bounds, less the constant, is positive definite. The constants
`|f|` and `|u*|` enter as rationals at or above the roots.
-/

@[expose] public section

namespace MicroSimulator

namespace Contract

open Spec.Flow

/-- **The buffers of the resolved solve**, as the probe is handed them: which sites are fluid,
the drag of each site, the axis of the flow, and the relative tolerance of the stopping test. -/
structure SolveBuffers (K : Type*) where
  /-- `fluid`, whether each site is fluid -/
  fluid : Array Bool
  /-- `drag`, the drag of each site -/
  drag : Array K
  /-- `axis`, the axis of the flow: `0`, `1`, or `2` -/
  axis : ℕ
  /-- `relative_tolerance`, the relative tolerance `τ` of the stopping test -/
  relativeTolerance : K

section Exact

variable {K : Type*} [Add K] [Sub K] [Mul K] [Div K] [Zero K] [One K] [NatCast K] [OfNat K 2]
  [OfNat K 8] [Inhabited K]

/-- **The flow between two plates on flat buffers**: `Spec.Flow.channelVelocity` at the flat
index of each face. -/
def channelVelocityBuffer (grid : Grid K) (axis across : Fin 3) : Array K :=
  faceBuffer grid.shape (channelVelocity grid axis across)

/-- **On buffers the flow between two plates is the specification** at every face. -/
theorem channelVelocityBuffer_faceIndex (grid : Grid K) (axis across : Fin 3) (component : Fin 3)
    (i : grid.shape.Faces component) :
    (channelVelocityBuffer grid axis across)[grid.shape.faceIndex component i]! =
      channelVelocity grid axis across component i :=
  faceBuffer_faceIndex _ _ component i

end Exact

/-- **The constants of a case's operators**: `α`, a lower bound of the momentum operator,
`Λ`, an upper bound of it, and `β`, a lower bound of the gradient. -/
structure SolveConstants where
  /-- `α`, with `α x · x ≤ x · A x` -/
  α : ℚ
  /-- `Λ`, with `|A x| ≤ Λ |x|` -/
  Λ : ℚ
  /-- `β`, with `β |q| ≤ |Dᵀ q|` -/
  β : ℚ

namespace SolveConstants

variable (constants : SolveConstants) (scale : ℚ)

/-- **The factor of the velocity's error**, `K = 1 / α + (1 + Λ / α) / (|c| β)`. -/
def velocityFactor : ℚ :=
  1 / constants.α + (1 + constants.Λ / constants.α) / (|scale| * constants.β)

/-- **The factor of the pressure's error**, `K' = (1 + Λ K) / β`. -/
def pressureFactor : ℚ :=
  (1 + constants.Λ * constants.velocityFactor scale) / constants.β

end SolveConstants

/-- **`γ_k` of a precision**, `k u / (1 - k u)` with `u = 2⁻ᵖ`. -/
def roundingGamma (precision k : ℕ) : ℚ :=
  (k : ℚ) / 2 ^ precision / (1 - (k : ℚ) / 2 ^ precision)

/-- **The magnitudes of the residual's terms**: `a_A`, `a_G`, and `a_D`, the bounds of the
matrices of the magnitudes of the terms of the momentum operator, the gradient, and the scaled
divergence, for the largest drag of a face, the spacing of each axis, whether the grid is more
than one site deep along it, and the scale `c` of the continuity rows. -/
def termBounds (largestDrag scale : ℚ) (spacing : Fin 3 → ℚ) (deep : Fin 3 → Bool) :
    ℚ × ℚ × ℚ :=
  let axes : List (Fin 3) := [0, 1, 2]
  let viscous := axes.foldl (fun total a =>
    if deep a then total + 6 / (spacing a * spacing a) else total) 0
  let across := axes.foldl (fun total a => total + 2 / spacing a) 0
  (largestDrag + viscous, across, |scale| * across)

/-- **The bound of the residual of the answer**, `R`: from the tolerance `τ`, an upper bound of
`|f|`, upper bounds of `|u*|` and `|p*|`, the magnitudes `a_A`, `a_G`, `a_D` of the residual's
terms, the factors `K` and `K'`, and the number `N` of entries of the residual, or none where
the denominator is not positive. -/
def residualBound (tolerance forceLength velocityLength pressureLength : ℚ)
    (bounds : ℚ × ℚ × ℚ) (velocityFactor pressureFactor : ℚ) (entries : ℕ) : Option ℚ :=
  let (momentumTerms, gradientTerms, divergenceTerms) := bounds
  let γ := roundingGamma 53 12
  let measured := tolerance * forceLength * (1 + roundingGamma 53 (2 * entries + 8))
  let denominator :=
    1 - γ * ((momentumTerms + divergenceTerms) * velocityFactor + gradientTerms * pressureFactor)
  if 0 < denominator then
    some ((measured + γ * (forceLength + (momentumTerms + divergenceTerms) * velocityLength +
      gradientTerms * pressureLength)) / denominator)
  else none

/-- **The contract of the resolved solve.** Each backend's own solve is refined by
`solve_refined`, whose stopping test is computed on the host in binary64, and the answer is
rounded once to binary32. -/
def solveContract : KernelContract where
  kernel := "resolved_flow_solve"
  specification := "MicroSimulator.Spec.Flow.channelVelocity"
  sources := [
    ⟨"cpu", "cpp/cpu/cpu_flow.cpp", "solve_resolved_system", 24⟩,
    ⟨"metal", "cpp/metal/metal_flow.mm", "solve_resolved_system", 24⟩,
    ⟨"cuda", "cpp/cuda/cuda_flow.cu", "solve_resolved_system", 24⟩]
  arguments := [⟨"fluid", .sites, .u8⟩, ⟨"drag", .sites, .f32⟩, ⟨"axis", .scalar, .u32⟩,
    ⟨"relative_tolerance", .scalar, .f32⟩]
  outputs := [⟨"velocity", .faces, 1⟩, ⟨"pressure", .sites, 1⟩]

end Contract

end MicroSimulator
