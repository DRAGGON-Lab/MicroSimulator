module

public import MicroSimulator.Engine.Buffer /- siteField, siteBuffer -/
public import MicroSimulator.Engine.Contract /- KernelContract -/
public import MicroSimulator.Flow.Kernels.Resolved.PressureOperator.Spec
public import Mathlib.Algebra.Order.Ring.Rat /- |q| on ℚ -/

/-!
# The contract of the pressure operator

`pressure_operator_dot` returns `Flow.Kernels.pressureOperator` at every site of the finest level
of the pressure hierarchy and, with it, `Flow.Kernels.pressureDot`. It serves the resolved solver:
the conjugate-gradient solves for the pressure of its least-squares commutator preconditioner
apply it, and divide by the dot as the curvature of each step. It reads four buffers: the vector
and the diagonal, one value a site, and the lower and the upper weights, three values a site, one
an axis, at `axis · sites + site`. Metal and CUDA run the kernel `pressure_operator_dot`, which
writes the operator and one partial sum of the dot for each block of `64` sites; the solve's step
length, `flow_pcg_step_length`, adds the partials as `flow_partial_reduce` does, and the probes
run that kernel after it. The CPU's solver applies the commutator as `-D M⁻¹ G` from the faces,
not from this stencil; it reads the stencil in its multigrid, as `pressure_residual`, the residual
`b - L x`, and the probe takes the operator as the residual of a zero right side, at the sites
whose diagonal is positive, which is where its smoother reads it, and the dot as the solver's own,
`dot_product`, the sum it divides by.

## The operator

At a site whose diagonal is positive the value is a sum of at most seven terms,

  `d_i x_i - Σ_d w_{i,d} x_{j(i,d)}`,

over the directions whose weight is positive. The inputs are exact, so the diagonal term is one
product, one rounding; each direction's term is a product and a subtraction, and the diagonal
term passes through every subtraction. A value with `m` terms subtracted takes `1 + m` roundings,
which the fixture gives each value as its own count, and the contract allows `k = 7`, against
the bound

  `B_i = |d_i| |x_i| + Σ_d |w_{i,d}| |x_{j(i,d)}|`.

A site whose diagonal is not positive returns zero, and its bound is zero: the kernel must return
zero exactly. The branches compare the inputs themselves with zero, so every backend takes the
specification's branches.

## The dot

The dot is `Σ_i v_i x_i`, of the computed values `v_i`, each within its own `k_i` roundings of a
sum of terms whose magnitudes sum to `B_i`. Each product takes one more rounding, and the sum then
takes as many as the depth of the tree in which a backend adds it, so the dot is within
`γ_K Σ_i B_i |x_i|` of its exact value (Higham 2002, chapter 4), for `K` the most of
`k_i + 1 + D` over the sites and the depth `D` of the deepest tree any backend uses:

* Metal and CUDA add the `64` products of a block in a tree of `log₂ 64 = 6` levels,
  `reduce_group` and `reduce_block`; each of the `64` threads of `flow_partial_reduce` then adds a
  run of `⌈blocks / 64⌉` partials with compensation, which for a level of at most `4096` sites is
  one partial, added to zero exactly; and the `64` runs are added in a tree of `6` levels again. So
  `D = 12`.
* The CPU's `dot_product` adds the products of each run of `4096` sites in order, from zero, and
  the runs in order, so for a level of at most `4096` sites the first product passes through
  `n - 1` additions: `D = n - 1`.

The contract holds the kernel on levels of at most `4096` sites, where those trees are as
counted, and there `K ≤ 7 + 1 + 4095`, so it allows `k = 4103`; each case gives the dot its own
`K`, of its own sites. The bound is `B = Σ_i B_i |x_i|`.

## Precision

Metal and CUDA compute in binary32, `p = 24`, and CUDA may fuse a product and a subtraction, which
the bound allows. The CPU computes the operator in binary64, `p = 53`, from binary32 weights, and
the dot in binary64.
-/

@[expose] public section

namespace MicroSimulator

namespace Flow.Kernels

open Engine

open Flow.Kernels Engine _root_.MicroSimulator.Lattice

/-- **A buffer of three values a site, one an axis, as a field on the sites**: the value along an
axis at a site is the value at the axis times the number of sites, plus the site's flat
index. -/
def axisSiteField {α : Type*} [Inhabited α] (s : Shape) (buffer : Array α) :
    s.Sites → Fin 3 → α :=
  fun i axis => buffer[axis.val * s.siteTotal + s.siteIndex i]!

/-- **The buffers of the pressure operator**, as `pressure_operator_dot` is handed them: the
vector and the diagonal, one value a site, and the weight toward the lower and toward the upper
neighbor, three values a site, one an axis. -/
structure PressureOperatorBuffers (K : Type*) where
  /-- `input`, the vector, one value a site -/
  input : Array K
  /-- `diagonal`, the diagonal of each site -/
  diagonal : Array K
  /-- `lower`, the weight toward the lower neighbor along each axis -/
  lower : Array K
  /-- `upper`, the weight toward the upper neighbor along each axis -/
  upper : Array K

namespace PressureOperatorBuffers

variable {K : Type*} [Inhabited K] (s : Shape) (buffers : PressureOperatorBuffers K)

/-- **The weights as a field**: in a direction down, the lower weight along its axis, and in a
direction up, the upper. -/
def weight : s.Sites → Direction → K :=
  fun i d => axisSiteField s (if d.2 then buffers.upper else buffers.lower) i d.1

end PressureOperatorBuffers

section PressureOperator

variable {K : Type*} [Add K] [Sub K] [Mul K] [Zero K] [LT K] [DecidableRel (α := K) (· < ·)]
  [Inhabited K]

/-- **The pressure operator on flat buffers**: `Flow.Kernels.pressureOperator` at the site of each
flat index. -/
def pressureOperatorBuffer (s : Shape) (buffers : PressureOperatorBuffers K) : Array K :=
  siteBuffer s fun i =>
    pressureOperator s (siteField s buffers.input) (siteField s buffers.diagonal)
      (buffers.weight s) i

omit [Add K] in
/-- **On buffers the operator is the specification**: at the flat index of a site it is
`Flow.Kernels.pressureOperator` at that site, of the fields the buffers hold. -/
theorem pressureOperatorBuffer_siteIndex (s : Shape) (buffers : PressureOperatorBuffers K)
    (i : s.Sites) :
    (pressureOperatorBuffer s buffers)[s.siteIndex i]! =
      pressureOperator s (siteField s buffers.input) (siteField s buffers.diagonal)
        (buffers.weight s) i :=
  siteBuffer_siteIndex _ _ i

/-- **The dot on flat buffers**, one value: `Flow.Kernels.pressureDot` of the fields the buffers
hold. -/
def pressureDotBuffer (s : Shape) (buffers : PressureOperatorBuffers K) : Array K :=
  #[pressureDot s (siteField s buffers.input) (siteField s buffers.diagonal) (buffers.weight s)]

/-- **On buffers the dot is the specification.** -/
theorem pressureDotBuffer_zero (s : Shape) (buffers : PressureOperatorBuffers K) :
    (pressureDotBuffer s buffers)[0]! =
      pressureDot s (siteField s buffers.input) (siteField s buffers.diagonal)
        (buffers.weight s) :=
  rfl

end PressureOperator

section Bound

variable (s : Shape) (input diagonal : s.Sites → ℚ) (weight : s.Sites → Direction → ℚ)

/-- **The bound of the pressure operator at a site**,
`B_i = |d_i| |x_i| + Σ_d |w_{i,d}| |x_{j(i,d)}|` over the directions whose weight is positive
and which lead to a site, and zero at a site whose diagonal is not positive. -/
def pressureBound (i : s.Sites) : ℚ :=
  if 0 < diagonal i then
    directions.foldl (fun total d =>
        if 0 < weight i d then
          match shift i d.1 d.2 with
          | some j => total + |weight i d| * |input j|
          | none => total
        else total)
      (|diagonal i| * |input i|)
  else 0

/-- **The roundings of the pressure operator at a site**: one for the diagonal term and one more
for each term subtracted, and none at a site whose diagonal is not positive. -/
def pressureRoundings (i : s.Sites) : ℕ :=
  if 0 < diagonal i then
    directions.foldl (fun count d =>
        if 0 < weight i d then
          match shift i d.1 d.2 with
          | some _ => count + 1
          | none => count
        else count)
      1
  else 0

/-- **The bound of the dot**, `B = Σ_i B_i |x_i|`. -/
def pressureDotBound : ℚ :=
  (siteList s).foldl (fun total i => total + pressureBound s input diagonal weight i * |input i|) 0

/-- **The block of the GPU reductions**, `flow_reduction_width`. -/
def reductionWidth : ℕ := 64

/-- **The depth of the deepest tree** in which a backend adds the dot of a level of `n` sites,
at most `4096`: `2 log₂ 64 = 12` on the GPUs, and `n - 1` on the CPU. -/
def pressureDotDepth (n : ℕ) : ℕ :=
  max (2 * Nat.log2 reductionWidth) (n - 1)

/-- **The roundings of the dot**: the most of the operator's roundings at a site, one for the
product, and the depth of the deepest tree. -/
def pressureDotRoundings : ℕ :=
  (siteList s).foldl (fun most i => max most (pressureRoundings s diagonal weight i)) 0 + 1 +
    pressureDotDepth s.siteTotal

end Bound

/-- **The most sites of a level** on which the contract holds the kernel: those whose dot the CPU
adds in one run, and the GPUs in one partial a thread. -/
def pressureLevelSites : ℕ := 4096

/-- **The contract of the pressure operator.** Metal and CUDA compute it in binary32, and the CPU
in binary64 from binary32 weights. -/
def pressureOperatorContract : KernelContract where
  kernel := "pressure_operator_dot"
  specification := ``MicroSimulator.Flow.Kernels.pressureOperator
  sources := [
    ⟨"cpu", "cpp/cpu/cpu_flow_multigrid.hpp", "pressure_residual", 53⟩,
    ⟨"metal", "cpp/metal/kernels/flow.metal", "pressure_operator_dot", 24⟩,
    ⟨"cuda", "cpp/cuda/kernels/flow.cu", "pressure_operator_dot", 24⟩]
  arguments := [
    ⟨"input", .sites, .f32⟩, ⟨"diagonal", .sites, .f32⟩, ⟨"lower", .sitesByAxis, .f32⟩,
    ⟨"upper", .sitesByAxis, .f32⟩]
  outputs := [⟨"output", .sites, 7⟩, ⟨"dot", .scalar, 7 + 1 + (pressureLevelSites - 1)⟩]

end Flow.Kernels

end MicroSimulator
