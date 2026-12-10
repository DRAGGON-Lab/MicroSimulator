module

public import MicroSimulator.Contract.Buffer /- faceField, siteField, siteBuffer -/
public import MicroSimulator.Contract.Kernel /- KernelContract -/
public import MicroSimulator.Spec.Flow.Divergence /- Spec.Flow.divergence -/
public import Mathlib.Algebra.Order.Ring.Rat /- |q| on ℚ -/

/-!
# The contract of the divergence

`resolved_flow_divergence` returns `Spec.Flow.divergence` at every site. At a fluid site the
value is a sum of three terms, one for each axis:

  `Σ_c (W_up u_up - W_low u_low) / h_c`.

A term takes four roundings: the two products, which are made side by side, the difference, and
the quotient by the spacing. The spacing is handed to the kernels in binary32, as the engine
stores it, so it is not rounded again. Adding the three terms to zero takes two more, since the
first addition to zero is exact. So the contract allows `k = 5` roundings, those on the longest
path, against the bound

  `B = Σ_c (|W_up u_up| + |W_low u_low|) / h_c`.

The CPU computes the same expression in binary64 from the binary32 weights and spacing, and the
GPU backends in binary32. A solid site returns zero, and its bound is zero: the kernel must
return zero exactly.
-/

@[expose] public section

namespace MicroSimulator

namespace Contract

open Spec.Flow _root_.MicroSimulator.Lattice

/-- **The buffers of the divergence**, as `resolved_flow_divergence` is handed them: the value of
each face, which sites are fluid, and the weight of each face, in the layout of `Layout`. -/
structure DivergenceBuffers (K : Type*) where
  /-- `velocity`, the value of each face -/
  velocity : Array K
  /-- `fluid`, whether each site is fluid -/
  fluid : Array Bool
  /-- `weight`, the weight of each face -/
  weight : Array K

section Divergence

variable {K : Type*} [Add K] [Sub K] [Mul K] [Div K] [Zero K] [Inhabited K]

/-- **The divergence on flat buffers**: `Spec.Flow.divergence` at the site of each flat index. -/
def divergenceBuffer (grid : Grid K) (buffers : DivergenceBuffers K) : Array K :=
  siteBuffer grid.shape fun i =>
    divergence grid (faceField grid.shape buffers.velocity) (faceField grid.shape buffers.weight)
      (siteField grid.shape buffers.fluid) i

/-- **On buffers the divergence is the specification**: at the flat index of a site it is
`Spec.Flow.divergence` at that site, of the fields the buffers hold. -/
theorem divergenceBuffer_siteIndex (grid : Grid K) (buffers : DivergenceBuffers K)
    (i : grid.shape.Sites) :
    (divergenceBuffer grid buffers)[grid.shape.siteIndex i]! =
      divergence grid (faceField grid.shape buffers.velocity)
        (faceField grid.shape buffers.weight) (siteField grid.shape buffers.fluid) i :=
  siteBuffer_siteIndex _ _ i

end Divergence

/-- **The bound of the divergence at a site**, `B = Σ_c (|W_up u_up| + |W_low u_low|) / h_c` at a
fluid site, and zero at a solid one. -/
def divergenceBound (grid : Grid ℚ) (velocity weight : FaceField grid.shape ℚ)
    (fluid : SiteField grid.shape Bool) (i : grid.shape.Sites) : ℚ :=
  if fluid i then
    axes.foldl (fun total component =>
        total + (|weight component (grid.shape.upperFace component i) *
            velocity component (grid.shape.upperFace component i)| +
          |weight component (grid.shape.lowerFace component i) *
            velocity component (grid.shape.lowerFace component i)|) / |grid.spacing component|)
      0
  else 0

/-- **The bound of the divergence on flat buffers.** -/
def divergenceBoundBuffer (grid : Grid ℚ) (buffers : DivergenceBuffers ℚ) : Array ℚ :=
  siteBuffer grid.shape fun i =>
    divergenceBound grid (faceField grid.shape buffers.velocity)
      (faceField grid.shape buffers.weight) (siteField grid.shape buffers.fluid) i

/-- **The contract of the divergence.** The CPU computes it in binary64 from binary32 weights and
spacing, and the GPU backends in binary32. -/
def divergenceContract : KernelContract where
  kernel := "resolved_flow_divergence"
  specification := "MicroSimulator.Spec.Flow.divergence"
  sources := [
    ⟨"cpu", "cpp/core/flow_resolved_system.hpp", "apply_resolved_divergence", 53⟩,
    ⟨"metal", "cpp/metal/kernels/flow.metal", "resolved_flow_divergence", 24⟩,
    ⟨"cuda", "cpp/cuda/kernels/flow.cu", "resolved_flow_divergence", 24⟩]
  arguments := [
    ⟨"velocity", .faces, .f32⟩, ⟨"fluid", .sites, .u8⟩, ⟨"weight", .faces, .f32⟩]
  outputs := [⟨"divergence", .sites, 5⟩]

end Contract

end MicroSimulator
