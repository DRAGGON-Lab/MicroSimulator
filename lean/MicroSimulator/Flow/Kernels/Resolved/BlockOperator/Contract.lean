module

public import MicroSimulator.Engine.Buffer /- faceSiteBuffer, siteFieldAfterFaces -/
public import MicroSimulator.Flow.Kernels.Resolved.Divergence.Contract /- divergenceBound -/
public import MicroSimulator.Flow.Kernels.Resolved.Gradient.Contract /- gradientBound -/
public import MicroSimulator.Flow.Kernels.Resolved.Momentum.Contract /- momentumBound -/
public import MicroSimulator.Flow.Kernels.Resolved.BlockOperator.Spec /- blockFace, blockSite -/
public import Mathlib.Algebra.Order.Ring.Rat /- |q| on ℚ -/

/-!
# The contract of the block operator

`resolved_flow_block_operator` reads one buffer that holds the velocity of every face and then
the pressure of every site, and writes one in the same layout: `Flow.Kernels.blockFace` at every
face, then `Flow.Kernels.blockSite` at every site.

At a face that carries flow the value is a sum of at most eight terms: the seven of the momentum
operator, `drag x - Σ_d (n_d - x) / h_d²`, and the gradient, `(p_upper - p_lower) / h`. A
direction's term takes four roundings, the square of the spacing, its inverse, the difference,
and the product; the drag term one; the gradient two, the difference and the quotient. Adding
the eight terms takes seven more: six within the momentum operator and one to add the gradient.
So a face takes at most `4 + 7 = 11` roundings, against the bound

  `B = |drag x| + Σ_d (|n_d| + |x|) / h_d² + (|p_upper| + |p_lower|) / h`,

over the directions along which the grid is more than one site deep. A face that carries no flow
returns zero, and its bound is zero: the kernel must return zero exactly.

At a fluid site the value is the scale `c` times a sum of three terms, one an axis,
`(W_upper u_upper - W_lower u_lower) / h`. A term takes three roundings, the products, the
difference, and the quotient; adding the three to zero takes two, since adding the first to zero
is exact; and the scale one more, six in all, against the bound

  `B = |c| Σ_a (|W_upper u_upper| + |W_lower u_lower|) / h_a`.

A solid site returns zero exactly. The contract states one count for the whole buffer, the
larger, `k = 11`. The scale and the spacings are handed to the kernel exactly, and the rounding
of the inverse square spacing, which the host computes in binary32, is among the four of a
direction's term.
-/

@[expose] public section

namespace MicroSimulator

namespace Flow.Kernels

open Engine

open Flow.Kernels Engine

/-- **The buffers of the block operator**, as `resolved_flow_block_operator` is handed them: the
velocity of each face and then the pressure of each site, which faces carry flow, which exist,
the drag of each face, which sites are fluid, the scale of the continuity rows, and the weight of
each face. -/
structure BlockOperatorBuffers (K : Type*) where
  /-- `input`, the velocity of each face and then the pressure of each site -/
  input : Array K
  /-- `active`, whether each face carries flow -/
  active : Array Bool
  /-- `exists`, whether each face exists -/
  present : Array Bool
  /-- `face_drag`, the drag of each face -/
  faceDrag : Array K
  /-- `fluid`, whether each site is fluid -/
  fluid : Array Bool
  /-- `continuity_scale`, the scale of the continuity rows -/
  continuityScale : K
  /-- `weight`, the weight of each face in the divergence -/
  weight : Array K

section BlockOperator

variable {K : Type*} [Add K] [Sub K] [Mul K] [Div K] [Neg K] [Zero K] [One K] [Inhabited K]

/-- **The block operator on flat buffers**: `Flow.Kernels.blockFace` at the flat index of each
face, and `Flow.Kernels.blockSite` after the faces at the flat index of each site, of the velocity
and pressure the input holds. -/
def blockOperatorBuffer (grid : Grid K) (buffers : BlockOperatorBuffers K) : Array K :=
  faceSiteBuffer grid.shape
    (fun component i =>
      blockFace grid (faceField grid.shape buffers.input)
        (siteFieldAfterFaces grid.shape buffers.input) (faceField grid.shape buffers.active)
        (faceField grid.shape buffers.present) (faceField grid.shape buffers.faceDrag)
        (siteField grid.shape buffers.fluid) component i)
    (fun i =>
      blockSite grid (faceField grid.shape buffers.input) (siteField grid.shape buffers.fluid)
        buffers.continuityScale (faceField grid.shape buffers.weight) i)

/-- **On buffers the operator is the specification at every face**: at the flat index of a face
it is `Flow.Kernels.blockFace` at that face, of the fields the buffers hold. -/
theorem blockOperatorBuffer_faceIndex (grid : Grid K) (buffers : BlockOperatorBuffers K)
    (component : Fin 3) (i : grid.shape.Faces component) :
    (blockOperatorBuffer grid buffers)[grid.shape.faceIndex component i]! =
      blockFace grid (faceField grid.shape buffers.input)
        (siteFieldAfterFaces grid.shape buffers.input) (faceField grid.shape buffers.active)
        (faceField grid.shape buffers.present) (faceField grid.shape buffers.faceDrag)
        (siteField grid.shape buffers.fluid) component i :=
  faceSiteBuffer_faceIndex _ _ _ component i

/-- **On buffers the operator is the specification at every site**: after the faces, at the
flat index of a site, it is `Flow.Kernels.blockSite` at that site, of the fields the buffers
hold. -/
theorem blockOperatorBuffer_siteIndex (grid : Grid K) (buffers : BlockOperatorBuffers K)
    (i : grid.shape.Sites) :
    siteFieldAfterFaces grid.shape (blockOperatorBuffer grid buffers) i =
      blockSite grid (faceField grid.shape buffers.input) (siteField grid.shape buffers.fluid)
        buffers.continuityScale (faceField grid.shape buffers.weight) i :=
  siteFieldAfterFaces_faceSiteBuffer _ _ _ i

end BlockOperator

section Bound

variable (grid : Grid ℚ) (velocity : FaceField grid.shape ℚ) (pressure : SiteField grid.shape ℚ)
  (active present : FaceField grid.shape Bool) (faceDrag : FaceField grid.shape ℚ)
  (fluid : SiteField grid.shape Bool) (continuityScale : ℚ) (weight : FaceField grid.shape ℚ)

/-- **The bound of the block operator at a face**: the bound of the momentum operator plus that
of the gradient. -/
def blockFaceBound (component : Fin 3) (i : grid.shape.Faces component) : ℚ :=
  momentumBound grid velocity active present faceDrag component i +
    gradientBound grid pressure fluid active component i

/-- **The bound of the block operator at a site**: the magnitude of the scale times the bound of
the divergence. -/
def blockSiteBound (i : grid.shape.Sites) : ℚ :=
  |continuityScale| * divergenceBound grid velocity weight fluid i

end Bound

/-- **The bound of the block operator on flat buffers**, in the layout of its output. -/
def blockOperatorBoundBuffer (grid : Grid ℚ) (buffers : BlockOperatorBuffers ℚ) : Array ℚ :=
  faceSiteBuffer grid.shape
    (fun component i =>
      blockFaceBound grid (faceField grid.shape buffers.input)
        (siteFieldAfterFaces grid.shape buffers.input) (faceField grid.shape buffers.active)
        (faceField grid.shape buffers.present) (faceField grid.shape buffers.faceDrag)
        (siteField grid.shape buffers.fluid) component i)
    (fun i =>
      blockSiteBound grid (faceField grid.shape buffers.input) (siteField grid.shape buffers.fluid)
        buffers.continuityScale (faceField grid.shape buffers.weight) i)

/-- **The contract of the block operator.** The CPU computes it in binary64 from binary32
inputs, and the GPU backends in binary32. The arguments are in the order of the Metal kernel. -/
def blockOperatorContract : KernelContract where
  kernel := "resolved_flow_block_operator"
  specification := ``MicroSimulator.Flow.Kernels.blockOperator
  sources := [
    ⟨"cpu", "cpp/core/flow_resolved_system.hpp", "apply_resolved_block_operator", 53⟩,
    ⟨"metal", "cpp/metal/kernels/flow.metal", "resolved_flow_block_operator", 24⟩,
    ⟨"cuda", "cpp/cuda/kernels/flow.cu", "resolved_flow_block_operator", 24⟩]
  arguments := [
    ⟨"input", .facesThenSites, .f32⟩, ⟨"active", .faces, .u8⟩, ⟨"exists", .faces, .u8⟩,
    ⟨"face_drag", .faces, .f32⟩, ⟨"fluid", .sites, .u8⟩, ⟨"continuity_scale", .scalar, .f32⟩,
    ⟨"weight", .faces, .f32⟩]
  outputs := [⟨"output", .facesThenSites, 11⟩]

end Flow.Kernels

end MicroSimulator
