module

public import MicroSimulator.Contract.Kernel /- KernelContract -/
public import MicroSimulator.Spec.Flow.Momentum /- Spec.Flow.momentum -/
public import Mathlib.Algebra.Order.Ring.Rat /- |q| on ℚ -/

/-!
# The contracts of the flow kernels

A flow kernel reads and writes flat buffers in the layout of `Layout`. This module states each
contract's specification on flat buffers, as the kernel sees them, and proves that it is the
specification on fields: the value at the flat index of a face is the value at that face.

## The momentum operator

`resolved_flow_momentum` returns `Spec.Flow.momentum` at every face. On a face that carries flow
the value is a sum of at most seven terms, the drag term and one for each direction:

  `drag x - Σ_d (n_d - x) / h_d²`.

The drag term is one product, one rounding. A direction's term takes four: the square of the
spacing, its inverse, the difference `n_d - x`, and the product. Adding the six terms takes six
more. So the contract allows `k = 10` roundings against the bound

  `B = |drag x| + Σ_d (|n_d| + |x|) / h_d²`,

over the directions along which the grid is more than one site deep. A face that carries no flow
returns zero, and its bound is zero: the kernel must return zero exactly.
-/

@[expose] public section

namespace MicroSimulator

namespace Contract

open Spec.Flow _root_.MicroSimulator.Lattice

/-- **The buffers of the momentum operator**, as `resolved_flow_momentum` is handed them: the
velocities, which faces carry flow, which exist, and the drag of each face, one value a face in
the layout of `Layout`. -/
structure MomentumBuffers (K : Type*) where
  /-- `input`, the velocity of each face -/
  input : Array K
  /-- `active`, whether each face carries flow -/
  active : Array Bool
  /-- `exists`, whether each face exists -/
  present : Array Bool
  /-- `face_drag`, the drag of each face -/
  faceDrag : Array K

/-- **A buffer as a field on the faces**: the value at a face is the value at its flat index. -/
def faceField {α : Type*} [Inhabited α] (s : Shape) (buffer : Array α) : FaceField s α :=
  fun component i => buffer[s.faceIndex component i]!

/-- **A field on the faces as a buffer**, one value at each flat index, and the default where no
face has the index. -/
def faceBuffer {α : Type*} [Inhabited α] (s : Shape) (field : FaceField s α) : Array α :=
  Array.ofFn fun k : Fin s.faceTotal =>
    match s.faceAt k.val with
    | some ⟨component, i⟩ => field component i
    | none => default

/-- **A field is read back from its buffer** at the flat index of every face. -/
theorem faceBuffer_faceIndex {α : Type*} [Inhabited α] (s : Shape) (field : FaceField s α)
    (component : Fin 3) (i : s.Faces component) :
    (faceBuffer s field)[s.faceIndex component i]! = field component i := by
  have below := s.faceIndex_lt component i
  unfold faceBuffer
  rw [getElem!_pos (Array.ofFn _) _ (by simpa using below), Array.getElem_ofFn,
    s.faceAt_faceIndex]

section Momentum

variable {K : Type*} [Sub K] [Mul K] [Div K] [Neg K] [Zero K] [One K] [Inhabited K]

/-- **The momentum operator on flat buffers**: `Spec.Flow.momentum` at the face of each flat
index. -/
def momentumBuffer (grid : Grid K) (buffers : MomentumBuffers K) : Array K :=
  faceBuffer grid.shape fun component i =>
    momentum grid (faceField grid.shape buffers.input) (faceField grid.shape buffers.active)
      (faceField grid.shape buffers.present) (faceField grid.shape buffers.faceDrag) component i

/-- **On buffers the operator is the specification**: at the flat index of a face it is
`Spec.Flow.momentum` at that face, of the fields the buffers hold. -/
theorem momentumBuffer_faceIndex (grid : Grid K) (buffers : MomentumBuffers K)
    (component : Fin 3) (i : grid.shape.Faces component) :
    (momentumBuffer grid buffers)[grid.shape.faceIndex component i]! =
      momentum grid (faceField grid.shape buffers.input) (faceField grid.shape buffers.active)
        (faceField grid.shape buffers.present) (faceField grid.shape buffers.faceDrag)
        component i :=
  faceBuffer_faceIndex _ _ component i

end Momentum

/-- **The bound of the momentum operator at a face**, `B = |drag x| + Σ_d (|n_d| + |x|) / h_d²`
over the directions along which the grid is more than one site deep, and zero on a face that
carries no flow. -/
def momentumBound (grid : Grid ℚ) (input : FaceField grid.shape ℚ)
    (active present : FaceField grid.shape Bool) (faceDrag : FaceField grid.shape ℚ)
    (component : Fin 3) (i : grid.shape.Faces component) : ℚ :=
  if active component i then
    directions.foldl (fun total d =>
        if grid.shape.dim d.1 = 1 then total
        else total + (|neighbor grid input present component i d| + |input component i|) *
          grid.inverseSpacingSquared d.1)
      |faceDrag component i * input component i|
  else 0

/-- **The bound of the momentum operator on flat buffers.** -/
def momentumBoundBuffer (grid : Grid ℚ) (buffers : MomentumBuffers ℚ) : Array ℚ :=
  faceBuffer grid.shape fun component i =>
    momentumBound grid (faceField grid.shape buffers.input) (faceField grid.shape buffers.active)
      (faceField grid.shape buffers.present) (faceField grid.shape buffers.faceDrag) component i

/-- **The contract of the momentum operator.** -/
def momentumContract : KernelContract where
  kernel := "resolved_flow_momentum"
  specification := "MicroSimulator.Spec.Flow.momentum"
  sources := [
    ⟨"cpu", "cpp/core/flow_resolved_system.hpp", "apply_resolved_momentum"⟩,
    ⟨"metal", "cpp/metal/kernels/flow.metal", "resolved_flow_momentum"⟩,
    ⟨"cuda", "cpp/cuda/kernels/flow.cu", "resolved_flow_momentum"⟩]
  roundings := 10

end Contract

end MicroSimulator
