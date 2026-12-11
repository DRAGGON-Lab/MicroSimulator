module

public import MicroSimulator.Engine.Grid /- Grid, FaceField -/

/-!
# The momentum operator

The resolved solver applies its momentum operator to a field on the faces, the velocities, many
times in every solve. This module specifies what the operator must return at each face, from
what it is handed: the velocities, which faces carry flow, which faces exist, the drag of each
face, and the grid.

On a face that carries flow the operator returns the drag times the velocity less the centered
second difference along each axis of the grid that is more than one site deep,

  `drag_i x_i - Σ_d (n_d - x_i) / h_d²`,

over the six directions `d`, along each axis down and then up. The value `n_d` read in a
direction is

* along the face's own axis, the next face, or the face's own value at the end of the grid;
* across it, the next face where it exists, and otherwise the opposite of the face's own value,
  which holds a wall's zero half a spacing away.

On any other face it returns zero. An axis along which the grid is one site deep is passed over.

The definition follows the kernels' order of operations: it starts from the drag term and takes
away one direction at a time. Over the real numbers the order does not matter; over binary32 it
is one of the things the tolerance of the kernel's contract allows for.

`MomentumKernel` states the same operator over `ℝ`, for the faces of one component, and proves it
is the stencil `L + diag(e)` of `Stencil`. `Flow.Kernels.Resolved.Momentum.Bridge` proves that the
definition here, taken over `ℝ`, is that operator, so the theorems of `Stencil`, `StaggeredGrid`,
and `Solvability` are about this specification. The engine computes it as `momentum_value` in
`cpp/metal/kernels/flow.metal` and `cpp/cuda/kernels/flow.cu`, run by the kernel
`resolved_flow_momentum`, and as `apply_resolved_momentum` in
`cpp/core/flow_resolved_system.hpp` on the CPU.
-/

@[expose] public section

namespace MicroSimulator

namespace Flow.Kernels

open Engine

open _root_.MicroSimulator.Lattice

variable {K : Type*} [Sub K] [Mul K] [Div K] [Neg K] [Zero K] [One K]

variable (grid : Grid K) (input : FaceField grid.shape K)
  (active present : FaceField grid.shape Bool) (faceDrag : FaceField grid.shape K)

/-- **The value the operator reads in a direction.** Along the face's own axis, the next face, or
the face's own value at the end of the grid. Across it, the next face if it exists, and otherwise
the opposite of the face's own value. -/
def neighbor (component : Fin 3) (i : grid.shape.Faces component) (d : Direction) : K :=
  match shift i d.1 d.2 with
  | some j =>
    if d.1 = component then input component j
    else if present component j then input component j else -input component i
  | none => if d.1 = component then input component i else -input component i

/-- **What one direction takes away** from the running value at a face: nothing along an axis one
site deep, and otherwise the difference of the value read and the face's own, over `h²`. -/
def momentumStep (component : Fin 3) (i : grid.shape.Faces component) (value : K)
    (d : Direction) : K :=
  if grid.shape.dim d.1 = 1 then value
  else value - (neighbor grid input present component i d - input component i) *
    grid.inverseSpacingSquared d.1

/-- **The momentum operator at a face.** On a face that carries flow, the drag times the velocity,
less each direction's second difference in the kernels' order; zero on any other face. -/
def momentum (component : Fin 3) (i : grid.shape.Faces component) : K :=
  if active component i then
    directions.foldl (momentumStep grid input present component i)
      (faceDrag component i * input component i)
  else 0

end Flow.Kernels

end MicroSimulator
