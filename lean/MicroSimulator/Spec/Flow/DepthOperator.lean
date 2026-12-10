module

public import MicroSimulator.Spec.Flow.Grid /- Grid, inverseSpacingSquared -/

/-!
# The depth-averaged operator

The depth-averaged solver holds one pressure for each *active* site: each site whose pressure
the system determines, numbered in ascending order of the site. Conjugate gradients applies the
system's operator to a vector over the active sites many times in every solve. This module
specifies what the operator must return at each active site, from what it is handed: the vector,
and for each active site its *neighbor* in each of the six directions, the conductance to it, and
its conductance to the pressures held beyond its open exterior faces.

A site's six neighbors are kept in the kernels' order of `directions`, along `x`, `y`, and `z` in
turn, down and then up, as six *slots*: the slot of a direction is `2 a`, for its axis `a`, and
one more for the direction up. A slot names the neighbor's place among the active sites, or no
neighbor, where the step leaves the grid or reaches a site that is not active.

At an active site `i` the operator returns the boundary conductance times the site's own value,
plus, over the slots that name a neighbor `j`, the conductance of the slot over the square of the
spacing along its axis, times the difference of the two values,

  `b_i x_i + Σ_d c_{i,d} / h_d² (x_i - x_j)`.

A slot that names no neighbor is passed over, and its conductance is not read.

The definition follows the kernels' order of operations: it starts from the boundary term, and
adds one direction at a time, the conductance times the inverse square spacing, times the
difference. Over the real numbers the order does not matter; in the kernels' arithmetic it is one
of the things the tolerance of the kernel's contract allows for. The kernels receive the inverse
square spacing from the host, in binary64 and on Metal as a pair of binary32 words.

`Theory.Flow.DepthOperator` proves that the definition, taken over `ℝ`, is the outflow of a
`PressureGrid` plus the boundary term, the stencil `L + diag(b)` of `Stencil`. The engine
computes it as `apply_depth_operator` in `cpp/core/flow_depth_system.hpp` on the CPU, as
`depth_flow_operator_double` in `cpp/cuda/kernels/flow_depth.cu`, and as `depth_operator_site`,
run by the kernel `depth_pair_operator`, in `cpp/metal/kernels/flow_depth.metal`.
-/

@[expose] public section

namespace MicroSimulator

namespace Spec.Flow

open _root_.MicroSimulator.Lattice

/-- **The slot of a direction** among a site's six neighbors: `2 a` along the axis `a`, and one
more for the direction up, in the kernels' order of `directions`. -/
def slot (d : Direction) : ℕ :=
  2 * d.1.val + if d.2 then 1 else 0

/-- The slot of a direction is one of the six. -/
theorem slot_lt (d : Direction) : slot d < 6 := by
  revert d
  decide

/-- **The reverse of a direction**: along the same axis, the other way. A step can be retraced
by a step in the reverse direction. -/
def reverse (d : Direction) : Direction :=
  (d.1, !d.2)

/-- Reversing a direction twice gives it back. -/
theorem reverse_reverse (d : Direction) : reverse (reverse d) = d := by
  simp [reverse]

variable {K : Type*} [Add K] [Sub K] [Mul K] [Div K] [One K] {n : ℕ}

variable (grid : Grid K) (input : Fin n → K) (neighbor : Fin n → Direction → Option (Fin n))
  (conductance : Fin n → Direction → K) (boundaryConductance : Fin n → K)

/-- **What one direction adds** to the running value at an active site: nothing where the slot
names no neighbor, and otherwise the conductance over the square of the spacing, times the
difference of the site's value and its neighbor's. -/
def depthStep (i : Fin n) (value : K) (d : Direction) : K :=
  match neighbor i d with
  | none => value
  | some j => value + conductance i d * grid.inverseSpacingSquared d.1 * (input i - input j)

/-- **The depth-averaged operator at an active site.** The boundary conductance times the site's
value, and each direction's term added in the kernels' order. -/
def depthOperator (i : Fin n) : K :=
  directions.foldl (depthStep grid input neighbor conductance i)
    (boundaryConductance i * input i)

end Spec.Flow

end MicroSimulator
