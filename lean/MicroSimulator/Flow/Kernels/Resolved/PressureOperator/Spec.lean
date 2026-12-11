module

public import MicroSimulator.Engine.Grid /- SiteField -/

/-!
# The pressure operator of the commutator

The resolved solver preconditions its block system with the least-squares commutator, and each
application of the preconditioner solves twice, by conjugate gradients, for a pressure under the
operator `L = -D M⁻¹ G` over the sites an open face holds. The GPU backends apply that operator
as the seven-point stencil of the finest level of the pressure hierarchy, which the host
assembles in `make_pressure_levels`, and with it the dot product of the vector with what the
operator makes of it, the curvature of the conjugate-gradient step. This module specifies both,
from what the kernel is handed: the vector, and over the level's lattice the diagonal of each
site and the weight toward its lower and its upper neighbor along each axis.

At a site whose diagonal is positive the operator returns the diagonal times the site's own
value, less, over the directions whose weight is positive, the weight times the neighbor's
value,

  `(L x)_i = d_i x_i - Σ_d w_{i,d} x_{j(i,d)}`.

A weight that is not positive is passed over, and the neighbor in its direction is not read. A
site whose diagonal is not positive is not part of the level: the operator returns zero there,
and reads none of its weights. The directions are taken in the kernels' order of `directions`,
along `x`, `y`, and `z` in turn, down and then up.

A positive weight toward no site, at an end of the lattice, makes the kernels read beyond the
lattice. The engine's assembly puts the weight of an open exterior face on the diagonal alone,
so no input it builds has one; the specification passes such a weight over, and the conditions
of `Flow.Kernels.Resolved.PressureOperator.Bridge`, which the oracle checks, exclude it.

The *dot* is `Σ_i (L x)_i x_i` over every site of the level. Each backend adds its terms in its
own order, so the definition adds them in the order of the flat index, which over the real
numbers is any order.

`Flow.Kernels.Resolved.PressureOperator.Bridge` proves that the definition, taken over `ℝ`, is the
outflow of a `PressureGrid` whose exterior is a column held at zero, so that the theorems of
`PressureGrid` hold of it: the dot is not negative, and a vector that the operator takes to zero
away from a set of ports has its extremes at a port or at the exterior's zero. The engine computes
the operator as `pressure_apply_value`, run with the dot by the kernel `pressure_operator_dot`, in
`cpp/metal/kernels/flow.metal` and `cpp/cuda/kernels/flow.cu`, and on the CPU reads the same
stencil in `pressure_residual` in `cpp/cpu/cpu_flow_multigrid.hpp`, its multigrid's residual.
-/

@[expose] public section

namespace MicroSimulator

namespace Flow.Kernels

open Engine

open _root_.MicroSimulator.Lattice

/-- **The sites of a level in the order of the flat index**: `x` slowest, then `y`, then `z`. -/
def siteList (s : Shape) : List s.Sites :=
  List.finRange s.nx ×ˢ (List.finRange s.ny ×ˢ List.finRange s.nz)

variable {K : Type*} [Add K] [Sub K] [Mul K] [Zero K] [LT K] [DecidableRel (α := K) (· < ·)]

variable (s : Shape) (input diagonal : SiteField s K) (weight : s.Sites → Direction → K)

/-- **What one direction takes away** from the running value at a site: where the weight is
positive and a site lies in its direction, the weight times that site's value; nothing
otherwise. -/
def pressureStep (i : s.Sites) (value : K) (d : Direction) : K :=
  if 0 < weight i d then
    match shift i d.1 d.2 with
    | some j => value - weight i d * input j
    | none => value
  else value

/-- **The pressure operator at a site.** Where the diagonal is positive, the diagonal times the
site's value, less each direction's term in the kernels' order; zero elsewhere. -/
def pressureOperator (i : s.Sites) : K :=
  if 0 < diagonal i then
    directions.foldl (pressureStep s input weight i) (diagonal i * input i)
  else 0

/-- **The dot of the vector with what the operator makes of it**, `Σ_i (L x)_i x_i`, added in the
order of the flat index. -/
def pressureDot : K :=
  (siteList s).foldl
    (fun total i => total + pressureOperator s input diagonal weight i * input i) 0

end Flow.Kernels

end MicroSimulator
