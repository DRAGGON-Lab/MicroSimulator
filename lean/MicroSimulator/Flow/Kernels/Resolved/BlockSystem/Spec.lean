module

public import MicroSimulator.Flow.Kernels.Resolved.BlockOperator.Spec /- blockOperator, blockFace,
blockSite -/

/-!
# The block system

The resolved solver solves one linear system for the velocity on the faces and the pressure at
the sites. Its operator is the block operator of `BlockOperator`,

  `(u, p) ↦ (A u + G p, c D (W u))`,

and this module states the rest of the system: which unknowns it holds, and the right-hand side
it is handed.

*The unknowns.* The system holds the velocity of every face of the grid and the pressure of every
site, in one vector, the faces first. A face that carries no flow holds zero: the operator returns
zero there and so does the right-hand side, so its row is empty, and the solution holds zero
there. A solid site's row is empty in the same way. The unknowns the system determines
are the velocities of the faces that carry flow and the pressures of the fluid sites. The masks
that say which these are, which faces carry flow, which exist, and which sites are fluid, are
inputs here, as they are to the kernels, and the theory states what it needs of them.

*The forcing.* At a face that carries flow the right-hand side is the negative gradient of a
*known pressure*, the pressure the solve corrects, plus the force of the cells beside the face:

  `f = -(P_upper - P_lower) / h + (s_lower + s_upper) / n`.

The known pressure of a side is that of the site there, or zero where no known pressure is
given, and on the missing side of a face at the end of the grid it is the pressure the boundary
holds beyond that face. It is read whether or not the site is fluid. The force of the cells,
where cells push, is the mean over the fluid sites beside the face of the component of their
force along the face's axis, `n` the number of those sites, one or two. At any other face the
forcing is zero. The known pressure is a binary64 field, and the first term is computed in
binary64 and rounded once to binary32; the force of the cells is computed in binary32. A system of
flow along one axis, which solves for the correction to a linear profile of the pressure along
that axis, has instead the forcing `1 / ((n + 1) h)` at every face of that axis that carries flow,
for the `n` sites and the spacing `h` of the axis, and zero at every other face.

*The continuity rows.* At a site the right-hand side is a target for the scaled divergence,
`c D (W u)`. It is zero for every system of a flow. A system that solves for the correction to an
approximate solution has the residual of that solution as its whole right-hand side, `blockResidual`
below, its forcing on the faces that carry flow and its continuity target at the fluid sites.

`Flow.Kernels.Resolved.BlockSystem.Bridge` proves that over `ℝ` the system with every face weight
one is a `StaggeredGrid`, so that `Solvability`, the minimality of the dissipation, and the symmetry
of the conductances are about the engine's own system; and that with weights it is the system of
`WeightedContinuity`. The engine forms the forcing as `resolved_force` in
`cpp/core/flow_resolved_system.hpp`, in the constructor of `ResolvedFlowSystem`, the residual in
`solve_refined`, and solves the system with the block operator `apply_resolved_block_operator` in
`solve_resolved_system` of `cpp/cpu/cpu_flow.cpp` on the CPU, and with
`resolved_flow_block_operator` on the GPU backends.
-/

@[expose] public section

namespace MicroSimulator

namespace Flow.Kernels

open Engine

variable {K : Type*} [Add K] [Sub K] [Mul K] [Div K] [Neg K] [Zero K] [One K]

section Forcing

variable (grid : Grid K) (active : FaceField grid.shape Bool) (fluid : SiteField grid.shape Bool)
  (boundaryPressure : FaceField grid.shape K) (hasKnown : Bool)
  (knownPressure : SiteField grid.shape K) (hasCells : Bool)
  (source : Fin 3 → SiteField grid.shape K)

/-- **The known pressure on one side of a face**: at a site, its known pressure, or zero where no
known pressure is given, whether or not the site is fluid; where there is no site, the pressure
the boundary holds beyond the face. -/
def knownSide (component : Fin 3) (i : grid.shape.Faces component) :
    Option grid.shape.Sites → K
  | some j => if hasKnown then knownPressure j else 0
  | none => boundaryPressure component i

/-- **The force of the cells at one side of a face**: the component along the face's axis of the
force at the site there if it is fluid, and zero otherwise. -/
def sideSource (component : Fin 3) : Option grid.shape.Sites → K
  | some j => if fluid j then source component j else 0
  | none => 0

/-- **Whether one side of a face is fluid**, as a count: one at a fluid site, and zero at a solid
site or where there is no site. -/
def sideCount : Option grid.shape.Sites → K
  | some j => if fluid j then 1 else 0
  | none => 0

/-- **The force of the cells on a face**: the mean over the fluid sites beside it of their force
along its axis. -/
def cellForce (component : Fin 3) (i : grid.shape.Faces component) : K :=
  (sideSource grid fluid source component (grid.shape.lowerSite component i) +
      sideSource grid fluid source component (grid.shape.upperSite component i)) /
    (sideCount grid fluid (grid.shape.lowerSite component i) +
      sideCount grid fluid (grid.shape.upperSite component i))

/-- **The forcing at a face.** On a face that carries flow, the negative gradient of the known
pressure, plus the force of the cells where cells push; zero on any other face. -/
def force (component : Fin 3) (i : grid.shape.Faces component) : K :=
  if active component i then
    let pressureForce :=
      -(knownSide grid boundaryPressure hasKnown knownPressure component i
            (grid.shape.upperSite component i) -
          knownSide grid boundaryPressure hasKnown knownPressure component i
            (grid.shape.lowerSite component i)) / grid.spacing component
    if hasCells then pressureForce + cellForce grid fluid source component i else pressureForce
  else 0

end Forcing

section System

variable (grid : Grid K)

/-- **The right-hand side of the block system**: the forcing at a face, and the continuity target
at a site. -/
def blockRightHandSide (forcing : FaceField grid.shape K) (continuity : SiteField grid.shape K) :
    ((component : Fin 3) × grid.shape.Faces component) ⊕ grid.shape.Sites → K
  | .inl ⟨component, i⟩ => forcing component i
  | .inr i => continuity i

variable (velocity : FaceField grid.shape K) (pressure : SiteField grid.shape K)
  (active present : FaceField grid.shape Bool) (faceDrag : FaceField grid.shape K)
  (fluid : SiteField grid.shape Bool) (continuityScale : K) (weight : FaceField grid.shape K)
  (forcing : FaceField grid.shape K) (continuity : SiteField grid.shape K)

/-- **The residual of the block system**: at a face that carries flow, the forcing less the block
operator, and at a fluid site, the continuity target less the block operator; zero at any other
face or site. It is the right-hand side of the system a correction to `(u, p)` solves. -/
def blockResidual : ((component : Fin 3) × grid.shape.Faces component) ⊕ grid.shape.Sites → K
  | .inl ⟨component, i⟩ =>
    if active component i then
      forcing component i -
        blockFace grid velocity pressure active present faceDrag fluid component i
    else 0
  | .inr i =>
    if fluid i then continuity i - blockSite grid velocity fluid continuityScale weight i else 0

end System

end Flow.Kernels

end MicroSimulator
