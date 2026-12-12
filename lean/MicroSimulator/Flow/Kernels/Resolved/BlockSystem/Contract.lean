module

public import MicroSimulator.Engine.Buffer /- faceField, faceBuffer, siteField -/
public import MicroSimulator.Engine.Contract /- KernelContract -/
public import MicroSimulator.Flow.Kernels.Resolved.BlockSystem.Spec /- Flow.Kernels.force -/
public import Mathlib.Algebra.Order.Ring.Rat /- |q| on ℚ -/

/-!
# The contract of the forcing of the block system

The operator of the block system is held to its specification by the contract of the block
operator. What no other contract holds is the right-hand side: `resolved_force` returns
`Flow.Kernels.force` at every face. It is host code that every backend shares, called in the
constructor of `ResolvedFlowSystem`, so the contract names the CPU's function only.

The function reads the fluid mask of the sites, the mask of the faces that carry flow, the
pressure the boundary holds beyond each face, the known pressure of each site, and the force of
the cells at each site, which the probe hands one component a buffer. A known pressure or a force
of the cells that is not given is an empty buffer, which the arguments `has_known_pressure` and
`has_cells` stand for. The boundary's pressure and the force of the cells are binary32, and the
known pressure binary64.

At a face that carries flow the value is

  `f = fl32(-(P_upper - P_lower) / h) + (s_lower + s_upper) / n`.

The difference and the quotient are rounded in binary64 and the quotient then to binary32, three
roundings; the force of the cells takes one for the sum of the two sides, the first added to zero
exactly, and none for the division by `n`, one or two; adding the two terms takes one more. The
longest path, from a known pressure, takes four, against the bound

  `B = (|P_upper| + |P_lower|) / h + (|s_lower| + |s_upper|) / n`,

with the second term only where cells push. The contract counts every rounding at the unit
roundoff of binary32, the precision of the last rounding of each path, which allows a binary64
rounding more than it can contribute, so the CPU's precision is stated as `24` and `k = 4`. A face
that carries no flow returns zero exactly, against a bound of zero.

A face that carries flow beside no fluid site would divide by zero where cells push. The engine's
assembly makes every such face carry no flow, and the oracle refuses a case with one.
-/

@[expose] public section

namespace MicroSimulator

namespace Flow.Kernels

open Engine

open Flow.Kernels Engine

/-- **The buffers of the forcing**, as `resolved_force` is handed them: which sites are fluid,
which faces carry flow, the boundary's pressure beyond each face, whether a known pressure is
given and its value at each site, and whether cells push and their force at each site, one
component a buffer. -/
structure ForceBuffers (K : Type*) where
  /-- `fluid`, whether each site is fluid -/
  fluid : Array Bool
  /-- `active`, whether each face carries flow -/
  active : Array Bool
  /-- `boundary_pressure`, the pressure the boundary holds beyond each face -/
  boundaryPressure : Array K
  /-- `has_known_pressure`, whether a known pressure is given -/
  hasKnown : Bool
  /-- `known_pressure`, the known pressure of each site -/
  knownPressure : Array K
  /-- `has_cells`, whether cells push -/
  hasCells : Bool
  /-- `source_x`, `source_y`, `source_z`, each component of the force of the cells at each
  site -/
  source : Fin 3 → Array K

section Force

variable {K : Type*} [Add K] [Sub K] [Mul K] [Div K] [Neg K] [Zero K] [One K] [Inhabited K]

/-- **The forcing at a face of the buffers**: `Flow.Kernels.force` of the fields the buffers hold.
-/
def ForceBuffers.forceAt (grid : Grid K) (buffers : ForceBuffers K) (component : Fin 3)
    (i : grid.shape.Faces component) : K :=
  force grid (faceField grid.shape buffers.active) (siteField grid.shape buffers.fluid)
    (faceField grid.shape buffers.boundaryPressure) buffers.hasKnown
    (siteField grid.shape buffers.knownPressure) buffers.hasCells
    (fun c => siteField grid.shape (buffers.source c)) component i

/-- **The forcing on flat buffers**: `Flow.Kernels.force` at the flat index of each face. -/
def forceBuffer (grid : Grid K) (buffers : ForceBuffers K) : Array K :=
  faceBuffer grid.shape (buffers.forceAt grid)

omit [Mul K] in
/-- **On buffers the forcing is the specification at every face**: at the flat index of a face
it is `Flow.Kernels.force` at that face, of the fields the buffers hold. -/
theorem forceBuffer_faceIndex (grid : Grid K) (buffers : ForceBuffers K) (component : Fin 3)
    (i : grid.shape.Faces component) :
    (forceBuffer grid buffers)[grid.shape.faceIndex component i]! =
      force grid (faceField grid.shape buffers.active) (siteField grid.shape buffers.fluid)
        (faceField grid.shape buffers.boundaryPressure) buffers.hasKnown
        (siteField grid.shape buffers.knownPressure) buffers.hasCells
        (fun c => siteField grid.shape (buffers.source c)) component i :=
  faceBuffer_faceIndex _ _ component i

end Force

section Bound

variable (grid : Grid ℚ) (buffers : ForceBuffers ℚ)

/-- **The bound of the forcing at a face**, `(|P_upper| + |P_lower|) / h`, plus
`(|s_lower| + |s_upper|) / n` where cells push, at a face that carries flow; zero at any other
face. -/
def forceBound (component : Fin 3) (i : grid.shape.Faces component) : ℚ :=
  let fluid := siteField grid.shape buffers.fluid
  let source := fun c => siteField grid.shape (buffers.source c)
  let known := knownSide grid (faceField grid.shape buffers.boundaryPressure) buffers.hasKnown
    (siteField grid.shape buffers.knownPressure) component i
  let lower := grid.shape.lowerSite component i
  let upper := grid.shape.upperSite component i
  if faceField grid.shape buffers.active component i then
    (|known upper| + |known lower|) / |grid.spacing component| +
      if buffers.hasCells then
        (|sideSource grid fluid source component lower| +
            |sideSource grid fluid source component upper|) /
          (sideCount grid fluid lower + sideCount grid fluid upper)
      else 0
  else 0

/-- **The bound of the forcing on flat buffers.** -/
def forceBoundBuffer : Array ℚ :=
  faceBuffer grid.shape (forceBound grid buffers)

end Bound

/-- **The contract of the forcing.** Host code that every backend shares, which the CPU computes
in binary64 and rounds to binary32, with every rounding counted at the unit roundoff of
binary32. -/
def forceContract : KernelContract where
  kernel := "resolved_flow_force"
  specification := ``MicroSimulator.Flow.Kernels.force
  sources := [⟨"cpu", "cpp/core/flow_resolved_system.hpp", "resolved_force", 24⟩]
  arguments := [
    ⟨"fluid", .sites, .u8⟩, ⟨"active", .faces, .u8⟩, ⟨"boundary_pressure", .faces, .f32⟩,
    ⟨"has_known_pressure", .scalar, .u8⟩, ⟨"known_pressure", .sites, .f64⟩,
    ⟨"has_cells", .scalar, .u8⟩, ⟨"source_x", .sites, .f32⟩, ⟨"source_y", .sites, .f32⟩,
    ⟨"source_z", .sites, .f32⟩]
  outputs := [⟨"force", .faces, 4⟩]

end Flow.Kernels

end MicroSimulator
