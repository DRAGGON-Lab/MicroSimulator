module

public import MicroSimulator.Flow.Kernels.Resolved.BlockSystem.Contract
public import Oracle.Flow.Cases

/-!
# The fixture of the forcing of the block system

`resolved_force` on every flow case. The boundary's pressure is given at every face and the known
pressure and the force of the cells at every site, so the case tests the function on every value
it reads and on values it must not read: the boundary's pressure of a face with a site on both
sides, and anything at a face that carries no flow. The known pressure is a binary64 field whose
values binary32 does not hold.

The fluid mask the function is handed marks solid, besides the case's solid sites, every site
within the ends of the grid along `x` whose flat index leaves `5` on division by `11`. Some of
these stand beside faces that carry flow, so the function reads the known pressure of a solid
site, which it reads whatever the mask, and leaves out the force of the cells there, branches the
engine's assembly, which makes the masks agree, never reaches. The channel is given a known
pressure and cells, the grid one site deep cells alone, and the cube a known pressure alone, so
each branch of a missing input is taken.

The oracle refuses a case in which cells push and a face that carries flow has no fluid site
beside it in the mask, and a case with a spacing that is not positive.
-/

@[expose] public section

open Lean MicroSimulator Numerics MicroSimulator.Flow.Kernels MicroSimulator.Engine

namespace Oracle

namespace FlowCase

variable (flowCase : FlowCase)

/-- The fluid mask the forcing is handed: the case's fluid sites, less those within the ends of
the grid along `x` whose flat index leaves `5` on division by `11`. -/
def forceFluid : SiteField flowCase.grid.shape Bool :=
  fun i => flowCase.fluid i &&
    !(flowCase.grid.shape.siteIndex i % 11 == 5 && 0 < i.1.val &&
      i.1.val + 1 < flowCase.grid.shape.nx)

/-- Whether a known pressure is given: in every case but the one a site deep. -/
def hasKnown : Bool :=
  flowCase.name != "one site deep"

/-- Whether cells push: in every case but the cube. -/
def hasCells : Bool :=
  flowCase.name != "open cube"

/-- The buffers of the forcing for the case. -/
def forceBuffers : ForceBuffers ℚ where
  fluid := siteBuffer flowCase.grid.shape flowCase.forceFluid
  active := faceBuffer flowCase.grid.shape flowCase.active
  boundaryPressure := faceBuffer flowCase.grid.shape fun component i =>
    dyadicAt 5 (flowCase.grid.shape.faceIndex component i)
  hasKnown := flowCase.hasKnown
  knownPressure := siteBuffer flowCase.grid.shape fun i =>
    dyadicAt 7 (flowCase.grid.shape.siteIndex i) + 1 / 2 ^ 30
  hasCells := flowCase.hasCells
  source := fun component => siteBuffer flowCase.grid.shape fun i =>
    dyadicAt (8 + component.val) (flowCase.grid.shape.siteIndex i)

/-- The faces that carry flow with no fluid site beside them in the mask the forcing is handed,
by flat index. -/
def forceViolations : List ℕ :=
  (List.range flowCase.grid.shape.faceTotal).filter fun k =>
    match flowCase.grid.shape.faceAt k with
    | some ⟨component, i⟩ =>
      let fluidAt : Option flowCase.grid.shape.Sites → Bool
        | some j => flowCase.forceFluid j
        | none => false
      flowCase.active component i &&
        !(fluidAt (flowCase.grid.shape.lowerSite component i) ||
          fluidAt (flowCase.grid.shape.upperSite component i))
    | none => false

/-- The case of the forcing, or the reason the oracle refuses it. -/
def forceCase : Except String Case := do
  let spacings := flowCase.spacingViolations
  unless spacings.isEmpty do
    throw s!"case '{flowCase.name}' has spacings that are not positive: {spacings}"
  let violations := flowCase.forceViolations
  if flowCase.hasCells && !violations.isEmpty then
    throw s!"case '{flowCase.name}' has faces that carry flow beside no fluid site: {violations}"
  let buffers := flowCase.forceBuffers
  return {
    name := flowCase.name
    shape := flowCase.grid.shape
    spacing := flowCase.grid.spacing
    inputs := [("fluid", mask buffers.fluid), ("active", mask buffers.active),
      ("boundary_pressure", rationals buffers.boundaryPressure),
      ("has_known_pressure", flag buffers.hasKnown),
      ("known_pressure", rationals buffers.knownPressure),
      ("has_cells", flag buffers.hasCells), ("source_x", rationals (buffers.source 0)),
      ("source_y", rationals (buffers.source 1)), ("source_z", rationals (buffers.source 2))]
    outputs := [("force", forceBuffer flowCase.grid buffers,
      forceBoundBuffer flowCase.grid buffers)] }

end FlowCase

/-- The fixture of the forcing of the block system. -/
def forceFixture : Fixture where
  path := "flow/resolved_flow_force.json"
  contract := forceContract
  cases := flowCases.mapM FlowCase.forceCase

end Oracle
