module

public import MicroSimulator.Contract.Flow.BlockOperator
public import Oracle.Flow.Momentum
/-!
# The fixture of the block operator

`resolved_flow_block_operator` on every flow case. The velocities and the masks of the faces are
those of the momentum operator's fixture, and the pressures are given at every site, solid ones
included, so the case tests the kernel on every value it reads. The weights of the faces are
dyadic values between `1/2` and `3/2`, and the scale of the continuity rows is the one the
solver hands the kernel, the inverse of the smallest spacing.

The fluid mask the kernel is handed marks solid, besides the case's solid sites, every site whose
flat index leaves `6` on division by `13`. Some of these stand beside faces that carry flow, so
the gradient reads a solid site's pressure as zero there and the divergence returns zero at a
site whose faces carry flow: branches the engine's assembly, which makes the masks agree, never
reaches. The theorems of `Theory.Flow.BlockOperator` hold for any masks. The oracle refuses a
case that fails the conditions of the momentum operator, `IsMomentumInput` of
`Theory.Flow.Momentum`.
-/

@[expose] public section

open Lean MicroSimulator MicroSimulator.Spec.Flow MicroSimulator.Contract

namespace Oracle

namespace FlowCase

variable (flowCase : FlowCase)

/-- The weight of a face: a dyadic value between `1/2` and `3/2`. -/
def weightAt (k : ℕ) : ℚ := (((k * 7 + 3) % 9 + 4 : ℕ) : ℚ) / 8

/-- The fluid mask the block operator is handed: the case's fluid sites, less those whose flat
index leaves `6` on division by `13`. -/
def blockFluid : SiteField flowCase.grid.shape Bool :=
  fun i => flowCase.fluid i && flowCase.grid.shape.siteIndex i % 13 != 6

/-- The scale of the continuity rows: the inverse of the smallest spacing. -/
def continuityScale : ℚ :=
  1 / min (min (flowCase.grid.spacing 0) (flowCase.grid.spacing 1)) (flowCase.grid.spacing 2)

/-- The buffers of the block operator for the case. -/
def blockOperatorBuffers : BlockOperatorBuffers ℚ where
  input := faceSiteBuffer flowCase.grid.shape
    (fun component i => dyadicAt 0 (flowCase.grid.shape.faceIndex component i))
    (fun i => dyadicAt 3 (flowCase.grid.shape.siteIndex i))
  active := faceBuffer flowCase.grid.shape flowCase.active
  present := faceBuffer flowCase.grid.shape flowCase.present
  faceDrag := faceBuffer flowCase.grid.shape flowCase.dragAt
  fluid := siteBuffer flowCase.grid.shape flowCase.blockFluid
  continuityScale := flowCase.continuityScale
  weight := faceBuffer flowCase.grid.shape fun component i =>
    weightAt (flowCase.grid.shape.faceIndex component i)

/-- The case of the block operator, or the faces at which it fails the momentum operator's
conditions. -/
def blockOperatorCase : Except String Case := do
  let violations := flowCase.momentumViolations
  unless violations.isEmpty do
    throw s!"case '{flowCase.name}' fails the conditions at faces {violations}"
  let buffers := flowCase.blockOperatorBuffers
  return {
    name := flowCase.name
    shape := flowCase.grid.shape
    spacing := flowCase.grid.spacing
    inputs := [("input", rationals buffers.input), ("active", mask buffers.active),
      ("exists", mask buffers.present), ("face_drag", rationals buffers.faceDrag),
      ("fluid", mask buffers.fluid), ("continuity_scale", rational buffers.continuityScale),
      ("weight", rationals buffers.weight)]
    outputs := [("output", blockOperatorBuffer flowCase.grid buffers,
      blockOperatorBoundBuffer flowCase.grid buffers)] }

end FlowCase

/-- The fixture of the block operator. -/
def blockOperatorFixture : Fixture where
  path := "flow/resolved_flow_block_operator.json"
  contract := blockOperatorContract
  cases := flowCases.mapM FlowCase.blockOperatorCase

end Oracle
