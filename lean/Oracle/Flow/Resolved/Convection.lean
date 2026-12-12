module

public import MicroSimulator.Flow.Kernels.Resolved.Convection.Contract
public import Oracle.Flow.Cases
/-!
# The fixture of the convective term

`resolved_flow_convection` on every flow case. The velocities are given on every face,
including those that carry no flow and those that do not exist, so the case tests the kernel on
every value it reads: a wall side reads the existence of its faces, an advecting velocity across
the component's axis reads faces of another component, and the far face of a side is read only
where it exists. The velocities are dyadic in `[-5/2, 5/2]`, drawn at the square of each
face's index so that neighbors differ by unequal amounts and the ratio of a limited increment
is not always one. In the channel, a side across the component's axis whose far face does not
exist, against an advecting velocity of either sign, would take a nonzero increment from that
face's velocity, so reading it shows. With them the advecting velocities of the sides take both
signs, the increments both vanish and do not, and every sum and difference the kernel forms is
exact in binary32, so the kernel takes the branches the specification takes.
`Flow.Kernels.Resolved.Convection.Bridge` holds for every input, so the oracle refuses no case.
-/

@[expose] public section

open Lean MicroSimulator Numerics MicroSimulator.Flow.Kernels MicroSimulator.Engine

namespace Oracle

namespace FlowCase

variable (flowCase : FlowCase)

/-- The buffers of the convective term for the case. -/
def convectionBuffers : ConvectionBuffers ℚ where
  velocity := faceBuffer flowCase.grid.shape fun component i =>
    dyadicAt 5 (flowCase.grid.shape.faceIndex component i ^ 2)
  active := faceBuffer flowCase.grid.shape flowCase.active
  present := faceBuffer flowCase.grid.shape flowCase.present

/-- The case of the convective term. -/
def convectionCase : Case :=
  let buffers := flowCase.convectionBuffers
  { name := flowCase.name
    shape := flowCase.grid.shape
    spacing := flowCase.grid.spacing
    inputs := [("velocity", rationals buffers.velocity), ("active", mask buffers.active),
      ("exists", mask buffers.present)]
    outputs := [("output", convectionBuffer flowCase.grid buffers,
      convectionBoundBuffer flowCase.grid buffers)] }

end FlowCase

/-- The fixture of the convective term. -/
def convectionFixture : Fixture where
  path := "flow/resolved_flow_convection.json"
  contract := convectionContract
  cases := pure (flowCases.map FlowCase.convectionCase)

end Oracle
