module

public import MicroSimulator.Flow.Kernels.Resolved.Momentum.Contract
public import Oracle.Flow.Cases
/-!
# The fixture of the momentum operator

`resolved_flow_momentum` on every flow case. The velocities are given on every face, including
those that carry no flow, so the case tests the kernel on every value it reads. The drag of a
face that the operator's own arithmetic holds may be as low as `-1/4`, as the drag of a wall
farther than the operator's own is; the oracle refuses a case in which a face that carries flow
does not exist or has a negative coefficient, the conditions `IsMomentumInput` of
`Flow.Kernels.Resolved.Momentum.Bridge`.
-/

@[expose] public section

open Lean MicroSimulator Numerics MicroSimulator.Flow.Kernels MicroSimulator.Engine

namespace Oracle

namespace FlowCase

variable (flowCase : FlowCase)

/-- The buffers of the momentum operator for the case. -/
def momentumBuffers : MomentumBuffers ℚ where
  input := faceBuffer flowCase.grid.shape fun component i =>
    dyadicAt 0 (flowCase.grid.shape.faceIndex component i)
  active := faceBuffer flowCase.grid.shape flowCase.active
  present := faceBuffer flowCase.grid.shape flowCase.present
  faceDrag := faceBuffer flowCase.grid.shape flowCase.dragAt

/-- The faces at which a condition of the momentum operator fails: a face that carries flow but
does not exist, or whose coefficient is negative. -/
def momentumViolations : List ℕ :=
  (List.finRange 3).flatMap fun component =>
    (List.finRange (flowCase.grid.shape.faceDim component 0)).flatMap fun x =>
      (List.finRange (flowCase.grid.shape.faceDim component 1)).flatMap fun y =>
        (List.finRange (flowCase.grid.shape.faceDim component 2)).filterMap fun z =>
          let i : flowCase.grid.shape.Faces component := (x, y, z)
          let fails := flowCase.active component i &&
            (!flowCase.present component i ||
              decide (flowCase.dragAt component i + flowCase.held component i < 0))
          if fails then some (flowCase.grid.shape.faceIndex component i) else none

/-- The case of the momentum operator, or the faces at which it fails the operator's
conditions. -/
def momentumCase : Except String Case := do
  let violations := flowCase.momentumViolations
  unless violations.isEmpty do
    throw s!"case '{flowCase.name}' fails the conditions at faces {violations}"
  let buffers := flowCase.momentumBuffers
  return {
    name := flowCase.name
    shape := flowCase.grid.shape
    spacing := flowCase.grid.spacing
    inputs := [("input", rationals buffers.input), ("active", mask buffers.active),
      ("exists", mask buffers.present), ("face_drag", rationals buffers.faceDrag)]
    outputs := [("output", momentumBuffer flowCase.grid buffers,
      momentumBoundBuffer flowCase.grid buffers)] }

end FlowCase

/-- The fixture of the momentum operator. -/
def momentumFixture : Fixture where
  path := "flow/resolved_flow_momentum.json"
  contract := momentumContract
  cases := flowCases.mapM FlowCase.momentumCase

end Oracle
