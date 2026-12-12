module

public import MicroSimulator.Flow.Kernels.Resolved.Divergence.Contract
public import Oracle.Flow.Cases
/-!
# The fixture of the divergence

`resolved_flow_divergence` on every flow case. The values and the weights are given on every
face, including the faces of solid sites and the faces that carry no flow, so the case tests the
kernel on every value it reads and shows that a solid site reads none. The weights are dyadic,
lie between `1/2` and `3/2`, and differ from face to face, so a weight read from the wrong face
or left out changes the value. The divergence
needs no condition of `Flow.Kernels.Resolved.Divergence.Bridge`; the oracle refuses a case whose
spacing is not positive, since the kernel divides by it.
-/

@[expose] public section

open Lean MicroSimulator Numerics MicroSimulator.Flow.Kernels MicroSimulator.Engine

namespace Oracle

namespace FlowCase

variable (flowCase : FlowCase)

/-- A dyadic weight from an index, spread over `[1/2, 3/2]`. -/
def weightAt (k : ℕ) : ℚ := (((k * 7 + 3) % 9 : ℕ) : ℚ) / 8 + 1 / 2

/-- The buffers of the divergence for the case. -/
def divergenceBuffers : DivergenceBuffers ℚ where
  velocity := faceBuffer flowCase.grid.shape fun component i =>
    dyadicAt 1 (flowCase.grid.shape.faceIndex component i)
  fluid := siteBuffer flowCase.grid.shape flowCase.fluid
  weight := faceBuffer flowCase.grid.shape fun component i =>
    weightAt (flowCase.grid.shape.faceIndex component i)

/-- The axes whose spacing is not positive. -/
def divergenceViolations : List (Fin 3) :=
  (List.finRange 3).filter fun axis => flowCase.grid.spacing axis ≤ 0

/-- The case of the divergence, or the axes at which its spacing is not positive. -/
def divergenceCase : Except String Case := do
  let violations := flowCase.divergenceViolations
  unless violations.isEmpty do
    throw s!"case '{flowCase.name}' has a spacing that is not positive along axes {violations}"
  let buffers := flowCase.divergenceBuffers
  return {
    name := flowCase.name
    shape := flowCase.grid.shape
    spacing := flowCase.grid.spacing
    inputs := [("velocity", rationals buffers.velocity), ("fluid", mask buffers.fluid),
      ("weight", rationals buffers.weight)]
    outputs := [("divergence", divergenceBuffer flowCase.grid buffers,
      divergenceBoundBuffer flowCase.grid buffers)] }

end FlowCase

/-- The fixture of the divergence. -/
def divergenceFixture : Fixture where
  path := "flow/resolved_flow_divergence.json"
  contract := divergenceContract
  cases := flowCases.mapM FlowCase.divergenceCase

end Oracle
