module

public import MicroSimulator.Flow.Kernels.Resolved.Gradient.Contract
public import Oracle.Flow.Cases
/-!
# The fixture of the pressure gradient

`resolved_flow_gradient` on every flow case. The pressures are given at every site, the solid
ones included, so the case tests that the kernel masks what it should not read. The faces that
carry flow are those of the engine's assembly and, besides them, every third face beside a
fluid site: so the fixture holds faces that carry flow with a solid site on one side, faces at
every end of the grid along every axis, and faces beside a fluid site that carry no flow. The
gradient asks nothing of its masks, and the oracle refuses only a case whose spacing is not
positive, since the bound divides by it.
-/

@[expose] public section

open Lean MicroSimulator Numerics MicroSimulator.Flow.Kernels MicroSimulator.Engine

namespace Oracle

namespace FlowCase

variable (flowCase : FlowCase)

/-- The faces that carry flow in the gradient's fixture: those of the engine's assembly, and
every third face that exists. -/
def gradientActive : FaceField flowCase.grid.shape Bool :=
  fun component i =>
    flowCase.active component i ||
      (flowCase.present component i && flowCase.grid.shape.faceIndex component i % 3 == 0)

/-- The buffers of the pressure gradient for the case. -/
def gradientBuffers : GradientBuffers ℚ where
  pressure := siteBuffer flowCase.grid.shape fun i =>
    dyadicAt 1 (flowCase.grid.shape.siteIndex i)
  fluid := siteBuffer flowCase.grid.shape flowCase.fluid
  active := faceBuffer flowCase.grid.shape flowCase.gradientActive

/-- The case of the pressure gradient, or the axes whose spacing is not positive. -/
def gradientCase : Except String Case := do
  let flat := (List.finRange 3).filter fun axis => flowCase.grid.spacing axis ≤ 0
  unless flat.isEmpty do
    throw s!"case '{flowCase.name}' has a spacing that is not positive along axes {flat}"
  let buffers := flowCase.gradientBuffers
  return {
    name := flowCase.name
    shape := flowCase.grid.shape
    spacing := flowCase.grid.spacing
    inputs := [("pressure", rationals buffers.pressure), ("fluid", mask buffers.fluid),
      ("active", mask buffers.active)]
    outputs := [("gradient", gradientBuffer flowCase.grid buffers,
      gradientBoundBuffer flowCase.grid buffers)] }

end FlowCase

/-- The fixture of the pressure gradient. -/
def gradientFixture : Fixture where
  path := "flow/resolved_flow_gradient.json"
  contract := gradientContract
  cases := flowCases.mapM FlowCase.gradientCase

end Oracle
