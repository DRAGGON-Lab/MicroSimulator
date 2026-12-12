module

public import MicroSimulator.Flow.Kernels.Depth.Scatter.Contract
public import Oracle.Flow.Depth.Operator
/-!
# The fixture of the scatter of the depth-averaged pressure

`depth_flow_scatter` on every flow case. The active sites are the fluid sites, in ascending order
of the site, as in the fixture of the depth-averaged operator, so the solid sites are the sites
no active site names, which must hold zero. The pressure of an active site is a dyadic plus a
small multiple of `2⁻³⁰`: exact in binary64, and exact on Metal as a pair of binary32 words whose
trailing word is not zero wherever the multiple is not, so the test sees whether both words move.

The oracle refuses a case whose active sites name a site twice or a flat index beyond the grid.
-/

@[expose] public section

open Lean MicroSimulator Numerics MicroSimulator.Flow.Kernels MicroSimulator.Engine

namespace Oracle

namespace FlowCase

variable (flowCase : FlowCase)

/-- The buffers of the scatter for the case. -/
def depthScatterBuffers : DepthScatterBuffers ℚ where
  active := (List.range flowCase.activeSites.length).toArray.map fun k =>
    dyadicAt 5 k + ((k % 7 : ℕ) : ℚ) / 2 ^ 30
  sites := (flowCase.activeSites.map flowCase.grid.shape.siteIndex).toArray

/-- The conditions of the scatter that the case's buffers fail, each named. -/
def depthScatterViolations : List String :=
  let buffers := flowCase.depthScatterBuffers
  let sizes := if buffers.sites.size = buffers.active.size then [] else ["buffer lengths"]
  let beyond := (List.range buffers.sites.size).filterMap fun k =>
    if buffers.sites[k]! < flowCase.grid.shape.siteTotal then none else some s!"site {k}"
  let twice := (List.range buffers.sites.size).filterMap fun k =>
    if (buffers.sites.toList.take k).contains buffers.sites[k]! then some s!"repeated site {k}"
    else none
  sizes ++ beyond ++ twice

/-- The case of the scatter, or the conditions it fails. -/
def depthScatterCase : Except String Case := do
  let violations := flowCase.depthScatterViolations
  unless violations.isEmpty do
    throw s!"case '{flowCase.name}' fails the conditions at {violations}"
  let buffers := flowCase.depthScatterBuffers
  return {
    name := flowCase.name
    shape := flowCase.grid.shape
    spacing := flowCase.grid.spacing
    activeCount := buffers.active.size
    inputs := [("active", rationals buffers.active), ("sites", indices buffers.sites)]
    outputs := [("pressure", depthScatterBuffer flowCase.grid.shape buffers,
      depthScatterBoundBuffer flowCase.grid.shape buffers)] }

end FlowCase

/-- The fixture of the scatter of the depth-averaged pressure. -/
def depthScatterFixture : Fixture where
  path := "flow/depth_flow_scatter.json"
  contract := depthScatterContract
  cases := flowCases.mapM FlowCase.depthScatterCase

end Oracle
