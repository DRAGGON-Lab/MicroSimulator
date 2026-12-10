module

public import MicroSimulator.Contract.Flow.DepthVelocity
public import Oracle.Flow.Cases
/-!
# The fixture of the depth-averaged velocity

`depth_flow_velocity` on every flow case. The pressure is dyadic at every site, the solid ones
included: a leading dyadic shared by the sites of flat index `2m` and `2m + 1`, plus a small
multiple of `2⁻³¹`. It is exact in binary64, and exact on Metal as a pair of binary32 words
whose trailing word is not zero wherever neither the leading dyadic nor the multiple is. Across
a face between two sites that share the leading dyadic, the difference of the pressures is the
small part alone, so the test sees whether the trailing words enter the difference.

The mobility is a positive dyadic at a fluid site, zero at a solid one, as the assembly of
`DepthAveragedFlowSystem` makes it, and zero at every thirteenth fluid site besides, a closed
column. So the fixture holds faces between two sites of positive mobility, faces with one side
closed, and, in the channel, faces between two solid sites, where the face mobility takes its
branch for a sum that is not positive.

A face of the inlet or the outlet, at either end of the grid along `x` beside a fluid site, has a
dyadic conductance, positive at the lower end and negative at the upper, as the assembly's
`face_conductance` has; every other face of the grid's boundary has none. Every face has a
dyadic pressure beyond it, the closed faces of the boundary included, and the faces between two
sites hold a negative conductance and a pressure that the kernel must not read.

The oracle refuses a case with a negative mobility or a spacing that is not positive.
-/

@[expose] public section

open Lean MicroSimulator MicroSimulator.Spec.Flow MicroSimulator.Contract
open _root_.MicroSimulator.Lattice

namespace Oracle

namespace FlowCase

variable (flowCase : FlowCase)

/-- The mobility of a site: a positive dyadic at a fluid site, and zero at a solid site and at
every thirteenth fluid site. -/
def mobilityAt (i : flowCase.grid.shape.Sites) : ℚ :=
  let k := flowCase.grid.shape.siteIndex i
  if flowCase.fluid i && k % 13 != 6 then (((k * 5 + 3) % 7 + 1 : ℕ) : ℚ) / 4 else 0

/-- The conductance of a face: a dyadic at a face of the inlet or the outlet beside a fluid
site, positive at the lower end and negative at the upper; zero at every other face of the
grid's boundary; and a negative dyadic, which the kernel must not read, between two sites. -/
def faceConductanceAt (component : Fin 3) (i : flowCase.grid.shape.Faces component) : ℚ :=
  let k := flowCase.grid.shape.faceIndex component i
  if flowCase.exterior component i then
    if component == 0 && flowCase.present component i then
      let magnitude : ℚ := (((k * 3 + 1) % 5 + 1 : ℕ) : ℚ) / 4
      if i.1.val == 0 then magnitude else -magnitude
    else 0
  else -(((k % 7 + 1 : ℕ)) : ℚ) / 2

/-- The buffers of the depth-averaged velocity for the case. -/
def depthVelocityBuffers : DepthVelocityBuffers ℚ where
  pressure := siteBuffer flowCase.grid.shape fun i =>
    let k := flowCase.grid.shape.siteIndex i
    dyadicAt 4 (k / 2) + dyadicAt 5 k / 2 ^ 28
  mobility := siteBuffer flowCase.grid.shape flowCase.mobilityAt
  faceConductance := faceBuffer flowCase.grid.shape flowCase.faceConductanceAt
  facePressure := faceBuffer flowCase.grid.shape fun component i =>
    dyadicAt 6 (flowCase.grid.shape.faceIndex component i)

/-- The conditions of the depth-averaged velocity that the case fails, each named. -/
def depthVelocityViolations : List String :=
  let spacing := (axes.filter fun axis => flowCase.grid.spacing axis ≤ 0).map
    fun axis => s!"spacing {axis}"
  let buffers := flowCase.depthVelocityBuffers
  let mobility := (List.range buffers.mobility.size).filterMap fun k =>
    if buffers.mobility[k]! < 0 then some s!"mobility {k}" else none
  spacing ++ mobility

/-- The case of the depth-averaged velocity, or the conditions it fails. -/
def depthVelocityCase : Except String Case := do
  let violations := flowCase.depthVelocityViolations
  unless violations.isEmpty do
    throw s!"case '{flowCase.name}' fails the conditions at {violations}"
  let buffers := flowCase.depthVelocityBuffers
  return {
    name := flowCase.name
    shape := flowCase.grid.shape
    spacing := flowCase.grid.spacing
    inputs := [("pressure", rationals buffers.pressure), ("mobility", rationals buffers.mobility),
      ("face_conductance", rationals buffers.faceConductance),
      ("face_pressure", rationals buffers.facePressure)]
    outputs := [("velocity", depthVelocityBuffer flowCase.grid buffers,
      depthVelocityBoundBuffer flowCase.grid buffers)] }

end FlowCase

/-- The fixture of the depth-averaged velocity. -/
def depthVelocityFixture : Fixture where
  path := "flow/depth_flow_velocity.json"
  contract := depthVelocityContract
  cases := flowCases.mapM FlowCase.depthVelocityCase

end Oracle
