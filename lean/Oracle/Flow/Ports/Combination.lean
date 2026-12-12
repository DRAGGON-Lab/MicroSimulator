module

public import MicroSimulator.Engine.Buffer
public import MicroSimulator.Flow.Kernels.Ports.Combination.Contract
public import Oracle.Flow.Cases
/-!
# The fixture of the combination of port flows

`port_flow_combination` on every flow case, with three ports: an inlet on the lower `x` side of
the grid, an outlet on its upper `x` side, and a port on its lower `y` side, each through the
faces of its side beside a fluid site. The basis is dyadic on every face and site, solid ones
included. Each port's unit velocity on its own faces points into the grid, as a unit pressure
drives it.

The channel has a speed port at its inlet and the cells drive nothing; the grid one site deep
has three pressure ports, one of them at zero, which the combination passes over; the cube has a
speed port at its outlet, with a stated speed out of the grid, and the cells drive a field. Where
the cells drive nothing, the buffers of their field still hold values, which must not be read.

The oracle refuses a case with more than one speed port, a speed port whose unit velocities on
its own faces change sign or carry no flux, a port with no faces, or a scale of pressure that is
not positive: the conditions of the contract's bounds and of `portStateFlux_of_single_speed` of
`Flow.Kernels.Ports.Combination.Bridge`.
-/

@[expose] public section

open Lean MicroSimulator Numerics MicroSimulator.Flow.Kernels MicroSimulator.Engine

namespace Oracle

namespace FlowCase

variable (flowCase : FlowCase)

/-- Whether a face is one of a port's: the inlet's on the lower `x` side, the outlet's on the
upper `x` side, the third port's on the lower `y` side, each beside a fluid site. -/
def portFace (port : ℕ) (component : Fin 3) (i : flowCase.grid.shape.Faces component) : Bool :=
  flowCase.present component i &&
    match port with
    | 0 => component == 0 && i.1.val == 0
    | 1 => component == 0 && i.1.val == flowCase.grid.shape.nx
    | _ => component == 1 && i.2.1.val == 0

/-- The signed area of one face of a port: positive on a lower side, negative on an upper one. -/
def portSignedArea (port : ℕ) : ℚ :=
  let spacing := flowCase.grid.spacing
  match port with
  | 0 => spacing 1 * spacing 2
  | 1 => -(spacing 1 * spacing 2)
  | _ => spacing 0 * spacing 2

/-- The unit velocity of a port on a face: into the grid on the port's own faces, and dyadic
elsewhere. -/
def unitVelocity (port : ℕ) (component : Fin 3) (i : flowCase.grid.shape.Faces component) : ℚ :=
  let value := dyadicAt (5 + port) (flowCase.grid.shape.faceIndex component i)
  if flowCase.portFace port component i then
    (if port == 1 then -1 else 1) * (|value| + 1 / 8)
  else value

/-- The buffers of the combination for the case, with which ports carry a speed, their values,
whether the cells drive a field, and the scale of pressure. -/
def portFlowBuffers (speed : Array Bool) (value : Array ℚ) (cells : Bool) (scale : ℚ) :
    PortFlowBuffers ℚ where
  velocities := (List.range 3).foldl (fun all port =>
    all ++ faceBuffer flowCase.grid.shape (flowCase.unitVelocity port)) #[]
  pressures := (List.range 3).foldl (fun all port =>
    all ++ siteBuffer flowCase.grid.shape fun i =>
      dyadicAt (9 + port) (flowCase.grid.shape.siteIndex i)) #[]
  cells := cells
  drivenVelocity := faceBuffer flowCase.grid.shape fun component i =>
    dyadicAt 13 (flowCase.grid.shape.faceIndex component i)
  drivenPressure := siteBuffer flowCase.grid.shape fun i =>
    dyadicAt 14 (flowCase.grid.shape.siteIndex i)
  portFaces := (List.range 3).foldl (fun all port =>
    all ++ faceBuffer flowCase.grid.shape (flowCase.portFace port)) #[]
  signedAreas := (List.range 3).toArray.map flowCase.portSignedArea
  pressureScale := scale
  speed := speed
  value := value

/-- **The buffers with the first port's unit flow stopped at its own faces**, so that it carries
nothing through itself. The first entry of the system of the speed ports is then zero, and the
elimination has to take its pivot from another row. -/
def withoutOwnFlux (buffers : PortFlowBuffers ℚ) : PortFlowBuffers ℚ :=
  { buffers with
    velocities := buffers.velocities.mapIdx fun face value =>
      if face < flowCase.grid.shape.faceTotal && buffers.portFaces[face]! then 0 else value }

/-- Why the combination's bounds do not hold for the buffers, if they do not. -/
def portFlowViolation (buffers : PortFlowBuffers ℚ) : Option String :=
  let s := flowCase.grid.shape
  let basis := buffers.basis s
  let ports := List.range buffers.value.size
  let speedPorts := ports.filter fun k => buffers.speed[k]!
  if buffers.speed.size != buffers.value.size || buffers.signedAreas.size != buffers.value.size
  then some "the ports' lists differ in length"
  else if 1 < speedPorts.length then some "more than one port carries a speed"
  else if buffers.pressureScale ≤ 0 then some "the scale of pressure is not positive"
  else if ports.any fun k => (basis.faces k).isEmpty then some "a port has no faces"
  else if speedPorts.any fun k =>
      let own := (basis.faces k).map (basis.velocity k)
      !(own.all (0 ≤ ·) || own.all (· ≤ 0)) ||
        portFlux (basis.faces k) (basis.signedArea k) (basis.velocity k) == 0
  then some "a speed port's own unit velocities change sign or carry no flux"
  else none

/-- The case of the combination, or the condition of its bounds it fails. -/
def portFlowCase (speed : Array Bool) (value : Array ℚ) (cells : Bool) (scale : ℚ) :
    Except String Case := do
  let buffers := flowCase.portFlowBuffers speed value cells scale
  if let some violation := flowCase.portFlowViolation buffers then
    throw s!"case '{flowCase.name}': {violation}"
  let s := flowCase.grid.shape
  let (velocityBound, pressureBound, portPressureBound, fluxBound, meanSpeedBound) :=
    portFlowBounds s buffers
  return {
    name := flowCase.name
    shape := s
    spacing := flowCase.grid.spacing
    inputs := [("velocities", rationals buffers.velocities),
      ("pressures", rationals buffers.pressures), ("cells", flag buffers.cells),
      ("driven_velocity", rationals buffers.drivenVelocity),
      ("driven_pressure", rationals buffers.drivenPressure),
      ("port_faces", mask buffers.portFaces), ("signed_areas", rationals buffers.signedAreas),
      ("pressure_scale", rational buffers.pressureScale), ("speed", mask buffers.speed),
      ("value", rationals buffers.value)]
    outputs := [
      ("velocity", portFlowVelocityBuffer s buffers, velocityBound),
      ("pressure", portFlowPressureBuffer s buffers, pressureBound),
      ("port_pressure", portPressureBuffer s buffers, portPressureBound),
      ("port_flux", portFluxBuffer s buffers, fluxBound),
      ("port_mean_speed", portMeanSpeedBuffer s buffers, meanSpeedBound)] }

end FlowCase

/-- The ports of each flow case: which carry a speed, their values, whether the cells drive a
field, and the scale of pressure. -/
def portFlowSettings : List (Array Bool × Array ℚ × Bool × ℚ) := [
  (#[true, false, false], #[3 / 2, 0, 5 / 4], false, 1 / 4),
  (#[false, false, false], #[2, -1 / 2, 0], false, 2),
  (#[false, true, false], #[1, -3 / 4, 0], true, 1 / 2)]

/-- The fixture of the combination of port flows. -/
def portFlowFixture : Fixture where
  path := "flow/port_flow_combination.json"
  contract := portFlowContract
  cases := (flowCases.zip portFlowSettings).mapM fun (flowCase, speed, value, cells, scale) =>
    flowCase.portFlowCase speed value cells scale

end Oracle
