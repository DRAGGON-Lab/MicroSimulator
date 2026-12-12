module

public import MicroSimulator.Flow.Kernels.Ports.Superposition.Contract
public import Numerics.FloatingPoint.Binary
public import Oracle.Flow.Ports.Elimination
/-!
# The fixture of the superposition of port flows

`port_superposition` with the three ports and the unit fields of the fixture of the combination of
port flows. The probe hands `superpose_port_flows` a solver that returns the superposition of the
unit fields for the pressures it is asked to hold, so the function is held both to the solves it
asks for and to what it makes of them. The cases are

* the channel with speed ports at its inlet and its outlet, a pressure port on its lower `y` side,
  and cells that drive nothing, so that the buffers of their field hold values that must not be
  read;
* the grid one site deep with all three ports carrying a speed and a field the cells drive;
* the cube with a speed port at its outlet, two pressure ports, a field the cells drive, and a
  scale of pressure that is not a power of two;
* the cube with three pressure ports, one of them at zero, where the function eliminates nothing;
* the cube with two speed ports, the unit flow of the first carrying nothing through it, so that an
  elimination that takes its pivots from the diagonal divides by zero.

The oracle refuses a case that fails a condition of the elimination, but for the number of speed
ports: lists that differ in length, a scale of pressure that is not positive, a port with no faces,
a pivot that is zero or not separated from the entries below it, or a bound that does not hold. It
refuses a case whose held field is not exact: a pressure port's weight or a velocity the solver
returns for the held pressures that is not a binary32 number, or a held field that is not one of
binary64. And it refuses a value or a bound that the engine's test does not read exactly.
-/

@[expose] public section

open Lean MicroSimulator Numerics MicroSimulator.Engine MicroSimulator.Flow.Kernels

namespace Oracle

namespace FlowCase

variable (flowCase : FlowCase)

/-- Why the superposition's theorems do not hold for the buffers along the pivots, if they do
not. -/
def superpositionViolation (buffers : PortFlowBuffers ℚ) (pivots : ℕ → ℕ) : Option String :=
  let s := flowCase.grid.shape
  let basis := buffers.basis s
  let settings := buffers.settings
  let ports := List.range buffers.value.size
  let n := (PortBasis.speedPorts settings).length
  let system := basis.portSystem settings
  let byPorts := ({ basis with driven := none } : PortBasis ℚ ℕ ℕ)
  if buffers.speed.size != buffers.value.size || buffers.signedAreas.size != buffers.value.size
  then some "the ports' lists differ in length"
  else if buffers.pressureScale ≤ 0 then some "the scale of pressure is not positive"
  else if ports.any fun k => (basis.faces k).isEmpty then some "a port has no faces"
  else if ports.any fun k =>
      !settings.speed k && !binary32 (settings.value k / buffers.pressureScale)
  then some "a pressure port's weight is not a binary32 number"
  else if (List.range s.faceTotal).any fun face =>
      !binary32 (byPorts.heldVelocity settings face) || !binary64 (basis.heldVelocity settings face)
  then some "the held velocity is not exact"
  else if (List.range s.siteTotal).any fun site =>
      !binary64 (byPorts.heldPressure settings site) || !binary64 (basis.heldPressure settings site)
  then some "the held pressure is not exact"
  else if (List.range n).any fun c => eliminatedAlong n pivots system c (pivots c) c == 0 then
    some "a pivot is zero"
  else if !buffers.superpositionSound s pivots then
    some "the approximations do not separate the pivots or bound an output"
  else none

/-- The case of the superposition, or the condition of its theorems it fails. -/
def portSuperpositionCase (name : String) (buffers : PortFlowBuffers ℚ) :
    Except String Case := do
  let s := flowCase.grid.shape
  let n := (PortBasis.speedPorts buffers.settings).length
  let chosen := chosenPivots n ((buffers.basis s).portSystem buffers.settings)
  let pivots := fun c => chosen[c]!
  if let some violation := flowCase.superpositionViolation buffers pivots then
    throw s!"case '{name}': {violation}"
  let (velocity, pressure, portPressure, flux, mean) := buffers.superposed s pivots
  let (velocityBound, pressureBound, portPressureBound, fluxBound, meanBound) :=
    superpositionBounds s buffers pivots
  unless [velocity, pressure, portPressure, flux, mean, velocityBound, pressureBound,
      portPressureBound, fluxBound, meanBound].all (·.all readable) do
    throw s!"case '{name}': a value or its bound is not read exactly"
  return {
    name := name
    shape := s
    spacing := flowCase.grid.spacing
    inputs := [("velocities", rationals buffers.velocities),
      ("pressures", rationals buffers.pressures), ("cells", flag buffers.cells),
      ("driven_velocity", rationals buffers.drivenVelocity),
      ("driven_pressure", rationals buffers.drivenPressure),
      ("port_faces", mask buffers.portFaces), ("signed_areas", rationals buffers.signedAreas),
      ("pressure_scale", rational buffers.pressureScale), ("speed", mask buffers.speed),
      ("value", rationals buffers.value)]
    outputs := [("velocity", velocity, velocityBound), ("pressure", pressure, pressureBound),
      ("port_pressure", portPressure, portPressureBound), ("port_flux", flux, fluxBound),
      ("port_mean_speed", mean, meanBound)] }

end FlowCase

/-- The fixture of the superposition of port flows. -/
def portSuperpositionFixture : Fixture where
  path := "flow/port_superposition.json"
  contract := portSuperpositionContract
  cases := do
    let [channel, slab, cube] := flowCases
      | throw "the flow cases are not three"
    return [
      ← channel.portSuperpositionCase channel.name
        (channel.portFlowBuffers #[true, true, false] #[3 / 2, -5 / 4, 1 / 2] false (1 / 4)),
      ← slab.portSuperpositionCase slab.name
        (slab.portFlowBuffers #[true, true, true] #[1, -1 / 2, 3 / 4] true 2),
      ← cube.portSuperpositionCase cube.name
        (cube.portFlowBuffers #[false, true, false] #[9 / 4, -3 / 4, 3 / 2] true 3),
      ← cube.portSuperpositionCase "open cube, every port at a pressure"
        (cube.portFlowBuffers #[false, false, false] #[2, 0, -1 / 2] true (1 / 2)),
      ← cube.portSuperpositionCase "open cube, the first pivot in the second row"
        (cube.withoutOwnFlux
          (cube.portFlowBuffers #[true, true, false] #[1, -1 / 2, 3 / 4] false (1 / 2)))]

end Oracle
