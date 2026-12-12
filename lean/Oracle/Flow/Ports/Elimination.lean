module

public import MicroSimulator.Flow.Kernels.Ports.Elimination.Contract
public import Oracle.Flow.Ports.Combination
/-!
# The fixture of the elimination of the speed ports

`port_elimination` on every flow case, with the three ports and the basis of the fixture of the
combination of port flows, and two or three of the ports carrying a stated speed: the channel has
speed ports at its inlet and its outlet and a pressure port on its lower `y` side, and the cells
drive nothing, so that the buffers of their field hold values that must not be read; the grid
one site deep has all three ports carrying a speed, and the cells drive a field; the cube has
speed ports at its inlet and on its lower `y` side, a pressure port at its outlet, and a field the
cells drive. A second case of the cube has speed ports at its inlet and its outlet, and a unit flow
of the inlet that carries nothing through it, so that an elimination that takes its pivots from the
diagonal divides by zero.

The pivots are those `pivotRow` chooses from the exact stages of the elimination. The oracle
refuses a case with fewer than two speed ports, a port with no faces, a scale of pressure that
is not positive, or a pivot that is zero; a case in which the magnitude of an entry from the
diagonal down is not clear of the pivot's, by `clearOf`; and a case whose approximations do not
separate the pivots or whose bound of a port's pressure does not hold, the conditions of
`portPressure_within_tolerance` of `Flow.Kernels.Ports.Elimination.Contract`. It also refuses a
value or a bound whose numerator or denominator exceeds `2⁵³`, which the engine's test does not read
exactly.
-/

@[expose] public section

open Lean MicroSimulator Numerics MicroSimulator.Engine MicroSimulator.Flow.Kernels

namespace Oracle

/-- The pivots `pivotRow` chooses at each column of the elimination of the `n` rows of `a`. -/
def chosenPivots (n : ℕ) (a : ℕ → ℕ → ℚ) : List ℕ :=
  ((List.range n).foldl (fun (stage, pivots) column =>
      let pivot := pivotRow n stage column
      (eliminateColumnAt n stage column pivot, pivots ++ [pivot]))
    (a, [])).2

/-- Whether a rational's numerator and denominator are at most `2⁵³`, as the engine's test reads
them exactly. -/
def readable (q : ℚ) : Bool :=
  q.num.natAbs ≤ 2 ^ 53 && q.den ≤ 2 ^ 53

namespace FlowCase

variable (flowCase : FlowCase)

/-- Why the elimination's theorems do not hold for the buffers along the pivots, if they do
not. -/
def eliminationViolation (buffers : PortFlowBuffers ℚ) (pivots : ℕ → ℕ) : Option String :=
  let s := flowCase.grid.shape
  let basis := buffers.basis s
  let ports := List.range buffers.value.size
  let n := (PortBasis.speedPorts buffers.settings).length
  let system := basis.portSystem buffers.settings
  let stage := fun c => eliminatedAlong n pivots system c
  if buffers.speed.size != buffers.value.size || buffers.signedAreas.size != buffers.value.size
  then some "the ports' lists differ in length"
  else if n < 2 then some "fewer than two ports carry a speed"
  else if buffers.pressureScale ≤ 0 then some "the scale of pressure is not positive"
  else if ports.any fun k => (basis.faces k).isEmpty then some "a port has no faces"
  else if (List.range n).any fun c => stage c (pivots c) c == 0 then some "a pivot is zero"
  else if (List.range n).any fun c => (List.range' c (n - c)).any fun r =>
      r != pivots c && !clearOf (magnitude (stage c r c)) (magnitude (stage c (pivots c) c))
  then some "an entry's magnitude is not clear of its pivot's"
  else if !buffers.eliminationSound s pivots then
    some "the approximations do not separate the pivots or bound a port's pressure"
  else none

/-- The case of the elimination, or the condition of its theorems it fails. -/
def portEliminationCase (name : String) (buffers : PortFlowBuffers ℚ) : Except String Case := do
  let s := flowCase.grid.shape
  let n := (PortBasis.speedPorts buffers.settings).length
  let chosen := chosenPivots n ((buffers.basis s).portSystem buffers.settings)
  let pivots := fun c => chosen[c]!
  if let some violation := flowCase.eliminationViolation buffers pivots then
    throw s!"case '{name}': {violation}"
  let exact := portPressureAlongBuffer s buffers pivots
  let bound := portEliminationBounds s buffers pivots
  unless (exact ++ bound).all readable do
    throw s!"case '{name}': a pressure or its bound is not read exactly"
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
    outputs := [("port_pressure", exact, bound)] }

end FlowCase

/-- The ports of each flow case: which carry a speed, their values, whether the cells drive a
field, and the scale of pressure. -/
def portEliminationSettings : List (Array Bool × Array ℚ × Bool × ℚ) := [
  (#[true, true, false], #[3 / 2, -5 / 4, 1 / 2], false, 1 / 4),
  (#[true, true, true], #[1, -1 / 2, 3 / 4], true, 2),
  (#[true, false, true], #[-3 / 4, 1, 5 / 4], true, 1 / 2)]

/-- The fixture of the elimination of the speed ports. -/
def portEliminationFixture : Fixture where
  path := "flow/port_elimination.json"
  contract := portEliminationContract
  cases := do
    let cases ← (flowCases.zip portEliminationSettings).mapM
      fun (flowCase, speed, value, cells, scale) =>
        flowCase.portEliminationCase flowCase.name
          (flowCase.portFlowBuffers speed value cells scale)
    let [_, _, cube] := flowCases
      | throw "the flow cases are not three"
    return cases ++ [
      ← cube.portEliminationCase "open cube, the first pivot in the second row"
        (cube.withoutOwnFlux
          (cube.portFlowBuffers #[true, true, false] #[1, -1 / 2, 3 / 4] false (1 / 2)))]

end Oracle
