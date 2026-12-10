module

public import MicroSimulator.Contract.Flow.DepthOperator
public import Oracle.Flow.Cases
/-!
# The fixture of the depth-averaged operator

`depth_flow_operator` on every flow case. The active sites are the fluid sites, in ascending
order of the site, as the assembly of `DepthAveragedFlowSystem` numbers the sites whose pressure
the system determines. A slot names the fluid site a step away, and no neighbor where the step
leaves the grid or reaches a solid site. The conductance between two neighbors is a positive
dyadic that both slots share; a slot that names no neighbor holds a negative conductance, which
the kernel must not read. A fluid site at either end of the grid along `x` has a boundary
conductance, as the inlet and outlet give one, and the vector is dyadic at every active site.

The oracle refuses a case whose buffers fail the conditions `IsDepthInput` of
`Theory.Flow.DepthOperator`, or whose neighbors name a place that is not an active site.
-/

@[expose] public section

open Lean MicroSimulator MicroSimulator.Spec.Flow MicroSimulator.Contract
open _root_.MicroSimulator.Lattice

namespace Oracle

namespace FlowCase

variable (flowCase : FlowCase)

/-- The sites of the grid in ascending flat order. -/
def sitesInOrder : List flowCase.grid.shape.Sites :=
  (List.range flowCase.grid.shape.siteTotal).filterMap flowCase.grid.shape.siteAt

/-- The active sites, the fluid ones, in ascending flat order. -/
def activeSites : List flowCase.grid.shape.Sites :=
  flowCase.sitesInOrder.filter flowCase.fluid

/-- The place of a site among the active sites, or `noNeighbor` for a site that is not active. -/
def place (i : flowCase.grid.shape.Sites) : ℕ :=
  if flowCase.fluid i then flowCase.activeSites.idxOf i else noNeighbor

/-- The neighbor of an active site in a direction: the place of the site a step away, or
`noNeighbor`. -/
def neighborPlace (i : flowCase.grid.shape.Sites) (d : Direction) : ℕ :=
  match shift i d.1 d.2 with
  | some j => flowCase.place j
  | none => noNeighbor

/-- The conductance of a slot: between two neighbors a positive dyadic of the lower site and the
axis, the same from both; elsewhere a negative dyadic, which the kernel must not read. -/
def slotConductance (i : flowCase.grid.shape.Sites) (d : Direction) : ℚ :=
  match shift i d.1 d.2 with
  | some j =>
    if flowCase.fluid j then
      let lower := min (flowCase.grid.shape.siteIndex i) (flowCase.grid.shape.siteIndex j)
      ((((lower * 7 + 3 * d.1.val + 1) % 9 + 1 : ℕ)) : ℚ) / 4
    else -(((flowCase.grid.shape.siteIndex i % 5 + 1 : ℕ)) : ℚ) / 2
  | none => -(((flowCase.grid.shape.siteIndex i % 5 + 1 : ℕ)) : ℚ) / 2

/-- The boundary conductance of an active site: a positive dyadic at either end of the grid along
`x`, and zero elsewhere. -/
def boundaryAt (i : flowCase.grid.shape.Sites) : ℚ :=
  if i.1.val = 0 || i.1.val + 1 = flowCase.grid.shape.nx then
    (((flowCase.grid.shape.siteIndex i * 5 + 1) % 7 + 1 : ℕ) : ℚ) / 8
  else 0

/-- The buffers of the depth-averaged operator for the case. -/
def depthOperatorBuffers : DepthOperatorBuffers ℚ where
  input := (List.range flowCase.activeSites.length).toArray.map (dyadicAt 3)
  neighbors := (flowCase.activeSites.flatMap fun i => directions.map
    (flowCase.neighborPlace i)).toArray
  conductance := (flowCase.activeSites.flatMap fun i => directions.map
    (flowCase.slotConductance i)).toArray
  boundaryConductance := (flowCase.activeSites.map flowCase.boundaryAt).toArray

/-- The conditions of the depth-averaged operator that the case's buffers fail, each named. -/
def depthOperatorViolations : List String :=
  let buffers := flowCase.depthOperatorBuffers
  let n := buffers.input.size
  let neighbor := neighborField n buffers.neighbors
  let conductance := slotField n buffers.conductance
  let sizes := if buffers.neighbors.size = 6 * n && buffers.conductance.size = 6 * n &&
      buffers.boundaryConductance.size = n then [] else ["buffer lengths"]
  let spacing := (axes.filter fun axis => flowCase.grid.spacing axis ≤ 0).map
    fun axis => s!"spacing {axis}"
  let places := (List.range buffers.neighbors.size).filterMap fun k =>
    let value := buffers.neighbors[k]!
    if value = noNeighbor || value < n then none else some s!"neighbor slot {k}"
  let boundary := (List.finRange n).filterMap fun i =>
    if activeField n buffers.boundaryConductance i < 0 then some s!"boundary {i}" else none
  let slots := (List.finRange n).flatMap fun i => directions.filterMap fun d =>
    match neighbor i d with
    | none => none
    | some j =>
      let fails := decide (conductance i d < 0) || neighbor j (reverse d) != some i ||
        decide (conductance j (reverse d) ≠ conductance i d)
      if fails then some s!"slot {slot d} of {i}" else none
  sizes ++ spacing ++ places ++ boundary ++ slots

/-- The case of the depth-averaged operator, or the conditions it fails. -/
def depthOperatorCase : Except String Case := do
  let violations := flowCase.depthOperatorViolations
  unless violations.isEmpty do
    throw s!"case '{flowCase.name}' fails the conditions at {violations}"
  let buffers := flowCase.depthOperatorBuffers
  return {
    name := flowCase.name
    shape := flowCase.grid.shape
    spacing := flowCase.grid.spacing
    activeCount := buffers.input.size
    inputs := [("input", rationals buffers.input), ("neighbors", indices buffers.neighbors),
      ("conductance", rationals buffers.conductance),
      ("boundary_conductance", rationals buffers.boundaryConductance)]
    outputs := [("output", depthOperatorBuffer flowCase.grid buffers,
      depthOperatorBoundBuffer flowCase.grid buffers)] }

end FlowCase

/-- The fixture of the depth-averaged operator. -/
def depthOperatorFixture : Fixture where
  path := "flow/depth_flow_operator.json"
  contract := depthOperatorContract
  cases := flowCases.mapM FlowCase.depthOperatorCase

end Oracle
