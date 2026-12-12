module

public import MicroSimulator.Grid.Examples /- device -/

/-!
# The ports of a device, worked out

By `Superposition` the flow of a device is the sum of the flow its cells drive and the *unit flows*
of its ports, each the flow of one port held alone at unit pressure, weighted by what the ports
hold. A port that states its pressure is given its weight. The weights of those that state a mean
speed are the solution of a small system of equations, one for each, that asks for that speed.

The examples are built from the answer. They choose the weights, add the flows up, and read off the
mean speed through each port, and the ports then state either that speed or their pressure. The
weights are found again from what is stated, because the system has one solution.

The flows are numbers with few digits and not flows of any device, since the combination does not
ask what drives them. A port's velocities are positive along an axis, so on the side where an axis
leaves the grid a flow into the device is negative.
-/

@[expose] public section

namespace MicroSimulator.FluidGrid

/-- **What the ports of an example state**: the pressure each is held at in the units of the unit
flows, and whether it states the mean speed that results instead. -/
structure PortWeights where
  /-- the pressures -/
  weight : Fin 3 → ℚ
  /-- whether a port states its speed -/
  speed : Fin 3 → Bool
  /-- whether cells push on the fluid -/
  cells : Bool
  /-- the pressure, in pascals, of one unit -/
  unit : ℚ
  /-- whether the unit flow of the first port carries nothing through the port itself -/
  stopped : Bool

variable (g : FluidGrid ℚ)

/-- **The faces of a port**: the ends of the grid along `x`, and its lower side along `y`. -/
def portFaces (port : Fin 3) (x : g.shape.Face) : Bool :=
  match port with
  | 0 => x.1 == 0 && Lattice.coordinate x.2 0 == 0
  | 1 => x.1 == 0 && Lattice.coordinate x.2 0 == g.shape.nx
  | 2 => x.1 == 1 && Lattice.coordinate x.2 1 == 0

/-- **The area of a face of a port**, negative where the axis leaves the grid. -/
def signedArea (port : Fin 3) : ℚ := ![g.h 1 * g.h 2, -(g.h 1 * g.h 2), g.h 0 * g.h 2] port

/-- **The flow through a port**: the area of its faces times the sum of the velocities on them. -/
def portFlux (u : g.shape.Face → ℚ) (port : Fin 3) : ℚ :=
  g.signedArea port * ((g.shape.faces.filter (g.portFaces port)).map u).sum

/-- **The area of a port.** -/
def portArea (port : Fin 3) : ℚ :=
  |g.signedArea port| * (g.shape.faces.filter (g.portFaces port)).length

/-- **A combination of port flows**, worked out on a grid. -/
def portsOf (name : String) (w : PortWeights) : Example :=
  let unitFlow (k : Fin 3) (x : g.shape.Face) : ℚ :=
    if g.portFaces k x then
      if w.stopped && k == 0 then 0
      else (if k == 1 then -1 else 1) * (scatter 13 (k + 11) x.2 / 8 + 2)
    else scatter 17 (4 * k + x.1) x.2 / 8 - 1
  let unitPressure (k : Fin 3) (t : g.shape.Sites) : ℚ := scatter 19 (k + 17) t / 8 - 1
  let cellFlow (x : g.shape.Face) : ℚ := scatter 23 (x.1 + 21) x.2 / 8 - 1
  let cellPressure (t : g.shape.Sites) : ℚ := scatter 29 25 t / 8 - 1
  let drives : ℚ := if w.cells then 1 else 0
  let terms {ι : Type} (cell : ι → ℚ) (unit : Fin 3 → ι → ℚ) (i : ι) : List ℚ :=
    (drives * cell i) :: (List.finRange 3).map fun k => w.weight k * unit k i
  let velocity (x : g.shape.Face) := (terms cellFlow unitFlow x).sum
  let sizes (x : g.shape.Face) := ((terms cellFlow unitFlow x).map (|·|)).sum
  let ports (f : Fin 3 → ℚ) : Quantity g.shape := .list ((List.finRange 3).map f)
  let flux := g.portFlux velocity
  let through (k : Fin 3) : ℚ := |g.portFlux sizes k|
  let pressure (k : Fin 3) : ℚ := w.weight k * w.unit
  { name := name, shape := g.shape, h := g.h
    inputs := [
      ("states a speed", ports fun k => if w.speed k then 1 else 0),
      ("stated", ports fun k => if w.speed k then flux k / g.portArea k else pressure k),
      ("signed area", ports g.signedArea), ("unit of pressure", .number w.unit),
      ("cells push", .number drives), ("flow of the cells", .faces cellFlow),
      ("pressure of the cells", .sites cellPressure)] ++
      (List.finRange 3).flatMap fun k => [
        (s!"faces of port {k}", .faces (indicator (g.portFaces k))),
        (s!"flow of port {k}", .faces (unitFlow k)),
        (s!"pressure of port {k}", .sites (unitPressure k))]
    answers := [
      ("velocity", ⟨.faces velocity, .faces sizes⟩),
      ("pressure", ⟨.sites fun t => w.unit * (terms cellPressure unitPressure t).sum,
        .sites fun t => w.unit * ((terms cellPressure unitPressure t).map (|·|)).sum⟩),
      ("pressure of each port", ⟨ports pressure, ports fun k => |pressure k|⟩),
      ("flux of each port", ⟨ports flux, ports through⟩),
      ("mean speed of each port", ⟨ports fun k => flux k / g.portArea k,
        ports fun k => through k / g.portArea k⟩)] }

/-- **The worked examples of the ports.** In the last the first equation does not hold the first
weight, so the equations cannot be solved in the order in which they stand. -/
def portExamples : List Example :=
  let layer := device ⟨4, 2, 1⟩ ![1 / 2, 1, 2] fun _ _ _ => false
  let block := device ⟨4, 2, 2⟩ ![1, 1 / 2, 3 / 4] fun _ _ _ => false
  [layer.portsOf "two speeds and a pressure" ⟨![3 / 4, -5 / 8, 1 / 2], ![true, true, false], false,
      1 / 4, false⟩,
    layer.portsOf "three speeds, and cells" ⟨![1, -1 / 2, 3 / 4], ![true, true, true], true, 3,
      false⟩,
    block.portsOf "a speed between two pressures" ⟨![-3 / 4, 1, 5 / 4], ![false, true, false], true,
      5 / 2, false⟩,
    block.portsOf "three pressures" ⟨![5 / 4, 0, -1 / 2], ![false, false, false], true, 3 / 4,
      false⟩,
    block.portsOf "a port whose own flow passes it by"
      ⟨![5 / 8, -3 / 2, 1 / 4], ![true, true, false], false, 3, true⟩]

end MicroSimulator.FluidGrid
