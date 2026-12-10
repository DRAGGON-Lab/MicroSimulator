module

public import MicroSimulator.Spec.Flow.Grid /- Grid, FaceField -/

/-!
# The convective term

The inertial solver carries each velocity component through the grid with itself, and inherits
the divergence of that flux, `∇·(u u)`, from velocities already known. This module specifies
what the kernel that evaluates it must return at each face, from what it is handed: the
velocities, which faces carry flow, which faces exist, and the grid.

The kernel names faces by their coordinates and steps between them, as the engine does with
`face_index`. A *place* is three coordinates, and the field is read at a place of a component's
lattice, `readFace`. Every place the kernel reads lies in the lattice; outside it the field reads
a default the kernel never sees.

Each face has a *control volume*, the grid's shifted half a site along its own axis, and the
control volumes of two neighbors along an axis share a *side*. Through the side above the face
at a place, along an axis, the kernel carries

  `F = a (u + δ)`,

the advecting velocity `a` times the upwind velocity `u` with its limited increment `δ`:

* `a`, along the component's own axis, is the mean of the two faces' velocities, `½ (x + y)`.
  Across it, it is the sum of the velocities along the crossing axis of the faces above the two
  sites beside the face, or above the one site an exterior face has, over their count, summed
  from zero one at a time.
* the upwind face is the lower one where `a ≥ 0` and the upper one otherwise; the far face is
  one further against `a`, where the row has one, and across the component's axis only where it
  exists. Otherwise the upwind velocity stands for it.
* with `ahead` the downwind velocity less the upwind one and `behind` the upwind less the far
  one, `δ = ½ (2 r / (1 + r)) ahead` for `r = behind / ahead`, where `ahead ≠ 0` and
  `behind ahead > 0`, and zero otherwise.
* across the component's axis, a side between two faces of which one does not exist carries
  nothing.

At the end of a row, where there is no side, the upper or lower flux is the face's own velocity
squared along the component's own axis and nothing across it. On a face that carries flow the
kernel returns, summed from zero over the axes in order and passing over an axis one site deep,

  `Σ_axis (F_upper - F_lower) / h_axis`,

and on any other face zero.

The definitions follow the kernels' order of operations: each comparison, each sum from zero,
the constants `½` and `2` where the kernels multiply by them. Over the real numbers
`Theory.Flow.Convection` proves the definition is the divergence `convectionValue` of
`MomentumFlux`. The engine computes it as `resolved_flow_convection` with its helper
`momentum_flux` in `cpp/metal/kernels/flow.metal` and `cpp/cuda/kernels/flow.cu`, and as
`apply_resolved_convection` with `resolved_momentum_flux` in
`cpp/core/flow_resolved_system.hpp` on the CPU.
-/

@[expose] public section

namespace MicroSimulator

namespace Spec.Flow

/-- **The place of a face**: its three coordinates in its component's lattice. -/
def faceCoordinate {nx ny nz : ℕ} (i : Lattice nx ny nz) : Fin 3 → ℕ
  | 0 => i.1.val
  | 1 => i.2.1.val
  | 2 => i.2.2.val

/-- **The place one up** along an axis. -/
def placeUp (place : Fin 3 → ℕ) (axis : Fin 3) : Fin 3 → ℕ :=
  Function.update place axis (place axis + 1)

/-- **The place one down** along an axis. -/
def placeDown (place : Fin 3 → ℕ) (axis : Fin 3) : Fin 3 → ℕ :=
  Function.update place axis (place axis - 1)

/-- **A field on the faces read at a place** of a component's lattice, and a default outside the
lattice. -/
def readFace {α : Type*} {s : Shape} (field : FaceField s α) (outside : α) (component : Fin 3)
    (place : Fin 3 → ℕ) : α :=
  if inside : place 0 < s.faceDim component 0 ∧ place 1 < s.faceDim component 1 ∧
      place 2 < s.faceDim component 2 then
    field component (⟨place 0, inside.1⟩, ⟨place 1, inside.2.1⟩, ⟨place 2, inside.2.2⟩)
  else outside

/-- A field read at the place of a face is its value at the face. -/
@[simp]
theorem readFace_faceCoordinate {α : Type*} {s : Shape} (field : FaceField s α) (outside : α)
    (component : Fin 3) (i : s.Faces component) :
    readFace field outside component (faceCoordinate i) = field component i := by
  obtain ⟨⟨a, a_lt⟩, ⟨b, b_lt⟩, ⟨c, c_lt⟩⟩ := i
  unfold readFace faceCoordinate
  simp only [a_lt, b_lt, c_lt, and_self, ↓reduceDIte]

variable {K : Type*} [Add K] [Sub K] [Mul K] [Div K] [Zero K] [One K] [OfNat K 2] [LE K] [LT K]
  [DecidableEq K] [DecidableRel (α := K) (· ≤ ·)] [DecidableRel (α := K) (· < ·)]

variable (grid : Grid K) (velocity : FaceField grid.shape K)
  (active present : FaceField grid.shape Bool)

/-- **The advecting velocity** through the side above a place along an axis. Along the
component's axis, `½ (x + y)` of the two faces. Across it, the velocities along the crossing axis
of the faces above the sites beside the face, summed from zero, over their count. -/
def sideCarrier (component : Fin 3) (place : Fin 3 → ℕ) (axis : Fin 3) : K :=
  if axis = component then
    1 / 2 * (readFace velocity 0 component place +
      readFace velocity 0 component (placeUp place axis))
  else
    let below := decide (0 < place component)
    let above := decide (place component < grid.shape.dim component)
    let sum : K :=
      if below then 0 + readFace velocity 0 axis (placeUp (placeDown place component) axis)
      else 0
    let count : K := if below then 0 + 1 else 0
    let sum : K := if above then sum + readFace velocity 0 axis (placeUp place axis) else sum
    let count : K := if above then count + 1 else count
    sum / count

/-- **The upwind velocity** of the side: the lower face's where the advecting velocity is not
negative, and the upper face's otherwise. -/
def sideUpwind (component : Fin 3) (place : Fin 3 → ℕ) (axis : Fin 3) : K :=
  if 0 ≤ sideCarrier grid velocity component place axis then readFace velocity 0 component place
  else readFace velocity 0 component (placeUp place axis)

/-- **The downwind velocity** of the side. -/
def sideDownwind (component : Fin 3) (place : Fin 3 → ℕ) (axis : Fin 3) : K :=
  if 0 ≤ sideCarrier grid velocity component place axis then
    readFace velocity 0 component (placeUp place axis)
  else readFace velocity 0 component place

/-- **The velocity beyond the upwind face**, one further against the advecting velocity, where
the row has such a face and, across the component's axis, it exists; the upwind velocity
otherwise. -/
def sideFar (component : Fin 3) (place : Fin 3 → ℕ) (axis : Fin 3) : K :=
  if 0 ≤ sideCarrier grid velocity component place axis then
    if 0 < place axis ∧
        (axis = component ∨ readFace present false component (placeDown place axis) = true) then
      readFace velocity 0 component (placeDown place axis)
    else sideUpwind grid velocity component place axis
  else
    if place axis + 1 + 1 < grid.shape.faceDim component axis ∧
        (axis = component ∨
          readFace present false component (placeUp (placeUp place axis) axis) = true) then
      readFace velocity 0 component (placeUp (placeUp place axis) axis)
    else sideUpwind grid velocity component place axis

/-- **The limited increment** of a side, from its upwind, downwind, and far velocities:
`½ (2 r / (1 + r)) ahead` with `r = behind / ahead`, where `ahead ≠ 0` and `behind ahead > 0`,
and zero otherwise. -/
def sideIncrement (upwind downwind far : K) : K :=
  if downwind - upwind ≠ 0 ∧ 0 < (upwind - far) * (downwind - upwind) then
    1 / 2 * (2 * ((upwind - far) / (downwind - upwind)) /
      (1 + (upwind - far) / (downwind - upwind))) * (downwind - upwind)
  else 0

/-- **Whether a side lies on a wall**: across the component's axis, unless both of its faces
exist. -/
def sideOnWall (component : Fin 3) (place : Fin 3 → ℕ) (axis : Fin 3) : Bool :=
  decide (axis ≠ component) &&
    (!readFace present false component place ||
      !readFace present false component (placeUp place axis))

/-- **The momentum flux** through the side above a place along an axis: nothing on a wall, and
otherwise the advecting velocity times the upwind velocity with its increment. -/
def sideFlux (component : Fin 3) (place : Fin 3 → ℕ) (axis : Fin 3) : K :=
  if sideOnWall grid present component place axis then 0
  else
    sideCarrier grid velocity component place axis *
      (sideUpwind grid velocity component place axis +
        sideIncrement (sideUpwind grid velocity component place axis)
          (sideDownwind grid velocity component place axis)
          (sideFar grid velocity present component place axis))

/-- **What the end of a row carries**: the face's own velocity squared along the component's
axis, and nothing across it. -/
def endFlux (component : Fin 3) (place : Fin 3 → ℕ) (axis : Fin 3) : K :=
  if axis = component then
    readFace velocity 0 component place * readFace velocity 0 component place
  else 0

/-- **The flux through the upper side** of the control volume at a place, or the end's. -/
def upperFlux (component : Fin 3) (place : Fin 3 → ℕ) (axis : Fin 3) : K :=
  if place axis + 1 < grid.shape.faceDim component axis then
    sideFlux grid velocity present component place axis
  else endFlux grid velocity component place axis

/-- **The flux through the lower side** of the control volume at a place, or the end's. -/
def lowerFlux (component : Fin 3) (place : Fin 3 → ℕ) (axis : Fin 3) : K :=
  if 0 < place axis then sideFlux grid velocity present component (placeDown place axis) axis
  else endFlux grid velocity component place axis

/-- **What an axis adds** to the divergence at a place: the difference of the fluxes through the
two sides over the spacing. -/
def convectionAxis (component : Fin 3) (place : Fin 3 → ℕ) (axis : Fin 3) : K :=
  (upperFlux grid velocity present component place axis -
    lowerFlux grid velocity present component place axis) / grid.spacing axis

/-- **One axis of the sum**: the running value, with what the axis adds unless the grid is one
site deep along it. -/
def convectionStep (component : Fin 3) (place : Fin 3 → ℕ) (result : K) (axis : Fin 3) : K :=
  if grid.shape.dim axis = 1 then result
  else result + convectionAxis grid velocity present component place axis

/-- **The convective term at a face.** On a face that carries flow, what each axis adds, summed
from zero in the kernels' order; zero on any other face. -/
def convection (component : Fin 3) (i : grid.shape.Faces component) : K :=
  if active component i then
    [0, 1, 2].foldl (convectionStep grid velocity present component (faceCoordinate i)) 0
  else 0

end Spec.Flow

end MicroSimulator
