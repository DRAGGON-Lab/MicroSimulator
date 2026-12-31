module

public import MicroSimulator.Foundations.Coordinates /- dotThree, crossThree -/
public import MicroSimulator.Example /- Example, Rounded -/
public import MicroSimulator.Growth.GrowthStep /- elongationRate -/
public import MicroSimulator.Growth.YieldingLength /- yieldPerLoad, yieldDelay, heldLoad, recoveryRate -/
public import MicroSimulator.Mechanics.Contact.Problem.Rows /- Colony, linkRow, contactLever -/
public import MicroSimulator.Mechanics.Drag.Mobility /- wallFriction -/
public import MicroSimulator.Mechanics.Links /- LinkGroup -/
public import MicroSimulator.Mechanics.Swimming /- DragBalance.swimming -/

/-!
# A substep in coordinates

`Rows` and `Complementarity` state the contact problem in the language of its proofs, with vectors
of `ℝ³`, linear maps and sums over the colony. This module writes the same quantities out in
coordinates, over any field, so that they can be evaluated at particular numbers, and proves over
`ℝ` that each is the quantity of those modules.

A substep of length `h` starts from where the cells are, with the forces `g` that the contacts and
links exert, and goes through these steps.

1. *Rows.* Each contact and each axis of each group of links gives a force, a torque and a lever on
   the cells it acts on (`contactSide`, `linkSide`), with an offset and a compliance. So does each
   axis of a joint between two cells of a chain (`jointSide`).
2. *Limits.* A contact pulls at most with the force that the strains of its two cells hold on to
   each other with, which falls to nothing as the gap between them widens (`State.hold`). The force
   of a group of links is held to its capacity (`limitedForce`). A joint has no limit. One that
   carries more than its strength over a step lets go at its end.
3. *Resistance.* The walls that a cell overlaps rub it. A wall that presses with the force `P` rubs
   half the cell's length `L` with the force `κ P L / 2` per unit speed (`wallFriction`), which adds
   to the fluid's drags.
4. *Motion.* The forces on a cell, the fluid's drag and the cell's own thrust give its velocity and
   its turning, and its axial load gives the rate at which its length changes.
5. *Gaps.* The motion gives the gap of each row at the end of the substep.
6. *The end of the substep.* The cell has moved, its length at rest has grown, and what its length
   falls short of that is compression.

The fluid turns a cell about an axis across its own, since a rod that spins about its axis does not
change, so only the resistance to tumbling decides how much of that turning the cell keeps
(`turned_across`).
-/

@[expose] public section

open Matrix
open scoped RealInnerProductSpace

namespace MicroSimulator

section Definitions

variable {K : Type*} [Zero K] [One K] [Add K] [Sub K] [Mul K] [Div K] [Neg K] [OfNat K 2]

/-- **A map symmetric about an axis**, in coordinates: `a` along `p` and `c` across it. -/
def axialThree (p : Fin 3 → K) (a c : K) (w : Fin 3 → K) : Fin 3 → K :=
  fun i => c * w i + (a - c) * dotThree p w * p i

/-- **The velocity in which a cell that swims is carried**, `u + w p`: that of the fluid, and its
own speed along its axis. -/
def swimmingThree (p u : Fin 3 → K) (w : K) : Fin 3 → K := fun i => u i + w * p i

/-- **A force held to a limit** `S` on its magnitude, in coordinates. -/
def limitedForce [LE K] [DecidableLE K] (root : K → K) (S : K) (v : Fin 3 → K) : Fin 3 → K :=
  if root (dotThree v v) ≤ S then v else fun i => S / root (dotThree v v) * v i

/-- **What a unit multiplier of a row does to a cell.** -/
structure RowSide (K : Type*) where
  /-- the force on the cell -/
  force : Fin 3 → K
  /-- the torque on the cell -/
  torque : Fin 3 → K
  /-- the force along the axis of the cell, positive where it presses -/
  lever : K

/-- **A contact on one of its cells**, of center `x`, axis `p`, centerline `l` and radius `r`. The
contact is at `y` on the surface of the cell, with the normal `m` out of it, and its force acts at
`place`. -/
def contactSide [Max K] [Min K] [OfNat K 10] (x p : Fin 3 → K) (l r : K)
    (place y m : Fin 3 → K) : RowSide K :=
  let push i := -m i
  let s := max (-(l / 2)) (min (l / 2) (dotThree p (fun i => y i - r * m i - x i)))
  { force := push
    torque := crossThree (fun i => place i - x i) push
    lever := contactLever (dotThree p m) s l (r / 10) }

/-- **The end of the centerline** of a cell on the side `σ`. -/
def poleEnd (x p : Fin 3 → K) (l σ : K) : Fin 3 → K := fun i => x i + σ * l / 2 * p i

/-- **One axis of a group of links on its cell**, at the pole on the side `σ`. -/
def linkSide (p : Fin 3 → K) (l σ : K) (axis : Fin 3) : RowSide K :=
  let pull i := if i = axis then -1 else 0
  { force := pull
    torque := crossThree (fun i => σ * l / 2 * p i) pull
    lever := σ / 2 * p axis }

/-- **The tip of a cell** on the side `σ`, `r` beyond the end of its centerline. -/
def tip (x p : Fin 3 → K) (l r σ : K) : Fin 3 → K := fun i => x i + σ * (l / 2 + r) * p i

/-- **One axis of a joint on one of its cells**, at the upper tip of the first cell, `σ = 1`, or the
lower tip of the second, `σ = -1`. -/
def jointSide (p : Fin 3 → K) (l r σ : K) (axis : Fin 3) : RowSide K :=
  let pull i := if i = axis then -σ else 0
  { force := pull
    torque := crossThree (fun i => σ * (l / 2 + r) * p i) pull
    lever := p axis / 2 }

/-- **What resists spin**, `s r² / 2 + ζ`. -/
def spinResistance (s r ζ : K) : K := s * (r * r) / 2 + ζ

/-- **What resists tumbling**, `s (L² + 3 r²) / 12 + ζ`. -/
def tumbleResistance [OfNat K 3] [OfNat K 12] (s L r ζ : K) : K :=
  s * (L * L + 3 * (r * r)) / 12 + ζ

/-- **The rate at which a row opens** on one of its cells, in its velocity `v`, its turning `ω` and
its elongation `rate`. -/
def RowSide.opening (side : RowSide K) (v ω : Fin 3 → K) (rate : K) : K :=
  dotThree side.force v + dotThree side.torque ω - side.lever * rate

/-- **The rate at which the length of a cell changes** under the axial load `F`, for the nominal
rate `ρ` and the factor `f` its response gives it. -/
def loadedRate (ρ f e held F : K) : K := ρ * f - e * (F - held)

end Definitions

/-! ## The coordinates are those of the contact problem -/

variable {x p m y : Fin 3 → ℝ} {l r σ S : ℝ}

/-- **The map symmetric about an axis** is that of `Drag.Mobility`. -/
theorem axialThree_eq (p w : Fin 3 → ℝ) (a c : ℝ) :
    WithLp.toLp 2 (axialThree p a c w) = axial (WithLp.toLp 2 p) a c (WithLp.toLp 2 w) := by
  rw [axial_apply, inner_toLp]
  ext i
  simp only [axialThree, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
  ring

/-- **The velocity in which a cell that swims is carried** is that of `Swimming`. -/
theorem swimmingThree_eq (cell : DragBalance) (u p : Fin 3 → ℝ) (w : ℝ)
    (fluid : cell.u = WithLp.toLp 2 u) (axis : cell.p = WithLp.toLp 2 p) :
    WithLp.toLp 2 (swimmingThree p u w) = (cell.swimming w).u := by
  change _ = cell.u + w • cell.p
  rw [fluid, axis]
  rfl

/-- **The limited force** is that of `Limits`. -/
theorem limitedForce_eq (S : ℝ) (v : Fin 3 → ℝ) :
    WithLp.toLp 2 (limitedForce Real.sqrt S v) = limited S (WithLp.toLp 2 v) := by
  have size : ‖WithLp.toLp 2 v‖ = √(dotThree v v) := by
    rw [← inner_toLp, real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]
  unfold limitedForce limited
  rw [size]
  split_ifs <;> rfl

/-- **The torque in coordinates** is that of `Rows`. -/
theorem crossThree_eq_torqueOf (arm F : Fin 3 → ℝ) :
    WithLp.toLp 2 (crossThree arm F) = torqueOf (WithLp.toLp 2 arm) (WithLp.toLp 2 F) := by
  rw [crossThree_eq]
  rfl

/-- **One axis of a group of links** is the row of `Rows`. -/
theorem linkSide_eq {κ : Type*} [DecidableEq κ] (cell : κ) (axis : Fin 3)
    (offset compliance : ℝ) (compliance_nonneg : 0 ≤ compliance) :
    let row := linkRow cell (WithLp.toLp 2 p) l σ axis offset compliance compliance_nonneg
    WithLp.toLp 2 (linkSide p l σ axis).force = row.force cell ∧
      WithLp.toLp 2 (linkSide p l σ axis).torque = row.torque cell ∧
      (linkSide p l σ axis).lever = row.lever cell := by
  have pull : WithLp.toLp 2 (linkSide p l σ axis).force =
      -(EuclideanSpace.single axis 1 : ℝ³) := by
    ext i
    by_cases same : i = axis <;> simp [linkSide, same]
  refine ⟨?_, ?_, ?_⟩
  · simpa [linkRow] using pull
  · have turns : (linkSide p l σ axis).torque =
        crossThree (fun i => σ * l / 2 * p i) (linkSide p l σ axis).force := rfl
    rw [turns, crossThree_eq_torqueOf, pull]
    simp only [linkRow, ite_true]
    rfl
  · simp [linkRow, linkSide]

/-- **One axis of a joint** is the row of `Rows`, on both of its cells. -/
theorem jointSide_eq {κ : Type*} [DecidableEq κ] {cell next : κ} (apart : next ≠ cell)
    (p' : Fin 3 → ℝ) (l' r' : ℝ) (axis : Fin 3) (offset compliance : ℝ)
    (compliance_nonneg : 0 ≤ compliance) :
    let row := jointRow cell next (WithLp.toLp 2 p) (WithLp.toLp 2 p') (l + 2 * r) (l' + 2 * r')
      axis offset compliance compliance_nonneg
    (WithLp.toLp 2 (jointSide p l r 1 axis).force = row.force cell ∧
      WithLp.toLp 2 (jointSide p l r 1 axis).torque = row.torque cell ∧
      (jointSide p l r 1 axis).lever = row.lever cell) ∧
    (WithLp.toLp 2 (jointSide p' l' r' (-1) axis).force = row.force next ∧
      WithLp.toLp 2 (jointSide p' l' r' (-1) axis).torque = row.torque next ∧
      (jointSide p' l' r' (-1) axis).lever = row.lever next) := by
  have first : WithLp.toLp 2 (jointSide p l r 1 axis).force =
      -(EuclideanSpace.single axis 1 : ℝ³) := by
    ext i
    by_cases same : i = axis <;> simp [jointSide, same]
  have second : WithLp.toLp 2 (jointSide p' l' r' (-1) axis).force =
      (EuclideanSpace.single axis 1 : ℝ³) := by
    ext i
    by_cases same : i = axis <;> simp [jointSide, same]
  have arm : (WithLp.toLp 2 fun i => 1 * (l / 2 + r) * p i) =
      ((l + 2 * r) / 2) • WithLp.toLp 2 p := by
    ext i
    simp only [PiLp.smul_apply, smul_eq_mul]
    ring
  have arm' : (WithLp.toLp 2 fun i => -1 * (l' / 2 + r') * p' i) =
      -((l' + 2 * r') / 2) • WithLp.toLp 2 p' := by
    ext i
    simp only [PiLp.smul_apply, smul_eq_mul]
    ring
  have turns (q : Fin 3 → ℝ) (a b τ : ℝ) : (jointSide q a b τ axis).torque =
      crossThree (fun i => τ * (a / 2 + b) * q i) (jointSide q a b τ axis).force := rfl
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · simpa [jointRow, apart.symm] using first
  · rw [turns, crossThree_eq_torqueOf, first, arm]
    simp only [jointRow, apart.symm, ite_true, ite_false, add_zero]
  · simp [jointRow, jointSide, apart.symm]
  · simpa [jointRow, apart] using second
  · rw [turns, crossThree_eq_torqueOf, second, arm']
    simp only [jointRow, apart, ite_true, ite_false, zero_add]
  · simp [jointRow, jointSide, apart]

/-- **The resistances** are those of `Drag.Mobility`. -/
theorem spinResistance_eq (cell : Resistance) :
    spinResistance cell.s cell.r cell.ζSpin = cell.spin := by
  rw [spinResistance, Resistance.spin, sq]

/-- What resists tumbling is that of `Drag.Mobility`. -/
theorem tumbleResistance_eq (cell : Resistance) :
    tumbleResistance cell.s cell.L cell.r cell.ζTumble = cell.tumble := by
  rw [tumbleResistance, Resistance.tumble, sq, sq]

/-- **The share of the fluid's velocity a cell keeps**, along its axis and across it. -/
theorem moved_drag (cell : Resistance) (u : ℝ³) :
    cell.moved (axial cell.p cell.ζAlong cell.ζAcross u) =
      axial cell.p (cell.ζAlong / (cell.s + cell.ζAlong)) (cell.ζAcross / (cell.s + cell.ζAcross))
        u := by
  rw [Resistance.moved, axial_axial cell.unit_p, one_div_mul_eq_div, one_div_mul_eq_div]

/-- **A turning across the axis is kept in one share**, that of the fluid's resistance to
tumbling. -/
theorem turned_across (cell : Resistance) {Ω : ℝ³} (across : ⟪cell.p, Ω⟫ = 0) :
    cell.turned (axial cell.p cell.ζSpin cell.ζTumble Ω) = (cell.ζTumble / cell.tumble) • Ω := by
  rw [Resistance.turned, axial_axial cell.unit_p, axial_apply, across, one_div_mul_eq_div,
    one_div_mul_eq_div]
  module

/-- **The opening of a row** is its part in the gap of `Rows`. -/
theorem opening_eq (side : RowSide ℝ) (v ω : Fin 3 → ℝ) (rate : ℝ) :
    side.opening v ω rate = ⟪WithLp.toLp 2 side.force, WithLp.toLp 2 v⟫
      + ⟪WithLp.toLp 2 side.torque, WithLp.toLp 2 ω⟫ - side.lever * rate := by
  rw [inner_toLp, inner_toLp]
  rfl

/-- **The rate of change of length** is that of `Rows`. -/
theorem loadedRate_eq {ι l κ : Type*} [Fintype ι] [Fintype l] (colony : Colony ι l κ)
    (g : ι ⊕ l × Fin 3 → ℝ) (b : κ) :
    loadedRate (colony.ρ b) (colony.f b (colony.load g b)) (colony.elastic b) (colony.held b)
      (colony.load g b) = colony.lengthRate g b :=
  rfl

/-! ## Worked examples -/

namespace Substep

/-- **A cell of an example.** -/
structure Cell where
  /-- the center -/
  x : Fin 3 → ℚ
  /-- the axis -/
  p : Fin 3 → ℚ
  /-- the length of the centerline -/
  l : ℚ
  /-- the radius -/
  r : ℚ
  /-- the velocity of the fluid -/
  u : Fin 3 → ℚ
  /-- the speed at which the cell swims along its axis -/
  swim : ℚ := 0
  /-- the turning of the fluid, across the axis -/
  Ω : Fin 3 → ℚ
  /-- the nominal growth rate -/
  growth : ℚ
  /-- the compression as the substep begins -/
  C : ℚ
  /-- what the cell has grown since the step began -/
  grown : ℚ := 0
  /-- the drags of the fluid: along the axis, across it, to spin, and to tumbling -/
  ζ : Fin 4 → ℚ
  /-- the strain of the cell -/
  strain : ℕ := 0
  /-- whether the cell is held in place -/
  held : Bool := false

/-- **A contact of an example**, between two cells or between a cell and a wall. -/
structure Contact where
  /-- the first cell -/
  first : ℕ
  /-- the second cell, or none for a wall -/
  second : Option ℕ := none
  /-- where it is on the surface of the first cell -/
  y : Fin 3 → ℚ
  /-- the normal out of the first cell -/
  n : Fin 3 → ℚ
  /-- the signed distance -/
  φ : ℚ
  /-- the multiplier -/
  g : ℚ

/-- **A group of links of an example.** -/
structure Links where
  /-- the cell -/
  cell : ℕ
  /-- the side of the pole -/
  σ : ℚ
  /-- the anchor -/
  anchor : Fin 3 → ℚ
  /-- the compliance -/
  compliance : ℚ
  /-- the most the links carry -/
  capacity : ℚ
  /-- the multipliers, before they are held to the capacity -/
  g : Fin 3 → ℚ

/-- **A joint of an example**, from the upper tip of a cell to the lower tip of the next. -/
structure Joint where
  /-- the cell whose upper tip it holds -/
  cell : ℕ
  /-- the cell whose lower tip it holds -/
  next : ℕ
  /-- the compliance -/
  compliance : ℚ
  /-- the multipliers -/
  g : Fin 3 → ℚ

/-- **A colony of an example.** -/
structure State where
  /-- the length of the substep -/
  h : ℚ := 1 / 4
  /-- the compliance of a contact between cells -/
  contactCompliance : ℚ := 1 / 8
  /-- the compliance of a wall -/
  wallCompliance : ℚ := 1 / 4
  /-- the most overlap a substep closes -/
  recovery : ℚ := 1 / 8
  /-- the friction of a wall -/
  friction : ℚ := 1 / 2
  /-- the force with which a cell of each strain holds on to one of each other -/
  holds : List (List ℚ) := [[0]]
  /-- the axial stiffness of a cell -/
  stiffness : ℚ := 16
  /-- the load up to which growth is free -/
  free : ℚ := 1 / 2
  /-- the load at which growth stalls -/
  stall : ℚ := 5 / 2
  /-- the cells -/
  cells : List Cell
  /-- the contacts -/
  contacts : List Contact
  /-- the links -/
  links : List Links
  /-- the joints -/
  joints : List Joint := []

/-- A row with what it does to each of its cells, in rounded numbers. -/
structure Row where
  /-- the cells, each with what the row does to it -/
  sides : List (ℕ × RowSide Rounded)
  /-- the gap as the substep begins -/
  offset : Rounded
  /-- the compliance -/
  compliance : Rounded
  /-- the multiplier -/
  g : Rounded
  /-- the most the row pulls, or none for a joint -/
  limit : Option Rounded

/-- What a substep does to one cell. -/
structure Outcome where
  /-- the velocity -/
  v : Fin 3 → Rounded
  /-- the turning -/
  ω : Fin 3 → Rounded
  /-- the axial load -/
  load : Rounded
  /-- the rate at which the length changes -/
  rate : Rounded
  /-- the factor of the load response -/
  f : Rounded

namespace State

variable (state : State)

/-- The sum of a list of numbers. -/
def total (a : List Rounded) : Rounded := a.foldl (· + ·) 0

/-- The sum of a list of vectors. -/
def totals (a : List (Fin 3 → Rounded)) : Fin 3 → Rounded :=
  fun i => total (a.map (· i))

/-- **The most that a contact pulls**, by the strains of its two cells and the gap between them. It
is their whole hold while the contact stretches under it, and falls from there to nothing at a gap
of a tenth. A wall holds no cell. -/
def hold (c : Contact) : Rounded :=
  let strain (cell : ℕ) := (state.cells[cell]?.map (·.strain)).getD 0
  let whole : ℚ := (c.second.bind fun second =>
    state.holds[strain c.first]?.bind (·[strain second]?)).getD 0
  let reach : Rounded := ((1 / 10 : ℚ) : Rounded)
  let left := (reach - c.φ) / (reach - whole * state.contactCompliance)
  whole * max 0 (min left 1)

/-- The rows of the contacts. -/
def contactRows : List Row := state.contacts.map fun c =>
  let compliance : ℚ := if c.second.isSome then state.contactCompliance else state.wallCompliance
  let side (cell : ℕ) (y m : Fin 3 → Rounded) : Option (ℕ × RowSide Rounded) :=
    state.cells[cell]?.map fun b =>
      (cell, contactSide (b.x ·) (b.p ·) b.l b.r (c.y ·) y m)
  let facing (b : ℕ) :=
    side b (fun i => c.y i + (c.φ : Rounded) * c.n i) fun i => ((-c.n i : ℚ) : Rounded)
  { sides := ([side c.first (c.y ·) (c.n ·), c.second.bind facing]).filterMap id
    offset := recoveredOffset c.φ state.recovery
    compliance := recoveredCompliance compliance c.φ state.recovery
    g := c.g
    limit := state.hold c }

/-- The rows of the links, each axis of each group. -/
def linkRows : List Row := state.links.flatMap fun group =>
  let force := limitedForce Rounded.sqrt group.capacity (group.g ·)
  (List.finRange 3).filterMap fun axis => state.cells[group.cell]?.map fun b =>
    { sides := [(group.cell, linkSide (b.p ·) b.l group.σ axis)]
      offset := group.anchor axis - poleEnd (b.x ·) (b.p ·) b.l group.σ axis
      compliance := group.compliance
      g := force axis
      limit := group.capacity }

/-- The rows of the joints, each axis of each joint. -/
def jointRows : List Row := state.joints.flatMap fun joint =>
  let force := fun axis => (joint.g axis : Rounded)
  (List.finRange 3).filterMap fun axis => do
    let a ← state.cells[joint.cell]?
    let b ← state.cells[joint.next]?
    return { sides := [(joint.cell, jointSide (a.p ·) a.l a.r 1 axis),
                (joint.next, jointSide (b.p ·) b.l b.r (-1) axis)]
             offset := tip (b.x ·) (b.p ·) b.l b.r (-1) axis - tip (a.x ·) (a.p ·) a.l a.r 1 axis
             compliance := joint.compliance
             g := force axis
             limit := none }

/-- The rows of the links and then of the joints, three to a group. -/
def groupRows : List Row := state.linkRows ++ state.jointRows

/-- All rows, the contacts first. -/
def rows : List Row := state.contactRows ++ state.groupRows

/-- The force with which the walls that a cell overlaps press on it. -/
def pressed (cell : ℕ) : Rounded :=
  total ((state.contacts.zip state.contactRows).filterMap fun (c, row) =>
    if c.first = cell ∧ c.second.isNone ∧ c.φ < 0 then some (-row.offset / row.compliance)
    else none)

/-- The motion of a cell. -/
def outcome (index : ℕ) (b : Cell) : Outcome :=
  let L : Rounded := (b.l : Rounded) + 2 * b.r
  let s := wallFriction (state.friction : Rounded) L (state.pressed index)
  let along := s + b.ζ 0
  let across := s + b.ζ 1
  let spin := spinResistance s b.r (b.ζ 2)
  let tumble := tumbleResistance s L b.r (b.ζ 3)
  let acting := state.rows.flatMap fun row => row.sides.filterMap fun (cell, side) =>
    if cell = index then some (row.g, side) else none
  let F := totals (acting.map fun (g, side) i => g * side.force i)
  let T := totals (acting.map fun (g, side) i => g * side.torque i)
  let load := max (total (acting.map fun (g, side) => g * side.lever)) 0
  let R : Rounded := (b.l : Rounded) + b.C
  let f := LoadResponse.linearFactor (state.free : Rounded) state.stall load
  let ρ := elongationRate (b.growth : Rounded) b.r R
  let τ := yieldDelay (b.ζ 0 : Rounded) L state.stiffness
  let p (i : Fin 3) : Rounded := b.p i
  let pushed := axialThree p (1 / along) (1 / across) F
  let carried := axialThree p (b.ζ 0 / along) (b.ζ 1 / across) (swimmingThree p (b.u ·) b.swim)
  let twisted := axialThree p (1 / spin) (1 / tumble) T
  { v := fun i => if b.held then 0 else pushed i + carried i
    ω := fun i => if b.held then 0 else twisted i + b.ζ 3 / tumble * b.Ω i
    load := load
    rate :=
      if b.l = 0 then ρ * f + recoveryRate (b.C : Rounded) state.h τ
      else loadedRate ρ f (yieldPerLoad (b.l : Rounded) state.stiffness state.h τ)
        (heldLoad (b.l : Rounded) b.C state.stiffness) load
    f := f }

/-- **The worked example of a substep**, from the rows to the state it ends in. -/
def worked (name : String) : Example :=
  let outcomes := state.cells.zipIdx.map fun (b, index) => (b, state.outcome index b)
  let h : Rounded := state.h
  let vector (v : Fin 3 → Rounded) := [v 0, v 1, v 2]
  let rational (v : Fin 3 → ℚ) := [v 0, v 1, v 2]
  let none : RowSide Rounded := ⟨0, 0, 0⟩
  let side (row : Row) (k : ℕ) := (row.sides[k]?.map Prod.snd).getD none
  let sides (k : ℕ) (part : RowSide Rounded → Fin 3 → Rounded) :=
    state.rows.flatMap fun row => vector (part (side row k))
  let opening (row : Row) := total (row.sides.filterMap fun (cell, side) =>
    outcomes[cell]?.map fun (_, o) => side.opening o.v o.ω o.rate)
  let length (b : Cell) (o : Outcome) := (b.l : Rounded) + h * o.rate
  let grown (b : Cell) (o : Outcome) :=
    h * (elongationRate (b.growth : Rounded) b.r ((b.l : Rounded) + b.C) * o.f)
  { name := name, shape := ⟨1, 1, 1⟩, h := ![1, 1, 1]
    inputs := [
      ("substep", .number state.h), ("friction", .number state.friction),
      ("compliance of cells", .number state.contactCompliance),
      ("compliance of walls", .number state.wallCompliance),
      ("most overlap closed", .number state.recovery),
      ("compliance of length", .number (1 / state.stiffness)),
      ("free load", .number state.free), ("stall load", .number state.stall),
      ("centers and lengths", .list (state.cells.flatMap fun b => rational b.x ++ [b.l])),
      ("axes and radii", .list (state.cells.flatMap fun b => rational b.p ++ [b.r])),
      ("held", .list (state.cells.map fun b => if b.held then 1 else 0)),
      ("fluid", .list (state.cells.flatMap fun b => rational b.u ++ rational b.Ω)),
      ("drags", .list (state.cells.flatMap fun b => [b.ζ 0, b.ζ 1, b.ζ 2, b.ζ 3])),
      ("swimming", .list (state.cells.map (·.swim))),
      ("growth", .list (state.cells.flatMap fun b => [b.growth, b.l + b.C, b.C, b.grown])),
      ("strains", .list (state.cells.map fun b => (b.strain : ℚ))),
      ("holds", .list state.holds.flatten),
      ("contact cells", .list (state.contacts.flatMap fun c =>
        [(c.first : ℚ), (c.second.map (Nat.cast : ℕ → ℚ)).getD (-1)])),
      ("contact places", .list (state.contacts.flatMap fun c => rational c.y ++ [c.φ])),
      ("contact normals", .list (state.contacts.flatMap fun c => rational c.n)),
      ("link cells", .list (state.links.map fun group => (group.cell : ℚ))),
      ("link poles", .list (state.links.map (·.σ))),
      ("link anchors", .list (state.links.flatMap fun group => rational group.anchor)),
      ("link compliances", .list (state.links.map (·.compliance))),
      ("link capacities", .list (state.links.map (·.capacity))),
      ("joint cells", .list (state.joints.flatMap fun j => [(j.cell : ℚ), (j.next : ℚ)])),
      ("joint compliances", .list (state.joints.map (·.compliance))),
      ("forces", .list (state.contacts.map (·.g) ++
        (state.links.map (·.g) ++ state.joints.map (·.g)).flatMap rational))]
    answers := [
      ("force on the first cell", .ofList (sides 0 (·.force))),
      ("torque on the first cell", .ofList (sides 0 (·.torque))),
      ("lever on the first cell", .ofList (state.rows.map (side · 0 |>.lever))),
      ("force on the second cell", .ofList (sides 1 (·.force))),
      ("torque on the second cell", .ofList (sides 1 (·.torque))),
      ("lever on the second cell", .ofList (state.rows.map (side · 1 |>.lever))),
      ("offset", .ofList (state.rows.map (·.offset))),
      ("compliance", .ofList (state.rows.map (·.compliance))),
      ("most pull", .ofList (state.rows.filterMap (·.limit))),
      ("limited forces", .ofList (state.rows.map (·.g))),
      ("velocity", .ofList (outcomes.flatMap fun (_, o) => vector o.v)),
      ("turning", .ofList (outcomes.flatMap fun (_, o) => vector o.ω)),
      ("axial load", .ofList (outcomes.map fun (_, o) => o.load)),
      ("rate of length", .ofList (outcomes.map fun (_, o) => o.rate)),
      ("gap", .ofList (state.rows.map fun row =>
        row.offset + h * opening row + row.compliance * row.g)),
      ("center after", .ofList (outcomes.flatMap fun (b, o) =>
        vector fun i => (b.x i : Rounded) + h * o.v i)),
      ("length after", .ofList (outcomes.map fun (b, o) => length b o)),
      ("compression after", .ofList (outcomes.map fun (b, o) =>
        remainingCompression ((b.l : Rounded) + b.C + grown b o) (length b o))),
      ("growth after", .ofList (outcomes.map fun (b, o) => (b.grown : Rounded) + grown b o)),
      ("force of the fluid", .ofList (outcomes.flatMap fun (b, o) =>
        vector (axialThree (b.p ·) (b.ζ 0) (b.ζ 1) fun i =>
          swimmingThree (b.p ·) (b.u ·) b.swim i - o.v i))),
      ("tension", .ofList ((List.range (state.links.length + state.joints.length)).map fun index =>
        let force (axis : ℕ) := (state.groupRows[3 * index + axis]?.map (·.g)).getD 0
        Rounded.sqrt (dotThree (force ·) (force ·))))] }

end State

/-- Two cells and a sphere that touch each other and walls, held by links at one pole each. One
group of links is within its capacity and the other is asked for twice as much. -/
def colony : State where
  cells := [
    { x := ![1 / 4, -1 / 2, 1 / 2], p := ![0, 0, 1], l := 2, r := 1 / 2
      u := ![1 / 4, -1 / 2, 1 / 8], Ω := ![1 / 2, -1 / 4, 0], growth := 1 / 2, C := 1 / 4
      grown := 1 / 8, ζ := ![1 / 16, 17 / 16, 1 / 128, 61 / 256] },
    { x := ![3 / 4, 1 / 4, 2], p := ![5 / 8, 0, 3 / 4], l := 3 / 2, r := 1 / 4
      u := ![-1 / 4, 1 / 8, 1 / 2], swim := 2, Ω := ![3 / 4, 1 / 2, -5 / 8]
      growth := 3 / 4, C := 1 / 2, ζ := ![3 / 8, 7 / 8, 3 / 256, 63 / 512] },
    { x := ![2, 1 / 2, 5 / 2], p := ![1, 0, 0], l := 0, r := 1 / 2
      u := ![1 / 2, 1 / 4, -1 / 8], swim := 3 / 4, Ω := ![0, 0, 0], growth := 1 / 2, C := 0
      ζ := ![1, 1, 1, 1], held := true }]
  contacts := [
    { first := 0, y := ![1 / 4, -1 / 2, -1], n := ![0, 0, -1], φ := -1 / 16, g := 1 },
    { first := 0, y := ![3 / 4, -1 / 2, 1], n := ![1, 0, 0], φ := -1 / 4, g := 2 },
    { first := 1, y := ![1 / 2, 0, 3 / 2], n := ![1 / 4, -1 / 2, -3 / 4], φ := -1 / 16
      g := 1 / 2 },
    { first := 0, second := some 1, y := ![1 / 2, -1 / 4, 15 / 8], n := ![1 / 4, 1 / 2, 3 / 4],
      φ := -1 / 32, g := 3 / 2 },
    { first := 1, second := some 2, y := ![3 / 2, 1 / 2, 5 / 2], n := ![3 / 4, 1 / 4, 1 / 2],
      φ := 1 / 16, g := 1 / 4 }]
  links := [
    { cell := 0, σ := -1, anchor := ![3 / 8, -1 / 2, -5 / 8], compliance := 1 / 16, capacity := 4
      g := ![3 / 4, -1, 3] },
    { cell := 1, σ := 1, anchor := ![1, 1 / 4, 5 / 2], compliance := 1 / 8, capacity := 3 / 2
      g := ![2, -1, 2] }]

/-- One cell that links at both poles pull outward harder than the wall presses on it, so that it
bears no load, and one that a wall and its links press until it stalls. -/
def pulledAndStalled : State where
  cells := [
    { x := ![0, 1 / 2, 0], p := ![0, 1, 0], l := 2, r := 1 / 2
      u := ![1 / 8, 1 / 2, -1 / 4], swim := 3 / 2, Ω := ![-1 / 2, 0, 1 / 4]
      growth := 1 / 2, C := 1 / 4, ζ := ![1 / 16, 17 / 16, 1 / 128, 61 / 256] },
    { x := ![2, 0, 1], p := ![-1, 0, 0], l := 3 / 2, r := 1 / 4
      u := ![0, 0, 1 / 2], Ω := ![0, 1 / 2, 1], growth := 3 / 4, C := 1 / 2, grown := 1 / 4
      ζ := ![3 / 8, 7 / 8, 3 / 256, 63 / 512] }]
  contacts := [
    { first := 0, y := ![0, 2, 0], n := ![0, 1, 0], φ := -1 / 16, g := 1 },
    { first := 0, y := ![0, 1 / 2, 1 / 2], n := ![0, 0, 1], φ := -1 / 4, g := 1 / 2 },
    { first := 1, y := ![1, 0, 1], n := ![-1, 0, 0], φ := -1 / 16, g := 3 }]
  links := [
    { cell := 0, σ := 1, anchor := ![1 / 8, 7 / 4, 0], compliance := 1 / 16, capacity := 4
      g := ![0, -3, 0] },
    { cell := 0, σ := -1, anchor := ![0, -3 / 4, 1 / 8], compliance := 1 / 16, capacity := 2
      g := ![0, 3, -4] },
    { cell := 1, σ := -1, anchor := ![5 / 2, 0, 1], compliance := 1 / 8, capacity := 8
      g := ![6, 2, 3] }]

/-- A cell that is nearly round, whose length is less than a tenth of its radius. Walls press on it
at an end, between its ends, and across its axis. -/
def nearlyRound : State where
  cells := [
    { x := ![1, 1 / 2, 0], p := ![1, 0, 0], l := 1 / 32, r := 1 / 2, u := ![1 / 4, 0, 1 / 8]
      Ω := ![0, 1 / 4, 0], growth := 1 / 2, C := 1 / 256
      ζ := ![859 / 1024, 1883 / 1024, 1883 / 8192, 422153 / 4194304] }]
  contacts := [
    { first := 0, y := ![97 / 64, 1 / 2, 0], n := ![1, 0, 0], φ := -1 / 16, g := 1 },
    { first := 0, y := ![177 / 128, 3 / 4, 0], n := ![3 / 4, 1 / 2, 0], φ := -1 / 32, g := 3 / 4 },
    { first := 0, y := ![1, 0, 0], n := ![0, -1, 0], φ := -1 / 16, g := 1 / 2 }]
  links := []

/-- A cell without a length that is short of its length at rest. Walls press on it from three sides,
and it recovers its compression as if they did not. -/
def pressedRound : State where
  cells := [
    { x := ![1, 1 / 2, 0], p := ![1, 0, 0], l := 0, r := 1 / 2, u := ![1 / 4, 0, 1 / 8]
      Ω := ![0, 1 / 4, 0], growth := 1 / 2, C := 1 / 16, ζ := ![1, 1, 1 / 4, 1 / 4] }]
  contacts := [
    { first := 0, y := ![3 / 2, 1 / 2, 0], n := ![1, 0, 0], φ := -1 / 16, g := 1 },
    { first := 0, y := ![11 / 8, 3 / 4, 0], n := ![3 / 4, 1 / 2, 0], φ := -1 / 32, g := 3 / 4 },
    { first := 0, y := ![1, 0, 0], n := ![0, -1, 0], φ := -1 / 16, g := 1 / 2 }]
  links := []

/-- Three cells in a row, of two strains. The middle one holds on to both of the others, and its
contact with one of them pulls, which takes off it some of the load of its contact with the other.
Two contacts are open farther than their hold stretches them, and pull with a part of it.
A wall presses on each of them and holds none. -/
def holding : State where
  holds := [[1 / 2, 1 / 4], [1 / 4, 0]]
  cells := [
    { x := ![0, 0, 0], p := ![1, 0, 0], l := 2, r := 1 / 2, u := ![1 / 4, 0, 0]
      Ω := ![0, 0, 1 / 2], growth := 1 / 2, C := 1 / 4
      ζ := ![1 / 16, 5 / 16, 5 / 128, 25 / 256] },
    { x := ![3, 0, 0], p := ![1, 0, 0], l := 2, r := 1 / 2, u := ![0, 1 / 2, 0]
      Ω := ![0, 1 / 4, 0], growth := 3 / 4, C := 1 / 8, ζ := ![1 / 8, 5 / 8, 1 / 64, 25 / 128] },
    { x := ![5, 1 / 4, 0], p := ![0, 1, 0], l := 1, r := 1 / 4, u := ![0, 0, 1 / 2]
      Ω := ![1 / 2, 0, 0], growth := 1 / 2, C := 0, strain := 1
      ζ := ![1 / 64, 5 / 64, 5 / 2048, 25 / 4096] }]
  contacts := [
    { first := 0, second := some 1, y := ![3 / 2, 0, 0], n := ![1, 0, 0], φ := 3 / 64
      g := -3 / 8 },
    { first := 2, second := some 1, y := ![19 / 4, 1 / 8, 0], n := ![-1, 0, 0], φ := 3 / 64
      g := -1 / 8 },
    { first := 0, y := ![1 / 2, 0, -1 / 2], n := ![0, 0, -1], φ := -1 / 16, g := 1 / 2 },
    { first := 1, second := some 2, y := ![19 / 4, -1 / 8, 0], n := ![1, 0, 0], φ := 1 / 16
      g := -1 / 8 },
    { first := 1, y := ![7 / 2, 0, 1 / 2], n := ![0, 0, 1], φ := -1 / 8, g := 3 / 2 },
    { first := 2, y := ![5, 0, -1 / 4], n := ![0, 0, -1], φ := -1 / 32, g := 1 / 4 },
    { first := 1, second := some 0, y := ![9 / 4, 1 / 4, 0], n := ![-3 / 4, 1 / 4, 0], φ := -1 / 16
      g := 4 }]
  links := [
    { cell := 2, σ := 1, anchor := ![5, 7 / 8, 0], compliance := 1 / 8, capacity := 2
      g := ![1 / 2, -3 / 8, 0] }]

/-- Three cells of a chain. The chain bends at its middle, where the caps of two cells press on each
other, and links hold the pole it starts with. -/
def chain : State where
  cells := [
    { x := ![0, 0, 0], p := ![1, 0, 0], l := 2, r := 1 / 2, u := ![1 / 4, 0, 0]
      Ω := ![0, 0, 1 / 2], growth := 1 / 2, C := 1 / 4
      ζ := ![1 / 16, 5 / 16, 5 / 128, 25 / 256] },
    { x := ![11 / 4, 9 / 8, 1 / 8], p := ![3 / 4, 5 / 8, 0], l := 2, r := 1 / 2
      u := ![0, 1 / 2, 0], Ω := ![0, 0, 1 / 4], growth := 3 / 4, C := 1 / 8
      ζ := ![1 / 8, 5 / 8, 1 / 64, 25 / 128] },
    { x := ![31 / 8, 23 / 8, 1 / 8], p := ![0, 1, 0], l := 1, r := 1 / 4
      u := ![0, 0, 1 / 2], Ω := ![1 / 2, 0, 0], growth := 1 / 2, C := 0
      ζ := ![1 / 64, 5 / 64, 5 / 2048, 25 / 4096] }]
  contacts := [
    { first := 0, second := some 1, y := ![11 / 8, 1 / 4, 0], n := ![3 / 4, 1 / 2, 0]
      φ := -1 / 16, g := 2 },
    { first := 0, y := ![1 / 2, 0, -1 / 2], n := ![0, 0, -1], φ := -1 / 16, g := 1 / 2 },
    { first := 1, y := ![11 / 4, 9 / 8, -3 / 8], n := ![0, 0, -1], φ := -1 / 8, g := 3 / 2 },
    { first := 2, y := ![31 / 8, 23 / 8, -1 / 8], n := ![0, 0, -1], φ := -1 / 32, g := 1 / 4 }]
  links := [
    { cell := 0, σ := -1, anchor := ![-7 / 8, 0, 0], compliance := 1 / 16, capacity := 4
      g := ![1 / 2, -3 / 8, 0] }]
  joints := [
    { cell := 0, next := 1, compliance := 1 / 8, g := ![3 / 4, -1, 3] },
    { cell := 1, next := 2, compliance := 1 / 16, g := ![2, -1, 2] }]

/-- **The worked examples of a substep.** A wall presses on every cell that moves, so each has a
wall's friction beside the fluid's drag. The axes and normals need not be unit vectors for the
formulas to be asked, and some are not, so that every component has a part. -/
def examples : List Example := [
  colony.worked "cells among walls, held by links",
  pulledAndStalled.worked "a cell that is pulled and a cell that has stalled",
  nearlyRound.worked "a cell that is nearly round",
  pressedRound.worked "a cell without a length that recovers",
  holding.worked "cells that hold on to each other",
  chain.worked "a chain of cells"]

end Substep

end MicroSimulator
