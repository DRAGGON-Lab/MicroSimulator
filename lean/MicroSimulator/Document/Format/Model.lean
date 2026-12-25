module

public import MicroSimulator.Document.Format.Distribution /- Distribution -/
public import MicroSimulator.Document.Format.Expression /- Expression -/

/-!
# Model documents

A user states a model as a *document*: the strains and what their cells do, the device they live in,
the media it carries, and how cells push on each other. `Model` holds what such a document states,
member by member of the model format, and nothing about how it is written. Left out are the members
that do not say what is modelled, such as titles, references, and the settings of the solvers.

## Names

A document names its signals, species, properties, and strains. They are numbered in the order in
which the document first names them, and the `Vocabulary` holds how many there are. A rule can then
only read what the model has.

## Numbers

The numbers of a document are finite decimals, so they are rational here, and a computer can decide
what the check of a document asks of them. Where the format bounds a number, the bound is part of
its type: a stiffness is a `Positive`, and a concentration, which cannot be negative, a `ℚ≥0`.

A member of a strain that names what it is about, such as the rate of each species, is a function
that has no value for what the document does not name.
-/

@[expose] public section

namespace MicroSimulator

/-- **Positive numbers** of a document. -/
abbrev Positive := {a : ℚ // 0 < a}

/-- **How many names** a document has of each sort. -/
structure Vocabulary where
  /-- how many signals the media carry -/
  signals : ℕ
  /-- how many species the cells hold -/
  species : ℕ
  /-- how many properties the cells have -/
  properties : ℕ
  /-- how many strains there are -/
  strains : ℕ
  /-- how many reactions a strain has at most -/
  reactions : ℕ := 0

namespace Document

/-- **Rules** over the names of a document. -/
abbrev Rule (names : Vocabulary) :=
  Expression (Fin names.signals) (Fin names.species) (Fin names.properties)

/-! ### Strains -/

/-- **The turn of a daughter's axis** at its birth. -/
inductive Jitter where
  /-- none -/
  | none
  /-- in the plane of `x` and `y` -/
  | xy
  /-- in every direction -/
  | xyz
  deriving DecidableEq

/-- **The way a daughter's axis points**, before its turn. -/
inductive DivisionAxis where
  /-- along the parent's -/
  | same
  /-- across the parent's -/
  | across
  /-- any way -/
  | any
  deriving DecidableEq

/-- **Reactions** among the molecules a cell holds in whole numbers. -/
structure Reaction (names : Vocabulary) where
  /-- what one occurrence adds to each count -/
  changes : Fin names.properties → ℤ
  /-- the rate at which it happens -/
  propensity : Rule names

/-- **What makes a cell become one of another strain.** -/
inductive Trigger (names : Vocabulary) where
  /-- a condition on the cell -/
  | condition (condition : Rule names)
  /-- a rate for each neighbor of the strains listed, whole where the two touch and falling evenly
  to zero where their surfaces are `reach` apart -/
  | neighbors (strains : List (Fin names.strains)) (rate : ℚ≥0)
    (reach : Positive := ⟨1 / 10, by norm_num⟩)

/-- **Changes of strain.** -/
structure Transition (names : Vocabulary) where
  /-- the strain the cell becomes one of -/
  target : Fin names.strains
  /-- what makes it change -/
  trigger : Trigger names

/-- **Founders**, the cells that a model starts with. -/
structure Founder (names : Vocabulary) where
  /-- the center -/
  position : Fin 3 → ℚ := ![0, 0, 0]
  /-- the axis, of any length -/
  direction : Fin 3 → ℚ := ![1, 0, 0]
  /-- the length of the cylinder -/
  length : ℚ≥0 := 7 / 2
  /-- the radius, where it is not that of the strain -/
  radius : Option Positive := none
  /-- the cell is held in place -/
  fixed : Bool := false
  /-- the level of each species that is not left to the strain -/
  species : Fin names.species → Option ℚ≥0 := fun _ => none
  /-- the value of each property that is not left to the strain -/
  properties : Fin names.properties → Option ℚ := fun _ => none

/-- **A particle that a cell sheds**, as a founder: a sphere that states nothing else. -/
def Founder.particle {names : Vocabulary} : Founder names := { length := 0 }

/-- **Strains**: a kind of cell and what it does. -/
structure Strain (names : Vocabulary) where
  /-- the radius of a founder that states none -/
  radius : Positive := ⟨1 / 2, by norm_num⟩
  /-- the rate at which biomass grows, as a fraction of itself -/
  growth : Option (Rule names) := none
  /-- the length above which growth takes a cell for no longer. No document states one.
  `Model.capped` sets it, to compare a colony whose cells all divide in time with one that is easier
  to reason about. -/
  lengthCap : Option ℚ≥0 := none
  /-- the rate of change of each species, besides its dilution by growth -/
  expression : Fin names.species → Option (Rule names) := fun _ => none
  /-- the amount of each signal that a cell gives to the medium per unit time -/
  exchange : Fin names.signals → Option (Rule names) := fun _ => none
  /-- the rate at which biomass removes each signal from the medium it sits in -/
  degradation : Fin names.signals → Option (Rule names) := fun _ => none
  /-- the value at which each species is held, in place of a rate -/
  assignment : Fin names.species → Option (Rule names) := fun _ => none
  /-- the reactions among the molecules of a cell, by their number -/
  reactions : Fin names.reactions → Option (Reaction names) := fun _ => none
  /-- the length at which a cell divides, drawn for each -/
  divisionLength : Option Distribution := none
  /-- the drawn length is what a cell grows by after its birth -/
  addsLength : Bool := false
  /-- a condition on which a cell divides -/
  divisionCondition : Option (Rule names) := none
  /-- the share of the first daughter, in place of a half -/
  divisionFraction : Option Distribution := none
  /-- the turn of a daughter's axis -/
  jitter : Jitter := .xy
  /-- the way a daughter's axis points before its turn -/
  divisionAxis : DivisionAxis := .same
  /-- what each daughter's level of a species is, as a multiple of the parent's -/
  inheritance : Fin names.species → Option Distribution := fun _ => none
  /-- groups of properties that count what a cell copies before it divides, and deals out -/
  partitions : List (List (Fin names.properties)) := []
  /-- properties that count molecules, each of which goes to one daughter -/
  shares : List (Fin names.properties) := []
  /-- one daughter of a fixed cell is released -/
  anchors : Bool := false
  /-- the speed at which a cell swims -/
  swimming : Option (Rule names) := none
  /-- the rate at which a cell turns to a new direction -/
  tumbling : Option (Rule names) := none
  /-- a tumble stays in the plane of `x` and `y` -/
  tumblesInPlane : Bool := false
  /-- the most force with which a cell and one of each strain hold together -/
  cohesion : Fin names.strains → Option Positive := fun _ => none
  /-- the most force that the joint of two daughters carries -/
  jointStrength : ℚ≥0 := 0
  /-- how fast a signal diffuses inside a cell, as a share of its diffusivity in the medium -/
  diffusionInside : {d : ℚ // 0 < d ∧ d ≤ 1} := ⟨1, by norm_num⟩
  /-- the rate at which a cell sheds particles of each strain, as a fraction of its biomass -/
  shedding : Fin names.strains → Option (Rule names) := fun _ => none
  /-- a condition on which a cell leaves the model -/
  death : Option (Rule names) := none
  /-- the changes of strain -/
  transitions : List (Transition names) := []
  /-- the level of each species in a founder that states none -/
  initialSpecies : Fin names.species → Option Distribution := fun _ => none
  /-- the value of each property in a founder that states none -/
  initialProperties : Fin names.properties → Option Distribution := fun _ => none
  /-- the cells of the strain that the model starts with -/
  founders : List (Founder names) := []

/-- **The condition on which a cell changes its strain** in the change of number `k`, which there is
none of where the change comes of contact. -/
def Strain.changeCondition {names : Vocabulary} (strain : Strain names) (k : ℕ) :
    Option (Rule names) :=
  strain.transitions[k]?.bind fun change =>
    match change.trigger with
    | .condition condition => some condition
    | .neighbors .. => none

/-- **The strain counts a property**: one of its reactions changes it. -/
def Strain.counts {names : Vocabulary} (strain : Strain names) (p : Fin names.properties) : Bool :=
  decide (∃ j, (strain.reactions j).any fun reaction => reaction.changes p ≠ 0)

/-! ### The device -/

/-- **A side** of a device: the lower or the upper face across an axis. -/
structure Side where
  /-- the axis that crosses the side -/
  axis : Fin 3
  /-- the side is the upper one -/
  upper : Bool
  deriving DecidableEq, Fintype

/-- **A quantity that changes in time**, by steps or along straight lines between the times
listed. -/
structure Schedule where
  /-- the value before the first time -/
  initial : ℚ
  /-- each time and the value from then on -/
  changes : List (ℚ × ℚ) := []
  /-- the value moves in a straight line from each to the next -/
  ramp : Bool := false
  deriving DecidableEq

/-- **What a port holds**, by itself or by the reservoir behind it. -/
structure Port (names : Vocabulary) where
  /-- the side that the port opens -/
  side : Side
  /-- the span of the port along its side, where it is not the whole side -/
  span : Option (ℚ × ℚ) := none
  /-- the port states a speed and not a pressure -/
  statesSpeed : Bool := false
  /-- the speed or the pressure -/
  value : Schedule := { initial := 0 }
  /-- the concentration of each signal outside, where it is not that of the medium -/
  media : Fin names.signals → Option ℚ≥0 := fun _ => none
  /-- the number of the reservoir that the port opens onto -/
  reservoir : Option ℕ := none
  /-- the inlet medium stands outside a port that states the speed zero, as at one of a chamber, and
  not the outlet medium, as at one of a layout -/
  feedsAtRest : Bool := true

/-- **The shapes that keep cells in or out** of a chamber. -/
inductive Wall where
  /-- a plane through a point, with a normal that points to the cells -/
  | plane (point inwardNormal : Fin 3 → ℚ)
  /-- a sphere, with cells inside it or outside -/
  | sphere (center : Fin 3 → ℚ) (radius : Positive) (holdsCells : Bool)
  /-- a box, with cells inside it or outside -/
  | box (center : Fin 3 → ℚ) (halfExtents : Fin 3 → Positive) (holdsCells : Bool)
  /-- a cylinder about the `z` axis, with cells inside it or outside -/
  | cylinder (center : Fin 3 → ℚ) (radius halfHeight : Positive) (holdsCells : Bool)

/-- **The region where signals live**, as the sites of a lattice fill it. -/
structure Lattice where
  /-- the center of the first site -/
  origin : Fin 3 → ℚ := ![0, 0, 0]
  /-- how many sites there are along each axis -/
  shape : Fin 3 → ℕ+
  /-- how far apart they are -/
  spacing : Fin 3 → Positive := fun _ => ⟨1, one_pos⟩

/-- **Devices** of a document. -/
inductive Shape (names : Vocabulary) where
  /-- a floor with no sides and no ceiling -/
  | substrate
  /-- walls stated one by one, around the region of the signals -/
  | chamber (walls : List Wall) (lattice : Option Lattice) (wallsBlockSignals : Bool)
      (ports : List (Port names))
  /-- boxes of fluid on a common floor, within a window -/
  | layout (boxes : List ((Fin 3 → ℚ) × (Fin 3 → ℚ))) (size : Fin 2 → Positive)
      (wallThickness : ℚ≥0) (ports : List (Port names)) (resolvedFlow : Bool)
  /-- a cylinder that holds cells -/
  | dish (radius height : Positive) (center : Fin 3 → ℚ)

/-! ### The media -/

/-- **Media**: a signal that the fluid carries. -/
structure Medium where
  /-- the diffusivity -/
  diffusion : Positive
  /-- the concentration of what enters -/
  inlet : Schedule := { initial := 0 }
  /-- the concentration outside where the medium leaves -/
  outlet : ℚ≥0 := 0
  /-- the concentration at the start -/
  initial : ℚ≥0 := 0

/-- **Reservoirs**: well-mixed volumes of liquid behind the ports. -/
structure Reservoir (names : Vocabulary) where
  /-- the volume -/
  volume : Positive
  /-- the concentration of each signal at the start -/
  initial : Fin names.signals → ℚ≥0 := fun _ => 0
  /-- the volume that a feed brings in per unit time -/
  feedFlow : ℚ≥0 := 0
  /-- the concentration of each signal in the feed -/
  feed : Fin names.signals → ℚ≥0 := fun _ => 0

/-- **Adhesion**: how the poles of cells stick to surfaces. -/
structure Adhesion where
  /-- the most force that one link carries -/
  strength : ℚ≥0 := 0
  /-- the force of a link per unit of its stretch -/
  stiffness : Positive := ⟨100, by norm_num⟩
  /-- how far from a wall a pole may bind -/
  reach : ℚ≥0 := 1 / 20
  /-- the rate at which a free site binds -/
  bindingRate : ℚ≥0 := 0
  /-- the rate at which a link with no force on it lets go -/
  unbindingRate : ℚ≥0 := 0
  /-- the force that multiplies that rate by `e`, where zero is a rate that no force changes -/
  forceScale : ℚ≥0 := 0
  /-- how many links a pole can hold -/
  sites : ℕ+ := 1

/-- **The surroundings** of the cells. -/
structure Environment (names : Vocabulary) where
  /-- where the cells live -/
  device : Shape names := .substrate
  /-- the viscosity of the fluid, in pascals times the model's unit of time -/
  viscosity : Positive := ⟨1 / 60000, by norm_num⟩
  /-- the mean speed of what enters through a port that holds a pressure, from which on the inlet
  medium alone stands outside it: 1 µm a minute, in the model's unit of time -/
  mediaBlend : Positive := ⟨1, one_pos⟩
  /-- the friction of a surface on a cell that it presses on -/
  friction : ℚ≥0 := 0
  /-- how poles stick to surfaces -/
  adhesion : Adhesion := {}
  /-- the reservoirs behind the ports -/
  reservoirs : List (Reservoir names) := []
  /-- each signal that the fluid carries -/
  media : Fin names.signals → Medium
  /-- a condition on which a cell of any strain leaves the model -/
  removal : Option (Rule names) := none
  /-- the flow is resolved over the depth of the device, and the fluid clings to every wall, as a
  layout with `resolvedFlow` states -/
  noSlip : Bool := false

/-! ### Mechanics and flow -/

/-- **How a load slows growth.** -/
inductive Response where
  /-- not at all -/
  | none
  /-- by the factor `exp (-s F)` -/
  | exponential (sensitivity : ℚ≥0)
  /-- in a straight line from a free load to one that stops growth -/
  | linear (freeLoad stallLoad : ℚ) (ordered : freeLoad < stallLoad)

/-- **Mechanics**: how cells push on each other and on walls. -/
structure Mechanics where
  /-- cells push -/
  enabled : Bool := true
  /-- the force per unit of overlap of two cells -/
  contactStiffness : Positive := ⟨10000, by norm_num⟩
  /-- the force per unit of overlap of a cell with a wall -/
  wallStiffness : Positive := ⟨20000, by norm_num⟩
  /-- the load that would press a cell's length to nothing -/
  axialStiffness : Positive := ⟨1000000, by norm_num⟩
  /-- how a load slows growth -/
  load : Response := .none

/-- **How the cells act on the flow.** -/
structure FlowFeedback where
  /-- the flow answers the cells, and is not solved once and kept -/
  enabled : Bool := false
  /-- how crowding raises the drag on a cell -/
  hindrance : ℚ≥0 := 10
  /-- the volume fraction at which crowding is capped -/
  maxVolumeFraction : {f : ℚ // 0 < f ∧ f < 1} := ⟨9 / 10, by norm_num⟩
  /-- the radius that a cell's force on the fluid is spread over -/
  averagingRadius : Positive := ⟨4, by norm_num⟩

end Document

/-- **Model documents.** -/
structure Model where
  /-- how many names there are of each sort -/
  names : Vocabulary
  /-- each strain -/
  strain : Fin names.strains → Document.Strain names
  /-- where the cells live -/
  environment : Document.Environment names
  /-- how cells push -/
  mechanics : Document.Mechanics := {}
  /-- how the cells act on the flow -/
  flowFeedback : Document.FlowFeedback := {}
  /-- the radius that a cell's biomass is spread over where it removes a signal -/
  degradationRadius : Positive := ⟨4, by norm_num⟩

end MicroSimulator
