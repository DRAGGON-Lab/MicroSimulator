module

public import MicroSimulator.Cells.Tent /- Kernel.tent -/
public import MicroSimulator.Cells.Dealing /- copiesOf, taken -/
public import MicroSimulator.Cells.Tumbling /- tumbleDirection -/
public import MicroSimulator.Coupling.History.Change /- change, remove -/
public import MicroSimulator.Coupling.Model.CoupledModel /- CoupledModel, Events -/
public import MicroSimulator.Coupling.History.Division /- divide -/
public import MicroSimulator.Document.Meaning.Crowding /- Model.crowding -/
public import MicroSimulator.Document.Meaning.Contact /- Model.contacts, Model.loadResponse -/
public import MicroSimulator.Document.Meaning.Meeting /- Strain.meeting -/
public import MicroSimulator.Document.Format.Model /- Model -/
public import MicroSimulator.Flow.Steady.AmongBodies /- FlowLaw.resisted -/
public import MicroSimulator.Document.Meaning.Ports /- device, current, level -/
public import MicroSimulator.Document.Meaning.Shedding /- keptPlace, particleRod -/
public import MicroSimulator.Transport.Crowding /- crowdedDiffusivity -/

/-!
# What a document means

`Model.coupled` is the coupled model that a document describes. Each member of the document becomes
a part of it: the region where signals live becomes a device, a rule becomes a function of what a
cell reads, and a condition becomes the margin of an event.

The features that are given a meaning here are those that `Model.isCovered` asks for, and the two
definitions grow together. A document with other features has them left out of `Model.coupled`,
which then is not its model, and `Model.validates` refuses it.

## Cells that push

Cells push on each other and on the walls, floor, and obstacles that the document states. A push
moves and turns a cell against the drag of the fluid and the friction of a wall that it presses on.
It also shortens the cell and slows its growth, as the document says. Where mechanics is off, cells
grow and divide where they are and pass through each other. A founder that is held in place, and all
that are held after it, neither move nor turn, though they push and yield as others do.

## Fluid that flows

Fluid flows through a chamber between two of its ports, `Model.current`, and is at rest in every
other device. It carries the signals, and it drags the cells along where mechanics is on. Where the
document says that the flow answers the cells, they hold it back and push it as they swim, by
`Model.flowLaw`, and `Model.crowding` raises the drag on each by the volume of the cells around it.
In every other document the ports alone decide how the fluid flows.

## The surroundings of a cell

A cell reads and exchanges signals through a tent of `5/2` of its radius. Its biomass, where it
breaks a signal down, is spread over a tent of a radius that the document states. A tent leaves out
the walls that block signals, and it reaches past one that is thinner than the tent is wide. A cell
whose center is pushed into such a wall loses touch with the fluid by degrees, `exposure`, and reads
and exchanges nothing where its center is one of its radii deep. Its breakdown of a signal ends at
two fifths of the radius over which that is spread.

A signal diffuses inside a cell at a share of its diffusivity in the medium that the strain states,
and so more slowly where there are cells, by `Model.shareAmong`. The volume of each cell is spread
as its biomass is, over a tent of the same radius that fades in the same way.

## The events of a cell

Six kinds of condition end in an event: the length at which a cell divides, a condition on which it
divides, its death, a condition on which it becomes a cell of another strain, a joint at its upper
tip that is pulled as hard as it is strong, and links at a pole that are. The length of a cell is
that which it has under its load. A cell divides only when it has room for two new caps, so
the margin of both divisions is at most `l - 2r`.

Where a cell meets several conditions at one instant, its death comes before all else. Of the
changes of strain, which a document lists in order, the first counts. A cell that also divides does
so as a cell of the new strain, and so do its daughters begin. A cell that changes its strain keeps
all else: its shape, its species and properties, and the length at which it divides. It keeps its
joints too, if the new strain grows in chains. The event of a joint is that its cell lets go, and
that of the links of a pole is that all of them do.

A division draws a share for the first daughter, and for each daughter a length at which to divide,
a factor for each species, and a jitter of its axis of at most a thousandth along each coordinate. A
strain may also draw the axis itself, any way or across that of the parent. Properties that count
copies or molecules are dealt out as `Cells.Dealing` says. The daughters of a cell that is held in
place are held too, unless the strain anchors its lineage. Then the lineage is attached at one
place, and only the daughter on that side of the split is held. Where the strain grows in chains, a
joint holds the daughters to each other, and they keep those of their parent. Each daughter keeps
the links of the pole that she inherits, and has none at the new one. The numbers drawn for an event
form one sequence. The first is for the share, and the others alternate between the two daughters.

The reactions among the molecules of a cell happen at random, each at the rate that its propensity
states, or not at all where that is negative or where the reaction would take a count below zero.
One occurrence changes the counts by whole numbers and leaves all else.

A cell may also change its strain at random, where neighbors of stated strains are near it, at a
rate that `Meeting` gives. It keeps all else, as on a condition.

A cell also tumbles, at random and at the rate that its strain states, or not at all where the rate
is negative. It turns about its center to a direction that points every way alike, or every way in
the plane of `x` and `y`. A cell that is held in place does not tumble.

A cell sheds particles of matrix, each a cell of another strain. If it sheds the share `κ` of its
biomass `B` in a unit of time, and a particle has the biomass `B₀`, it sheds particles at the rate
`κ B / B₀`. `Shedding` says where one starts. Its levels and properties are those of a founder that
states none. Where no place is kept there is no particle.

The poles of a cell stick to surfaces through links, which bind and let go one at a time and at
random. A free site of a pole binds at the rate that the document states where the pole touches a
surface, and more slowly the farther it is from one, down to not at all at the reach. A link lets go
at the rate of Bell's law for the force that it carries. The links of a pole hold it at one point,
the mean of the points at which they bound, and pull as `Mechanics.Contact.Force.LinkForce` says. A
cell that is held in place binds as any other does.
-/

@[expose] public section

namespace MicroSimulator

open Document

/-! ### Marks and rules -/

/-- **Marks** of the cells of a document: what only events change. -/
structure Mark (names : Vocabulary) where
  /-- the strain -/
  strain : Fin names.strains
  /-- the value of each property -/
  property : Fin names.properties → ℝ
  /-- the length at which the cell divides, where its strain has one -/
  divisionLength : ℝ
  /-- the place at which the lineage of a cell that is held is attached -/
  anchor : ℝ³
  /-- the cell is held in place -/
  fixed : Bool
  /-- the joints at the two tips -/
  tips : Tips
  /-- how many links hold each pole to a surface, the upper one for `true` -/
  links : Bool → ℕ
  /-- the point at which the links of each pole hold it, where it has any -/
  linkedAt : Bool → ℝ³

/-- **What a mark keeps**: the values of the properties, whether the cell is held in place, its
joints, and how many links it has. -/
def Mark.kept {names : Vocabulary} (mark : Mark names) :
    (Fin names.properties → ℝ) × Bool × Tips × (Bool → ℕ) :=
  (mark.property, mark.fixed, mark.tips, mark.links)

/-- **What decides how others push and pull a cell**: its strain and its joints. -/
def Mark.who {names : Vocabulary} (mark : Mark names) : Fin names.strains × Tips :=
  (mark.strain, mark.tips)

/-- **Marks are close** where their strains and what they keep are the same and their division
lengths and the places where they are attached, by their lineage or by links, are close. A rule may
switch on a property, so two values of one are never close. -/
instance {names : Vocabulary} : TopologicalSpace (Mark names) :=
  .induced (fun mark => (mark.strain, mark.divisionLength, mark.anchor, mark.linkedAt))
      inferInstance ⊓
    .induced Mark.kept ⊥

section Rules

variable {names : Vocabulary}

/-- **The sorts of random event** that happen to a cell. -/
inductive Vocabulary.Chance (names : Vocabulary)
  /-- the cell turns to another direction -/
  | tumble
  /-- a reaction of a strain happens in the cell -/
  | react (strain : Fin names.strains) (j : Fin names.reactions)
  /-- neighbors make the cell one of another strain -/
  | meet (target : Fin names.strains)
  /-- the cell sheds a particle of a strain -/
  | shed (matrix : Fin names.strains)
  /-- a link binds at the upper pole or at the lower one -/
  | bind (up : Bool)
  /-- a link of a pole lets go -/
  | unbind (up : Bool)
  deriving DecidableEq, Fintype

/-- **Each sort of random event has a number**, which is part of the names of what it sheds. -/
instance (names : Vocabulary) : Encodable names.Chance :=
  .ofLeftInverse
    (fun
      | .tumble => (none : Option (Fin names.strains × Fin names.reactions ⊕
          Fin names.strains ⊕ Fin names.strains ⊕ Bool ⊕ Bool))
      | .react strain j => some (.inl (strain, j))
      | .meet target => some (.inr (.inl target))
      | .shed matrix => some (.inr (.inr (.inl matrix)))
      | .bind up => some (.inr (.inr (.inr (.inl up))))
      | .unbind up => some (.inr (.inr (.inr (.inr up)))))
    (fun
      | none => .tumble
      | some (.inl (strain, j)) => .react strain j
      | some (.inr (.inl target)) => .meet target
      | some (.inr (.inr (.inl matrix))) => .shed matrix
      | some (.inr (.inr (.inr (.inl up)))) => .bind up
      | some (.inr (.inr (.inr (.inr up)))) => .unbind up)
    fun sort => by cases sort <;> rfl

/-- **The counts after a reaction.** -/
def Document.Reaction.after (reaction : Reaction names) (held : Fin names.properties → ℝ) :
    Fin names.properties → ℝ :=
  fun p => held p + reaction.changes p

/-- **The counts allow a reaction**: it takes none of those that it changes below zero. -/
def Document.Reaction.IsAllowed (reaction : Reaction names) (held : Fin names.properties → ℝ) :
    Prop :=
  ∀ p, reaction.changes p ≠ 0 → 0 ≤ reaction.after held p

/-- A cell of a document. -/
abbrev Vocabulary.Cell (names : Vocabulary) :=
  MicroSimulator.Cell (Fin names.species) names.Chance (Mark names)

/-- What a cell of a document reads. -/
abbrev Vocabulary.Reading (names : Vocabulary) :=
  MicroSimulator.Reading (Fin names.signals) (Fin names.species) names.Chance (Mark names)

/-- **What a rule is evaluated on**, for a cell that grows at the rate `growth` with no load and
gains biomass at the rate `gain`. -/
noncomputable def scope (reading : names.Reading) (growth gain : ℝ) :
    Scope (Fin names.signals) (Fin names.species) (Fin names.properties) where
  signal := reading.c
  species := reading.cell.q
  property := reading.cell.mark.property
  cell
    | .x => reading.rod.x 0
    | .y => reading.rod.x 1
    | .z => reading.rod.x 2
    | .length => reading.rod.l
    | .radius => reading.rod.r
    | .growthRate => growth
    | .strain => (reading.cell.mark.strain : ℕ)
    | .volume => reading.cell.rest.B
    | .surfaceArea => 2 * Real.pi * reading.rod.r * reading.rod.L
    | .volumeChangeRate => gain
    | .divisionLength => reading.cell.mark.divisionLength
    | .anchor i => reading.cell.mark.anchor i

/-- **The length that growth takes a cell for**: its own, up to the cap of its strain. -/
noncomputable def Document.Strain.lengthSeen (strain : Strain names) (l : ℝ) : ℝ :=
  strain.lengthCap.elim l fun cap => min l (cap : ℝ)

/-- **What the rule of growth is evaluated on**, with the length and the surface of a cell of the
length that growth takes it for. -/
noncomputable def Document.Strain.growthScope (strain : Strain names) (reading : names.Reading) :
    Scope (Fin names.signals) (Fin names.species) (Fin names.properties) :=
  { scope reading 0 0 with
    cell := fun
      | .length => strain.lengthSeen reading.rod.l
      | .surfaceArea => 2 * Real.pi * reading.rod.r *
        (strain.lengthSeen reading.rod.l + 2 * reading.rod.r)
      | terminal => (scope reading 0 0).cell terminal }

/-- **The rate at which a strain grows**, zero for one that states none. -/
noncomputable def Document.Strain.growthRate (strain : Strain names) (reading : names.Reading) :
    ℝ :=
  strain.growth.elim 0 (Expression.value (strain.growthScope reading))

/-- The value of a rule that a strain may state, zero where it states none. -/
noncomputable def Document.Strain.valueOf (strain : Strain names) (reading : names.Reading)
    (gain : ℝ) (rule : Option (Rule names)) : ℝ :=
  rule.elim 0 (Expression.value (scope reading (strain.growthRate reading) gain))

/-- The margin of a condition that a strain may state, which is never reached where it states
none. -/
noncomputable def Document.Strain.marginOf (strain : Strain names) (reading : names.Reading)
    (condition : Option (Rule names)) : ℝ :=
  condition.elim (-1) (Expression.margin (scope reading (strain.growthRate reading) 0))

end Rules

/-! ### The device -/

namespace Model

variable (model : Model)

/-- A tent kernel in the device of a document, about a cell or a little beside it. -/
noncomputable def tentBeside (R : Rod → ℝ) (R_pos : ∀ rod, 0 < R rod) (shift : Rod → ℝ³)
    (small : ∀ rod, ‖shift rod‖ ≤ 2 / 5 * R rod) : Kernel model.device :=
  .tent model.device model.environment.device.region.seat
    model.environment.device.region.seat_mem R R_pos shift small

/-- A tent kernel in the device of a document, about a cell. -/
noncomputable def tentOf (R : Rod → ℝ) (R_pos : ∀ rod, 0 < R rod) : Kernel model.device :=
  model.tentBeside R R_pos (fun _ => 0) (norm_zero_le_tent R_pos)

/-- **The kernel through which a cell reads and exchanges signals**, a tent of `5/2` of its
radius. -/
noncomputable def exchangeKernel : Kernel model.device :=
  model.tentOf (fun rod => 5 / 2 * rod.r) fun rod => mul_pos (by norm_num) rod.r_pos

/-- **How far around it a cell reads the flow**: over `5/2` of its radius, as it reads signals, and
where the flow answers the cells over the radius that its force on the fluid is spread over. -/
noncomputable def flowReach (rod : Rod) : ℝ :=
  if model.answers then model.averagingRadius else 5 / 2 * rod.r

/-- A cell reads the flow over some distance. -/
theorem flowReach_pos (rod : Rod) : 0 < model.flowReach rod := by
  unfold flowReach
  split_ifs
  exacts [model.averagingRadius_pos, mul_pos (by norm_num) rod.r_pos]

/-- **The kernel through which a cell reads the flow and acts on it.** -/
noncomputable def dragKernel : Kernel model.device :=
  model.tentOf model.flowReach model.flowReach_pos

/-- **The law of flow of a document**: the flow among the cells where it answers them, and otherwise
the one that the ports drive, whatever the cells do. -/
noncomputable def flowLaw : FlowLaw model.device :=
  if model.answers then
    .resisted model.resistance model.freeMotions (fun t => (model.push t).1.1)
      (fun t => (model.push t).2) model.dragKernel
  else .given fun t => (model.fluid t).1

/-- **The kernels through which a cell compares the flow on its two sides**, tents of `5/2` of its
radius that stand one radius from it, up or down an axis. -/
noncomputable def besideKernel (axis : Fin 3) (up : Bool) : Kernel model.device :=
  model.tentBeside (fun rod => 5 / 2 * rod.r) (fun rod => mul_pos (by norm_num) rod.r_pos)
    (fun rod => EuclideanSpace.single axis (if up then rod.r else -rod.r)) fun rod => by
      cases up <;> simp [abs_of_pos rod.r_pos] <;> linarith

/-! ### Events -/

/-- Postures of the cells of a document. -/
abbrev Posture :=
  MicroSimulator.Posture model.device (Fin model.names.signals) (Fin model.names.species)
    model.names.Chance (Mark model.names)

/-- States of a document. -/
abbrev State :=
  MicroSimulator.State model.device (Fin model.names.signals) (Fin model.names.species)
    model.names.Chance (Mark model.names)

/-- The strain of a cell. -/
def strainOf (now : model.Posture) (i : now.alive) : Strain model.names :=
  model.strain (now.cell i).mark.strain

/-- **A strain grows in chains**: its daughters stay joined. -/
def _root_.MicroSimulator.Document.Strain.growsInChains {names : Vocabulary}
    (strain : Strain names) : Bool :=
  decide (0 < strain.jointStrength)

/-- What the conditions of a cell see. -/
noncomputable def reading (now : model.Posture) (i : now.alive) : model.names.Reading where
  t := now.t
  c k := model.exchangeKernel.read (now.rod i) (now.c k)
  cell := now.cell i
  rod := now.rod i

/-- The most changes of strain that a strain of the document lists. -/
def mostChanges : ℕ :=
  Finset.univ.sup fun s => (model.strain s).transitions.length

/-- **The kinds of condition** that end in an event of a cell. -/
inductive Condition where
  /-- the cell reaches the length at which it divides -/
  | divisionLength
  /-- the cell meets the condition on which it divides -/
  | divisionCondition
  /-- the cell dies -/
  | death
  /-- the cell becomes one of another strain, by the change of this number -/
  | change (k : Fin model.mostChanges)
  /-- the joint at the upper tip of the cell lets go -/
  | joint
  /-- the links of the upper pole or of the lower one carry all that they can, and let go -/
  | detach (up : Bool)

/-- **What the links of a cell do to it** at the place `x`. -/
noncomputable def pulled (mark : Mark model.names) (x : RodPlace ℝ³) : Pull :=
  model.linkLaw.pull mark.links mark.linkedAt x

/-- **What pushes and pulls each cell** of a colony of the given marks and rods. -/
noncomputable def pushing {ι : Type} [Fintype ι] [LinearOrder ι] (mark : ι → Mark model.names)
    (rod : ι → Rod) (i : ι) : ContactForce :=
  model.contacts.on (fun j => (mark j).who) (fun j => (rod j).place) i
    (model.pulled (mark i) (rod i).place)

/-- Without mechanics links do nothing. -/
theorem pulled_eq_zero (none : model.mechanics.enabled = false) (mark : Mark model.names)
    (x : RodPlace ℝ³) : model.pulled mark x = 0 :=
  LinkLaw.pull_eq_zero (by simp [linkLaw, none]) _ _ _

/-- **How far the links of a pole are past what they can carry**, for a cell at the place `x`: by
how much each would carry more than its strength. A pole without links never lets go. -/
noncomputable def slipping (mark : Mark model.names) (x : RodPlace ℝ³) (up : Bool) : ℝ :=
  if mark.links up = 0 then -1
  else model.linkLaw.tension (mark.linkedAt up) x up - model.linkLaw.strength

/-- **The margin of each condition** of a cell. -/
noncomputable def margin (now : model.Posture) (i : now.alive) : model.Condition → ℝ
  | .divisionLength => (model.strainOf now i).divisionLength.elim (-1) fun _ =>
    min ((now.cell i).pressed.l - (now.cell i).mark.divisionLength)
      ((now.cell i).pressed.l - 2 * (now.cell i).rest.r)
  | .divisionCondition => min
    ((model.strainOf now i).marginOf (model.reading now i)
      (model.strainOf now i).divisionCondition)
    ((now.cell i).pressed.l - 2 * (now.cell i).rest.r)
  | .death => (model.strainOf now i).marginOf (model.reading now i) (model.strainOf now i).death
  | .change k =>
    (model.strainOf now i).marginOf (model.reading now i) ((model.strainOf now i).changeCondition k)
  | .joint =>
    model.contacts.past (fun j => (now.cell j).mark.who) (fun j => (now.rod j).place) i
  | .detach up => model.slipping (now.cell i).mark (now.rod i).place up

open Classical in
/-- **The strain that a cell of the strain `s` becomes one of**, where the changes that are due are
those of which `due` holds: that of the first, or its own. -/
noncomputable def nextOf (s : Fin model.names.strains) (due : Fin model.mostChanges → Prop) :
    Fin model.names.strains :=
  ((List.finRange _).find? fun k => decide (due k)).elim s fun k =>
    (model.strain s).transitions[(k : ℕ)]?.elim s (·.target)

/-- **The joints that a cell keeps** as it goes from the strain `s` to the strain `next`: all,
unless it becomes one of a strain that does not grow in chains. -/
def tipsIn (s next : Fin model.names.strains) (tips : Tips) : Tips :=
  if s = next ∨ (model.strain next).growsInChains then tips else .free

open Classical in
/-- **The mark of a cell after its change of strain and after its joint and its links let go**,
where the conditions that are due are those of which `due` holds. -/
noncomputable def changedMark (mark : Mark model.names) (due : model.Condition → Prop) :
    Mark model.names :=
  let next := model.nextOf mark.strain fun k => due (.change k)
  { mark with
    strain := next
    tips := model.tipsIn mark.strain next (if due .joint then mark.tips.letGo else mark.tips)
    links := fun up => if due (.detach up) then 0 else mark.links up }

/-- **A cell after its change of strain and after its joint and its links let go**, or as it was
where none of these is due. -/
noncomputable def changed (now : model.Posture) (i : now.alive) :
    model.names.Cell :=
  { now.cell i with
    mark := model.changedMark (now.cell i).mark fun kind => 0 ≤ model.margin now i kind }

end Model

section Daughters

variable {names : Vocabulary} (strain : Strain names) (u : ℕ → unitInterval)

/-- **The number `k` drawn for a daughter** of an event. -/
def drawFor (second : Bool) (k : ℕ) : unitInterval :=
  u (2 * k + second.toNat + 1)

/-- **The jitter of a daughter's axis**, of at most a thousandth along each coordinate it has one
in. -/
noncomputable def Document.Strain.wobble (second : Bool) : ℝ³ :=
  let along (k : ℕ) : ℝ := (2 * drawFor u second k - 1) / 1000
  match strain.jitter with
  | .none => 0
  | .xy => WithLp.toLp 2 ![along 0, along 1, 0]
  | .xyz => WithLp.toLp 2 ![along 0, along 1, along 2]

/-- **The direction drawn for a daughter**, which her strain may use for her axis. -/
noncomputable def Document.Strain.drawnAxis (second : Bool) : ℝ³ :=
  tumbleDirection (strain.jitter = .xy) fun k => drawFor u second (4 + k)

/-- **The part of the direction drawn for a daughter that lies across** the axis `p` of her
parent. -/
noncomputable def Document.Strain.drawnAcross (p : ℝ³) (second : Bool) : ℝ³ :=
  strain.drawnAxis u second - inner ℝ (strain.drawnAxis u second) p • p

open Classical in
/-- **The axis of a daughter before its jitter**, for a parent with the axis `p`. Where the
direction drawn has no part across that axis, the daughter keeps it. -/
noncomputable def Document.Strain.newAxis (p : ℝ³) (second : Bool) : ℝ³ :=
  match strain.divisionAxis with
  | .same => p
  | .any => strain.drawnAxis u second
  | .across => if strain.drawnAcross u p second = 0 then p else
    ‖strain.drawnAcross u p second‖⁻¹ • strain.drawnAcross u p second

/-- **The turn of a daughter's axis** from the axis `p` of her parent. -/
noncomputable def Document.Strain.turn (p : ℝ³) (second : Bool) : ℝ³ :=
  strain.newAxis u p second - p + strain.wobble u second

/-- The share that the numbers drawn give the first daughter. -/
noncomputable def Document.Strain.share : ℝ :=
  let share : ℝ := strain.divisionFraction.elim (1 / 2) (·.sample (u 0))
  open Classical in if 0 < share ∧ share < 1 then share else 1 / 2

/-- **The share of the biomass of a cell that its first daughter gets**, where it has room to
divide. -/
noncomputable def Document.Strain.biomassShare
    (parent : names.Cell) : ℝ :=
  ({ parent.rest with
    l := max (strain.share u * (parent.pressed.l - 2 * parent.rest.r) + strain.share u * parent.C) 0
    l_nonneg := le_max_right _ _ } : Rod).B / parent.rest.B

/-- **The numbers drawn to deal out** the counts of number `n`: those of a group of copies, or of a
kind of molecule. -/
def dealFor (names : Vocabulary) (n m : ℕ) : unitInterval :=
  drawFor u false (6 + names.species + Nat.pair n m)

/-- The numbers drawn to deal out the molecules that a property counts. -/
def Document.Strain.moleculesFor (p : Fin names.properties) : ℕ → unitInterval :=
  dealFor u names (strain.partitions.length + p)

/-- **The properties of a daughter**, for a parent with the properties `held` whose first daughter
gets the share `share` of the biomass. Copies are dealt evenly and molecules by biomass. Any other
property is that of the parent. -/
noncomputable def Document.Strain.deals (share : ℝ) (held : Fin names.properties → ℝ)
    (second : Bool) (p : Fin names.properties) : ℝ :=
  match strain.partitions.find? (p ∈ ·) with
  | some group => (copiesOf group (fun q => countOf (held q))
      (dealFor u names (strain.partitions.idxOf group)) second p : ℕ)
  | none =>
    if p ∈ strain.shares then
      let first := taken (countOf (held p)) share (strain.moleculesFor u p)
      ((if second then countOf (held p) - first else first : ℕ) : ℝ)
    else held p

/-- **How far past the split of a cell its lineage is attached**, along its axis. The first daughter
lies before the split and the second after it. -/
noncomputable def Document.Strain.pastSplit (parent : names.Cell) : ℝ :=
  inner ℝ (parent.mark.anchor - parent.rest.x) parent.rest.p -
    (strain.share u * (parent.pressed.l - 2 * parent.rest.r) + parent.rest.r - parent.pressed.l / 2)

open Classical in
/-- **A daughter is held in place** where her parent is, and where her strain anchors, only if the
lineage is attached on her side of the split. -/
noncomputable def Document.Strain.keepsHeld (parent : names.Cell) (second : Bool) : Bool :=
  parent.mark.fixed && (!strain.anchors || (second == decide (0 < strain.pastSplit u parent)))

/-- **A division is on an edge** where a daughter is to lie across her parent, and the direction
drawn for her is the parent's axis. It is also on one where the number drawn for a molecule is just
the share of the biomass that decides which daughter gets it, and where the lineage is attached just
at the split that decides which daughter stays. -/
def Document.Strain.OnEdge (parent : names.Cell) : Prop :=
  (strain.divisionAxis = .across ∧ ∃ second, strain.drawnAcross u parent.rest.p second = 0) ∨
    (∃ p ∈ strain.shares, ∃ m < countOf (parent.mark.property p),
      (strain.moleculesFor u p m : ℝ) = strain.biomassShare u parent) ∨
    strain.anchors ∧ parent.mark.fixed ∧ strain.pastSplit u parent = 0

/-- **The length at which a cell divides**, for one born with the length `l`. -/
noncomputable def Document.Strain.nextDivision (number : unitInterval) (l : ℝ) : ℝ :=
  strain.divisionLength.elim 0 fun length =>
    (if strain.addsLength then l else 0) + length.sample number

/-- **What a daughter inherits** of each species, at least nothing. -/
noncomputable def Document.Strain.inherits (q : Fin names.species → ℝ) (second : Bool)
    (s : Fin names.species) : ℝ :=
  (strain.inheritance s).elim (q s) fun factor =>
    max 0 (q s * factor.sample (drawFor u second (6 + s)))

open Classical in
/-- **The division of a rod** that has room for it, into the drawn shares. A share outside zero and
one, which a sound strain never draws, is a half. -/
noncomputable def Document.Strain.division (rod : Rod) (long_enough : 2 * rod.r ≤ rod.l) :
    Division rod :=
  let share : ℝ := strain.divisionFraction.elim (1 / 2) (·.sample (u 0))
  if within : 0 < share ∧ share < 1 then ⟨share, within.1, within.2, long_enough⟩
  else ⟨1 / 2, by norm_num, by norm_num, long_enough⟩

/-- The shares of a division depend on nothing but the numbers drawn. -/
theorem Document.Strain.α_division (rod : Rod) (room : 2 * rod.r ≤ rod.l) :
    (strain.division u rod room).α = strain.share u := by
  unfold division share
  dsimp only
  split_ifs <;> rfl

end Daughters

namespace Model

variable (model : Model)

open Classical in
/-- **What an event leaves.** A cell that is due to die leaves the colony. One that is due to
divide, and has room, divides. Any other changes its strain, or lets go of its joint or its
links. -/
noncomputable def jump (now : model.Posture) (i : now.alive) (u : ℕ → unitInterval) :
    model.State :=
  let cell := now.cell i
  let next := (model.changed now i).mark
  let strain := model.strain next.strain
  if 0 ≤ model.margin now i .death then now.toState.remove i
  else if due : 2 * cell.rest.r ≤ cell.pressed.l ∧
      (0 ≤ model.margin now i .divisionLength ∨ 0 ≤ model.margin now i .divisionCondition) then
    let division := strain.division u cell.pressed due.1
    let length (second : Bool) : ℝ := if second then division.second.l else division.first.l
    now.toState.divide i division (strain.turn u cell.rest.p) (strain.inherits u cell.q) fun
      second =>
      { next with
        property := strain.deals u (strain.biomassShare u cell) next.property second
        divisionLength := strain.nextDivision (drawFor u second 3) (length second)
        fixed := strain.keepsHeld u cell second
        tips := next.tips.daughter i strain.growsInChains second
        links := fun up => if up = second then next.links up else 0 }
  else now.toState.change i next

/-- **A cell with this mark stays where it is**: it is held in place, or the model has no
mechanics. -/
def holds (mark : Mark model.names) : Bool :=
  mark.fixed || !model.mechanics.enabled

/-- **The rate at which a cell tumbles**, zero for one that is held in place. -/
noncomputable def tumbling (now : model.Posture) (i : now.alive) : ℝ :=
  if model.holds (now.cell i).mark then 0 else
    max ((model.strainOf now i).valueOf (model.reading now i) 0 (model.strainOf now i).tumbling) 0

/-- A rate is not negative. -/
theorem tumbling_nonneg (now : model.Posture) (i : now.alive) : 0 ≤ model.tumbling now i := by
  unfold tumbling
  split_ifs
  exacts [le_rfl, le_max_right _ _]

open Classical in
/-- **The rate of a reaction in a cell**: its propensity, or zero where that is negative, where the
counts do not allow the reaction, and in cells of other strains. -/
noncomputable def reacting (now : model.Posture) (i : now.alive) (s : Fin model.names.strains)
    (j : Fin model.names.reactions) : ℝ :=
  ((model.strain s).reactions j).elim 0 fun reaction =>
    if (now.cell i).mark.strain = s ∧ reaction.IsAllowed (now.cell i).mark.property then
      max ((model.strain s).valueOf (model.reading now i) 0 (some reaction.propensity)) 0
    else 0

/-- A rate is not negative. -/
theorem reacting_nonneg (now : model.Posture) (i : now.alive) (s : Fin model.names.strains)
    (j : Fin model.names.reactions) : 0 ≤ model.reacting now i s j := by
  unfold reacting
  cases (model.strain s).reactions j with
  | none => exact le_rfl
  | some reaction =>
    simp only [Option.elim]
    split_ifs
    exacts [le_max_right _ _, le_rfl]

/-- **The rate at which neighbors make a cell one of the strain `target`.** Cells meet as they are
under their loads. -/
noncomputable def meeting (now : model.Posture) (i : now.alive)
    (target : Fin model.names.strains) : ℝ :=
  (model.strainOf now i).meeting target (fun j => (now.rod j).place)
    (fun j => (now.cell j).mark.strain) i

/-- **The rate at which a cell sheds particles** of the strain `m`: the biomass that it sheds in a
unit of time, over that of one particle. -/
noncomputable def shedding (now : model.Posture) (i : now.alive) (m : Fin model.names.strains) :
    ℝ :=
  max ((model.strainOf now i).valueOf (model.reading now i) 0 ((model.strainOf now i).shedding m))
    0 * ((now.cell i).rest.B / (model.particleRod m 0).B)

/-- A rate is not negative. -/
theorem shedding_nonneg (now : model.Posture) (i : now.alive) (m : Fin model.names.strains) :
    0 ≤ model.shedding now i m :=
  mul_nonneg (le_max_right _ _)
    (div_nonneg (now.cell i).rest.B_pos.le (model.particleRod m 0).B_pos.le)

/-- **The rate at which links bind at a pole**: that of one site, for each that is free, times how
near the pole is to a surface. Links that carry nothing do not bind. -/
noncomputable def binding (now : model.Posture) (i : now.alive) (up : Bool) : ℝ :=
  if model.linkLaw.strength = 0 then 0 else
    ((model.environment.adhesion.bindingRate : ℚ) : ℝ) *
      model.contacts.touch (model.environment.adhesion.reach : ℚ) (now.rod i).place up *
        (model.environment.adhesion.sites - (now.cell i).mark.links up : ℕ)

/-- A rate is not negative. -/
theorem binding_nonneg (now : model.Posture) (i : now.alive) (up : Bool) :
    0 ≤ model.binding now i up := by
  unfold binding
  split_ifs
  · exact le_rfl
  · have rate : (0 : ℝ) ≤ (model.environment.adhesion.bindingRate : ℚ) := by
      exact_mod_cast model.environment.adhesion.bindingRate.2
    exact mul_nonneg (mul_nonneg rate (Contacts.touch_mem _ _ _ _).1) (Nat.cast_nonneg _)

/-- **The rate at which the links of a pole let go**, one at a time: that of Bell's law for the
force that each carries, for each of them. -/
noncomputable def unbinding (now : model.Posture) (i : now.alive) (up : Bool) : ℝ :=
  (now.cell i).mark.links up *
    bellRate (model.environment.adhesion.unbindingRate : ℚ)
      (model.environment.adhesion.forceScale : ℚ)
      ‖model.linkLaw.force ((now.cell i).mark.linkedAt up) (now.rod i).place up‖

/-- A rate is not negative. -/
theorem unbinding_nonneg (now : model.Posture) (i : now.alive) (up : Bool) :
    0 ≤ model.unbinding now i up := by
  have rate : (0 : ℝ) ≤ (model.environment.adhesion.unbindingRate : ℚ) := by
    exact_mod_cast model.environment.adhesion.unbindingRate.2
  exact mul_nonneg (Nat.cast_nonneg _) (mul_nonneg rate (Real.exp_pos _).le)

/-- **The rate of the random events** of each sort. -/
noncomputable def hazard (now : model.Posture) (i : now.alive) : model.names.Chance → ℝ
  | .tumble => model.tumbling now i
  | .react s j => model.reacting now i s j
  | .meet target => model.meeting now i target
  | .shed m => model.shedding now i m
  | .bind up => model.binding now i up
  | .unbind up => model.unbinding now i up

/-- A rate is not negative. -/
theorem hazard_nonneg (now : model.Posture) (i : now.alive) (sort : model.names.Chance) :
    0 ≤ model.hazard now i sort := by
  cases sort
  exacts [model.tumbling_nonneg now i, model.reacting_nonneg now i _ _,
    Strain.meeting_nonneg _ _ _ _ i, model.shedding_nonneg now i _,
    model.binding_nonneg now i _, model.unbinding_nonneg now i _]

open Classical in
/-- **The properties of a cell after a random event**: one reaction changes its counts, where they
allow it, and all else leaves them. -/
noncomputable def propertyAfter (mark : Mark model.names) (sort : model.names.Chance) :
    Fin model.names.properties → ℝ :=
  match sort with
  | .tumble | .meet _ | .shed _ | .bind _ | .unbind _ => mark.property
  | .react s j => ((model.strain s).reactions j).elim mark.property fun reaction =>
    if mark.strain = s ∧ reaction.IsAllowed mark.property then reaction.after mark.property
    else mark.property

/-- **The strain of a cell after a random event**: that which its neighbors bring to a cell whose
strain may change so, and its own after all else. -/
def strainAfter (s : Fin model.names.strains) :
    model.names.Chance → Fin model.names.strains
  | .meet target => if (model.strain s).mayMeet target then target else s
  | .tumble | .react .. | .shed _ | .bind _ | .unbind _ => s

/-- **The joints of a cell after a random event**: those that its strain keeps where its neighbors
change that, and its own after all else. -/
def tipsAfter (mark : Mark model.names) : model.names.Chance → Tips
  | .meet target =>
    model.tipsIn mark.strain (model.strainAfter mark.strain (.meet target)) mark.tips
  | .tumble | .react .. | .shed _ | .bind _ | .unbind _ => mark.tips

/-- **How many links each pole has after a random event**: one more at a pole where one binds, as
long as a site is free, and one less where one lets go. -/
def linksAfter (links : Bool → ℕ) : model.names.Chance → Bool → ℕ
  | .bind up => Function.update links up (min (links up + 1) model.environment.adhesion.sites)
  | .unbind up => Function.update links up (links up - 1)
  | .tumble | .react .. | .meet _ | .shed _ => links

/-- **Where the links of each pole hold it after a random event**, for a cell at the place `x`. A
link binds at rest, at the end of the centerline, and moves the point that its pole is held at to
the mean of those at which the links bound. -/
noncomputable def linkedAfter (mark : Mark model.names) (x : RodPlace ℝ³) :
    model.names.Chance → Bool → ℝ³
  | .bind up => Function.update mark.linkedAt up (WithLp.toLp 2 fun j =>
      meanAnchor (mark.links up : ℝ) 1 (mark.linkedAt up j) (poleAt x up j))
  | .tumble | .react .. | .meet _ | .shed _ | .unbind _ => mark.linkedAt

/-- **The mark of a cell after a random event**, for a cell at the place `x`. -/
noncomputable def markAfter (mark : Mark model.names) (x : RodPlace ℝ³)
    (sort : model.names.Chance) : Mark model.names :=
  { mark with
    strain := model.strainAfter mark.strain sort
    tips := model.tipsAfter mark sort
    property := model.propertyAfter mark sort
    links := model.linksAfter mark.links sort
    linkedAt := model.linkedAfter mark x sort }

/-- **What a cell is after a random event** of each sort. One that tumbles faces a direction that is
drawn, a reaction changes the counts of its cell, neighbors change its strain, and links bind and
let go. -/
noncomputable def struck (cell : model.names.Cell) (sort : model.names.Chance)
    (u : ℕ → unitInterval) :
    model.names.Cell :=
  match sort with
  | .tumble => cell.tumbled .tumble _
    (norm_tumbleDirection (model.strain cell.mark.strain).tumblesInPlane u)
  | sort => { cell.struck sort with mark := model.markAfter cell.mark cell.pressed.place sort }

/-- A random event leaves its cell as one does. -/
theorem isStruck_struck (cell : model.names.Cell) (sort : model.names.Chance)
    (u : ℕ → unitInterval) :
    (model.struck cell sort u).IsStruck cell sort := by
  cases sort
  case tumble => exact cell.isStruck_tumbled _ _
  all_goals exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- It keeps its mark but for its strain, its counts, its joints, and its links. -/
theorem mark_struck (cell : model.names.Cell) (sort : model.names.Chance)
    (u : ℕ → unitInterval) :
    (model.struck cell sort u).mark = model.markAfter cell.mark cell.pressed.place sort := by
  cases sort <;> rfl

/-- **A cell that a strain founds** with the shape `rod`, for the numbers `u`. It starts with a
whole number of whatever its strain shares out at division or changes in a reaction. One that is
held is attached at the place `anchor`. -/
noncomputable def foundedCell (strain : Fin model.names.strains) (founder : Founder model.names)
    (rod : Rod) (anchor : ℝ³) (u : ℕ → unitInterval) : model.names.Cell where
  rest := rod
  C := 0
  q s := ((model.strain strain).founderSpecies founder s).sample (u (2 * s + 1))
  mark :=
    { strain := strain
      property := fun p =>
        let drawn := ((model.strain strain).founderProperty founder p).sample (u (2 * p + 2))
        if p ∈ (model.strain strain).shares ∨ (model.strain strain).counts p then
          (countOf drawn : ℝ) else drawn
      divisionLength := (model.strain strain).nextDivision (u 0) (founder.length : ℚ)
      anchor := anchor
      fixed := founder.fixed
      tips := .free
      links := 0
      linkedAt := 0 }
  chances := 0
  waited := 0

/-- **A particle of the strain `m`** at the place `x`: a sphere, and otherwise a founder that states
nothing. The places that are tried take 32 numbers, and it draws from those that follow. -/
noncomputable def particle (m : Fin model.names.strains) (x : ℝ³) (u : ℕ → unitInterval) :
    model.names.Cell :=
  model.foundedCell m .particle (model.particleRod m x) 0 fun k => u (32 + k)

/-- **What a cell sheds in a random event**, which is nothing where the event is of another sort or
no place is kept. The cell sheds from the shape that it has under its load. -/
noncomputable def shedBy (cell : model.names.Cell) (sort : model.names.Chance)
    (u : ℕ → unitInterval) : Option model.names.Cell :=
  match sort with
  | .shed m =>
    if ((model.strain cell.mark.strain).shedding m).isSome then
      (model.keptPlace cell.pressed ((model.strain m).radius : ℚ)
        ((model.strain cell.mark.strain).jitter = .xy) u).map fun x => model.particle m x u
    else none
  | _ => none

/-- What a cell sheds in an event in which it sheds. -/
theorem shedBy_shed (cell : model.names.Cell) (m : Fin model.names.strains)
    (u : ℕ → unitInterval) : model.shedBy cell (.shed m) u =
      if ((model.strain cell.mark.strain).shedding m).isSome then
        (model.keptPlace cell.pressed ((model.strain m).radius : ℚ)
          ((model.strain cell.mark.strain).jitter = .xy) u).map fun x => model.particle m x u
      else none :=
  rfl

/-- **What a random event leaves**, by its sort. A particle is named for the cell that sheds it. -/
noncomputable def chance (now : model.Posture) (i : now.alive) (sort : model.names.Chance)
    (u : ℕ → unitInterval) : model.State :=
  let struck := model.struck (now.cell i) sort u
  (model.shedBy (now.cell i) sort u).elim (now.toState.strike i struck) fun born =>
    now.toState.shed i struck
      (Name.shed i (Encodable.encode sort) ((now.cell i).chances sort)) born

/-- What a cell sheds is a particle at a place that is kept, of a strain of which it sheds any. -/
theorem exists_of_shedBy {cell born : model.names.Cell} {sort : model.names.Chance}
    {u : ℕ → unitInterval} (sheds : model.shedBy cell sort u = some born) :
    ∃ m x, sort = .shed m ∧ ((model.strain cell.mark.strain).shedding m).isSome ∧
      model.keptPlace cell.pressed ((model.strain m).radius : ℚ)
        ((model.strain cell.mark.strain).jitter = .xy) u = some x ∧
          born = model.particle m x u := by
  unfold shedBy at sheds
  split at sheds
  · next m =>
    split_ifs at sheds with states
    obtain ⟨x, kept, rfl⟩ := Option.map_eq_some_iff.mp sheds
    exact ⟨m, x, rfl, states, kept, rfl⟩
  · simp at sheds

/-- **A random event changes its cell**, and may add a particle that the cell sheds. -/
theorem chance_cases (now : model.Posture) (i : now.alive) (sort : model.names.Chance)
    (u : ℕ → unitInterval) :
    model.chance now i sort u = now.toState.strike i (model.struck (now.cell i) sort u) ∨
      ∃ m x, ((model.strain (now.cell i).mark.strain).shedding m).isSome ∧
        model.keptPlace (now.cell i).pressed ((model.strain m).radius : ℚ)
          ((model.strain (now.cell i).mark.strain).jitter = .xy) u = some x ∧
        model.chance now i sort u =
          now.toState.shed i (model.struck (now.cell i) sort u)
            (Name.shed i (Encodable.encode sort) ((now.cell i).chances sort))
            (model.particle m x u) := by
  unfold chance
  cases sheds : model.shedBy (now.cell i) sort u with
  | none => exact .inl rfl
  | some born =>
    obtain ⟨m, x, _, states, kept, rfl⟩ := model.exists_of_shedBy sheds
    exact .inr ⟨m, x, states, kept, rfl⟩

/-- A random event takes no time. -/
theorem chance_t (now : model.Posture) (i : now.alive) (sort : model.names.Chance)
    (u : ℕ → unitInterval) : (model.chance now i sort u).t = now.t := by
  rcases model.chance_cases now i sort u with eq | ⟨_, _, _, _, eq⟩ <;> rw [eq] <;> rfl

/-- It leaves the signals as they are. -/
theorem chance_c (now : model.Posture) (i : now.alive) (sort : model.names.Chance)
    (u : ℕ → unitInterval) : (model.chance now i sort u).c = now.c := by
  rcases model.chance_cases now i sort u with eq | ⟨_, _, _, _, eq⟩ <;> rw [eq] <;> rfl

/-- **The numbers drawn for a random event leave it on an edge** where the cell sheds, and a place
that is drawn for the particle is on one. -/
def IsChanceOnEdge (cell : model.names.Cell) (sort : model.names.Chance)
    (u : ℕ → unitInterval) : Prop :=
  match sort with
  | .shed m => model.IsShedOnEdge cell.pressed ((model.strain m).radius : ℚ)
      ((model.strain cell.mark.strain).jitter = .xy) u
  | _ => False

/-- **The events of a document**: divisions, deaths, changes of strain, and joints and links that
let go on their conditions, and reactions, tumbles, changes of strain on contact, the shedding of
matrix, and links that bind and let go at random. -/
noncomputable def events :
    Events model.device (Fin model.names.signals) (Fin model.names.species)
      model.names.Chance (Mark model.names) where
  Kind := model.Condition
  hazard := model.hazard
  margin := model.margin
  jump := model.jump
  chance := model.chance
  OnEdge now i cause u := match cause with
    | .inl _ => (model.strain (model.changed now i).mark.strain).OnEdge u (now.cell i)
    | .inr sort => model.IsChanceOnEdge (now.cell i) sort u
  hazard_nonneg := model.hazard_nonneg
  jump_eq now i u u' fresh stays := by
    unfold jump at stays ⊢
    dsimp only at stays ⊢
    split_ifs at stays ⊢ with leaves divides
    · rfl
    · simp only [State.divide, Finset.mem_insert, Finset.mem_erase, ne_eq, not_true_eq_false,
        false_and, or_false] at stays
      exact (stays.elim (fun same => fresh false (same ▸ i.2))
        fun same => fresh true (same ▸ i.2)).elim
    · rfl
  after_jump now i u fresh := by
    unfold jump
    dsimp only
    split_ifs
    · exact now.toState.isAfterEvent_remove i
    · exact now.toState.isAfterEvent_divide i _ _ _ _ fresh
    · exact now.toState.isAfterEvent_change i _
  after_chance now i sort u := by
    have struck := model.isStruck_struck (now.cell i) sort u
    rcases model.chance_cases now i sort u with eq | ⟨m, x, _, _, eq⟩ <;> rw [eq]
    exacts [now.toState.isAfterChance_strike i struck,
      now.toState.isAfterChance_shed i struck rfl rfl rfl]

/-! ### Diffusion among the cells -/

/-- **The kernel by which a cell fills the space around it**, a tent of one radius for all cells. -/
noncomputable def crowdKernel : Kernel model.device :=
  model.tentOf (fun _ => (model.degradationRadius : ℚ)) fun _ =>
    Rat.cast_pos.mpr model.degradationRadius.2

/-- **How fast a signal diffuses inside a cell** of a strain, over how fast it does in the
medium. -/
noncomputable def inside (s : Fin model.names.strains) : ℝ :=
  ((model.strain s).diffusionInside.1 : ℚ)

/-- **The share of its diffusivity that a signal keeps** at the place `x` among rods of the given
strains, each of which fills there a fraction of the space. -/
noncomputable def shareAmong {ι : Type} [Fintype ι] (rod : ι → Rod)
    (strain : ι → Fin model.names.strains) (x : ℝ³) : ℝ :=
  crowdedDiffusivity
    (∑ i, hindrance (model.inside (strain i)) *
      ((rod i).capsuleVolume * model.crowdKernel.w (rod i) x))
    (∑ i, (rod i).capsuleVolume * model.crowdKernel.w (rod i) x)

/-- A signal diffuses inside a cell, and no faster than in the medium. -/
theorem inside_mem (s : Fin model.names.strains) : model.inside s ∈ Set.Ioc 0 1 :=
  ⟨Rat.cast_pos.mpr (model.strain s).diffusionInside.2.1,
    by unfold inside; exact_mod_cast (model.strain s).diffusionInside.2.2⟩

/-- A cell fills no less than nothing. -/
theorem filled_nonneg (rod : Rod) (x : ℝ³) : 0 ≤ rod.capsuleVolume * model.crowdKernel.w rod x :=
  mul_nonneg rod.capsuleVolume_pos.le (model.crowdKernel.nonneg rod x)

/-- **However many cells there are, they leave a signal some of its diffusivity**: one share above
zero is below what it keeps among any cells, anywhere. -/
theorem exists_shareAmong_mem_Icc : ∃ least : ℝ, 0 < least ∧ ∀ {ι : Type} [Fintype ι]
    (rod : ι → Rod) (strain : ι → Fin model.names.strains) (x : ℝ³),
      model.shareAmong rod strain x ∈ Set.Icc least 1 := by
  obtain ⟨least, below, least_pos, least_le⟩ :=
    ((Filter.eventually_all.mpr fun s => Ioc_mem_nhdsGT (model.inside_mem s).1).and
      (Ioc_mem_nhdsGT (zero_lt_one (α := ℝ)))).exists
  refine ⟨least, least_pos, fun rod strain x => ?_⟩
  exact crowdedDiffusivity_mem_Icc _ ⟨least_pos.le, least_le⟩
    (fun i _ => ⟨(below (strain i)).2, (model.inside_mem _).2⟩)
      fun i _ => model.filled_nonneg (rod i) x

/-! ### The model -/

/-- **The rules of the cells** of a document. -/
noncomputable def rules :
    CellRules (Fin model.names.signals) (Fin model.names.species) model.names.Chance
      (Mark model.names) where
  growth reading := (model.strain reading.cell.mark.strain).growthRate reading
  swimming reading :=
    let strain := model.strain reading.cell.mark.strain
    strain.valueOf reading 0 strain.swimming
  expression reading gain s :=
    let strain := model.strain reading.cell.mark.strain
    strain.valueOf reading gain (strain.expression s)
  exchange reading gain k :=
    let strain := model.strain reading.cell.mark.strain
    strain.valueOf reading gain (strain.exchange k)
  degradation reading k :=
    let strain := model.strain reading.cell.mark.strain
    strain.valueOf reading 0 (strain.degradation k)

/-- **The coupled model that a document describes**, for the features that `Model.isCovered` asks
for. -/
noncomputable def coupled :
    CoupledModel model.device (Fin model.names.signals) (Fin model.names.species)
      model.names.Chance (Mark model.names) where
  rules := model.rules
  Fixed mark := model.holds mark = true
  contact := model.contacts.law model.presses_contacts Mark.who model.pulled
  drag := .crowded (model.environment.viscosity : ℚ) (model.environment.friction : ℚ) model.crowding
    (Rat.cast_pos.mpr model.environment.viscosity.2)
    (by exact_mod_cast model.environment.friction.2) model.crowding_nonneg
  flow := model.flowLaw
  dragKernel := model.dragKernel
  besideKernel := model.besideKernel
  exchangeKernel := model.exchangeKernel
  crowdKernel := model.crowdKernel
  f := model.loadResponse
  stiffness := (model.mechanics.axialStiffness : ℚ)
  D k := ((model.environment.media k).diffusion : ℚ)
  slowing rod mark := model.shareAmong rod fun i => (mark i).strain
  level k t := model.level k (model.statement t)
  feed := model.feed
  events := model.events
  stiffness_pos := Rat.cast_pos.mpr model.mechanics.axialStiffness.2
  D_pos k := Rat.cast_pos.mpr (model.environment.media k).diffusion.2
  slowing_pos rod mark x := by
    obtain ⟨least, least_pos, share_mem⟩ := model.exists_shareAmong_mem_Icc
    exact least_pos.trans_le (share_mem rod _ x).1
  slowing_le_one rod mark x := by
    obtain ⟨least, least_pos, share_mem⟩ := model.exists_shareAmong_mem_Icc
    exact (share_mem rod _ x).2
  level_nonneg k t := level_nonneg k (model.statement t)

/-- A model without mechanics has no contacts. -/
theorem contacts_eq_none (none : model.mechanics.enabled = false) : model.contacts = .none := by
  unfold contacts
  rw [none]
  rfl

/-- Where nothing pushes, nothing slows growth. -/
theorem response_eq_one (none : model.mechanics.enabled = false) (F : ℝ) :
    model.coupled.f F = 1 := by
  change model.loadResponse F = 1
  unfold loadResponse
  rw [none]
  rfl

end Model

end MicroSimulator
