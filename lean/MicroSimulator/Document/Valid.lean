module

public import Mathlib.Data.Rat.Floor /- ⌈⌉₊ -/
public import MicroSimulator.Document.Bound /- Bound, Expression.bound, isSoundCondition -/
public import MicroSimulator.Document.Resolved /- Model, Model.resolved -/

/-!
# Which documents are valid

`Model.validates` is the check that a document passes before it runs. It is a computation on the
document. The aim of the library is the theorem that every document that passes describes a
well-posed model, so the check asks for what the proof needs and for what a document can show.

A species that a rule holds at a value stands for that rule, so the check first writes these rules
out. `Model.isSettled` asks that this can be done, and the rest of the check is of the document that
results, `Model.resolved`.

It has two halves. `Model.isSound` holds the conditions that a model needs. `Model.isCovered` holds
the document to the features whose meaning and proof the library has, and it is there to be taken
away, feature by feature, until nothing is left of it.

## What a sound model needs

*Rates vary continuously.* `Expression.bound` gives up on a rule that does not.

*Nothing becomes negative.* The rate of a species is not negative where its level is zero. Nor is
the exchange of a signal, so that a cell takes up nothing where there is nothing. Growth is not
negative, nor is the rate at which biomass breaks a signal down.

*Conditions have boundaries.* A condition is built from comparisons of what varies continuously.

*Nothing runs away.* A species that makes itself at the rate `y²` reaches infinity in finite time,
and `Refused` proves it. Two species that each speed the other, `y' = y z` and `z' = y`, do so as
well. Say that a quantity *feeds* another whose production grows with it. Quantities that feed each
other, directly or through more, form a loop. Every monomial of the production of a quantity may
then have the quantities of its loop only to a total power of one. The rest of the monomial depends
on what is settled before the loop is, and a rate linear in the loop gives no more than exponential
growth.

The size of the colony is one of these quantities. It feeds every signal that a cell releases,
because twice the cells release twice as much. So a model whose cells release a signal and grow in
proportion to it, without a limit, is refused: with `B' = c B` and `c' = B` the colony is infinite
in finite time, although neither rate is more than linear for one cell. The place of a cell grows
with the colony too, so growth that rises with the place without a limit is refused, and so is a
cell that swims at the speed `x²`.

*Every push has a direction.* A round wall pushes a cell toward its middle, so it must be wider than
the cells that it holds.

Division produces a species too, where a daughter may inherit more of it than its parent held. Let a
cell grow at the rate `q`, and let its daughters hold three times the `q` of their parent. Each
generation is then shorter than the last by a fixed share, and infinitely many divisions fall in a
finite time. A line of cells divides as often as its growth allows, so such a species is counted as
produced at the rate of growth times its level, which is `q²` here and is refused.
-/

@[expose] public section

namespace MicroSimulator

open Document

namespace Document.Strain

variable {names : Vocabulary} (strain : Strain names)

/-- The radii of the founders of a strain, and its own. -/
def radii : List ℚ :=
  strain.radius :: strain.founders.map fun founder => (founder.radius.getD strain.radius : ℚ)

/-- No cell of the strain is thinner. -/
def leastRadius : ℚ :=
  strain.radii.foldl min strain.radius

/-- No cell of the strain is thicker. -/
def greatestRadius : ℚ :=
  strain.radii.foldl max strain.radius

/-- What founders draw for a property: a stated value, the strain's distribution, or zero. -/
def founderProperty (founder : Founder names) (p : Fin names.properties) : Distribution :=
  match founder.properties p with
  | some value => { spread := .constant value }
  | none => (strain.initialProperties p).getD { spread := .constant 0 }

/-- What founders draw for a species: a stated level, the strain's distribution, or zero. -/
def founderSpecies (founder : Founder names) (s : Fin names.species) : Distribution :=
  match founder.species s with
  | some level => { spread := .constant level }
  | none => (strain.initialSpecies s).getD { spread := .constant 0 }

/-- What no cell of the strain has less of, for a property. It is not above zero, so a count that a
division deals out is not below it. -/
def leastProperty (p : Fin names.properties) : Option ℚ :=
  (strain.founders.map fun founder => (strain.founderProperty founder p).least).foldl
    (fun a b => a.bind fun a => b.map (min a)) (some 0)

/-- What no founder of the strain has more of. -/
def greatestFounder (p : Fin names.properties) : Option ℚ :=
  (strain.founders.map fun founder => (strain.founderProperty founder p).greatest).foldl
    (fun a b => a.bind fun a => b.map (max a)) (some 0)

/-- What the counts of a group come to in no founder of the strain. -/
def greatestCount (group : List (Fin names.properties)) : Option ℕ :=
  group.foldr (fun p sum => sum.bind fun sum =>
    (strain.greatestFounder p).map fun most => ⌈most⌉₊ + sum) (some 0)

/-- **What no cell of the strain has more of.** A daughter may get all copies of a group in one
kind, and a founder's molecules are rounded to a whole number. -/
def greatestProperty (p : Fin names.properties) : Option ℚ :=
  match strain.partitions.find? (p ∈ ·) with
  | some group => (strain.greatestCount group).map (↑)
  | none => if p ∈ strain.shares then (strain.greatestFounder p).map fun most => (⌈most⌉₊ : ℚ)
    else strain.greatestFounder p

/-! ### What is known of a cell -/

/-- Quantities of a document. -/
abbrev _root_.MicroSimulator.Vocabulary.Quantity (names : Vocabulary) :=
  Document.Quantity (Fin names.signals) (Fin names.species)

/-- A level, which is not negative and may be arbitrarily large, unless it is `absent`. -/
def level (absent : Option names.Quantity) (v : names.Quantity) :
    Bound (Fin names.signals) (Fin names.species) :=
  if absent = some v then .constant 0 else ⟨some 0, none, [.of v], [], [.of v]⟩

/-- What is known of a volume or a surface, which is above `least` and at most linear in the length
at rest. It is linear in that length where no load presses the cell shorter. -/
def extent (pressed : Bool) (least : ℚ) : Bound (Fin names.signals) (Fin names.species) :=
  ⟨some least, none, [0, .of .length], [], if pressed then [] else [.of .length]⟩

/-- **What is known of a cell** of the strain, where the level `absent` is zero and the bound of its
growth is `growth`. The volume and the surface of a rod of radius `r` are more than `6 r³` and
`12 r²`. The length at which a cell divides is known where its draws have bounds.

Where cells are `pressed`, a load may leave a cell any part of its length at rest, and that is the
length it reads. Its volume is that of its rod at rest. -/
def known (pressed : Bool) (absent : Option names.Quantity)
    (growth : Option (Bound (Fin names.signals) (Fin names.species))) :
    Known (Fin names.signals) (Fin names.species) (Fin names.properties) where
  signal k := level absent (.signal k)
  species s := level absent (.species s)
  property p := { Bound.ofSteady with
    least := strain.leastProperty p, greatest := strain.greatestProperty p }
  cell
    | .x | .y | .z => some .reach
    | .divisionLength => if strain.divisionLength.all fun length =>
        length.least.isSome && length.greatest.isSome then some .reach else none
    | .length => some ((level none .length).under pressed)
    | .radius => some
      ⟨some strain.leastRadius, some strain.greatestRadius, [0], [], []⟩
    | .volume => some (extent false (6 * strain.leastRadius ^ 3))
    | .surfaceArea => some (extent pressed (12 * strain.leastRadius ^ 2))
    | .strain => some ⟨some 0, some names.strains, [0], [], []⟩
    | .growthRate => growth
    | .volumeChangeRate | .anchor _ => none

/-- **The bound of a rule**, which may read the rate of growth and not the rate at which the cell
gains biomass. A strain without growth has the rate zero. -/
def growthBound (pressed : Bool) (absent : Option names.Quantity) :
    Option (Bound (Fin names.signals) (Fin names.species)) :=
  strain.growth.elim (some (.constant 0)) fun rule => rule.bound (strain.known pressed absent none)

/-- What a rule can read. -/
def rules (pressed : Bool) (absent : Option names.Quantity) :
    Known (Fin names.signals) (Fin names.species) (Fin names.properties) :=
  strain.known pressed absent (strain.growthBound pressed absent)

/-- What a rate can read: also the rate at which the cell gains biomass, which a load may
lessen. -/
def rates (pressed : Bool) (absent : Option names.Quantity) :
    Known (Fin names.signals) (Fin names.species) (Fin names.properties) :=
  { strain.rules pressed absent with
    cell := fun
      | .volumeChangeRate => (strain.growthBound pressed absent).map fun growth =>
        (growth.mul (extent false (6 * strain.leastRadius ^ 3)).tidy).tidy.under pressed
      | terminal => (strain.rules pressed absent).cell terminal }

/-! ### The conditions on one strain -/

/-- Whatever a rule states, its bound meets a condition. -/
def meets (rule : Option (Rule names))
    (known : Known (Fin names.signals) (Fin names.species) (Fin names.properties))
    (condition : Bound (Fin names.signals) (Fin names.species) → Bool) : Bool :=
  rule.all fun rule => (rule.bound known).any condition

/-- **A rate keeps a level from becoming negative**: it has a bound, and is not negative where the
level is zero. -/
def keepsNonneg (pressed : Bool) (rule : Option (Rule names)) (v : names.Quantity) : Bool :=
  meets rule (strain.rates pressed none) (fun _ => true) &&
    meets rule (strain.rates pressed (some v)) Bound.isNonneg

/-- A distribution has no negative draw. -/
def hasNonneg (distribution : Option Distribution) : Bool :=
  distribution.all fun distribution => distribution.least.any (0 ≤ ·)

/-- **A sound strain**: its rates vary continuously and make nothing negative, its conditions have
boundaries, what it draws can be used, its cells swim at a speed and tumble at a rate that vary
continuously, and no property is dealt out twice at division. -/
def isSound (pressed : Bool) : Bool :=
  (strain.growthBound pressed none).any Bound.isNonneg &&
  decide (∀ s, strain.keepsNonneg pressed (strain.expression s) (.species s)) &&
  decide (∀ k, strain.keepsNonneg pressed (strain.exchange k) (.signal k)) &&
  decide (∀ k, meets (strain.degradation k) (strain.rules pressed none) Bound.isNonneg) &&
  [strain.divisionCondition, strain.death].all
    (·.all fun condition => condition.isSoundCondition (strain.rules pressed none)) &&
  decide (∀ s, hasNonneg (strain.initialSpecies s) && hasNonneg (strain.inheritance s)) &&
  strain.divisionFraction.all (fun share =>
    share.least.any (0 < ·) && share.greatest.any (· < 1)) &&
  [strain.swimming, strain.tumbling].all
    (meets · (strain.rules pressed none) fun _ => true) &&
  decide (strain.partitions.flatten ++ strain.shares).Nodup

/-- **What the check says of a strain**, one fact for each condition. -/
structure Facts (pressed : Bool) (strain : Strain names) : Prop where
  /-- growth varies continuously and is not negative -/
  growth : (strain.growthBound pressed none).any Bound.isNonneg
  /-- expression makes no level negative -/
  expression : ∀ s, strain.keepsNonneg pressed (strain.expression s) (.species s)
  /-- exchange makes no concentration negative -/
  exchange : ∀ k, strain.keepsNonneg pressed (strain.exchange k) (.signal k)
  /-- degradation varies continuously and is not negative -/
  degradation : ∀ k, meets (strain.degradation k) (strain.rules pressed none) Bound.isNonneg
  /-- the condition of division has a boundary -/
  divisionCondition : strain.divisionCondition.all fun condition =>
    condition.isSoundCondition (strain.rules pressed none)
  /-- the condition of death has a boundary -/
  death : strain.death.all fun condition =>
    condition.isSoundCondition (strain.rules pressed none)
  /-- no founder draws a negative level -/
  initialSpecies : ∀ s, hasNonneg (strain.initialSpecies s)
  /-- the speed at which a cell swims varies continuously -/
  swimming : meets strain.swimming (strain.rules pressed none) fun _ => true
  /-- the rate at which a cell tumbles varies continuously -/
  tumbling : meets strain.tumbling (strain.rules pressed none) fun _ => true
  /-- no property is dealt out twice -/
  nodup : (strain.partitions.flatten ++ strain.shares).Nodup

variable {strain} in
/-- **A sound strain meets every condition.** -/
theorem facts {pressed : Bool} (sound : strain.isSound pressed) : Facts pressed strain := by
  simp only [isSound, Bool.and_eq_true, List.all_cons, List.all_nil, decide_eq_true_eq] at sound
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨growth, expression⟩, exchange⟩, degradation⟩, conditions⟩, species⟩, _⟩, motility⟩,
    nodup⟩ := sound
  exact ⟨growth, expression, exchange, degradation, conditions.1, conditions.2.1,
    fun s => (species s).1, motility.1, motility.2.1, nodup⟩

end Document.Strain

namespace Model

variable (model : Model)

/-! ### Nothing runs away -/

/-- What bounds the positive part of a rate. -/
def rise (strain : Fin model.names.strains) (rule : Option (Rule model.names)) :
    List (Monomial (Fin model.names.signals) (Fin model.names.species)) :=
  (rule.bind (·.bound ((model.strain strain).rates model.mechanics.enabled none))).elim []
    Bound.rise

/-- What bounds the negative part of a rate. -/
def fall (strain : Fin model.names.strains) (rule : Option (Rule model.names)) :
    List (Monomial (Fin model.names.signals) (Fin model.names.species)) :=
  (rule.bind (·.bound ((model.strain strain).rates model.mechanics.enabled none))).elim []
    Bound.fall

/-- Some daughter may have more of a species than its parent had. -/
def multiplies (strain : Fin model.names.strains) (s : Fin model.names.species) : Bool :=
  ((model.strain strain).inheritance s).any fun factor => !factor.greatest.any (· ≤ 1)

/-- **What the production of a quantity grows with.** A cell gives a signal what its rule states,
and the colony gives as many times that as it has cells. A species is produced by its rule, and by
division where daughters may have more of it than their parent. A line of cells divides as often as
its growth allows, so division produces the species at the rate of growth times its level. A colony
spreads as it grows. Where its cells push, it also spreads by at most a multiple of one more than
its reach, and where they swim, by the speed at which they do, forward or backward. -/
def production : model.names.Quantity →
    List (Monomial (Fin model.names.signals) (Fin model.names.species))
  | .signal k => (List.finRange _).flatMap fun strain =>
    (model.rise strain ((model.strain strain).exchange k)).map (· + .of .colony)
  | .species s => (List.finRange _).flatMap fun strain =>
    model.rise strain ((model.strain strain).expression s) ++
      if model.multiplies strain s then
        (model.rise strain (model.strain strain).growth).map (· + .of (.species s))
      else []
  | .length => (List.finRange _).flatMap fun strain =>
    (model.rise strain (model.strain strain).growth).map (· + .of .length)
  | .colony => ((List.finRange _).flatMap fun strain =>
    (model.rise strain (model.strain strain).growth).map (· + .of .colony)) ++
      if model.mechanics.enabled then [0, .of .colony] ++ (List.finRange _).flatMap fun strain =>
        model.rise strain (model.strain strain).swimming ++
          model.fall strain (model.strain strain).swimming
      else []

/-- What feeds a quantity directly. -/
def feeders (v : model.names.Quantity) : Finset model.names.Quantity :=
  {w | ∃ t ∈ model.production v, t w ≠ 0}

/-- **What feeds a quantity**, directly or through others. -/
def sources (v : model.names.Quantity) : Finset model.names.Quantity :=
  (fun found => found ∪ found.biUnion model.feeders)^[Fintype.card model.names.Quantity]
    (model.feeders v)

/-- **The loop of a quantity**: itself, and what feeds it and is fed by it. -/
def loop (v : model.names.Quantity) : Finset model.names.Quantity :=
  {w | w = v ∨ w ∈ model.sources v ∧ v ∈ model.sources w}

/-- **Nothing runs away**: every production is at most linear in the quantities of its loop. -/
def isTame : Bool :=
  decide (∀ v, ∀ t ∈ model.production v, ∑ w ∈ model.loop v, t w ≤ 1)

/-! ### What fits -/

/-- **The walls that a device lists.** -/
def _root_.MicroSimulator.Document.Shape.walls {names : Vocabulary} : Shape names → List Wall
  | .chamber walls _ _ _ => walls
  | _ => []

/-- The radius of a round wall that holds cells. -/
def _root_.MicroSimulator.Document.Wall.bore : Wall → Option Positive
  | .sphere _ radius true | .cylinder _ radius _ true => some radius
  | _ => none

/-- **Every round wall that holds cells is wider than the thickest of them.** The push of such a
wall is toward its middle, which is no direction for a cell that is there. -/
def fits : Bool :=
  !model.mechanics.enabled || model.environment.device.walls.all fun wall =>
    wall.bore.all fun W => decide (∀ s, (model.strain s).greatestRadius < W)

/-! ### What flows -/

/-- **The times of a schedule rise.** -/
def _root_.MicroSimulator.Document.Schedule.isOrdered (schedule : Schedule) : Bool :=
  decide (schedule.changes.Pairwise fun now next => now.1 < next.1)

/-- **No value of a schedule is negative.** -/
def _root_.MicroSimulator.Document.Schedule.isNonneg (schedule : Schedule) : Bool :=
  0 ≤ schedule.initial && schedule.changes.all fun change => 0 ≤ change.2

/-- **The ports that a device lists.** -/
def _root_.MicroSimulator.Document.Shape.ports {names : Vocabulary} :
    Shape names → List (Port names)
  | .chamber _ _ _ ports | .layout _ _ _ ports _ => ports
  | _ => []

/-- **Open sides lie across one axis**, each with one port, and one of them holds a pressure. Ports
on sides that meet at an edge would drive an infinite flux around it where their pressures differ,
and where all state a speed, the fluid may have nowhere to go. -/
def isStraight : Bool :=
  let ports := model.environment.device.ports
  (ports.map (·.side)).Nodup &&
  ports.all (fun port => port.side.axis ≠ 2 &&
    ports.all fun other => port.side.axis = other.side.axis) &&
  (ports.isEmpty || ports.any (!·.statesSpeed)) &&
  ports.all (·.value.isOrdered) &&
  decide (∀ k, (model.environment.media k).inlet.isOrdered) &&
  decide (∀ k, (model.environment.media k).inlet.isNonneg)

/-! ### What a model needs -/

/-- **Sound models.** The conditions that a model needs to be well posed. -/
def isSound : Bool :=
  decide (∀ s, (model.strain s).isSound model.mechanics.enabled) &&
    model.isTame && model.fits && model.isStraight

/-! ### What is covered -/

/-- A strain uses only what is covered: growth, chemistry, runs and tumbles, division, and
death. -/
def coversStrain (strain : Strain model.names) : Bool :=
  strain.reactions.isEmpty && !strain.anchors &&
  decide (∀ s, (strain.cohesion s).isNone) && strain.jointStrength = 0 &&
  strain.diffusionInside.1 = 1 && decide (∀ s, (strain.shedding s).isNone) &&
  strain.transitions.isEmpty

/-- A device is covered: a floor, or a chamber whose walls do not hold signals. A model with signals
or ports has a region for them, and a port of a chamber opens its whole side. -/
def coversDevice : Bool :=
  match model.environment.device with
  | .substrate => model.names.signals = 0
  | .chamber _ lattice wallsBlockSignals ports =>
    (lattice.isSome || (model.names.signals = 0 && ports.isEmpty)) && !wallsBlockSignals &&
      ports.all fun port => port.span.isNone && port.reservoir.isNone
  | .layout .. | .dish .. => false

/-- **Covered models**: those whose every feature has a meaning in the library. Their cells grow,
swim, tumble, push on each other and on walls, exchange signals, divide, and die. They do not stick
to anything. Fluid may flow through their chamber, and does not feel them. -/
def isCovered : Bool :=
  decide (∀ s, model.coversStrain (model.strain s)) && model.coversDevice &&
  !model.flowFeedback.enabled &&
  model.environment.reservoirs.isEmpty && model.environment.adhesion.strength = 0

/-! ### The check -/

/-- **Every assigned species has a value**, and it varies continuously with what a cell reads. -/
def isSettled : Bool :=
  decide (∀ s, (model.strain s).isSettled ∧ ∀ v, Strain.meets ((model.strain s).assigned v)
    ((model.resolved.strain s).rules model.mechanics.enabled none) fun _ => true)

/-- **The check of a document.** Its assigned species have values, and the document in which these
are written out is sound and covered. -/
def validates : Bool :=
  model.isSettled && model.resolved.isCovered && model.resolved.isSound

end Model

end MicroSimulator
