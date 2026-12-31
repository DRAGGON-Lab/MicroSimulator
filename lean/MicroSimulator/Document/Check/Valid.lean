module

public import Mathlib.Data.Rat.Floor /- ⌈⌉₊ -/
public import MicroSimulator.Document.Check.Bound /- Bound, Expression.bound, isSoundCondition -/
public import MicroSimulator.Document.Check.Facing /- Shape.facesOneWay -/
public import MicroSimulator.Document.Check.Loops /- Model.unwinds -/
public import MicroSimulator.Document.Check.Passage /- Shape.hasWays, Shape.hasDepth -/
public import MicroSimulator.Document.Check.Supply /- isSupplied -/
public import MicroSimulator.Document.Format.Resolved /- Model, Model.resolved -/

/-!
# Which documents are valid

`Model.validates` is the check that a document passes before it runs. It is a computation on the
document. The aim of the library is the theorem that every document that passes describes a
well-posed model, so the check asks for what the proof needs and for what a document can show.

A species that a rule holds at a value stands for that rule, so the check first writes these rules
out. `Model.isSettled` asks that this can be done. It also writes a layout out as the
chamber that it draws, if `Shape.isDrawn` says that it can be built. The rest of the check is of the
document that results, `Model.resolved`.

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

The biomass of the colony is one of these quantities. It feeds every signal that a cell releases,
because twice the cells release twice as much. So a model whose cells release a signal and grow in
proportion to it, without a limit, is refused: with `B' = c B` and `c' = B` the colony is infinite
in finite time, although neither rate is more than linear for one cell. How far the colony reaches
is another, and it rises with the biomass. So growth that rises with the place of a cell without a
limit is refused, and so is a cell that swims at the speed `x²`.

Growth in proportion to the length of a cell is refused in the same way, unless every cell divides
in time, `Model.dividesInTime`: then no cell gets longer than some number. The check looks at the
document in which growth takes no cell for longer than that, `Model.bounded`.

*Changes of strain take time.* Two strains whose conditions each lead to the other could change
forever at one instant. So conditions may form a loop only if two of them cannot hold together, by
a level that one puts above a number and the other below a lesser one, as `Loops` says. Changes that
neighbors bring may form a loop, since they happen at random and at a bounded rate, so that only so
many fall in any time. A strain also receives the
cells of others, so its rules are checked over a `Range` that holds its founders and every cell that
may come to be one of it. The check asks whether daughters may multiply a species of the whole line,
since a line may do so in one strain and grow on it in the next.

*No reservoir is overdrawn.* `Supply` compares what the ports draw with what the feed replaces.

*Every part has what it acts through.* Signals and ports need a lattice. Links, joints, and a flow
that answers the cells need the forces that mechanics gives.

*Every push has a direction.* A round wall pushes a cell toward its middle, so it must be wider than
the cells that it holds.

Division produces a species too, where a daughter may inherit more of it than its parent held. Let a
cell grow at the rate `q`, and let its daughters hold three times the `q` of their parent. Each
generation is then shorter than the last by a fixed share, and infinitely many divisions fall in a
finite time. A line of cells divides as often as its growth allows, so such a species is counted as
produced at the rate of growth times its level, which is `q²` here and is refused.

Counts of molecules are such quantities too. Reactions happen one at a time, but a reaction whose
rate is the square of the count that it raises still adds infinitely many molecules in finite time.
Reactions that turn molecules into each other raise one count and lower another, and nothing runs
away by them. So what is held to the rule is the size of a `pool`, all counts that reactions or
divisions exchange, and a reaction feeds it only if it leaves the pool larger.

Cells may grow in proportion to a count, as those do that carry a gene in many copies. Then a line
of cells divides about as often as a reaction adds to the count, and the number of lines doubles
with every few reactions. It takes ever longer odds for so many reactions to fall in a given time,
and these win over the number of lines as long as the reactions follow each other at a bounded rate.
So what divisions feed on is growth without the count, and whatever adds to the count. Growth in
proportion to the square of a count can run away, and the count itself is then taken to feed them.

A count may in turn be made in proportion to another, as proteins are from messages. Twice the
messages then make proteins twice as fast, but the messages themselves still come at a bounded
rate, and it takes longer odds for many of them than the lines that they allow can make up for. So
where the counts come in an order, `Model.inOrder`, in which each is made at most in proportion to
earlier ones, divisions feed on what makes any of them, without the counts. A count that makes more
of itself comes in no such order.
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

/-- **The founders of a strain**, and the particle that another strain may shed. -/
def founds : List (Founder names) :=
  .particle :: strain.founders

/-- What no founder of the strain has less of, for a property, or zero. -/
def leastFounder (p : Fin names.properties) : Option ℚ :=
  (strain.founds.map fun founder => (strain.founderProperty founder p).least).foldl
    (fun a b => a.bind fun a => b.map (min a)) (some 0)

/-- What no founder of the strain has more of, for a property, or zero. -/
def greatestFounder (p : Fin names.properties) : Option ℚ :=
  (strain.founds.map fun founder => (strain.founderProperty founder p).greatest).foldl
    (fun a b => a.bind fun a => b.map (max a)) (some 0)

/-- What no founder of the strain has more of, where nothing is known of a property that is
`counted`. -/
def mostFounded (counted : Fin names.properties → Bool) (p : Fin names.properties) : Option ℚ :=
  if counted p then none else strain.greatestFounder p

/-- What the counts of a group come to at most, for cells with at most `most` of each kind. -/
def greatestCount (most : Fin names.properties → Option ℚ) (group : List (Fin names.properties)) :
    Option ℕ :=
  group.foldr (fun p sum => sum.bind fun sum => (most p).map fun most => ⌈most⌉₊ + sum) (some 0)

/-- **What no descendant has more of**, in a line of the strain whose first cell has at most `most`
of each kind. A daughter may get all copies of a group in one kind, and molecules are rounded to a
whole number. -/
def greatestDealt (most : Fin names.properties → Option ℚ) (p : Fin names.properties) : Option ℚ :=
  match strain.partitions.find? (p ∈ ·) with
  | some group => (greatestCount most group).map (↑)
  | none => if p ∈ strain.shares then (most p).map fun most => (⌈most⌉₊ : ℚ) else most p

/-- **The lengths drawn for the strain have bounds.** -/
def holdsLength : Bool :=
  strain.divisionLength.all fun length => length.least.isSome && length.greatest.isSome

/-- **Every cell of the strain divides in time**: at a drawn length, whose draws have bounds. -/
def dividesInTime : Bool :=
  strain.divisionLength.isSome && strain.holdsLength

/-- **The strain is idle**: its cells do not grow, divide, or become cells of another strain. -/
def isIdle : Bool :=
  strain.growth.isNone && strain.transitions.isEmpty && strain.divisionLength.isNone &&
    strain.divisionCondition.isNone

end Document.Strain

/-! ### The range of a strain -/

/-- The one number is known to be at most the other, which is none where no number bounds it. -/
def isAtMost (a b : Option ℚ) : Bool :=
  b.all fun b => a.any (· ≤ b)

/-- The one number is known to be at least the other, which is none where no number bounds it. -/
def isAtLeast (a b : Option ℚ) : Bool :=
  b.all fun b => a.any (b ≤ ·)

/-- **What is known of all cells of a strain**, whichever strain their line began in. -/
structure Document.Range (names : Vocabulary) where
  /-- a load may make cells shorter -/
  pressed : Bool
  /-- no cell is thinner -/
  leastRadius : ℚ
  /-- no cell is thicker -/
  greatestRadius : ℚ
  /-- no cell has less of a property -/
  leastProperty : Fin names.properties → Option ℚ
  /-- no cell has more of a property when it first is of the strain -/
  most : Fin names.properties → Option ℚ
  /-- no cell has more of a property -/
  greatestProperty : Fin names.properties → Option ℚ
  /-- the lengths at which the cells divide have bounds -/
  holdsLength : Bool
  /-- a cell has a radius -/
  leastRadius_pos : 0 < leastRadius
  /-- counts may fall to zero -/
  leastProperty_nonpos : ∀ p low, leastProperty p = some low → low ≤ 0

/-- **The cells of the one range are in the other** as they first come to it. -/
def Document.Range.within {names : Vocabulary} (range other : Range names) : Bool :=
  other.leastRadius ≤ range.leastRadius && range.greatestRadius ≤ other.greatestRadius &&
  decide (∀ p, isAtLeast (range.leastProperty p) (other.leastProperty p)) &&
  decide (∀ p, isAtMost (range.most p) (other.most p)) &&
  (!other.holdsLength || range.holdsLength)

namespace Document.Strain

variable {names : Vocabulary} (strain : Strain names)

/-- A list of positive numbers has a positive least. -/
theorem foldl_min_pos (list : List ℚ) (pos : ∀ a ∈ list, 0 < a) {b : ℚ} (b_pos : 0 < b) :
    0 < list.foldl min b := by
  induction list generalizing b with
  | nil => exact b_pos
  | cons a list step =>
    exact step (fun c c_mem => pos c (List.mem_cons_of_mem _ c_mem))
      (lt_min b_pos (pos a List.mem_cons_self))

/-- A list of numbers has no greater least than what it starts with. -/
theorem foldl_least_nonpos (list : List (Option ℚ)) {a : Option ℚ} {low : ℚ}
    (nonpos : ∀ v, a = some v → v ≤ 0)
    (least : list.foldl (fun a b => a.bind fun a => b.map (min a)) a = some low) : low ≤ 0 := by
  induction list generalizing a with
  | nil => exact nonpos low least
  | cons c list step =>
    refine step (fun v v_eq => ?_) least
    rcases a with _ | a
    · simp at v_eq
    rcases c with _ | c
    · simp at v_eq
    have eq : min a c = v := Option.some.inj v_eq
    exact (eq.symm.trans_le (min_le_left _ _)).trans (nonpos a rfl)

/-- **The range of the founders** of a strain and of all that descend from them within it. There is
no greatest value of a property that is `counted`, one that a reaction of some strain changes. -/
def founded (pressed : Bool) (counted : Fin names.properties → Bool) : Range names where
  pressed := pressed
  leastRadius := strain.leastRadius
  greatestRadius := strain.greatestRadius
  leastProperty := strain.leastFounder
  most := strain.mostFounded counted
  greatestProperty := strain.greatestDealt (strain.mostFounded counted)
  holdsLength := strain.holdsLength
  leastRadius_pos := foldl_min_pos _ (fun a a_mem => by
    rcases List.mem_cons.mp a_mem with rfl | a_mem
    · exact strain.radius.2
    · obtain ⟨founder, _, rfl⟩ := List.mem_map.mp a_mem
      exact (founder.radius.getD strain.radius).2) strain.radius.2
  leastProperty_nonpos _ _ := foldl_least_nonpos _ (by simp)

/-- **A range with more cells in it**: those that come from another strain, with the range
`other`. -/
def joined (range other : Range names) : Range names :=
  let most (p : Fin names.properties) : Option ℚ :=
    (range.most p).bind fun a => (other.greatestProperty p).map (max a)
  { pressed := range.pressed
    leastRadius := min range.leastRadius other.leastRadius
    greatestRadius := max range.greatestRadius other.greatestRadius
    leastProperty := fun p =>
      (range.leastProperty p).bind fun a => (other.leastProperty p).map (min a)
    most := most
    greatestProperty := strain.greatestDealt most
    holdsLength := range.holdsLength && other.holdsLength
    leastRadius_pos := lt_min range.leastRadius_pos other.leastRadius_pos
    leastProperty_nonpos := fun p low low_eq => by
      obtain ⟨a, a_eq, rest⟩ := Option.bind_eq_some_iff.mp low_eq
      obtain ⟨b, _, rfl⟩ := Option.map_eq_some_iff.mp rest
      exact (min_le_left _ _).trans (range.leastProperty_nonpos p a a_eq) }

/-! ### What is known of a cell -/

/-- Quantities of a document. -/
abbrev _root_.MicroSimulator.Vocabulary.Quantity (names : Vocabulary) :=
  Document.Quantity (Fin names.signals) (Fin names.species) (Fin names.properties)

/-- The monomials of these quantities. -/
abbrev _root_.MicroSimulator.Vocabulary.Monomial (names : Vocabulary) :=
  MicroSimulator.Monomial (Fin names.signals) (Fin names.species) (Fin names.properties)

/-- What is known of a number that a document computes from them. -/
abbrev _root_.MicroSimulator.Vocabulary.Bound (names : Vocabulary) :=
  MicroSimulator.Bound (Fin names.signals) (Fin names.species) (Fin names.properties)

/-- What is known of all that its rules read. -/
abbrev _root_.MicroSimulator.Vocabulary.Known (names : Vocabulary) :=
  MicroSimulator.Known (Fin names.signals) (Fin names.species) (Fin names.properties)

/-- A level, which is not negative and may be arbitrarily large, unless it is `absent`. -/
def level (absent : Option names.Quantity) (v : names.Quantity) : names.Bound :=
  if absent = some v then .constant 0 else ⟨some 0, none, [.of v], [], [.of v]⟩

/-- **What is known of a property**: its range, and that it is no larger than its size, which may
be arbitrarily large where reactions change it. -/
def property (range : Range names) (p : Fin names.properties) : names.Bound :=
  ⟨range.leastProperty p, range.greatestProperty p, [.of (.count p)], [.of (.count p)],
    if (range.leastProperty p).any (0 ≤ ·) then [.of (.count p)] else []⟩

/-- What is known of a volume or a surface, which is above `least` and at most linear in the length
at rest. It is linear in that length where no load presses the cell shorter. -/
def extent (pressed : Bool) (least : ℚ) : names.Bound :=
  ⟨some least, none, [0, .of .length], [], if pressed then [] else [.of .length]⟩

/-- **What is known of a cell** of the strain, where the level `absent` is zero and the bound of its
growth is `growth`. The volume and the surface of a rod of radius `r` are more than `6 r³` and
`12 r²`. The length at which a cell divides is known where its draws have bounds.

Where cells are pressed, a load may leave a cell any part of its length at rest, and that is the
length it reads. Its volume is that of its rod at rest. -/
def _root_.MicroSimulator.Document.Range.known (range : Range names)
    (absent : Option names.Quantity)
    (growth : Option names.Bound) : names.Known where
  signal k := level absent (.signal k)
  species s := level absent (.species s)
  property p := property range p
  cell
    | .x | .y | .z | .anchor _ => some .reach
    | .divisionLength => if range.holdsLength then some .reach else none
    | .length => some ((level none .length).under range.pressed)
    | .radius => some
      ⟨some range.leastRadius, some range.greatestRadius, [0], [], []⟩
    | .volume => some (extent false (6 * range.leastRadius ^ 3))
    | .surfaceArea => some (extent range.pressed (12 * range.leastRadius ^ 2))
    | .strain => some ⟨some 0, some names.strains, [0], [], []⟩
    | .growthRate => growth
    | .volumeChangeRate => none

/-- **What is known of what growth reads.** Where the strain has a cap, the length and the surface
that growth sees have a bound, although the check does not say which. -/
def growthKnown (range : Range names) (absent : Option names.Quantity) : names.Known :=
  let known := range.known absent none
  if strain.lengthCap.isSome then
    { known with
      cell := fun
        | .length => some ⟨some 0, none, [0], [], []⟩
        | .surfaceArea => some ⟨some (12 * range.leastRadius ^ 2), none, [0], [], []⟩
        | terminal => known.cell terminal }
  else known

/-- **The bound of the rate of growth.** Its rule reads neither that rate nor the rate at which the
cell gains biomass. A strain without growth has the rate zero. -/
def growthBound (range : Range names) (absent : Option names.Quantity) : Option names.Bound :=
  strain.growth.elim (some (.constant 0)) fun rule => rule.bound (strain.growthKnown range absent)

/-- What a rule can read. -/
def rules (range : Range names) (absent : Option names.Quantity) : names.Known :=
  range.known absent (strain.growthBound range absent)

/-- What a rate can read: also the rate at which the cell gains biomass, which a load may
lessen. -/
def rates (range : Range names) (absent : Option names.Quantity) : names.Known :=
  { strain.rules range absent with
    cell := fun
      | .volumeChangeRate => (strain.growthBound range absent).map fun growth =>
        (growth.mul (extent false (6 * range.leastRadius ^ 3)).tidy).tidy.under range.pressed
      | terminal => (strain.rules range absent).cell terminal }

/-! ### The conditions on one strain -/

/-- Whatever a rule states, its bound meets a condition. -/
def meets (rule : Option (Rule names))
    (known : names.Known)
    (condition : names.Bound → Bool) : Bool :=
  rule.all fun rule => (rule.bound known).any condition

/-- **A rate keeps a level from becoming negative**: it has a bound, and is not negative where the
level is zero. -/
def keepsNonneg (range : Range names) (rule : Option (Rule names)) (v : names.Quantity) : Bool :=
  meets rule (strain.rates range none) (fun _ => true) &&
    meets rule (strain.rates range (some v)) Bound.isNonneg

/-- A distribution has no negative draw. -/
def hasNonneg (distribution : Option Distribution) : Bool :=
  distribution.all fun distribution => distribution.least.any (0 ≤ ·)

/-- **A sound strain**: its rates vary continuously and make nothing negative, its conditions have
boundaries, what it draws can be used, its cells swim at a speed and tumble and shed at rates that
vary continuously, and no property is dealt out twice at division. -/
def isSound (range : Range names) : Bool :=
  (strain.growthBound range none).any Bound.isNonneg &&
  decide (∀ s, strain.keepsNonneg range (strain.expression s) (.species s)) &&
  decide (∀ k, strain.keepsNonneg range (strain.exchange k) (.signal k)) &&
  decide (∀ k, meets (strain.degradation k) (strain.rules range none) Bound.isNonneg) &&
  ([strain.divisionCondition, strain.death] ++
    (List.range strain.transitions.length).map strain.changeCondition).all
    (·.all fun condition => condition.isSoundCondition (strain.rules range none)) &&
  decide (∀ s, hasNonneg (strain.initialSpecies s) && hasNonneg (strain.inheritance s)) &&
  strain.divisionFraction.all (fun share =>
    share.least.any (0 < ·) && share.greatest.any (· < 1)) &&
  [strain.swimming, strain.tumbling].all
    (meets · (strain.rules range none) fun _ => true) &&
  decide (∀ j, (strain.reactions j).all fun reaction =>
    meets (some reaction.propensity) (strain.rules range none) fun _ => true) &&
  decide (∀ m, meets (strain.shedding m) (strain.rules range none) fun _ => true) &&
  decide (strain.partitions.flatten ++ strain.shares).Nodup

/-- **What the check says of a strain**, one fact for each condition. -/
structure Facts (range : Range names) (strain : Strain names) : Prop where
  /-- growth varies continuously and is not negative -/
  growth : (strain.growthBound range none).any Bound.isNonneg
  /-- expression makes no level negative -/
  expression : ∀ s, strain.keepsNonneg range (strain.expression s) (.species s)
  /-- exchange makes no concentration negative -/
  exchange : ∀ k, strain.keepsNonneg range (strain.exchange k) (.signal k)
  /-- degradation varies continuously and is not negative -/
  degradation : ∀ k, meets (strain.degradation k) (strain.rules range none) Bound.isNonneg
  /-- the condition of division has a boundary -/
  divisionCondition : strain.divisionCondition.all fun condition =>
    condition.isSoundCondition (strain.rules range none)
  /-- the condition of death has a boundary -/
  death : strain.death.all fun condition =>
    condition.isSoundCondition (strain.rules range none)
  /-- the condition of each change of strain has a boundary -/
  change : ∀ k, (strain.changeCondition k).all fun condition =>
    condition.isSoundCondition (strain.rules range none)
  /-- no founder draws a negative level -/
  initialSpecies : ∀ s, hasNonneg (strain.initialSpecies s)
  /-- a division leaves each daughter a share of the parent -/
  fraction : ∀ share ∈ strain.divisionFraction,
    share.least.any (0 < ·) ∧ share.greatest.any (· < 1)
  /-- the speed at which a cell swims varies continuously -/
  swimming : meets strain.swimming (strain.rules range none) fun _ => true
  /-- the rate at which a cell tumbles varies continuously -/
  tumbling : meets strain.tumbling (strain.rules range none) fun _ => true
  /-- the propensity of each reaction varies continuously between events -/
  propensity : ∀ j, ∀ reaction ∈ strain.reactions j,
    meets (some reaction.propensity) (strain.rules range none) fun _ => true
  /-- the rate at which a cell sheds varies continuously -/
  shedding : ∀ m, meets (strain.shedding m) (strain.rules range none) fun _ => true
  /-- no property is dealt out twice -/
  nodup : (strain.partitions.flatten ++ strain.shares).Nodup

variable {strain} in
/-- **A sound strain meets every condition.** -/
theorem facts {range : Range names} (sound : strain.isSound range) : Facts range strain := by
  simp only [isSound, Bool.and_eq_true, List.all_cons, List.all_nil, decide_eq_true_eq,
    List.all_append, List.all_map] at sound
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨growth, expression⟩, exchange⟩, degradation⟩, conditions⟩, species⟩, fraction⟩,
    motility⟩, propensity⟩, shedding⟩, nodup⟩ := sound
  refine ⟨growth, expression, exchange, degradation, conditions.1.1, conditions.1.2.1, fun k => ?_,
    fun s => (species s).1, fun share mem => by
      simpa using (Option.all_eq_true _ _).mp fraction share mem, motility.1, motility.2.1,
    fun j reaction mem => (Option.all_eq_true _ _).mp (propensity j) reaction mem, shedding, nodup⟩
  by_cases listed : k < strain.transitions.length
  · exact List.all_eq_true.mp conditions.2 k (List.mem_range.mpr listed)
  · simp [changeCondition, List.getElem?_eq_none (not_lt.mp listed)]

end Document.Strain

namespace Model

variable (model : Model)

/-! ### Lines of cells -/

/-- **A cell of the one strain may become one of the other**, in one change. -/
def becomes (strain other : Fin model.names.strains) : Bool :=
  (model.strain strain).transitions.any (·.target = other)

/-- **The model counts a property**: a reaction of one of its strains changes it. -/
def counts (p : Fin model.names.properties) : Bool :=
  decide (∃ s, (model.strain s).counts p)

/-- What `n` changes of strain bring into the range of a strain. -/
def rangeAfter : ℕ → Fin model.names.strains → Range model.names
  | 0, s => (model.strain s).founded model.mechanics.enabled model.counts
  | n + 1, s => ((List.finRange _).filter (model.becomes · s)).foldl
    (fun range other => (model.strain s).joined range (rangeAfter n other))
      ((model.strain s).founded model.mechanics.enabled model.counts)

/-- **The range of a strain**: that of its founders and of all cells that may become ones of it. -/
def rangeOf (s : Fin model.names.strains) : Range model.names :=
  model.rangeAfter model.names.strains s

/-- The strains that a cell and all of its line may have been of or may come to be, found in `n`
steps. -/
def familyWithin (s : Fin model.names.strains) : ℕ → Finset (Fin model.names.strains)
  | 0 => {s}
  | n + 1 => familyWithin s n ∪
    Finset.univ.filter fun other => ∃ known ∈ familyWithin s n,
      model.becomes known other ∨ model.becomes other known

/-- Some daughter may have more of a species than its parent had. -/
def multipliesNow (strain : Fin model.names.strains) (s : Fin model.names.species) : Bool :=
  ((model.strain strain).inheritance s).any fun factor => !factor.greatest.any (· ≤ 1)

/-- **A line of cells may multiply a species**: in this strain, or in another that its cells may
have been of or may come to be. -/
def multiplies (strain : Fin model.names.strains) (s : Fin model.names.species) : Bool :=
  decide (∃ other ∈ model.familyWithin strain model.names.strains, model.multipliesNow other s)

/-! ### Matrix -/

/-- Cells of this strain shed particles. -/
def shedsNow (strain : Fin model.names.strains) : Bool :=
  decide (∃ m, ((model.strain strain).shedding m).isSome)

/-- **A line of cells may shed**: in this strain, or in another that its cells may have been of or
may come to be. -/
def sheds (strain : Fin model.names.strains) : Bool :=
  decide (∃ other ∈ model.familyWithin strain model.names.strains, model.shedsNow other)

/-! ### Cells that hold on to each other -/

/-- **The most force with which cells of two strains pull at each other**, which either strain may
state. -/
def clinging (s other : Fin model.names.strains) : ℚ≥0 :=
  (((model.strain s).cohesion other).or ((model.strain other).cohesion s)).elim 0 fun force =>
    ⟨force, force.2.le⟩

/-- **The pull that a strain states can act**: cells push, the spring of a contact pulls as hard
before the cells are out of reach, and the other strain does not state a pull of its own. -/
def clings : Bool :=
  decide (∀ s other, ((model.strain s).cohesion other).all fun force : Positive =>
    model.mechanics.enabled && decide ((force : ℚ) < model.mechanics.contactStiffness * (1 / 10)) &&
      (s = other || ((model.strain other).cohesion s).isNone))

/-- **Chains can form** where a strain joins its daughters: cells push, daughters lie along the axis
of their parent, and no cell tumbles out of its chain. -/
def chains : Bool :=
  decide (∀ s, (model.strain s).jointStrength = 0 ∨ (model.mechanics.enabled = true ∧
    (model.strain s).divisionAxis = .same ∧ (model.strain s).tumbling = none))

/-- **Cells can stick to surfaces** where links carry force: cells push, and a pole binds within
some distance of a wall, over which the rate falls to zero. At a reach of zero it would jump
instead. -/
def sticks : Bool :=
  model.environment.adhesion.strength = 0 ||
    model.mechanics.enabled && decide (0 < model.environment.adhesion.reach)

/-! ### Pools of molecules -/

/-- **Two properties are linked** where a reaction changes both, or where a division deals out
copies of both together. -/
def links (p q : Fin model.names.properties) : Bool :=
  decide (∃ s, (∃ group ∈ (model.strain s).partitions, p ∈ group ∧ q ∈ group) ∨
    ∃ j, ((model.strain s).reactions j).any fun reaction =>
      reaction.changes p ≠ 0 && reaction.changes q ≠ 0)

/-- **The pool of a property**: all that are linked to it, directly or through others. -/
def pool (p : Fin model.names.properties) : Finset (Fin model.names.properties) :=
  (fun found => found ∪ Finset.univ.filter fun q => ∃ r ∈ found, model.links r q)^[
    model.names.properties] {p}

/-- **What a reaction adds to a pool**, or takes from it. -/
def gain (p : Fin model.names.properties) (reaction : Reaction model.names) : ℤ :=
  ∑ q ∈ model.pool p, reaction.changes q

/-- A reaction of this strain adds to the pool of a property. -/
def raisesNow (strain : Fin model.names.strains) (p : Fin model.names.properties) : Bool :=
  decide (∃ j, ((model.strain strain).reactions j).any fun reaction => 0 < model.gain p reaction)

/-- **A line of cells may add to the pool of a property**: in this strain, or in another that its
cells may have been of or may come to be. -/
def raises (strain : Fin model.names.strains) (p : Fin model.names.properties) : Bool :=
  decide (∃ other ∈ model.familyWithin strain model.names.strains, model.raisesNow other p)

/-- **What cells shed is matrix**: a strain whose cells shed nothing, multiply no species, and add
to no pool, in all strains of their line. A particle starts with levels below a known number and
with properties that are not left to chance. The lines that lead to more cells are then those of
the founders alone. -/
def isMatrix (m : Fin model.names.strains) : Bool :=
  !model.sheds m && decide (∀ s, !model.multiplies m s) && decide (∀ p, !model.raises m p) &&
  decide (∀ s, ((model.strain m).initialSpecies s).all (·.greatest.isSome)) &&
  decide (∀ p, ((model.strain m).initialProperties p).all fun value =>
    value.least.isSome && value.least = value.greatest)

/-- **Only matrix is shed**, and all strains of a line are said to shed or none is. -/
def holdsMatrix : Bool :=
  decide (∀ s other, model.becomes s other → model.sheds s = model.sheds other) &&
  decide (∀ s, model.shedsNow s → model.sheds s) &&
  decide (∀ s m, ((model.strain s).shedding m).isSome → model.isMatrix m)

/-- **Pools hold what is dealt out together**, and no greatest value is claimed of a property that
a reaction changes. -/
def isPooled : Bool :=
  decide (∀ p, p ∈ model.pool p ∧ ∀ s, ∀ group ∈ (model.strain s).partitions,
    (∀ q ∈ group, q ∈ model.pool p) ∨ ∀ q ∈ group, q ∉ model.pool p) &&
  decide (∀ s p, (model.strain s).counts p → (model.rangeOf s).greatestProperty p = none)

/-- **The cells of a line are known** in all strains that they may come to be of. The range of
each strain holds its founders and the cells that become ones of it, and all strains of a line are
said to multiply the same species and to add to the same pools. -/
def isLineal : Bool :=
  decide (∀ s, ((model.strain s).founded model.mechanics.enabled model.counts).within
    (model.rangeOf s)) &&
  decide (∀ s other, model.becomes s other →
    (model.rangeOf s).within (model.rangeOf other) ∧
    (∀ p, isAtMost ((model.rangeOf s).greatestProperty p) ((model.rangeOf other).most p)) ∧
    (∀ q, model.multiplies s q = model.multiplies other q) ∧
    ∀ p, model.raises s p = model.raises other p) &&
  decide (∀ s q, model.multipliesNow s q → model.multiplies s q) &&
  decide (∀ s p, model.raisesNow s p → model.raises s p)

/-- What no cell of a strain has more of follows from what no cell brings to it. -/
theorem greatestProperty_rangeOf (s : Fin model.names.strains) :
    (model.rangeOf s).greatestProperty =
      (model.strain s).greatestDealt (model.rangeOf s).most := by
  have joins (list : List (Fin model.names.strains)) (other : Fin model.names.strains → Range _)
      (range : Range model.names)
      (eq : range.greatestProperty = (model.strain s).greatestDealt range.most) :
      let last := list.foldl (fun range t => (model.strain s).joined range (other t)) range
      last.greatestProperty = (model.strain s).greatestDealt last.most := by
    induction list generalizing range with
    | nil => exact eq
    | cons t list step => exact step _ rfl
  unfold rangeOf
  cases model.names.strains with
  | zero => rfl
  | succ n => exact joins _ _ _ rfl

/-- Whether a load presses cells is a matter of the model. -/
@[simp]
theorem pressed_rangeOf (s : Fin model.names.strains) :
    (model.rangeOf s).pressed = model.mechanics.enabled := by
  have joins (list : List (Fin model.names.strains)) (other : Fin model.names.strains → Range _)
      (range : Range model.names) :
      (list.foldl (fun range t => (model.strain s).joined range (other t)) range).pressed =
        range.pressed := by
    induction list generalizing range with
    | nil => rfl
    | cons t list step => exact step _
  unfold rangeOf
  cases model.names.strains with
  | zero => rfl
  | succ n => exact joins _ _ _

/-! ### Nothing runs away -/

/-- What bounds the positive part of a rate. -/
def rise (strain : Fin model.names.strains) (rule : Option (Rule model.names)) :
    List model.names.Monomial :=
  (rule.bind (·.bound ((model.strain strain).rates (model.rangeOf strain) none))).elim []
    Bound.rise

/-- **What bounds the rate of growth** of a strain. -/
def growthRise (strain : Fin model.names.strains) : List model.names.Monomial :=
  ((model.strain strain).growthBound (model.rangeOf strain) none).elim [] Bound.rise

/-- What bounds the negative part of a rate. -/
def fall (strain : Fin model.names.strains) (rule : Option (Rule model.names)) :
    List model.names.Monomial :=
  (rule.bind (·.bound ((model.strain strain).rates (model.rangeOf strain) none))).elim []
    Bound.fall

/-- **What the biomass of a colony grows with.** It rises as the cells grow and as they shed, each
at a rate that is a multiple of the biomass. -/
def increase : List model.names.Monomial :=
  ((List.finRange _).flatMap fun strain =>
    (model.growthRise strain).map (· + .of .biomass)) ++
      (List.finRange _).flatMap fun strain => (List.finRange _).flatMap fun m =>
        (model.rise strain ((model.strain strain).shedding m)).map (· + .of .biomass)

/-- **What the reach of a colony grows with** where its cells push. They push each other at speeds
of at most a multiple of one more than the reach, and swim as fast as their rules state, forward or
backward. -/
def spread : List model.names.Monomial :=
  [0, .of .colony] ++ (List.finRange _).flatMap fun strain =>
    model.rise strain (model.strain strain).swimming ++
      model.fall strain (model.strain strain).swimming

/-- **The flow answers the cells**: the document says so, and has a lattice to solve it on. -/
def answers : Bool :=
  match model.environment.device with
  | .chamber _ (some _) _ _ => model.flowFeedback.enabled
  | _ => false

/-- **What adds to a pool**: the propensity of every reaction that leaves it larger. -/
def raising (p : Fin model.names.properties) : List model.names.Monomial :=
  (List.finRange _).flatMap fun strain => (List.finRange _).flatMap fun j =>
    ((model.strain strain).reactions j).elim [] fun reaction =>
      if 0 < model.gain p reaction then model.rise strain (some reaction.propensity) else []

/-- **The counts that are made in proportion to others** of a given set, or to no count. -/
def madeFrom (earlier : Finset (Fin model.names.properties)) :
    Finset (Fin model.names.properties) :=
  {p | ∀ t ∈ model.raising p, ∑ q, t (.count q) ≤ 1 ∧ ∀ q, t (.count q) ≠ 0 → q ∈ earlier}

/-- **The counts that come in an order**, in which each is made at most in proportion to earlier
ones. -/
def inOrder : Finset (Fin model.names.properties) :=
  model.madeFrom^[model.names.properties] ∅

/-- The given counts, and those that the ones among them which come in an order are made from. -/
def withMakers (counts : Finset (Fin model.names.properties)) :
    Finset (Fin model.names.properties) :=
  counts ∪ (counts ∩ model.inOrder).biUnion fun p =>
    {q | ∃ t ∈ model.raising p, t (.count q) ≠ 0}

/-- **The counts behind a monomial**: those that it reads, those that these are made from, and so
on. -/
def behind (t : model.names.Monomial) : Finset (Fin model.names.properties) :=
  model.withMakers^[model.names.properties] {p | t (.count p) ≠ 0}

/-- **What the divisions of a line add to a quantity with**, where each may leave more of it: the
rate of growth times the quantity. Where growth is at most in proportion to counts, a line divides
about as often as the counts are added to. So it is growth without the counts, and what adds to
them, that are taken times the quantity. Of what adds to a count that is made from others, in an
order, the others are left out as well, and what adds to them is taken too. -/
def dividing (strain : Fin model.names.strains) (v : model.names.Quantity) :
    List model.names.Monomial :=
  (model.growthRise strain).flatMap fun t =>
    if ∑ p, t (.count p) ≤ 1 then
      let behind := model.behind t
      let inOrder := model.inOrder
      (t.uncounted + .of v) :: (List.finRange _).flatMap fun p =>
        if p ∈ behind then
          (model.raising p).map fun s => (if p ∈ inOrder then s.uncounted else s) + .of v
        else []
    else [t + .of v]

/-- **What the production of a quantity grows with.** A cell gives a signal what its rule states,
and the colony gives as many times that as it has cells. A species is produced by its rule, and by
division where daughters may have more of it than their parent, by `Model.dividing`. A colony
spreads as its biomass rises, and by `Model.spread` where its cells push. Where the flow answers
them, each cell pushes the fluid as hard as it is pushed and as it swims, and the fluid carries all
the others. So the same speeds count once more for all the biomass.

A count grows with the propensity of every reaction that adds to its pool. One that only turns the
molecules of a pool into each other, or takes some away, makes nothing. Each cell of a line begins
its waits anew, and may be a little ahead of what its propensities allow. So a line whose reactions
add to a pool is counted as if its divisions did so too. -/
def production : model.names.Quantity →
    List model.names.Monomial
  | .signal k => (List.finRange _).flatMap fun strain =>
    (model.rise strain ((model.strain strain).exchange k)).map (· + .of .biomass)
  | .species s => (List.finRange _).flatMap fun strain =>
    model.rise strain ((model.strain strain).expression s) ++
      if model.multiplies strain s then model.dividing strain (.species s) else []
  | .length => (List.finRange _).flatMap fun strain =>
    (model.growthRise strain).map (· + .of .length)
  | .biomass => model.increase
  | .colony => model.increase ++
      if model.mechanics.enabled then model.spread ++
        if model.answers then model.spread.map (· + .of .biomass) else []
      else []
  | .count p => model.raising p ++ (List.finRange _).flatMap fun strain =>
    if model.raises strain p then model.dividing strain (.count p) else []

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

/-- **What something is for each quantity**, worked out once and kept. -/
structure Table (names : Vocabulary) (α : Type) where
  /-- for each signal -/
  signals : Vector α names.signals
  /-- for each species -/
  species : Vector α names.species
  /-- for each count -/
  counts : Vector α names.properties
  /-- for the length of the cells -/
  length : α
  /-- for the biomass of the colony -/
  biomass : α
  /-- for the reach of the colony -/
  colony : α

/-- The table of a function. -/
def Table.of {names : Vocabulary} {α : Type} (f : names.Quantity → α) : Table names α where
  signals := .ofFn fun k => f (.signal k)
  species := .ofFn fun s => f (.species s)
  counts := .ofFn fun p => f (.count p)
  length := f .length
  biomass := f .biomass
  colony := f .colony

/-- What a table holds for a quantity. -/
def Table.get {names : Vocabulary} {α : Type} (table : Table names α) : names.Quantity → α
  | .signal k => table.signals[k]
  | .species s => table.species[s]
  | .count p => table.counts[p]
  | .length => table.length
  | .biomass => table.biomass
  | .colony => table.colony

@[simp] theorem Table.get_of {names : Vocabulary} {α : Type} (f : names.Quantity → α) :
    (Table.of f).get = f := by
  funext v
  cases v <;> simp [Table.get, Table.of]

/-- **Whether each quantity is tame**, where what each is made with is worked out once. -/
def tameTable : Table model.names Bool :=
  let made := Table.of model.production
  let feeders := Table.of fun v =>
    ({w | ∃ t ∈ made.get v, t w ≠ 0} : Finset model.names.Quantity)
  let sources := Table.of fun v => (fun found => found ∪ found.biUnion feeders.get)^[
    Fintype.card model.names.Quantity] (feeders.get v)
  Table.of fun v =>
    let loop : Finset model.names.Quantity := {w | w = v ∨ w ∈ sources.get v ∧ v ∈ sources.get w}
    decide (∀ t ∈ made.get v, ∑ w ∈ loop, t w ≤ 1)

/-- The table says what the definition does. -/
theorem get_tameTable : model.tameTable.get =
    fun v => decide (∀ t ∈ model.production v, ∑ w ∈ model.loop v, t w ≤ 1) := by
  simp only [tameTable, Table.get_of]
  rfl

/-- Whether nothing runs away, by the table. -/
def isTameByTable : Bool :=
  let tame := model.tameTable
  decide (∀ v, tame.get v)

/-- **The two say the same**, so that a program may take the quicker one. -/
@[csimp] theorem isTame_eq_isTameByTable : @isTame = @isTameByTable := by
  funext model
  simp only [isTameByTable, get_tameTable, isTame, decide_eq_true_eq]

/-! ### What fits -/

/-- **The walls of a device**: those that a chamber lists, and the cylinder that a dish is. -/
def _root_.MicroSimulator.Document.Shape.walls {names : Vocabulary} : Shape names → List Wall
  | .chamber walls _ _ _ => walls
  | .dish radius height center =>
    [.cylinder center radius ⟨height / 2, half_pos height.2⟩ true]
  | _ => []

/-- The radius of a round wall that holds cells. -/
def _root_.MicroSimulator.Document.Wall.bore : Wall → Option Positive
  | .sphere _ radius true | .cylinder _ radius _ true => some radius
  | _ => none

/-- **Every round wall that holds cells is wider than the thickest of them.** The push of such a
wall is toward its middle, which is no direction for a cell that is there. -/
def fits : Bool :=
  !model.mechanics.enabled || model.environment.device.walls.all fun wall =>
    wall.bore.all fun W => decide (∀ s, (model.rangeOf s).greatestRadius < W)

/-! ### What flows -/

/-- **The times of a schedule rise.** -/
def _root_.MicroSimulator.Document.Schedule.isOrdered (schedule : Schedule) : Bool :=
  decide (schedule.changes.Pairwise fun now next => now.1 < next.1)

/-- **No value of a schedule is negative.** -/
def _root_.MicroSimulator.Document.Schedule.isNonneg (schedule : Schedule) : Bool :=
  0 ≤ schedule.initial && schedule.changes.all fun change => 0 ≤ change.2

/-- **No two ports touch**, and one of them holds a pressure. Two that touch would drive an infinite
flux around the edge where they meet if their pressures or their media differ. Those that state
speeds take different pressures as well. Where all state a speed, the fluid may have nowhere to
go. -/
def opensApart : Bool :=
  let ports := model.environment.device.ports
  (match model.environment.device with
    | .chamber _ (some lattice) _ ports => decide (ports.Pairwise (lattice.areApart · ·))
    | _ => true) &&
  ports.all (·.side.axis ≠ 2) &&
  (ports.isEmpty || ports.any (!·.statesSpeed)) &&
  ports.all (·.value.isOrdered) &&
  decide (∀ k, (model.environment.media k).inlet.isOrdered) &&
  decide (∀ k, (model.environment.media k).inlet.isNonneg)

/-- **Signals and ports have a lattice** to live on. A layout has one once it is drawn as a
chamber. -/
def hasRegion : Bool :=
  match model.environment.device with
  | .substrate => model.names.signals = 0
  | .chamber _ lattice _ ports => lattice.isSome || (model.names.signals = 0 && ports.isEmpty)
  | .dish .. => true
  | .layout .. => false

/-- **A flow that answers the cells** is one that ports drive, and it answers the forces that
mechanics gives. -/
def answersForces : Bool :=
  !model.flowFeedback.enabled || (model.mechanics.enabled && decide model.numbers.Nonempty)

/-- **The cells of a document are alone** in their device: it states no signals and no ports. -/
def isLone : Bool := decide (model.names.signals = 0) && decide (model.numbers = ∅)

/-- **The walls in the way of the fluid face one way**, where there is a fluid to speak of. Where
they do not, two of them touch without overlapping, and the fluid of a lattice need not come near
that of the device. -/
def facesOneWay : Bool := model.isLone || model.environment.device.facesOneWay

/-! ### What a model needs -/

/-- **Sound models.** The conditions that a model needs to be well posed, and for the engine to come
near it. -/
def isSound : Bool :=
  decide (∀ s, (model.strain s).isSound (model.rangeOf s)) &&
    model.isTame && model.fits && model.opensApart && model.isLineal && model.unwinds &&
    model.isPooled &&
    model.holdsMatrix && model.clings && model.chains && model.sticks && model.isSupplied &&
    model.hasRegion && model.answersForces && model.environment.device.hasDepth &&
    model.facesOneWay

variable {model} in
/-- **What the check says of a model**, one fact for each condition. -/
structure Facts (model : Model) : Prop where
  /-- every strain is sound -/
  strain : ∀ s, (model.strain s).isSound (model.rangeOf s)
  /-- nothing runs away -/
  tame : model.isTame
  /-- round walls are wide enough -/
  fits : model.fits
  /-- no two ports touch -/
  opens : model.opensApart
  /-- the cells of a line are known in all strains -/
  lineal : model.isLineal
  /-- no loop of conditions can be gone around at one instant -/
  unwinds : model.unwinds
  /-- pools hold what is dealt out together -/
  pooled : model.isPooled
  /-- only matrix is shed -/
  matrix : model.holdsMatrix
  /-- cells that hold on to each other can -/
  clings : ∀ s other, ((model.strain s).cohesion other).all fun force : Positive =>
    model.mechanics.enabled && decide ((force : ℚ) < model.mechanics.contactStiffness * (1 / 10)) &&
      (s = other || ((model.strain other).cohesion s).isNone)
  /-- no reservoir is ever overdrawn -/
  supplied : model.isSupplied
  /-- signals and ports have a lattice -/
  region : model.hasRegion
  /-- the walls in the way of the fluid face one way -/
  faces : model.facesOneWay

variable {model} in
/-- **A sound model meets every condition.** -/
theorem facts (sound : model.isSound) : Facts model := by
  simp only [isSound, Bool.and_eq_true, decide_eq_true_eq] at sound
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨strain, tame⟩, fits⟩, opens⟩, lineal⟩, unwinds⟩, pooled⟩, matrix⟩, clings⟩,
    _⟩, _⟩, supplied⟩, region⟩, _⟩, _⟩, faces⟩ := sound
  exact ⟨strain, tame, fits, opens, lineal, unwinds, pooled, matrix,
    by simpa [Model.clings] using clings, supplied, region, faces⟩

variable {model} in
/-- In a sound document the walls face one way, unless its cells are alone. -/
theorem faces_of_isSound (sound : model.isSound) (crowd : ¬ model.isLone) :
    model.environment.device.facesOneWay :=
  (Bool.or_eq_true_iff.mp (facts sound).faces).resolve_left crowd

/-! ### What is covered -/

/-- **A schedule stands at one value** at all times. -/
def _root_.MicroSimulator.Document.Schedule.standsAt (schedule : Schedule) (value : ℚ) : Bool :=
  schedule.initial = value && schedule.changes.all (·.2 = value)

/-- **The same stands outside a port whichever way the fluid goes**: a reservoir, media of its own,
or an inlet medium that is also the outlet medium. -/
def keepsMedia (port : Port model.names) : Bool :=
  port.reservoir.isSome || decide (∀ k, (port.media k).isSome ∨
    (model.environment.media k).inlet.standsAt (model.environment.media k).outlet)

/-- **The cells cannot change what stands outside the ports.** Between two ports that hold a
pressure they may turn the flow around. So either all ports but one state their speed, and what
enters by the last follows from the others, or each that holds a pressure keeps its media whichever
way the fluid goes. -/
def settlesMedia : Bool :=
  decide ((model.numbers \ model.stating).card = 1 ∨
    ∀ n ∈ model.numbers \ model.stating, (model.portAt n).all model.keepsMedia)

/-- **The flow follows the signals through the places of the cells alone**: no cell swims at a speed
that may follow a signal. -/
def swimsAlike : Bool :=
  decide (∀ s, (model.strain s).swimming.all (!·.followsSignals))

/-- **A flow that answers the cells is covered** where what stands outside the ports follows from
the places of the cells: they cannot change it, or no signal tells how fast they swim. A place
changes at a bounded rate and what a cell reads need not, so the media that a flow turns around then
change at a bounded rate too. -/
def coversFeedback : Bool :=
  !model.flowFeedback.enabled || model.settlesMedia || model.swimsAlike

/-- **Covered models**: those whose every feature has a meaning in the library. Their cells grow,
swim, tumble, push on each other and on walls, exchange signals, play out reactions among their
molecules, divide, stay joined in chains, change their strain on a condition or on contact, shed
matrix, hold on to each other and to surfaces, slow what diffuses among them, and die. Fluid may
flow through their chamber, and answer them. -/
def isCovered : Bool :=
  model.environment.device.hasWays && model.coversFeedback

variable {model} in
/-- Fluid gets through the device of a covered model, and what the cells do to it is covered. -/
theorem covers_of_isCovered (covered : model.isCovered) :
    model.environment.device.hasWays ∧ model.coversFeedback := by
  simpa only [isCovered, Bool.and_eq_true] using covered

/-! ### The check -/

/-- **Every assigned species has a value**, and it varies continuously with what a cell reads. -/
def isSettled : Bool :=
  decide (∀ s, (model.strain s).isSettled ∧ ∀ v, Strain.meets ((model.strain s).assigned v)
    ((model.resolved.strain s).rules (model.resolved.rangeOf s) none) fun _ => true)

/-- **A cell keeps to its assigned species** as it changes its strain: the new strain assigns all
that the old one does. -/
def keepsAssigned : Bool :=
  decide (∀ s other, model.becomes s other → ∀ v,
    ((model.strain s).assignment v).isSome → ((model.strain other).assignment v).isSome)

/-- **No cell grows long**: those of every strain divide in time, or are idle. -/
def dividesInTime : Bool :=
  decide (∀ s, (model.strain s).dividesInTime || (model.strain s).isIdle)

/-- **The model in which growth takes no cell for longer than `cap`**, or than the cap that a strain
has. -/
def capped (cap : ℚ≥0) : Model :=
  { model with strain := fun s =>
      { model.strain s with lengthCap := some ((model.strain s).lengthCap.getD cap) } }

/-- **The model with a cap where all cells divide in time.** None of them is then ever longer than
some number, and growth may take it for no longer than that. -/
def within (cap : ℚ≥0) : Model :=
  { model with strain := if model.dividesInTime then (model.capped cap).strain else model.strain }

/-- **The model that the check looks at.** The check does not ask how long cells may be, so it takes
zero. -/
def bounded : Model := model.within 0

/-- **The check of a document.** Its assigned species have values, its device can be built, and the
document in which both are written out is covered, and the one that the check looks at is sound. -/
def validates : Bool :=
  model.isSettled && model.keepsAssigned && model.environment.device.isDrawn &&
    model.resolved.isCovered && model.resolved.bounded.isSound

end Model

end MicroSimulator
