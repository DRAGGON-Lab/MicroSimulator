module

public import MicroSimulator.Document.Check.Valid /- isSound, isCovered, validates -/

/-!
# Why a document does not pass

`Model.validates` is a yes or a no. Here are the reasons for a no, in words, for someone who holds
the document. They are of two sorts. What is *unsound* breaks a condition that a well-posed model
needs, or that the check needs to see that it has. What is *uncovered* is a feature that the theorem
does not speak of.

No reason is missing and none is made up: there are none exactly when the check passes
(`Model.validates_iff`). So a document with no reasons describes a well-posed model, by the theorem
about the check.
-/

@[expose] public section

namespace MicroSimulator

/-- **What a document calls its parts.** -/
structure Document.Labels (names : Vocabulary) where
  /-- the name of each signal -/
  signal : Fin names.signals → String
  /-- the name of each species -/
  species : Fin names.species → String
  /-- the name of each property -/
  property : Fin names.properties → String
  /-- the name of each strain -/
  strain : Fin names.strains → String

namespace Document

/-- A reason, unless a condition holds. -/
def need (holds : Bool) (reason : String) : List String := if holds then [] else [reason]

@[simp] theorem need_eq_nil (holds : Bool) (reason : String) :
    need holds reason = [] ↔ holds = true := by
  cases holds <;> simp [need]

/-- The reasons for each of finitely many things. -/
def each {n : ℕ} (reasons : Fin n → List String) : List String := (List.finRange n).flatMap reasons

@[simp] theorem each_eq_nil {n : ℕ} (reasons : Fin n → List String) :
    each reasons = [] ↔ ∀ i, reasons i = [] := by
  simp [each, List.flatMap_eq_nil_iff]

/-- What is wrong with a rate that has no bound. -/
def jumps : String :=
  "may jump, or divide by zero, or take a logarithm or a root of what can be zero"

namespace Strain

variable {names : Vocabulary} (strain : Strain names) (labels : Labels names) (range : Range names)

/-- What is wrong with a rate that must not make a level negative. -/
def levelReasons (what : String) (rule : Option (Rule names)) (v : names.Quantity) : List String :=
  need (meets rule (strain.rates range none) fun _ => true) s!"{what} {jumps}" ++
    need (meets rule (strain.rates range (some v)) Bound.isNonneg)
      s!"{what} may be negative where there is none of it left"

/-- **What is unsound in a strain.** -/
def unsound : List String :=
  need ((strain.growthBound range none).any Bound.isNonneg)
    s!"growth may be negative, or {jumps}" ++
  each (fun s => strain.levelReasons range s!"the expression of {labels.species s}"
    (strain.expression s) (.species s)) ++
  each (fun k => strain.levelReasons range s!"the exchange of {labels.signal k}"
    (strain.exchange k) (.signal k)) ++
  each (fun k => need (meets (strain.degradation k) (strain.rules range none) Bound.isNonneg)
    s!"the degradation of {labels.signal k} may be negative, or {jumps}") ++
  need (([strain.divisionCondition, strain.death] ++
    (List.range strain.transitions.length).map strain.changeCondition).all
    (·.all fun condition => condition.isSoundCondition (strain.rules range none)))
    ("a condition for division, death, or a change of strain is not built from comparisons that " ++
      "vary continuously") ++
  each (fun s => need (hasNonneg (strain.initialSpecies s) && hasNonneg (strain.inheritance s))
    s!"{labels.species s} may start at a negative level, or be inherited by a negative factor") ++
  need (strain.divisionFraction.all fun share =>
    share.least.any (0 < ·) && share.greatest.any (· < 1))
    "divisionFraction may leave a daughter nothing" ++
  need ([strain.swimming, strain.tumbling].all
    (meets · (strain.rules range none) fun _ => true)) s!"swimming or tumbling {jumps}" ++
  each (fun j => need ((strain.reactions j).all fun reaction =>
    meets (some reaction.propensity) (strain.rules range none) fun _ => true)
    s!"the propensity of reaction {(j : ℕ)} {jumps}") ++
  each (fun m => need (meets (strain.shedding m) (strain.rules range none) fun _ => true)
    s!"the shedding of {labels.strain m} {jumps}") ++
  need (decide (strain.partitions.flatten ++ strain.shares).Nodup)
    "a property is dealt out twice at division"

/-- **A strain is sound where nothing is unsound in it.** -/
theorem unsound_eq_nil : strain.unsound labels range = [] ↔ strain.isSound range := by
  simp only [unsound, levelReasons, isSound, keepsNonneg, List.append_eq_nil_iff, need_eq_nil,
    each_eq_nil, Bool.and_eq_true, decide_eq_true_eq]

end Strain

end Document

namespace Model

open Document

variable (model : Model) (labels : Labels model.names)

/-- What a quantity is called. -/
def quantityName : model.names.Quantity → String
  | .signal k => s!"the signal {labels.signal k}"
  | .species s => s!"the species {labels.species s}"
  | .length => "the length of the cells"
  | .biomass => "the size of the colony"
  | .colony => "how far the colony reaches"
  | .count p => s!"the count {labels.property p}"

/-- All quantities of a document. -/
def allQuantities : List model.names.Quantity :=
  (List.finRange _).map .signal ++ (List.finRange _).map .species ++ [.length, .biomass, .colony] ++
    (List.finRange _).map .count

theorem mem_allQuantities (v : model.names.Quantity) : v ∈ model.allQuantities := by
  cases v <;> simp [allQuantities]

/-- What can run away. -/
def untamed : List String :=
  model.allQuantities.flatMap fun v =>
    need (decide (∀ t ∈ model.production v, ∑ w ∈ model.loop v, t w ≤ 1))
      s!"{model.quantityName labels v} may run away, since it feeds its own increase"

theorem untamed_eq_nil : model.untamed labels = [] ↔ model.isTame := by
  simp [untamed, isTame, List.flatMap_eq_nil_iff, mem_allQuantities]

/-- What pulls at cells and cannot. -/
def unclung : List String :=
  each fun s => each fun other => need (((model.strain s).cohesion other).all
    fun force : Positive => model.mechanics.enabled &&
      decide ((force : ℚ) < model.mechanics.contactStiffness * (1 / 10)) &&
        (s = other || ((model.strain other).cohesion s).isNone))
    (s!"the cohesion of {labels.strain s} with {labels.strain other} needs mechanics, a force " ++
      "below a tenth of contactStiffness, and to be stated by one of the two strains")

theorem unclung_eq_nil : model.unclung labels = [] ↔ model.clings := by
  simp only [unclung, clings, each_eq_nil, need_eq_nil, decide_eq_true_eq]

/-- The strains that cannot grow in chains although they join their daughters. -/
def unchained : List String :=
  each fun s => need (decide ((model.strain s).jointStrength = 0 ∨
    (model.mechanics.enabled = true ∧ (model.strain s).divisionAxis = .same ∧
      (model.strain s).tumbling = none)))
    s!"strain {labels.strain s}: jointStrength needs mechanics, a divisionAxis of Same, and no \
      tumbling"

theorem unchained_eq_nil : model.unchained labels = [] ↔ model.chains := by
  simp only [unchained, chains, each_eq_nil, need_eq_nil, decide_eq_true_eq]

/-- **What is unsound in a document** whose assigned species are written out. -/
def unsoundParts : List String :=
  each (fun s => ((model.strain s).unsound labels (model.rangeOf s)).map
    (s!"strain {labels.strain s}: " ++ ·)) ++
  model.untamed labels ++
  need model.fits "a round wall around the cells is no wider than the thickest of them" ++
  need model.opensApart ("two ports touch, none holds a pressure, one opens the floor or the " ++
    "ceiling, or a schedule is out of order or negative") ++
  need model.isLineal "changes of strain on conditions form a loop, or cannot be followed" ++
  need model.isPooled ("a partition deals out counts together that reactions do not exchange, " ++
    "or a bound is claimed of a count that a reaction changes") ++
  need model.holdsMatrix ("what cells shed may itself shed, multiply, gain molecules, or start " ++
    "with properties drawn at random") ++
  model.unclung labels ++
  model.unchained labels ++
  need model.sticks ("the adhesion of cells to surfaces needs mechanics, and a reach above " ++
    "zero, over which the rate at which links bind falls") ++
  need model.isSupplied ("the ports may draw more from a reservoir than they return and its " ++
    "feed replaces, or their speeds do not tell how much")

theorem unsoundParts_eq_nil : model.unsoundParts labels = [] ↔ model.isSound := by
  simp only [unsoundParts, isSound, List.append_eq_nil_iff, each_eq_nil, List.map_eq_nil_iff,
    Strain.unsound_eq_nil, untamed_eq_nil, unclung_eq_nil, unchained_eq_nil, need_eq_nil,
    Bool.and_eq_true, decide_eq_true_eq]

/-- **What is unsound in a document.** -/
def unsound : List String :=
  each (fun s => need (model.strain s).isSettled
    s!"strain {labels.strain s}: an assigned species depends on itself" ++
    each fun v => need (Strain.meets ((model.strain s).assigned v)
      ((model.resolved.strain s).rules (model.resolved.rangeOf s) none) fun _ => true)
      s!"strain {labels.strain s}: the value assigned to {labels.species v} {jumps}") ++
  each (fun s => each fun other => each fun v => need (decide (model.becomes s other →
    ((model.strain s).assignment v).isSome → ((model.strain other).assignment v).isSome))
    (s!"strain {labels.strain s} assigns {labels.species v}, and {labels.strain other}, which " ++
      "its cells become, does not")) ++
  need model.environment.device.isDrawn
    ("a box of the Layout does not stand on the floor within the window, its walls have no " ++
      "thickness, a port of it does not open onto fluid, or a port of a Chamber states a span") ++
  model.resolved.unsoundParts labels

/-- What the theorem does not speak of in a device. -/
def uncoveredDevice : List String :=
  match model.environment.device with
  | .substrate => need (model.names.signals = 0) "signals over a Substrate"
  | .chamber _ lattice _ ports =>
    need (lattice.isSome || (model.names.signals = 0 && ports.isEmpty))
      "signals or ports in a Chamber with no lattice" ++
    need model.environment.device.isGap
      ("walls that block signals inside the lattice of a Chamber with ports, where a wall does " ++
        "not hang from the ceiling or no way is found from a port that states a speed to one " ++
        "that holds a pressure")
  | .dish .. => []
  | .layout .. => ["a Layout that draws no chamber"]

theorem uncoveredDevice_eq_nil : model.uncoveredDevice = [] ↔ model.coversDevice := by
  cases device : model.environment.device <;>
    simp [uncoveredDevice, coversDevice, device]

/-- **What the theorem does not speak of** in a document. -/
def uncovered : List String :=
  model.uncoveredDevice ++
  need model.coversFeedback
    ("a flow that is solved again as the cells move, where mechanics is off, or where cells " ++
      "that swim by a signal may turn the flow between two pressures around, and with it the " ++
      "media that enter")

theorem uncovered_eq_nil : model.uncovered = [] ↔ model.isCovered := by
  simp only [uncovered, isCovered, List.append_eq_nil_iff, need_eq_nil, uncoveredDevice_eq_nil,
    Bool.and_eq_true]

/-- **A document passes the check exactly when there is no reason that it should not.** -/
theorem validates_iff :
    model.validates ↔ model.unsound labels = [] ∧ model.resolved.uncovered = [] := by
  have covered : model.resolved.uncovered = [] ↔ model.resolved.isCovered :=
    uncovered_eq_nil model.resolved
  have parts : model.resolved.unsoundParts labels = [] ↔ model.resolved.isSound :=
    unsoundParts_eq_nil model.resolved labels
  rw [covered]
  simp only [validates, unsound, isSettled, keepsAssigned, List.append_eq_nil_iff, each_eq_nil,
    need_eq_nil, Bool.and_eq_true, decide_eq_true_eq, parts]
  exact ⟨fun ⟨⟨⟨⟨settled, keeps⟩, drawn⟩, covered⟩, sound⟩ =>
    ⟨⟨⟨⟨settled, fun s other v becomes => keeps s other becomes v⟩, drawn⟩, sound⟩, covered⟩,
      fun ⟨⟨⟨⟨settled, keeps⟩, drawn⟩, sound⟩, covered⟩ =>
        ⟨⟨⟨⟨settled, fun s other becomes v => keeps s other v becomes⟩, drawn⟩, covered⟩, sound⟩⟩

end Model

end MicroSimulator
