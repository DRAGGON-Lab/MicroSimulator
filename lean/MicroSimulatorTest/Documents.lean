import MicroSimulator

/-!
# Documents that pass and documents that do not

The check of a document is a computation, and here it is carried out. A culture that grows on a
nutrient, holds a gene that represses itself, and divides at a drawn length passes. Each of the
others breaks one condition.
-/

open MicroSimulator MicroSimulator.Document

set_option linter.hashCommand false -- the checks are evaluated with `#guard`

namespace Documents

/-- `a / (K + a)` -/
def saturating {κ ξ π : Type*} (K : ℚ) (a : Expression κ ξ π) : Expression κ ξ π :=
  .binary .divide a (.binary .add (.constant K) a)

/-- A chamber of ten sites a side. -/
def chamber {names : Vocabulary} : Shape names :=
  .chamber [] (some { shape := fun _ => 10 }) false []

/-! ### A culture that passes -/

/-- One signal, one species, and one strain. -/
def names : Vocabulary := { signals := 1, species := 1, properties := 0, strains := 1 }

/-- The level of the nutrient around a cell. -/
def nutrient : Rule names := .signal (0 : Fin 1)

/-- The level of the species in a cell. -/
def y : Rule names := .species (0 : Fin 1)

/-- Monod growth on the nutrient. -/
def monodGrowth : Rule names := saturating 1 nutrient

/-- A cell grows on the nutrient and takes up what it grows by. Its gene represses itself. -/
def cell : Strain names where
  growth := some monodGrowth
  exchange _ := some (.unary .negate (.binary .multiply monodGrowth (.cell .volume)))
  expression _ := some (.binary .subtract
    (.binary .divide (.constant 4)
      (.binary .add (.constant 1) (.binary .power y (.constant 2))))
    y)
  divisionLength := some { spread := .normal 3 (1 / 10) }
  inheritance _ := some { spread := .uniform (9 / 10) (11 / 10) }
  founders := [{}, { position := ![3, 0, 0], species := fun _ => some 2 }]

/-- The culture, in a chamber where cells do not push. -/
def culture : Model where
  names := names
  strain _ := cell
  environment := { device := chamber, media := fun _ => { diffusion := ⟨50, by norm_num⟩ } }
  mechanics := { enabled := false }

#guard culture.validates

/-- The founders of the culture are a start, for all draws. -/
example (sound : culture.isSound) (u : ℕ → ℕ → unitInterval) :
    culture.founding u ∈ culture.starts :=
  Model.isStart_founding sound u

/-- The same culture with cells that push. -/
def pushing : Model := { culture with mechanics := {} }

#guard pushing.validates

/-- Cells that push and that a signal diffuses through slowly. -/
def slowing : Model :=
  { pushing with strain := fun _ => { cell with diffusionInside := ⟨1 / 4, by norm_num⟩ } }

#guard slowing.validates

/-- Cells held in place, whose lineages stay where they are attached. Their growth may read that
place, which is somewhere along the founder. -/
def attached (growth : Rule names) : Model :=
  { culture with
    strain := fun _ =>
      { cell with growth := some growth, anchors := true, founders := [{ fixed := true }] } }

#guard (attached monodGrowth).validates
#guard (attached (.binary .multiply monodGrowth (.binary .minimum (.constant 1)
  (.binary .maximum (.cell (.anchor 0)) (.constant 0))))).validates

/-- Names with three properties: the copies of two plasmids and the molecules of a protein. -/
def counted : Vocabulary := { names with properties := 3 }

/-- A strain that holds two plasmids and dies when it has lost the first. -/
def plasmids (partitions : List (List (Fin 3))) (shares : List (Fin 3)) : Model where
  names := counted
  strain _ :=
    { growth := some (.constant 1)
      divisionLength := some { spread := .normal 3 (1 / 10) }
      partitions := partitions
      shares := shares
      initialProperties := fun _ => some { spread := .constant 5 }
      death := some (.binary .less (.property ⟨0, by decide⟩) (.constant 1))
      founders := [{}] }
  environment := { device := chamber, media := fun _ => { diffusion := ⟨50, by norm_num⟩ } }

#guard (plasmids [[0, 1]] [2]).validates
#guard (plasmids [[0], [1]] []).validates
-- a property that is dealt out twice has no one value
#guard !(plasmids [[0, 1]] [1]).validates
#guard !(plasmids [[0], [0, 1]] []).validates

/-- Names with two counts and up to four reactions. -/
def reacting : Vocabulary := { names with properties := 2, reactions := 4 }

/-- The number of the first kind of molecule, and that of the second. -/
def count (p : Fin 2) : Rule reacting := .property p

/-- What a reaction adds to each count, and its rate. -/
def reaction (first second : ℤ) (propensity : Rule reacting) : Option (Reaction reacting) :=
  some ⟨![first, second], propensity⟩

/-- Cells that grow, divide, and play out reactions among two counts, which they share out. -/
def molecules (reactions : Fin 4 → Option (Reaction reacting))
    (growth : Rule reacting := .constant 1) : Model where
  names := reacting
  strain _ :=
    { growth := some growth
      divisionLength := some { spread := .normal 3 (1 / 10) }
      shares := [(0 : Fin 2), (1 : Fin 2)]
      reactions := reactions
      expression := fun _ => some (.binary .subtract
        (.binary .divide (count 1) (.cell .volume)) (.species (0 : Fin 1)))
      founders := [{}] }
  environment := { device := chamber, media := fun _ => { diffusion := ⟨50, by norm_num⟩ } }

-- a gene that is read at random into messages, and they into proteins, which decay
#guard (molecules ![reaction 1 0 (.constant 5), reaction (-1) 0 (count 0),
  reaction 0 1 (.binary .multiply (.constant 20) (count 0)), reaction 0 (-1) (count 1)]).validates
-- a gene that its own protein switches on, at a rate that levels off
#guard (molecules ![reaction 0 1 (saturating 10 (.binary .power (count 1) (.constant 2))),
  reaction 0 (-1) (count 1), none, none]).validates
-- molecules that pair up, and pairs that come apart
#guard (molecules ![reaction 1 0 (.constant 5),
  reaction (-2) 1 (.binary .multiply (count 0) (.binary .subtract (count 0) (.constant 1))),
  reaction 1 (-1) (count 1), none]).validates
-- molecules that each make one like themselves
#guard (molecules ![reaction 1 0 (count 0), none, none, none]).validates
-- molecules that make more of themselves in pairs run away
#guard !(molecules ![reaction 1 0 (.binary .multiply (count 0) (count 0)),
  none, none, none]).isSound
-- so they do where one kind makes the other
#guard !(molecules ![reaction 1 0 (.binary .multiply (count 1) (count 1)),
  reaction 0 1 (count 0), none, none]).isSound
-- a rate that a cell's growth is part of is known only within a step
#guard !(molecules ![reaction 1 0 (.cell .volumeChangeRate), none, none, none]).isSound
-- growth in proportion to a count that a reaction adds to at a bounded rate, or to two of them
#guard (molecules ![reaction 1 0 (.constant 5), none, none, none] (count 0)).validates
#guard (molecules ![reaction 1 0 (.constant 5), reaction 0 1 (saturating 2 (count 0)), none, none]
  (.binary .add (count 0) (.binary .multiply (.constant 3) (count 1)))).validates
-- a count that makes itself, in cells that grow in proportion to the other
#guard (molecules ![reaction 1 0 (.constant 5), reaction 0 1 (count 1), none, none]
  (count 0)).validates
-- growth in proportion to the square of a count, or to the product of two, can run away
#guard !(molecules ![reaction 1 0 (.constant 5), none, none, none]
  (.binary .multiply (count 0) (count 0))).isSound
#guard !(molecules ![reaction 1 0 (.constant 5), reaction 0 1 (.constant 5), none, none]
  (.binary .multiply (count 0) (count 1))).isSound
-- growth in proportion to a count that is made in proportion to another
#guard (molecules ![reaction 1 0 (.constant 5), reaction 0 1 (count 0), none, none]
  (count 1)).validates
-- a count that is made in proportion to the square of the other, or that makes itself, directly or
-- through the other, is refused
#guard !(molecules ![reaction 1 0 (.constant 5),
  reaction 0 1 (.binary .multiply (count 0) (count 0)), none, none] (count 1)).isSound
#guard !(molecules ![reaction 1 0 (count 1), reaction 0 1 (count 0), none, none]
  (count 1)).isSound
#guard !(molecules ![reaction 1 0 (count 0), none, none, none] (count 0)).isSound
#guard (molecules ![reaction 1 0 (.constant 5), none, none, none]
  (saturating 1 (count 0))).validates

/-- Names with two strains. -/
def paired : Vocabulary := { names with strains := 2 }

/-- The level of the species, where there are two strains. -/
def level : Rule paired := .species (0 : Fin 1)

/-- The level of the signal, where there are two strains. -/
def signal : Rule paired := .signal (0 : Fin 1)

/-- A culture whose cells become persisters, which do not grow, as they gather a species,
if no other condition is said. The changes that lead a persister back are stated. -/
def persisters (back : List (Transition paired))
    (on : Rule paired := .binary .greater level (.constant 1)) : Model where
  names := paired
  strain := ![
    { growth := some (.constant 1)
      expression := fun _ => some (.binary .subtract (.constant 2) level)
      divisionLength := some { spread := .normal 3 (1 / 10) }
      transitions := [⟨(1 : Fin 2), .condition on⟩]
      founders := [{}] },
    { transitions := back }]
  environment := { device := chamber, media := fun _ => { diffusion := ⟨50, by norm_num⟩ } }

#guard (persisters []).validates
-- changes that lead back could follow each other without end
#guard !(persisters [⟨(0 : Fin 2), .condition (.binary .greater level (.constant 1))⟩]).isSound
-- unless the level has to fall in between, however little
#guard (persisters [⟨(0 : Fin 2), .condition (.binary .less level (.constant (9 / 10)))⟩]).validates
#guard (persisters [⟨(0 : Fin 2), .condition
  (.binary .minimum (.binary .lessEqual level (.constant (9 / 10)))
    (.binary .greater (.cell .length) (.constant 2)))⟩]).validates
-- at one level, or where one condition may be met without the other, it need not
#guard !(persisters [⟨(0 : Fin 2), .condition (.binary .less level (.constant 1))⟩]).unwinds
#guard !(persisters [⟨(0 : Fin 2), .condition
  (.binary .maximum (.binary .less level (.constant (9 / 10)))
    (.binary .greater (.cell .length) (.constant 2)))⟩]).unwinds
-- the length of the cell may be what has to change in between
#guard (persisters [⟨(0 : Fin 2), .condition (.binary .less (.cell .length) (.constant 2))⟩]
  (.binary .greater (.cell .length) (.constant 3))).validates
#guard !(persisters [⟨(0 : Fin 2), .condition (.binary .less (.cell .length) (.constant 3))⟩]
  (.binary .greater (.cell .length) (.constant 3))).unwinds
-- so may a product, or a share that is made of levels without a jump
#guard (persisters [⟨(0 : Fin 2), .condition
    (.binary .less (.binary .multiply level (.cell .length)) (.constant 2))⟩]
  (.binary .greater (.binary .multiply level (.cell .length)) (.constant 3))).validates
#guard (persisters [⟨(0 : Fin 2), .condition
    (.binary .less (saturating 1 level) (.constant (1 / 4)))⟩]
  (.binary .greater (saturating 1 level) (.constant (1 / 2)))).validates
-- but a change that neighbors bring takes time, so it may lead back, and at any rate and reach
#guard (persisters [⟨(0 : Fin 2), .neighbors [(0 : Fin 2)] 1⟩]).validates
#guard (persisters
  [⟨(0 : Fin 2), .neighbors [(0 : Fin 2), (1 : Fin 2)] 1000 ⟨20, by norm_num⟩⟩]).validates

/-- A colony that senses its density. All cells release a signal. They switch to another strain
on one condition, that there is more of it than `1` if nothing else is said, and back on another.
`inside` says how fast the signal diffuses within cells. -/
def quorum (back : Rule paired) (inside : {d : ℚ // 0 < d ∧ d ≤ 1} := ⟨1, by norm_num⟩)
    (on : Rule paired := .binary .greater signal (.constant 1)) : Model where
  names := paired
  strain := ![
    { growth := some (.constant 1)
      exchange := fun _ => some (.constant 1)
      divisionLength := some { spread := .normal 3 (1 / 10) }
      transitions := [⟨(1 : Fin 2), .condition on⟩]
      diffusionInside := inside
      founders := [{}] },
    { exchange := fun _ => some (.constant 1)
      transitions := [⟨(0 : Fin 2), .condition back⟩]
      diffusionInside := inside }]
  environment := { device := chamber, media := fun _ => { diffusion := ⟨50, by norm_num⟩ } }

-- the signal has to fall before a cell switches back
#guard (quorum (.binary .less signal (.constant (1 / 2)))).validates
#guard !(quorum (.binary .less signal (.constant 1))).unwinds
-- a species says nothing of the signal
#guard !(quorum (.binary .less level (.constant (1 / 2)))).unwinds
-- cells that slow the signal do not change that
#guard (quorum (.binary .less signal (.constant (1 / 2))) ⟨1 / 4, by norm_num⟩).validates
-- a sum may keep the conditions apart, in whatever order it is written
#guard (quorum (.binary .less (.binary .add level signal) (.constant 1))
  (on := .binary .greater (.binary .add signal level) (.constant 2))).validates
#guard !(quorum (.binary .less (.binary .add level signal) (.constant 2))
  (on := .binary .greater (.binary .add signal level) (.constant 2))).unwinds
-- and so may the difference between two levels, or the place of the cell
#guard (quorum (.binary .less signal level)
  (on := .binary .greater signal (.binary .add level (.constant 1)))).validates
#guard (quorum (.binary .less (.cell .x) (.constant 0))
  (on := .binary .greater (.cell .x) (.constant 1))).validates

/-- Three strains: recipients of a plasmid, donors, and what a recipient becomes of it. A recipient
takes the plasmid from any cell that has it, and one that has it may lose it as it gathers a
species. -/
def conjugation (loses : Bool) : Model where
  names := { names with strains := 3 }
  strain := ![
    { growth := some (.constant 1)
      divisionLength := some { spread := .normal 3 (1 / 10) }
      transitions := [⟨(2 : Fin 3), .neighbors [(1 : Fin 3), (2 : Fin 3)] 5⟩]
      founders := [{}] },
    { growth := some (.constant 1)
      divisionLength := some { spread := .normal 3 (1 / 10) }
      founders := [{ position := ![2, 0, 0] }] },
    { growth := some (.constant (1 / 2))
      expression := fun _ => some (.binary .subtract (.constant 2) (.species (0 : Fin 1)))
      divisionLength := some { spread := .normal 3 (1 / 10) }
      transitions := if loses then
        [⟨(0 : Fin 3), .condition (.binary .greater (.species (0 : Fin 1)) (.constant 1))⟩]
      else [] }]
  environment := { device := chamber, media := fun _ => { diffusion := ⟨50, by norm_num⟩ } }

#guard (conjugation false).validates
-- a loop that takes one contact to close is no loop of conditions
#guard (conjugation true).validates

/-- Cells that shed particles of matrix at a rate, and what the matrix does. -/
def shedders (rate : Rule paired) (matrix : Strain paired) : Model where
  names := paired
  strain := ![
    { growth := some (.constant 1)
      divisionLength := some { spread := .normal 3 (1 / 10) }
      shedding := ![none, some rate]
      founders := [{}] },
    matrix]
  environment := { device := chamber, media := fun _ => { diffusion := ⟨50, by norm_num⟩ } }

#guard (shedders (.constant (1 / 5)) { radius := ⟨1 / 4, by norm_num⟩ }).validates
-- a rate that reads what is around the cell
#guard (shedders (saturating 1 signal) {}).validates
-- matrix that dissolves on a condition, or that grows
#guard (shedders (.constant 1)
  { death := some (.binary .greater signal (.constant 1)) }).validates
#guard (shedders (.constant 1) { growth := some (.constant 1) }).validates
-- a rate that jumps
#guard !(shedders (.select (.binary .less signal (.constant 1)) (.constant 1) (.constant 0))
  {}).isSound
-- matrix that releases the signal by which it is shed: the more there is, the faster it is made
#guard !(shedders signal { exchange := fun _ => some (.constant 1) }).isSound
#guard (shedders (saturating 1 signal) { exchange := fun _ => some (.constant 1) }).validates
-- matrix that sheds matrix of its own kind
#guard !(shedders (.constant 1) { shedding := ![none, some (.constant 1)] }).isSound

/-- Cells that hold on to their own kind and to matrix, each with the force it states, and matrix
that holds on to the cells with another. -/
def sticky (own matrix back : Option Positive) (mechanics : Mechanics := {}) : Model where
  names := paired
  strain := ![
    { growth := some (.constant 1)
      divisionLength := some { spread := .normal 3 (1 / 10) }
      shedding := ![none, some (.constant (1 / 5))]
      cohesion := ![own, matrix]
      founders := [{}] },
    { radius := ⟨1 / 4, by norm_num⟩, cohesion := ![back, none] }]
  environment := { device := chamber, media := fun _ => { diffusion := ⟨50, by norm_num⟩ } }
  mechanics := mechanics

/-- A force of a hundred. -/
def hundred : Positive := ⟨100, by norm_num⟩

#guard (sticky (some hundred) (some hundred) none).validates
#guard (sticky none none (some hundred)).validates
-- either strain of a pair states the force, and not both
#guard !(sticky none (some hundred) (some hundred)).isSound
-- a force that the spring of a contact does not reach before the cells are apart
#guard !(sticky (some ⟨1000, by norm_num⟩) none none).isSound
#guard (sticky (some ⟨1000, by norm_num⟩) none none
  { contactStiffness := ⟨20000, by norm_num⟩ }).validates
-- cells that do not push cannot pull
#guard !(sticky (some hundred) none none { enabled := false }).isSound

/-- The culture in a chamber with a floor that its cells stick to, by links that bind within the
stated reach. -/
def gripping (reach : ℚ≥0) (mechanics : Mechanics := {}) : Model :=
  { culture with
    environment := { culture.environment with
      adhesion := { strength := 10, reach, bindingRate := 2, unbindingRate := 1, forceScale := 5,
                    sites := 8 } }
    mechanics := mechanics }

#guard (gripping (1 / 20)).validates
-- a pole that binds only where it touches does so at a rate that jumps
#guard !(gripping 0).isSound
-- cells that do not push are not held either
#guard !(gripping (1 / 20) { enabled := false }).isSound

/-- The same culture with daughters that lie across their parent, or any way. -/
def crossing (axis : DivisionAxis) : Model :=
  { pushing with strain := fun _ => { cell with divisionAxis := axis } }

#guard (crossing .across).validates
#guard (crossing .any).validates

/-- The same culture with a founder that nothing moves. -/
def held : Model :=
  { pushing with strain := fun _ => { cell with founders := [{ fixed := true }] } }

#guard held.validates

/-- The culture in a sphere of the stated radius. -/
def inSphere (radius : Positive) : Model :=
  { pushing with
    environment := { pushing.environment with
      device := .chamber [.sphere ![3, 3, 3] radius true] (some { shape := fun _ => 8 })
        false [] } }

#guard (inSphere ⟨4, by norm_num⟩).validates
#guard !(inSphere ⟨1 / 2, by norm_num⟩).isSound

/-- The culture in a box of the stated half-width about its lattice, whose walls block signals. -/
def walled (half : Positive) : Model :=
  { pushing with
    environment := { pushing.environment with
      device := .chamber [.box ![9 / 2, 9 / 2, 9 / 2] (fun _ => half) true]
        (some { shape := fun _ => 10 }) true [] } }

#guard (walled ⟨5, by norm_num⟩).validates
#guard (walled ⟨4, by norm_num⟩).validates

/-- The culture among walls that signals do not pass, in a chamber with the stated ports. -/
def among (walls : List Wall) (ports : List (Port names)) : Model :=
  { pushing with
    environment := { pushing.environment with
      device := .chamber walls (some { shape := fun _ => 10 }) true ports } }

/-- A pillar of the stated half height. -/
def pillar (half : Positive) : Wall := .cylinder ![7, 7, 9 / 2] ⟨1, by norm_num⟩ half false

/-- The culture around a pillar that stands from the floor to the ceiling. -/
def aroundPillar (ports : List (Port names)) : Model := among [pillar ⟨5, by norm_num⟩] ports

#guard (aroundPillar []).validates

/-- Two opposite ports, the first of which holds a pressure or states a speed. -/
def across (statesSpeed : Bool) : List (Port names) :=
  [{ side := ⟨0, false⟩, statesSpeed, value := { initial := 10 } }, { side := ⟨0, true⟩ }]

-- fluid that a pressure drives goes around the pillar
#guard (aroundPillar (across false)).validates
-- and so does fluid that a stated speed drives
#guard (aroundPillar (across true)).validates

/-- The culture around the pillar, in a flow that answers its cells. -/
def answered (statesSpeed : Bool) : Model :=
  { aroundPillar (across statesSpeed) with flowFeedback := { enabled := true } }

-- the flow may answer the cells where a port states its speed, and its cells push
#guard (answered true).validates
#guard !{ answered true with mechanics := { enabled := false } }.isSound
-- links hold cells in a flow that answers them, too
#guard { answered true with environment := { (answered true).environment with
  adhesion := (gripping (1 / 20)).environment.adhesion } }.validates
-- between two pressures the cells could turn it around, which makes no difference where the same
-- medium enters and leaves
#guard (answered false).validates

/-- The same culture between two pressures, where a medium enters that is not the one that leaves,
unless each port states what stands outside. Its cells may swim. -/
def turned (stated : Option ℚ≥0) (swimming : Option (Rule names) := none) : Model :=
  let ports := (across false).map fun port => { port with media := fun _ => stated }
  let model := { aroundPillar ports with flowFeedback := { enabled := true } }
  { model with
    strain := fun s => { model.strain s with swimming }
    environment := { model.environment with
      media := fun k => { model.environment.media k with inlet := { initial := 5 } } } }

-- the media outside follow the flow gradually, and the flow follows the places of the cells
#guard (turned none).validates
#guard (turned none (some (.constant 20))).validates
-- cells that swim by a signal could turn the flow around as fast as the signal changes
#guard (turned none (some (saturating 1 nutrient))).isSound
#guard !(turned none (some (saturating 1 nutrient))).isCovered
-- and so could cells that swim by how fast they grow
#guard !(turned none (some (.cell .growthRate))).isCovered
-- which makes no difference where each port states what stands outside
#guard (turned (some 1) (some (saturating 1 nutrient))).validates

/-- A port in part of a side, which states a speed or holds a pressure. -/
def opening (side : Side) (start stop : ℚ) (statesSpeed := false) : Port names :=
  { side, span := some (start, stop), statesSpeed, value := { initial := 10 } }

/-- Two ports on one side, the second of which begins at the stated place, and one that takes the
whole of the opposite side. -/
def forked (start : ℚ) : List (Port names) :=
  [opening ⟨0, false⟩ (-1 / 2) 3 true, opening ⟨0, false⟩ start (19 / 2) true,
    { side := ⟨0, true⟩ }]

/-- The culture around the pillar between ports that were trimmed to the fluid beside them. -/
def trimmed (ports : List (Port names)) : Bool :=
  (aroundPillar ports).resolved.isSound && (aroundPillar ports).resolved.isCovered

-- ports that do not touch may lie on one side, and two streams may meet
#guard trimmed (forked 6)
-- but not where one ends at the place where the next begins
#guard !(aroundPillar (forked 3)).isSound
-- nor may two whole sides that meet at an edge be open
#guard !(aroundPillar [{ side := ⟨0, false⟩ }, { side := ⟨1, false⟩ }]).isSound
-- ports on two such sides that stay clear of the edge may
#guard trimmed [opening ⟨0, false⟩ 4 8 true, opening ⟨1, false⟩ 4 8]
-- one of the ports has to hold a pressure
#guard !(aroundPillar [opening ⟨0, false⟩ 4 8 true, opening ⟨1, false⟩ 4 8 true]).isSound
-- where all ports but one state their speeds the flow may answer the cells
#guard { aroundPillar (forked 6) with flowFeedback := { enabled := true } }.resolved.isCovered
-- a port of a chamber opens its whole side, as in the engine
#guard !(aroundPillar (forked 6)).validates

/-- The culture around the pillar between two opposite ports, the first of which states the speed
one through its hundred units of area. Each opens onto the reservoir of its number, if it has one,
and both reservoirs are fed at the stated flow. -/
def supplied (first second : Option ℕ) (feedFlow : ℚ≥0) (speed : Schedule := { initial := 1 }) :
    Model :=
  let model := aroundPillar [
    { side := ⟨0, false⟩, statesSpeed := true, value := speed, reservoir := first },
    { side := ⟨0, true⟩, reservoir := second }]
  let tank : Reservoir names := { volume := ⟨1000, by norm_num⟩, feedFlow, feed := fun _ => 1 }
  { model with environment := { model.environment with reservoirs := [tank, tank] } }

-- fluid may go around a loop through a reservoir that is never fed
#guard (supplied (some 0) (some 0) 0).validates
-- one that the fluid comes from lasts if its feed replaces what is drawn
#guard (supplied (some 0) none 100).validates
#guard !(supplied (some 0) none 99).isSound
#guard !(supplied (some 0) (some 1) 99).isSound
-- one that the fluid goes to needs no feed
#guard (supplied none (some 1) 0).validates
-- unless the flow turns around at some time
#guard !(supplied none (some 1) 0 { initial := 1, changes := [(5, -1)] }).isSound
#guard (supplied none (some 1) 100 { initial := 1, changes := [(5, -1)] }).validates

/-- The same with a pressure in each port, in a fluid of which one unit of pressure drives ten units
of volume at the most through the ten units of length and the hundred of cross-section. -/
def driven (first second : Schedule) (feedFlow : ℚ≥0) (more : List (Port names) := []) : Model :=
  let model := aroundPillar ([{ side := ⟨0, false⟩, value := first, reservoir := some 0 },
    { side := ⟨0, true⟩, value := second }] ++ more)
  { model with environment := { model.environment with
      viscosity := ⟨25 / 3, by norm_num⟩
      reservoirs := (supplied none none feedFlow).environment.reservoirs } }

-- between two pressures a reservoir lasts if its feed replaces the most that they drive
-- which only the difference between the two tells
#guard (driven { initial := 3 } { initial := 0 } 30).validates
#guard !(driven { initial := 3 } { initial := 0 } 29).isSound
#guard (driven { initial := 103 } { initial := 100 } 30).validates
-- one that the fluid goes to needs none
#guard (driven { initial := 0 } { initial := 3 } 0).validates
-- a schedule counts by the greatest difference that it lists
#guard !(driven { initial := 3, changes := [(5, 4)] } { initial := 0 } 30).isSound
#guard (driven { initial := 3, changes := [(5, 4)] } { initial := 0 } 40).validates
-- the cells of a flow that answers them may drive any amount
#guard !{ driven { initial := 3 } { initial := 0 } 30 with
  flowFeedback := { enabled := true } }.isSound
-- and where the other ports hold two pressures the check cannot tell
#guard !(driven { initial := 3 } { initial := 0 } 1000
  [{ side := ⟨1, false⟩, span := some (4, 6), value := { initial := 1 } }]).isSound

/-- A pillar that hangs from the ceiling to the stated height above the floor. -/
def hanging (height : Positive) : Wall :=
  .cylinder ![7, 7, 19 / 2 + height - 1 / 2] ⟨1, by norm_num⟩ ⟨19 / 2, by norm_num⟩ false

-- fluid passes under a pillar that hangs from the ceiling
#guard (among [hanging ⟨2, by norm_num⟩] (across true)).validates
-- under and over a pillar that hangs in between there are two depths, and a flow goes by one
#guard !(among [pillar ⟨2, by norm_num⟩] (across false)).isSound
-- in still fluid it makes no difference
#guard (among [pillar ⟨2, by norm_num⟩] []).validates

/-- A box that lowers the ceiling of the chamber and leaves its sides open. -/
def lowered : Wall :=
  .box ![9 / 2, 9 / 2, 4] ![⟨6, by norm_num⟩, ⟨6, by norm_num⟩, ⟨9 / 2, by norm_num⟩] true

-- a pillar stands in a lowered chamber if it reaches the lowered ceiling
#guard (among [lowered, pillar ⟨5, by norm_num⟩] (across true)).validates

/-- A wall across the whole channel. -/
def dam : Wall :=
  .box ![8, 9 / 2, 9 / 2] ![⟨1 / 2, by norm_num⟩, ⟨6, by norm_num⟩, ⟨6, by norm_num⟩] false

-- between pressures the fluid behind a dam is at rest, and no speed can be stated there
#guard (among [dam] (across false)).validates
#guard (among [dam] (across true)).isSound
#guard !(among [dam] (across true)).isCovered

/-! ### Layouts -/

/-- A box of fluid from the floor to the height `H`. -/
def drawn (a b c d : ℚ) (H : ℚ := 6) : Drawn := (![a, b, 0], ![c, d, H])

/-- A channel with two rooms beside it, which a passage joins around an island. -/
def rooms : List Drawn :=
  [drawn 0 0 40 240, drawn 40 105 160 135, drawn 80 20 120 105, drawn 40 200 160 220,
    drawn 140 135 160 200]

/-- The center and the half extents of each box among some walls. -/
def corners (walls : List Wall) : List (List ℚ) :=
  walls.filterMap fun wall => match wall with
    | .box center half _ => some (List.ofFn center ++ List.ofFn fun i => (half i : ℚ))
    | _ => none

-- the walls that the engine builds for it
#guard corners ((Layout.walls rooms ![160, 240] 10 6).getD []) =
  [[105, 5, 3, 65, 15, 13], [60, 125 / 2, 3, 20, 85 / 2, 13], [145, 125 / 2, 3, 25, 85 / 2, 13],
    [90, 335 / 2, 3, 50, 65 / 2, 13], [105, 235, 3, 65, 15, 13], [80, 120, 3, 80, 120, 3]]

/-- The culture in a layout with ports at the two ends of a channel, the first of which states a
speed. -/
def laidOut (boxes : List Drawn) (span : Option (ℚ × ℚ) := none) (resolvedFlow := false) :
    Model :=
  { pushing with
    environment := { pushing.environment with
      device := .layout boxes ![⟨160, by norm_num⟩, ⟨240, by norm_num⟩] 10
        [{ side := ⟨1, false⟩, span, statesSpeed := true, value := { initial := 20 } },
          { side := ⟨1, true⟩ }] resolvedFlow } }

#guard (laidOut rooms).validates
-- a flow that is resolved over the depth is a matter of the fluid, in the same chamber
#guard (laidOut rooms (resolvedFlow := true)).validates
#guard (laidOut rooms (resolvedFlow := true)).resolved.environment.noSlip
#guard !(laidOut rooms).resolved.environment.noSlip
-- a span that takes in all the fluid at the side is as good as none
#guard (laidOut rooms (some (0, 50))).validates
-- and one that takes in a part of it opens that part
#guard (laidOut rooms (some (10, 30))).validates
-- a port has to open onto fluid, and a box to lie in the window
#guard !(laidOut rooms (some (50, 60))).environment.device.isDrawn
#guard !(laidOut (drawn 0 0 170 10 :: rooms)).environment.device.isDrawn

/-- A port at the lower end of the channel, which opens a span and states a speed. -/
def inlet (start stop speed : ℚ) : Port names :=
  { side := ⟨1, false⟩, span := some (start, stop), statesSpeed := true,
    value := { initial := speed } }

/-- The culture in a layout with two inlets side by side, the second of which begins at the stated
place, and an outlet at the other end. -/
def merging (start : ℚ) : Model :=
  { laidOut rooms with
    environment := { pushing.environment with
      device := .layout rooms ![⟨160, by norm_num⟩, ⟨240, by norm_num⟩] 10
        [inlet 0 15 20, inlet start 40 0, { side := ⟨1, true⟩ }] false } }

-- two streams run side by side, if wall stands between their ports
#guard (merging 25).validates
#guard !(merging 15).resolved.isSound

-- the outlet medium stands outside a port of a layout that states the speed zero
#guard (merging 25).resolved.environment.device.ports.all (!·.feedsAtRest)

/-- Boxes of several heights, some of which overlap. -/
def steps : List Drawn :=
  [drawn 0 0 40 240, drawn 40 105 160 135 2, drawn 80 20 120 105 2, drawn 100 120 140 200 4,
    drawn 20 30 60 50 3]

-- the walls that the engine builds for them
#guard corners ((Layout.walls steps ![160, 240] 10 6).getD []) =
  [[105, 5, 3, 65, 15, 13], [60, 25, 3, 20, 5, 13], [100, 125 / 2, 9, 20, 85 / 2, 7],
    [145, 125 / 2, 3, 25, 85 / 2, 13], [50, 40, 19 / 2, 10, 10, 13 / 2], [70, 40, 3, 10, 10, 13],
    [60, 155 / 2, 3, 20, 55 / 2, 13], [105, 225 / 2, 9, 65, 15 / 2, 7],
    [70, 255 / 2, 9, 30, 15 / 2, 7], [120, 160, 10, 20, 40, 6], [155, 255 / 2, 9, 15, 15 / 2, 7],
    [70, 335 / 2, 3, 30, 65 / 2, 13], [155, 335 / 2, 3, 15, 65 / 2, 13], [105, 225, 3, 65, 25, 13],
    [80, 120, 3, 80, 120, 3]]
#guard (laidOut steps).validates
-- fluid gets through a neck that is lower than the channel on either side
#guard (laidOut [drawn 0 0 40 100, drawn 0 100 40 120 1, drawn 0 120 40 240]).validates
-- a channel that ends in a wall cannot carry a speed
#guard !(laidOut [drawn 0 0 40 100, drawn 0 120 40 240]).resolved.isCovered

/-- The culture in a dish of the stated radius, which is no deeper than a cell is wide. -/
def inDish (radius : Positive) : Model :=
  { pushing with
    environment := { pushing.environment with
      device := .dish radius ⟨1, by norm_num⟩ ![3, 3, 3] } }

#guard (inDish ⟨30, by norm_num⟩).validates
#guard !(inDish ⟨1 / 2, by norm_num⟩).isSound

/-! ### One condition broken at a time -/

/-- The culture with another strain. -/
def cultureOf (strain : Strain names) : Model := { culture with strain := fun _ => strain }

/-- The culture whose species follows a rate. -/
def followed (rate : Rule names) : Model := cultureOf { cell with expression := fun _ => some rate }

/-- A rate that runs away, `y²`. -/
def square : Rule names := .binary .multiply y y

#guard !(followed square).isSound

/-- The same rate with a limit, `y² / (1 + y²)`. -/
def hill : Rule names := saturating 1 (.binary .power y (.constant 2))

#guard (followed hill).validates

/-- A runaway behind a factor that bounds it only while the level is positive, `y² exp((-y)³)`, is
beyond the check, and is refused. -/
def damped : Rule names :=
  .binary .multiply square (.unary .exponential (.binary .power (.unary .negate y) (.constant 3)))

#guard !(followed damped).isSound

/-- A rate that jumps at a level. -/
def switch : Rule names :=
  .select (.binary .less y (.constant 1)) (.constant 1) (.constant 0)

#guard !(followed switch).isSound

/-- A power below one of what can be zero, `√y`. -/
def root : Rule names := .binary .power y (.constant (1 / 2))

#guard !(followed root).isSound

/-- A level that falls though there is nothing left of it. -/
def drain : Rule names := .constant (-1)

#guard !(followed drain).isSound

/-- A quotient by what can be zero. -/
def inverse : Rule names := .binary .divide (.constant 1) y

#guard !(followed inverse).isSound

/-- Uptake that goes on where nothing is left. -/
def hungry : Strain names := { cell with exchange := fun _ => some (.constant (-1)) }

#guard !(cultureOf hungry).isSound

/-- Growth that follows a signal without a limit. Cells that release the signal then run away,
although each releases a constant amount: the more of them there are, the more they release. Cells
that only take it up do not. -/
def boundless (exchange : Rule names) : Strain names :=
  { cell with growth := some nutrient, exchange := fun _ => some exchange }

#guard !(cultureOf (boundless (.constant 1))).isSound

/-- Uptake in proportion to the signal. -/
def uptake : Rule names := .unary .negate nutrient

#guard (cultureOf (boundless uptake)).validates

/-- A cell that grows by what it holds of a species, whose daughters inherit `least` to `greatest`
times the level of their parent. -/
def heir (least greatest : ℚ) : Strain names :=
  { cell with
    growth := some y
    exchange := fun _ => none
    expression := fun _ => none
    inheritance := fun _ => some { spread := .uniform least greatest } }

/- Daughters that hold three times what their parent held divide sooner than it did, and theirs
sooner still, so that infinitely many divisions fall in a finite time. -/
#guard !(cultureOf (heir 3 5)).isSound

#guard (cultureOf (heir (1 / 2) 1)).validates

/-- A cell that grows faster the farther out it lies. -/
def outward (growth : Rule names) : Strain names :=
  { cell with
    growth := some growth
    exchange := fun _ => none
    divisionLength := some { spread := .constant 3 } }

/- Each division places a daughter a step farther out, where it divides sooner, so that the edge of
the colony is infinitely far away in a finite time. -/
#guard !(cultureOf (outward (.unary .exponential (.cell .x)))).isSound

/- Growth that a place changes between limits does not run away. -/
#guard (cultureOf (outward (.unary .exponential
  (.unary .negate (.binary .power (.cell .x) (.constant 2)))))).validates

/-- The culture whose cells die on a condition. Equality with a level that varies is not one, and a
level that is passed is. -/
def dies (condition : Rule names) : Model := cultureOf { cell with death := some condition }

#guard !(dies (.binary .equal y (.constant 1))).isSound

#guard (dies (.binary .greater y (.constant 3))).validates

/-! ### Steady conditions -/

/-- **A steady condition does not hold on its boundary**: a cell that dies when it has less than one
copy of a plasmid lives when it has one. -/
example {scope : Scope Empty Empty Unit} (one : scope.property () = 1) :
    (Expression.binary .less (.property ()) (.constant 1) :
      Expression Empty Empty Unit).margin scope < 0 := by
  simp [Expression.margin, Expression.isSteady, Expression.value, BinaryOp.apply,
    Expression.verdict, one]

end Documents
