module

public import MicroSimulator.Document.Meaning.Start /- Model.starts, Model.validates -/

/-!
# Documents that pass

A theorem about every document that passes the check would be empty if none did. `quorum` is a
document that passes, `validates_quorum`, by a computation of the check on it. Its colony uses most
of what the check covers. The cells grow on a nutrient that they take up, at a rate that levels off
as the nutrient rises. They hold a species and release a signal in proportion to it, and make more
of the species the more of the signal there is, up to a limit. They divide at lengths that are
drawn, into two shares that are drawn, and die where the signal is strong.

`crowd` is the same colony in a closed box, where its cells push on each other and on the walls, and
grow more slowly the harder they are pressed. In `packed` none of them dies. Those of `steady` do
not push and grow a little even where no nutrient is left, and nothing befalls them but that they
divide. The cells of `filaments` stay joined to their daughters as well, until a pull tears them
apart. `channel` is the colony of `crowd` with two sides open, through which medium flows at a speed
and with a nutrient that change in time. `corner` opens two sides that meet at an edge instead, and
the check refuses it.

The cells of `noisy` read a gene into whole messages and these into whole proteins, one molecule at
a time and at random. In `explosive` a molecule is made at the square of the number there is, and
the check refuses it, since there would be infinitely many in finite time.

The cells of `swimmers` also swim along their axes, faster where there is more nutrient. Those of
`tumblers` turn at random times as well, more often where there is less. Those of `reporters` hold a
species at a value that the level of another one gives. A species of `paradox` is assigned one more
than its own level, and the check refuses it. The cells of `runaway` swim
faster the farther out they are, so fast that they are infinitely far away in finite time, and the
check refuses them.
-/

@[expose] public section

namespace MicroSimulator.Accepted

open Document Expression

/-- The names of the document: a nutrient and a signal, one species, and one strain. -/
def names : Vocabulary :=
  { signals := 2, species := 1, properties := 0, strains := 1 }

/-- What the cells grow on. -/
def nutrient : Fin names.signals := ⟨0, by decide⟩

/-- What the cells count each other by. -/
def signal : Fin names.signals := ⟨1, by decide⟩

/-- What the cells make the signal in proportion to. -/
def maker : Fin names.species := ⟨0, by decide⟩

/-- The level of a quantity as a share of its greatest effect, `v / (1 + v)`. -/
def saturating (v : Rule names) : Rule names :=
  .binary .divide v (.binary .add (.constant 1) v)

/-- **Cells that count each other** by a signal that they release. -/
def quorum : Model where
  names := names
  strain _ :=
    { growth := some (saturating (.signal nutrient))
      expression := fun _ => some (.binary .add (.constant (1 / 10)) (saturating (.signal signal)))
      exchange := fun k => some (if k = nutrient then
        .unary .negate (saturating (.signal nutrient)) else .species maker)
      divisionLength := some { spread := .uniform 3 4 }
      divisionFraction := some { spread := .uniform (2 / 5) (3 / 5) }
      death := some (.binary .greater (.signal signal) (.constant 100))
      founders := [{ length := 2 }, { length := 2, position := ![5, 0, 0] }] }
  environment :=
    { device := .chamber [] (some { shape := fun _ => 8 }) false []
      media := fun k =>
        { diffusion := ⟨100, by norm_num⟩, initial := if k = nutrient then 1 else 0 } }
  mechanics := { enabled := false }

/-- **The document passes the check.** -/
theorem validates_quorum : quorum.validates := by
  decide +kernel

/-- **The same cells, growing at all times**, at a rate that never falls below a tenth. They do not
die. -/
def steady : Model :=
  { quorum with
    strain := fun s =>
      { quorum.strain s with
        growth := some (.binary .add (.constant (1 / 10)) (saturating (.signal nutrient)))
        death := none } }

/-- **The document passes the check.** -/
theorem validates_steady : steady.validates := by
  decide +kernel

/-- **The same cells in a box that they fill**: they push on each other and on its sides, a surface
that they press on holds them back, and the load on a cell slows its growth. -/
def crowd : Model where
  names := names
  strain := quorum.strain
  environment :=
    { quorum.environment with
      device := .chamber [.box ![7 / 2, 7 / 2, 7 / 2] (fun _ => ⟨4, by norm_num⟩) true]
        (some { shape := fun _ => 8 }) false []
      friction := 1 / 10 }
  mechanics := { load := .exponential (1 / 100) }

/-- **The document passes the check.** -/
theorem validates_crowd : crowd.validates := by
  decide +kernel

/-- **The cells of the box, none of which dies.** -/
def packed : Model :=
  { crowd with strain := fun s => { crowd.strain s with death := none } }

/-- **The document passes the check.** -/
theorem validates_packed : packed.validates := by
  decide +kernel

/-- **The cells of the box in chains**: a division leaves its daughters joined, and a joint lets go
when it is pulled with a force of `50`. -/
def filaments : Model :=
  { crowd with strain := fun s => { crowd.strain s with jointStrength := 50 } }

/-- **The document passes the check.** -/
theorem validates_filaments : filaments.validates := by
  decide +kernel

/-- **The same cells in a channel** through which medium flows. The medium enters at a speed that
rises from `10` to `20` in the first hour, carries less nutrient from the fifth hour on, and leaves
through the opposite side. -/
def channel : Model where
  names := names
  strain := quorum.strain
  environment :=
    { device := .chamber [.box ![7 / 2, 7 / 2, 7 / 2] (fun _ => ⟨4, by norm_num⟩) true]
        (some { shape := fun _ => 8 }) false
        [{ side := ⟨0, false⟩, statesSpeed := true,
           value := { initial := 10, changes := [(0, 10), (1, 20)], ramp := true } },
          { side := ⟨0, true⟩ }]
      media := fun k =>
        { diffusion := ⟨100, by norm_num⟩
          inlet := if k = nutrient then { initial := 1, changes := [(5, 1 / 2)] }
            else { initial := 0 }
          initial := if k = nutrient then 1 else 0 } }
  mechanics := crowd.mechanics

/-- **The document passes the check.** -/
theorem validates_channel : channel.validates := by
  decide +kernel

/-- **A channel around a corner**: medium enters through one side and leaves through one that meets
it at an edge. -/
def corner : Model :=
  { channel with
    environment :=
      { channel.environment with
        device := .chamber [] (some { shape := fun _ => 8 }) false
          [{ side := ⟨0, false⟩, value := { initial := 1 } }, { side := ⟨1, false⟩ }] } }

/-- **The check refuses it.** Two pressures that meet at an edge drive an infinite flux around
it. -/
theorem not_validates_corner : corner.validates = false := by
  decide +kernel

/-- **The cells of the channel, swimming** at a speed that levels off as the nutrient rises. -/
def swimmers : Model :=
  { channel with
    strain := fun s =>
      { channel.strain s with
        swimming := some (.binary .multiply (.constant 20) (saturating (.signal nutrient))) } }

/-- **The document passes the check.** -/
theorem validates_swimmers : swimmers.validates := by
  decide +kernel

/-- **The swimming cells, tumbling** less often where there is more nutrient, so that they gather
there. -/
def tumblers : Model :=
  { swimmers with
    strain := fun s =>
      { swimmers.strain s with
        tumbling := some (.binary .subtract (.constant 2) (saturating (.signal nutrient))) } }

/-- **The document passes the check.** -/
theorem validates_tumblers : tumblers.validates := by
  decide +kernel

/-- The names of a document with one signal, one species, and two counts. -/
def expressed : Vocabulary :=
  { signals := 1, species := 1, properties := 2, strains := 1, reactions := 4 }

/-- How many messages a cell has. -/
def messages : Rule expressed := .property (0 : Fin 2)

/-- How many proteins it has. -/
def proteins : Rule expressed := .property (1 : Fin 2)

/-- **Cells that read a gene at random.** A gene is read into messages, each message into proteins,
and both decay. Each molecule goes to one of the daughters at a division. The concentration of the
protein is a species, which the cells release a signal in proportion to. -/
def noisy : Model where
  names := expressed
  strain _ :=
    { growth := some (.constant (1 / 40))
      divisionLength := some { spread := .uniform (16 / 5) (19 / 5) }
      shares := [(0 : Fin 2), (1 : Fin 2)]
      reactions := ![some ⟨![1, 0], .constant (1 / 4)⟩,
        some ⟨![-1, 0], .binary .multiply (.constant (3 / 10)) messages⟩,
        some ⟨![0, 1], .binary .multiply (.constant 6) messages⟩,
        some ⟨![0, -1], .binary .multiply (.constant (1 / 10)) proteins⟩]
      assignment := fun _ => some (.binary .divide proteins (.cell .volume))
      exchange := fun _ => some (.species (0 : Fin 1))
      founders := [{ properties := ![none, some 200] }] }
  environment :=
    { device := .chamber [] (some { shape := fun _ => 8 }) false []
      media := fun _ => { diffusion := ⟨100, by norm_num⟩ } }

/-- **The document passes the check.** -/
theorem validates_noisy : noisy.validates := by
  decide +kernel

/-- **The same cells, with messages that make each other in pairs**, at the rate `n²`. -/
def explosive : Model :=
  { noisy with
    strain := fun s =>
      { noisy.strain s with
        reactions := ![some ⟨![1, 0], .binary .multiply messages messages⟩, none, none, none] } }

/-- **The check refuses it.** From `n` messages the next comes after the time `1 / n²` on average,
and these times have a finite sum. -/
theorem not_validates_explosive : explosive.validates = false := by
  decide +kernel

/-- The names of a document with one signal and two species. -/
def reported : Vocabulary :=
  { signals := 1, species := 2, properties := 0, strains := 1 }

/-- **Cells that report the share of a species**, `q / (1 + q)`, as a species of its own. They
release the signal in proportion to it, and leave the device when it reaches nine tenths. -/
def reporters : Model where
  names := reported
  strain _ :=
    { expression := ![some (.constant 1), none]
      assignment := ![none, some (.binary .divide (.species ⟨0, by decide⟩)
        (.binary .add (.constant 1) (.species ⟨0, by decide⟩)))]
      exchange := fun _ => some (.species ⟨1, by decide⟩) }
  environment :=
    { device := .chamber [] (some { shape := fun _ => 8 }) false []
      media := fun _ => { diffusion := ⟨100, by norm_num⟩ }
      removal := some (.binary .greater (.species ⟨1, by decide⟩) (.constant (9 / 10))) }

/-- **The document passes the check.** -/
theorem validates_reporters : reporters.validates := by
  decide +kernel

/-- **Cells with a species that is one more than itself.** -/
def paradox : Model :=
  { reporters with
    strain := fun s =>
      { reporters.strain s with
        assignment := fun s => some (.binary .add (.species s) (.constant 1)) } }

/-- **The check refuses it.** No number is one more than itself. -/
theorem not_validates_paradox : paradox.validates = false := by
  decide +kernel

/-- **Cells that swim faster the farther out they are**, at the speed `x²`. -/
def runaway : Model :=
  { channel with
    strain := fun s =>
      { channel.strain s with
        swimming := some (.binary .multiply (.cell .x) (.cell .x)) } }

/-- **The check refuses it.** A cell whose axis lies along `x` moves as `x' = x²`, which reaches
infinity in finite time. -/
theorem not_validates_runaway : runaway.validates = false := by
  decide +kernel

end MicroSimulator.Accepted
