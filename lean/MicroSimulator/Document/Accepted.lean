module

public import MicroSimulator.Document.Start /- Model.starts, Model.validates -/

/-!
# Documents that pass

A theorem about every document that passes the check would be empty if none did. `quorum` is a
document that passes, `validates_quorum`, by a computation of the check on it. Its colony uses most
of what the check covers. The cells grow on a nutrient that they take up, at a rate that levels off
as the nutrient rises. They hold a species and release a signal in proportion to it, and make more
of the species the more of the signal there is, up to a limit. They divide at lengths that are
drawn, into two shares that are drawn, and die where the signal is strong.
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

end MicroSimulator.Accepted
