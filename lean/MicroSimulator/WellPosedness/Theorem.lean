module

public import MicroSimulator.Document.Accepted /- quorum, crowd -/
public import MicroSimulator.WellPosedness.Continuity.Dependence /- eventually_reaches -/
public import MicroSimulator.WellPosedness.Measurability.Outcome /- outcome -/
public import MicroSimulator.Document.Check.Read /- File -/
public import MicroSimulator.WellPosedness.Goal /- EveryValidModelIsWellPosed -/
public import MicroSimulator.WellPosedness.InTime /- isWellPosed_of_capped -/

/-!
# Every valid model is well-posed

> Every Model document that passes validation describes a well-posed mathematical model.

`everyValidModelIsWellPosed` proves it for the documents that `Model.validates` accepts. A document
that passes has one history for almost all draws, one distribution of states at each time, and
depends continuously on its start wherever its thresholds are crossed cleanly. Its user proves
nothing. The check is a computation, and this theorem says what its answer means.
`isWellPosed_quorum` applies it to a document, whose check Lean computes, and `isWellPosed_crowd` to
one whose cells push on each other and on the walls of a box.
-/

@[expose] public section

open MeasureTheory

namespace MicroSimulator

namespace Model

variable {model : Model}

/-- **A sound document has one distribution** at each time: the state that it reaches is a
measurable function of the draws. -/
theorem exists_outcome (sound : model.isSound) (covered : model.isCovered) :
    ∀ start ∈ model.starts, ∀ T ≥ start.t,
      ∃ outcome : Draws model.names.Chance → model.State, AEMeasurable outcome Draws.law ∧
        ∀ᵐ draws ∂Draws.law, model.coupled.Reaches draws start T (outcome draws) := by
  intro start allowed T later
  obtain ⟨limits, reach, inRange⟩ := IsStart.exists_inRange sound allowed
  refine ⟨fun draws => outcome T draws start,
    (stronglyMeasurable_outcome sound covered ⟨reach, inRange⟩ later).measurable.aemeasurable, ?_⟩
  filter_upwards [existsUnique_reaches sound covered start allowed] with draws one
  obtain ⟨stop, reaches⟩ := (one T later).exists
  have ends : outcome T draws start = stop := by
    obtain ⟨_, _, history, rfl⟩ := reaches
    exact outcome_eq sound covered ⟨reach, inRange⟩
      (Path.of_isHistory sound covered ⟨reach, inRange⟩ history (clean := False) nofun)
  exact ends ▸ reaches

/-- **A sound document is well-posed**, if the theorem speaks of what it states. -/
theorem isWellPosed_of_isSound (sound : model.isSound) (covered : model.isCovered) :
    model.coupled.IsWellPosed model.starts where
  existsUnique := existsUnique_reaches sound covered
  measurable := exists_outcome sound covered
  continuous := eventually_reaches sound covered

/-- **A valid document describes a well-posed model.** Where all its cells divide in time, the check
has looked at the document in which growth takes no cell for longer than some cap. That one is sound
for every cap, and so well-posed, and `isWellPosed_of_capped` concludes. -/
theorem isWellPosed_of_validates (valid : model.validates) : model.IsWellPosed := by
  obtain ⟨sound, covered⟩ := isSound_of_validates valid
  unfold IsWellPosed
  generalize model.resolved = model at *
  cases divides : model.dividesInTime with
  | false =>
    rw [bounded, within_eq_self _ divides] at sound
    exact isWellPosed_of_isSound sound covered
  | true =>
    rw [bounded, within_eq_capped _ divides] at sound
    have shares := exists_share_le sound
    refine isWellPosed_of_capped divides shares fun cap => isWellPosed_of_isSound ?_ ?_
    · exact (isSound_capped cap 0).trans sound
    · exact (isCovered_capped cap).trans covered

end Model

/-- **Every valid model is well-posed.** -/
theorem everyValidModelIsWellPosed : EveryValidModelIsWellPosed :=
  fun _ => Model.isWellPosed_of_validates

/-- **A model file is well-posed where nothing speaks against it.** `Document.read` takes the JSON
of a Model document to such a file, and `lake exe check_model` says whether anything does. -/
theorem Document.File.isWellPosed (file : Document.File)
    (sound : file.model.unsound file.labels = [])
    (covered : file.model.resolved.uncovered = []) : file.model.IsWellPosed :=
  everyValidModelIsWellPosed _ ((file.model.validates_iff file.labels).mpr ⟨sound, covered⟩)

/-- **A colony that counts itself is well-posed**, because its document passes the check. -/
theorem isWellPosed_quorum : Accepted.quorum.IsWellPosed :=
  everyValidModelIsWellPosed _ Accepted.validates_quorum

/-- **A colony that fills a box is well-posed**, though its cells push, slide, and slow down under
load. -/
theorem isWellPosed_crowd : Accepted.crowd.IsWellPosed :=
  everyValidModelIsWellPosed _ Accepted.validates_crowd

end MicroSimulator
