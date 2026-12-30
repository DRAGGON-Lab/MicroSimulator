module

public import MicroSimulator.Convergence.GridMethod /- gridStepsApproach -/
public import MicroSimulator.Convergence.Method /- stepsApproach -/
public import MicroSimulator.Convergence.Theorem /- runsApproach, of_strain -/
public import MicroSimulator.WellPosedness.Clean.Conditions /- ae_path_of_meetsConditions -/

/-!
# The method computes every valid model that meets its conditions cleanly

The theorems on convergence ask that almost all histories of a document be clean. In every valid
document the random events are clean of themselves, almost surely, `Model.ae_not_waitGoesWrong`. So
it is enough to ask it of the events on conditions, `Model.MeetsConditions`: a cell that comes to a
condition goes past it, meets no other just then, and does not do so at the very end.

With this the method computes every valid model, from every start and up to any time,
`everyValidModelIsComputed`. For the documents of `Clean` and `Drawn` the conditions are met
cleanly, or all but the deaths are, and nothing or less is asked of them there.

If all cells divide in time, the convergence is to the document in which growth takes no cell for
longer than a cap, as in `Theorem`, and the conditions are those of that document.
-/

@[expose] public section

open MeasureTheory Set Topology

namespace MicroSimulator

open Document

/-- **The method computes every valid model whose conditions are met cleanly.** Take any start and
any time, and the states `outcome` that the model reaches. For every cap that is large enough, if
almost all histories meet their conditions cleanly, all runs approach the outcome, and so do the
states in which the method ends, with no signals or on grids. -/
theorem everyValidModelIsComputed (model : Model) (valid : model.validates) :
    ∀ start ∈ model.resolved.starts, ∀ T,
      ∀ outcome : Draws model.resolved.names.Chance → model.resolved.State,
        (∀ᵐ draws ∂Draws.law, model.resolved.coupled.Reaches draws start T (outcome draws)) →
          ∃ cap₀, ∀ cap ≥ cap₀,
            (∀ᵐ draws ∂Draws.law,
              Model.MeetsConditions (model := model.resolved.within cap) T draws start) →
            (model.resolved.within cap).RunsApproach start T outcome ∧
            (model.resolved.isLone → (model.resolved.within cap).StepsApproach start T outcome) ∧
            (¬ model.resolved.isLone →
              (model.resolved.within cap).GridStepsApproach start T outcome) := by
  intro start allowed T outcome reaches
  obtain ⟨sound, covered⟩ := Model.isSound_of_validates valid
  generalize model.resolved = model at *
  let Approach (model : Model) (start : model.State) (T : ℝ)
      (outcome : Draws model.names.Chance → model.State) : Prop :=
    (∀ᵐ draws ∂Draws.law, Model.MeetsConditions T draws start) →
      model.RunsApproach start T outcome ∧ (model.isLone → model.StepsApproach start T outcome) ∧
        (¬ model.isLone → model.GridStepsApproach start T outcome)
  have approach (model : Model) (sound : model.isSound) (covered : model.isCovered)
      (start : model.State) (allowed : start ∈ model.starts)
      (outcome : Draws model.names.Chance → model.State)
      (reaches : ∀ᵐ draws ∂Draws.law, model.coupled.Reaches draws start T (outcome draws)) :
      Approach model start T outcome := fun meets => by
    obtain ⟨_, inRange⟩ := Model.IsStart.exists_inRange sound allowed
    have clean := (Model.ae_path_of_meetsConditions sound covered allowed reaches).mp
      (meets.mono fun _ meets path => path meets)
    exact ⟨Model.runsApproach sound covered inRange clean,
      fun lone => Model.stepsApproach sound covered lone inRange clean,
      fun crowd => Model.gridStepsApproach sound covered crowd inRange clean⟩
  cases divides : model.dividesInTime with
  | false =>
    rw [Model.bounded, Model.within_eq_self _ divides] at sound
    exact ⟨0, fun cap _ => Model.of_strain (Approach := Approach)
      (by simp [Model.within, divides]) (approach _ sound covered start allowed outcome reaches)⟩
  | true =>
    rw [Model.bounded, Model.within_eq_capped _ divides] at sound
    have shares := Model.exists_share_le sound
    obtain ⟨Λ₀, ceilings⟩ := Model.exists_isCeiling divides shares
    obtain ⟨Λ, short, ceiling, -, cap₀, le⟩ := Model.exists_isShort ceilings start
    refine ⟨cap₀, fun cap cap_ge => ?_⟩
    have le : Λ + 1 ≤ cap := le.trans (by exact_mod_cast cap_ge)
    refine Model.of_strain (Approach := Approach) (strain := (model.capped cap).strain)
      (by simp only [Model.within, divides]; rfl) (approach (model.capped cap)
        ((Model.isSound_capped cap 0).trans sound) ((Model.isCovered_capped cap).trans covered)
          start ((Model.starts_capped cap).symm ▸ allowed) outcome ?_)
    exact reaches.mono fun draws reaches =>
      (Model.reaches_capped divides ceiling (by linarith) short).mpr reaches

end MicroSimulator
