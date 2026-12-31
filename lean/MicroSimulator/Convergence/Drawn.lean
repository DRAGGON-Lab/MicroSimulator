module

public import MicroSimulator.Convergence.GridMethod /- gridStepsApproach -/
public import MicroSimulator.Convergence.Method /- stepsApproach -/
public import MicroSimulator.Convergence.Theorem /- runsApproach, of_strain -/
public import MicroSimulator.WellPosedness.Clean.Almost /- ae_path -/

/-!
# The method computes colonies whose cells divide at drawn lengths

The theorems on convergence ask that almost all histories of a document be clean. This module
proves it of the documents that `Model.drawsLengths` recognizes, whose cells may push on each other
and feel the load, follow signals, and wait for random events.

If no cell dies on a condition, `Model.neverDies`, the method computes such a document with nothing
assumed of its histories, `drawnLengthsAreComputed`. The document `Accepted.packed` is one of these,
`packedIsComputed`.

If cells die, for instance where they leave a channel, one thing is asked of almost all histories,
`Model.DiesCleanly`. A cell that comes to the condition on which she dies has to go past it, and not
just touch it. The condition is stated in the document and nothing is drawn for it, so this can
fail: a cell can be pushed to just the end of a channel and stay there. The model takes her out, and
a run that is a little off does not. All else that a clean history needs is proved,
`dyingCellsAreComputed`. No division and no random event falls together with a death, and none of
them goes wrong by itself.

The sentence is about the colony that the document founds, not about every start. If a start gave a
cell the very length to which she grows before she stalls, nothing would hold for it. The lengths at
which the founders divide are drawn from the numbers `v`, and what is said holds for almost all of
these. The other numbers of the founders, `u`, may be any.

If all cells divide in time, the convergence is to the document in which growth takes no cell for
longer than a cap, as in `Theorem`. The numbers `v` for which something goes wrong could be others
for each cap. But the caps are rational numbers, so there are countably many, and almost all `v` are
right for all of them at once, `Model.ae_approach_of_validates`.
-/

@[expose] public section

open MeasureTheory Set Topology

namespace MicroSimulator

namespace Model

open Document

/-- With a cap a document founds the same colony. -/
private theorem founding_capped (model : Model) (cap : ℚ≥0) (u : ℕ → ℕ → unitInterval) :
    (model.capped cap).founding u = model.founding u := by
  obtain ⟨_, _, ⟨device⟩⟩ := model
  cases device <;> rfl

/-- **What approaches the ends of the clean paths of all sound documents approaches those of a valid
one whose cells divide at drawn lengths**, for almost all lengths of the founders and any cap that
is large enough, if almost all of its histories have clean deaths. -/
theorem ae_approach_of_validates
    {Approach : (model : Model) → model.State → ℝ →
      (Draws model.names.Chance → model.State) → Prop}
    (approach : ∀ model : Model, model.isSound → model.isCovered →
      ∀ {start : model.State}, start ∈ model.starts → ∀ {T : ℝ}
        {outcome : Draws model.names.Chance → model.State},
          (∀ᵐ draws ∂Draws.law, ∃ n, Path draws T True start n (outcome draws)) →
            Approach model start T outcome)
    {model : Model} (valid : model.validates) (drawn : model.resolved.bounded.drawsLengths) {T : ℝ}
    (T_pos : 0 < T) (u : ℕ → ℕ → unitInterval) :
    ∀ᵐ v ∂Measure.infinitePi fun _ : ℕ => (volume : Measure unitInterval),
      ∀ outcome : Draws model.resolved.names.Chance → model.resolved.State,
        (∀ᵐ draws ∂Draws.law, model.resolved.coupled.Reaches draws
          (model.resolved.founding (withFirst u v)) T (outcome draws)) →
            ∃ cap₀, ∀ cap ≥ cap₀, (∀ᵐ draws ∂Draws.law, DiesCleanly
                (model := model.resolved.within cap) T draws
                  (model.resolved.founding (withFirst u v))) →
              Approach (model.resolved.within cap) (model.resolved.founding (withFirst u v)) T
                outcome := by
  obtain ⟨sound, covered⟩ := isSound_of_validates valid
  generalize model.resolved = model at *
  let Dies (model : Model) (start : model.State) (T : ℝ)
      (outcome : Draws model.names.Chance → model.State) : Prop :=
    (∀ᵐ draws ∂Draws.law, DiesCleanly T draws start) → Approach model start T outcome
  cases divides : model.dividesInTime with
  | false =>
    rw [bounded, within_eq_self _ divides] at sound drawn
    filter_upwards [ae_path drawn sound covered u T_pos] with v clean outcome reaches
    exact ⟨0, fun cap _ =>
      of_strain (Approach := Dies) (by simp [Model.within, divides]) fun deaths =>
        approach _ sound covered (isStart_founding sound _)
          ((clean outcome reaches).mp (deaths.mono fun _ dies path => path dies))⟩
  | true =>
    have drawn (cap) : (model.capped cap).drawsLengths := by
      rw [← within_eq_capped cap divides, drawsLengths_within]
      exact drawn
    have : Countable ℚ≥0 := inferInstanceAs (Countable {q : ℚ // 0 ≤ q})
    rw [bounded, within_eq_capped _ divides] at sound
    have sound (cap) : (model.capped cap).isSound := (isSound_capped cap 0).trans sound
    have covered (cap) : (model.capped cap).isCovered := (isCovered_capped cap).trans covered
    have shares := exists_share_le (sound 0)
    obtain ⟨Λ₀, ceilings⟩ := exists_isCeiling divides shares
    filter_upwards [ae_all_iff.mpr fun cap =>
      ae_path (drawn cap) (sound cap) (covered cap) u T_pos] with v clean outcome reaches
    obtain ⟨Λ, short, ceiling, -, cap₀, le⟩ :=
      exists_isShort ceilings (model.founding (withFirst u v))
    refine ⟨cap₀, fun cap cap_ge => ?_⟩
    have le : Λ + 1 ≤ cap := le.trans (by exact_mod_cast cap_ge)
    refine of_strain (Approach := Dies) (strain := (model.capped cap).strain)
      (by simp only [Model.within, divides]; rfl) fun deaths => approach (model.capped cap)
        (sound cap) (covered cap)
          ((founding_capped model cap _) ▸ isStart_founding (sound cap) (withFirst u v))
            (((((founding_capped model cap _) ▸ clean cap) outcome ?_)).mp
              (deaths.mono fun _ dies path => path dies))
    exact reaches.mono fun draws reaches =>
      (reaches_capped divides ceiling (by linarith) short).mpr reaches

end Model

/-- **The method computes every valid model whose cells divide at drawn lengths and die cleanly**,
from its founders and up to any time. The cells may push on each other. For almost all numbers `v`
that set the lengths at which the founders divide, whatever other numbers `u` are drawn for the
founders, and for every cap that is large enough, all runs approach the state that the model
reaches, and so do the states in which the method ends, with no signals or on grids. Of the
histories it is assumed only that almost all have clean deaths. -/
theorem dyingCellsAreComputed (model : Model) (valid : model.validates)
    (drawn : model.resolved.bounded.drawsLengths) (T : ℝ) (T_pos : 0 < T)
    (u : ℕ → ℕ → unitInterval) :
    ∀ᵐ v ∂Measure.infinitePi fun _ : ℕ => (volume : Measure unitInterval),
      let start := model.resolved.founding (Model.withFirst u v)
      ∀ outcome : Draws model.resolved.names.Chance → model.resolved.State,
        (∀ᵐ draws ∂Draws.law, model.resolved.coupled.Reaches draws start T (outcome draws)) →
          ∃ cap₀, ∀ cap ≥ cap₀,
            (∀ᵐ draws ∂Draws.law,
              Model.DiesCleanly (model := model.resolved.within cap) T draws start) →
            (model.resolved.within cap).RunsApproach start T outcome ∧
            (model.resolved.isLone → (model.resolved.within cap).StepsApproach start T outcome) ∧
            (¬ model.resolved.isLone →
              (model.resolved.within cap).GridStepsApproach start T outcome) :=
  Model.ae_approach_of_validates
    (Approach := fun model start T outcome => model.RunsApproach start T outcome ∧
      (model.isLone → model.StepsApproach start T outcome) ∧
      (¬ model.isLone → model.GridStepsApproach start T outcome))
    (fun _ sound covered _ allowed _ _ clean => by
      obtain ⟨_, inRange⟩ := Model.IsStart.exists_inRange sound allowed
      exact ⟨Model.runsApproach sound covered inRange clean,
        fun lone => Model.stepsApproach sound covered lone inRange clean,
        fun crowd => Model.gridStepsApproach sound covered crowd inRange clean⟩)
    valid drawn T_pos u

/-- **The method computes every valid model whose cells divide at drawn lengths and never die on a
condition**, in the same way. That almost all histories are clean is proved here and not assumed. -/
theorem drawnLengthsAreComputed (model : Model) (valid : model.validates)
    (drawn : model.resolved.bounded.drawsLengths) (never : model.resolved.neverDies) (T : ℝ)
    (T_pos : 0 < T) (u : ℕ → ℕ → unitInterval) :
    ∀ᵐ v ∂Measure.infinitePi fun _ : ℕ => (volume : Measure unitInterval),
      let start := model.resolved.founding (Model.withFirst u v)
      ∀ outcome : Draws model.resolved.names.Chance → model.resolved.State,
        (∀ᵐ draws ∂Draws.law, model.resolved.coupled.Reaches draws start T (outcome draws)) →
          ∃ cap₀, ∀ cap ≥ cap₀, (model.resolved.within cap).RunsApproach start T outcome ∧
            (model.resolved.isLone → (model.resolved.within cap).StepsApproach start T outcome) ∧
            (¬ model.resolved.isLone →
              (model.resolved.within cap).GridStepsApproach start T outcome) := by
  filter_upwards [dyingCellsAreComputed model valid drawn T T_pos u] with v approach
  intro start outcome reaches
  obtain ⟨cap₀, near⟩ := approach outcome reaches
  exact ⟨cap₀, fun cap cap_ge => near cap cap_ge (.of_forall fun draws =>
    Model.diesCleanly_of_neverDies ((Model.neverDies_within cap).trans never) _)⟩

/-- **The method on grids computes the colony of `packed`**, whose cells push on each other and on
the walls of a box, take up a nutrient, and count each other by a signal. -/
theorem packedIsComputed (T : ℝ) (T_pos : 0 < T) (u : ℕ → ℕ → unitInterval) :
    ∀ᵐ v ∂Measure.infinitePi fun _ : ℕ => (volume : Measure unitInterval),
      let start := Accepted.packed.resolved.founding (Model.withFirst u v)
      ∀ outcome : Draws Accepted.packed.resolved.names.Chance → Accepted.packed.resolved.State,
        (∀ᵐ draws ∂Draws.law, Accepted.packed.resolved.coupled.Reaches draws start T
          (outcome draws)) →
            ∃ cap₀, ∀ cap ≥ cap₀,
              (Accepted.packed.resolved.within cap).GridStepsApproach start T outcome := by
  have drawn : Accepted.packed.resolved.bounded.drawsLengths := by decide +kernel
  have never : Accepted.packed.resolved.neverDies := by decide +kernel
  have crowd : ¬ Accepted.packed.resolved.isLone := by decide +kernel
  filter_upwards [drawnLengthsAreComputed _ Accepted.validates_packed drawn never T T_pos u]
    with v approach
  intro start outcome reaches
  obtain ⟨cap₀, near⟩ := approach outcome reaches
  exact ⟨cap₀, fun cap cap_ge => (near cap cap_ge).2.2 crowd⟩

end MicroSimulator
