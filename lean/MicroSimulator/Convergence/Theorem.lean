module

public import MicroSimulator.Convergence.Distribution /- Runs.ae_tendsto -/
public import MicroSimulator.WellPosedness.Theorem /- isSound_of_validates, isHistory_capped -/

/-!
# The runs of every valid model converge

> The runs of every Model document that passes validation approach its history.

`everyValidModelConverges` is that sentence. The document is the one of
`everyValidModelIsWellPosed`, with nothing asked of it besides, and the history is the one that this
theorem gives. What a run is and how small its errors are is said by `Model.Runs`. That a method
makes such runs is another statement, which `Method` proves of documents without signals and ports.

The histories have to be clean for almost all draws, as in the third demand of well-posedness. If a
cell comes exactly to the length at which it divides and stalls there, a run with the least error
may miss the division however fine it is.

Where all cells of a document divide in time, a run is held against the document in which growth
takes no cell for longer than a cap, `Model.within`. The two have the same laws as long as no cell
is longer than the cap. The cells of the history never are if the cap is large enough, and so
neither are those of a run that is near it.
-/

@[expose] public section

open MeasureTheory Filter Topology

namespace MicroSimulator

namespace Model

open Document

variable {model : Model}

/-- **The runs of a document approach the states `outcome`** at the time `T`: for almost all draws
the run with these draws ends near the state, once its grid is fine, its steps are short, its errors
are small, and it begins near `start`. The numbers `H`, `G`, `α`, and `D₁` bound the device, what
a run has from before it begins, and the diffusivities, and `lag` is how many steps the medium
around the cells and their drag on the fluid may stay as they are. -/
def RunsApproach (model : Model) (start : model.State) (T : ℝ)
    (outcome : Draws model.names.Chance → model.State) : Prop :=
  ∃ limits : model.Limits, ∀ {lag : ℕ} {H G α D₁ : ℝ}, 0 < H → 0 < α →
    ∀ {now : ℕ → Moment model}, Tendsto now atTop (Moment.near limits start) →
      ∀ {run : ℕ → Draws model.names.Chance → Moment model},
        (∀ᵐ draws ∂Draws.law, ∀ R, ∀ᶠ j in atTop, ∃ legs,
          Runs limits draws lag H R α D₁ T G (now j) legs (run j draws)) →
        ∀ᵐ draws ∂Draws.law,
          Tendsto (fun j => run j draws) atTop (Moment.near limits (outcome draws))

/-- **Almost all histories from `start` are clean** up to the time `T`, and lead to `outcome`. -/
def IsCleanTo (model : Model) (start : model.State) (T : ℝ)
    (outcome : Draws model.names.Chance → model.State) : Prop :=
  ∀ᵐ draws ∂Draws.law, ∃ N stretch, model.coupled.IsHistory draws start T N stretch ∧
    model.coupled.CrossesCleanly draws N stretch ∧ (stretch N).stop = outcome draws

/-- The runs of a sound document approach the ends of its clean paths. -/
theorem runsApproach (sound : model.isSound) (covered : model.isCovered) {start : model.State}
    {limits : model.Limits} (inRange : ∃ reach, InRange limits reach start) {T : ℝ}
    {outcome : Draws model.names.Chance → model.State}
    (clean : ∀ᵐ draws ∂Draws.law, ∃ n, Path draws T True start n (outcome draws)) :
    model.RunsApproach start T outcome :=
  ⟨limits, fun H_pos α_pos _ near _ runs =>
    Runs.ae_tendsto sound covered H_pos α_pos inRange clean near runs⟩

/-- The runs of a sound document approach its histories. -/
theorem runsApproach_of_isSound (sound : model.isSound) (covered : model.isCovered)
    {start : model.State} (allowed : start ∈ model.starts) {T : ℝ}
    {outcome : Draws model.names.Chance → model.State} (clean : model.IsCleanTo start T outcome) :
    model.RunsApproach start T outcome := by
  obtain ⟨limits, reach, inRange⟩ := IsStart.exists_inRange sound allowed
  refine runsApproach sound covered ⟨reach, inRange⟩ ?_
  filter_upwards [clean] with draws ⟨N, stretch, history, crosses, ends⟩
  exact ⟨N, ends ▸ Path.of_isHistory sound covered ⟨reach, inRange⟩ history fun _ => crosses⟩

/-- What is said of a document with the strains that it has with a cap is said of that with the
cap. -/
theorem of_strain {cap : ℚ≥0} {start : model.State} {T : ℝ}
    {outcome : Draws model.names.Chance → model.State}
    {Approach : (model : Model) → model.State → ℝ →
      (Draws model.names.Chance → model.State) → Prop}
    {strain : Fin model.names.strains → Strain model.names}
    (same : (model.within cap).strain = strain)
    (approach : Approach { model with strain := strain } start T outcome) :
    Approach (model.within cap) start T outcome := by
  subst same
  exact approach

/-- **What approaches the clean histories of all sound documents approaches those of a valid one**,
for any cap that is large enough. -/
theorem exists_cap_of_validates
    {Approach : (model : Model) → model.State → ℝ →
      (Draws model.names.Chance → model.State) → Prop}
    (approach : ∀ model : Model, model.isSound → model.isCovered →
      ∀ {start : model.State}, start ∈ model.starts → ∀ {T : ℝ}
        {outcome : Draws model.names.Chance → model.State}, model.IsCleanTo start T outcome →
          Approach model start T outcome)
    (valid : model.validates) {start : model.resolved.State}
    (allowed : start ∈ model.resolved.starts) {T : ℝ}
    {outcome : Draws model.resolved.names.Chance → model.resolved.State}
    (clean : model.resolved.IsCleanTo start T outcome) :
    ∃ cap₀, ∀ cap ≥ cap₀, Approach (model.resolved.within cap) start T outcome := by
  obtain ⟨sound, covered⟩ := isSound_of_validates valid
  generalize model.resolved = model at *
  cases divides : model.dividesInTime with
  | false =>
    rw [bounded, within_eq_self _ divides] at sound
    exact ⟨0, fun cap _ => of_strain (Approach := Approach) (by simp [Model.within, divides])
      (approach _ sound covered allowed clean)⟩
  | true =>
    rw [bounded, within_eq_capped _ divides] at sound
    have shares := exists_share_le sound
    obtain ⟨Λ₀, ceilings⟩ := exists_isCeiling divides shares
    obtain ⟨Λ, short, ceiling, -, cap₀, le⟩ := exists_isShort ceilings start
    refine ⟨cap₀, fun cap cap_ge => ?_⟩
    have le : Λ + 1 ≤ cap := le.trans (by exact_mod_cast cap_ge)
    refine of_strain (Approach := Approach) (strain := (model.capped cap).strain)
      (by simp only [Model.within, divides]; rfl) (approach (model.capped cap)
        ((isSound_capped cap 0).trans sound) ((isCovered_capped cap).trans covered)
          ((starts_capped cap).symm ▸ allowed) ?_)
    filter_upwards [clean] with draws ⟨N, stretch, history, crosses, ends⟩
    exact ⟨N, stretch, (isHistory_capped divides ceiling (by linarith) short).mpr history,
      crossesCleanly_capped divides ceiling le short history crosses, ends⟩

/-- **The runs of a valid document approach its histories**, for any cap that is large enough. -/
theorem runsApproach_of_validates (valid : model.validates) {start : model.resolved.State}
    (allowed : start ∈ model.resolved.starts) {T : ℝ}
    {outcome : Draws model.resolved.names.Chance → model.resolved.State}
    (clean : model.resolved.IsCleanTo start T outcome) :
    ∃ cap₀, ∀ cap ≥ cap₀, (model.resolved.within cap).RunsApproach start T outcome :=
  exists_cap_of_validates (Approach := RunsApproach)
    (fun _ sound covered _ allowed _ _ => runsApproach_of_isSound sound covered allowed) valid
      allowed clean

end Model

/-- **The runs of every valid model approach its histories.** -/
theorem everyValidModelConverges (model : Model) (valid : model.validates) :
    ∀ start ∈ model.resolved.starts, ∀ T outcome, model.resolved.IsCleanTo start T outcome →
      ∃ cap₀, ∀ cap ≥ cap₀, (model.resolved.within cap).RunsApproach start T outcome :=
  fun _ allowed _ _ => Model.runsApproach_of_validates valid allowed

end MicroSimulator
