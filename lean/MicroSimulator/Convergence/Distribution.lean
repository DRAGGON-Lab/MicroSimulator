module

public import MicroSimulator.Convergence.Events /- Runs -/

/-!
# Runs converge in distribution

The state of a model at a time is random, and its distribution is what a simulation is to find. For
almost all draws a run approaches the state that the model reaches with the same draws, if almost
all histories are clean, `Runs.ae_tendsto`. So the expected value of what is observed of the runs
approaches that of the model, `Runs.tendsto_integral`, for every bounded observation that has no
jump at the states that the model reaches.

A run may draw in every step whether an event happens, and not once for all how long it waits. By
`StepRun.ae_state_eq` it is a run with waits that are made out of these draws. Those are distributed
as the draws of the model are, though they depend on the steps of the run and differ from those of
another. `Runs.tendsto_integral_of_steps` allows for this. It asks of each run only that its waits
have the right distribution.
-/

@[expose] public section

open MeasureTheory Set Filter Topology

namespace MicroSimulator.Model

open Document

variable {model : Model} {limits : model.Limits} {start : model.State}
  {axis : ℕ → Fin 3} {H G α D₁ T a b : ℝ}

/-- **Almost all runs approach the state that the model reaches with their draws**, if almost all
histories are clean. The errors of the runs go to zero, and the laws hold for readings up to any
bound `R`, once a run is fine enough. -/
theorem Runs.ae_tendsto (plain : model.IsPlain axis a b) (H_pos : 0 < H) (α_pos : 0 < α)
    (T_lt : T < b) (inRange : ∃ reach, InRange limits reach start) (starts : a ≤ start.t)
    {outcome : Draws model.names.Chance → model.State}
    (clean : ∀ᵐ draws ∂Draws.law, ∃ n, Path draws T True start n (outcome draws))
    {now : ℕ → Moment model} (near : Tendsto now atTop (Moment.near limits start))
    (after : ∀ j, a ≤ (now j).state.t) {run : ℕ → Draws model.names.Chance → Moment model}
    (runs : ∀ᵐ draws ∂Draws.law, ∀ R, ∀ᶠ j in atTop, ∃ m,
      Runs limits draws axis H G R α D₁ T (now j) m (run j draws)) :
    ∀ᵐ draws ∂Draws.law,
      Tendsto (fun j => run j draws) atTop (Moment.near limits (outcome draws)) := by
  filter_upwards [clean, runs] with draws ⟨n, path⟩ runs V V_mem
  obtain ⟨R, close⟩ := (Runs.eventually_near plain H_pos α_pos T_lt (G := G) (D₁ := D₁)
    inRange starts path).exists
  have ends : ∀ᶠ j in atTop, run j draws ∈ V := by
    filter_upwards [near.eventually (close V V_mem), runs R] with j close ⟨m, runs⟩
    exact (close (after j) m _ runs).2
  exact ends

/-- **The expected value of what is observed of the runs approaches that of the model**, for a
bounded observation `f` of runs that approaches the observation `g` of a state near it. -/
theorem Runs.tendsto_integral (plain : model.IsPlain axis a b) (H_pos : 0 < H) (α_pos : 0 < α)
    (T_lt : T < b) (inRange : ∃ reach, InRange limits reach start) (starts : a ≤ start.t)
    {outcome : Draws model.names.Chance → model.State}
    (clean : ∀ᵐ draws ∂Draws.law, ∃ n, Path draws T True start n (outcome draws))
    {now : ℕ → Moment model} (near : Tendsto now atTop (Moment.near limits start))
    (after : ∀ j, a ≤ (now j).state.t) {run : ℕ → Draws model.names.Chance → Moment model}
    (runs : ∀ᵐ draws ∂Draws.law, ∀ R, ∀ᶠ j in atTop, ∃ m,
      Runs limits draws axis H G R α D₁ T (now j) m (run j draws))
    {f : Moment model → ℝ} {g : model.State → ℝ} {C : ℝ} (bounded : ∀ now, |f now| ≤ C)
    (measurable : ∀ j, AEStronglyMeasurable (fun draws => f (run j draws)) Draws.law)
    (continuous : ∀ᵐ draws ∂Draws.law,
      Tendsto f (Moment.near limits (outcome draws)) (𝓝 (g (outcome draws)))) :
    Tendsto (fun j => ∫ draws, f (run j draws) ∂Draws.law) atTop
      (𝓝 (∫ draws, g (outcome draws) ∂Draws.law)) := by
  have : IsProbabilityMeasure (Draws.law (η := model.names.Chance)) :=
    inferInstanceAs (IsProbabilityMeasure (Measure.infinitePi fun _ => Draws.lawOfOne))
  refine tendsto_integral_of_dominated_convergence (fun _ => C) measurable (integrable_const C)
    (fun j => .of_forall fun draws => bounded _) ?_
  filter_upwards [Runs.ae_tendsto plain H_pos α_pos T_lt inRange starts clean near after runs,
    continuous] with draws ends continuous
  exact continuous.comp ends

/-- **The same for runs with draws of their own**, out of which each makes the waits `waits j`.
These have the distribution of the draws of the model, as those have that a run makes out of what it
draws in every step. -/
theorem Runs.tendsto_integral_of_steps (plain : model.IsPlain axis a b) (H_pos : 0 < H)
    (α_pos : 0 < α) (T_lt : T < b) (inRange : ∃ reach, InRange limits reach start)
    (starts : a ≤ start.t) {outcome : Draws model.names.Chance → model.State}
    (clean : ∀ᵐ draws ∂Draws.law, ∃ n, Path draws T True start n (outcome draws))
    {now : ℕ → Moment model} (near : Tendsto now atTop (Moment.near limits start))
    (after : ∀ j, a ≤ (now j).state.t) {run : ℕ → Draws model.names.Chance → Moment model}
    (runs : ∀ᵐ draws ∂Draws.law, ∀ R, ∀ᶠ j in atTop, ∃ m,
      Runs limits draws axis H G R α D₁ T (now j) m (run j draws))
    {f : Moment model → ℝ} {g : model.State → ℝ} {C : ℝ} (bounded : ∀ now, |f now| ≤ C)
    (measurable : ∀ j, AEStronglyMeasurable (fun draws => f (run j draws)) Draws.law)
    (continuous : ∀ᵐ draws ∂Draws.law,
      Tendsto f (Moment.near limits (outcome draws)) (𝓝 (g (outcome draws))))
    {Ω : ℕ → Type*} [∀ j, MeasurableSpace (Ω j)] {P : ∀ j, Measure (Ω j)}
    {waits : ∀ j, Ω j → Draws model.names.Chance}
    (fair : ∀ j, MeasurePreserving (waits j) (P j) Draws.law) :
    Tendsto (fun j => ∫ ω, f (run j (waits j ω)) ∂P j) atTop
      (𝓝 (∫ draws, g (outcome draws) ∂Draws.law)) := by
  refine (Runs.tendsto_integral plain H_pos α_pos T_lt inRange starts clean near after runs bounded
    measurable continuous).congr fun j => ?_
  have own := measurable j
  rw [← (fair j).map_eq] at own
  rw [← (fair j).map_eq, integral_map (fair j).measurable.aemeasurable own]

end MicroSimulator.Model
