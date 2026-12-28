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

Where two events come to one cell in the same step, a run may take one of them and lose the other.
It is then no run with these waits. The theorem allows for this as well, if the probability of it
goes to zero with the steps, as `StepRun.measure_state_ne_le` proves for rates that have a bound.
-/

@[expose] public section

open MeasureTheory Set Filter Topology

namespace MicroSimulator.Model

open Document

variable {model : Model} {limits : model.Limits} {start : model.State}
  {lag : ℕ} {H G α D₁ T : ℝ}

/-- **Almost all runs approach the state that the model reaches with their draws**, if almost all
histories are clean. The errors of the runs go to zero, and the laws hold for readings up to any
bound `R`, once a run is fine enough. -/
theorem Runs.ae_tendsto (sound : model.isSound) (covered : model.isCovered)
    (H_pos : 0 < H) (α_pos : 0 < α)
    (inRange : ∃ reach, InRange limits reach start)
    {outcome : Draws model.names.Chance → model.State}
    (clean : ∀ᵐ draws ∂Draws.law, ∃ n, Path draws T True start n (outcome draws))
    {now : ℕ → Moment model} (near : Tendsto now atTop (Moment.near limits start))
    {run : ℕ → Draws model.names.Chance → Moment model}
    (runs : ∀ᵐ draws ∂Draws.law, ∀ R, ∀ᶠ j in atTop, ∃ m,
      Runs limits draws lag H R α D₁ T G (now j) m (run j draws)) :
    ∀ᵐ draws ∂Draws.law,
      Tendsto (fun j => run j draws) atTop (Moment.near limits (outcome draws)) := by
  filter_upwards [clean, runs] with draws ⟨n, path⟩ runs V V_mem
  obtain ⟨R, close⟩ := (Runs.eventually_near sound covered H_pos α_pos
    (lag := lag) (G := G) (D₁ := D₁)
    inRange path).exists
  have ends : ∀ᶠ j in atTop, run j draws ∈ V := by
    filter_upwards [near.eventually (close V V_mem), runs R] with j close ⟨m, runs⟩
    exact (close m _ runs).2
  exact ends

/-- **The expected value of what is observed of the runs approaches that of the model**, for a
bounded observation `f` of runs that approaches the observation `g` of a state near it. -/
theorem Runs.tendsto_integral (sound : model.isSound) (covered : model.isCovered)
    (H_pos : 0 < H) (α_pos : 0 < α)
    (inRange : ∃ reach, InRange limits reach start)
    {outcome : Draws model.names.Chance → model.State}
    (clean : ∀ᵐ draws ∂Draws.law, ∃ n, Path draws T True start n (outcome draws))
    {now : ℕ → Moment model} (near : Tendsto now atTop (Moment.near limits start))
    {run : ℕ → Draws model.names.Chance → Moment model}
    (runs : ∀ᵐ draws ∂Draws.law, ∀ R, ∀ᶠ j in atTop, ∃ m,
      Runs limits draws lag H R α D₁ T G (now j) m (run j draws))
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
  filter_upwards [Runs.ae_tendsto sound covered H_pos α_pos inRange clean near runs,
    continuous] with draws ends continuous
  exact continuous.comp ends

/-- What differs from a bounded quantity with a small probability, and has the same bound, has
nearly its expected value. -/
private theorem abs_integral_sub_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {f f' : Ω → ℝ} {C : ℝ} (f_meas : AEStronglyMeasurable f P)
    (f'_meas : AEStronglyMeasurable f' P) (f_le : ∀ ω, |f ω| ≤ C) (f'_le : ∀ ω, |f' ω| ≤ C)
    {A : Set Ω} (same : ∀ ω ∉ A, f ω = f' ω) : |∫ ω, f ω ∂P - ∫ ω, f' ω ∂P| ≤ 2 * C * P.real A := by
  have f_int : Integrable f P := .of_bound f_meas C (.of_forall f_le)
  have f'_int : Integrable f' P := .of_bound f'_meas C (.of_forall f'_le)
  have A_meas := measurableSet_toMeasurable P A
  rw [← integral_sub f_int f'_int, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (g := (toMeasurable P A).indicator fun _ => 2 * C)
    ((integrable_const _).indicator A_meas) (.of_forall fun ω => ?_)).trans_eq ?_
  · by_cases ω_mem : ω ∈ toMeasurable P A
    · rw [indicator_of_mem ω_mem, two_mul]
      exact (abs_sub _ _).trans (add_le_add (f_le ω) (f'_le ω))
    · rw [indicator_of_notMem ω_mem, same ω fun mem => ω_mem (subset_toMeasurable P A mem),
        sub_self, norm_zero]
  · rw [integral_indicator_const _ A_meas, smul_eq_mul, mul_comm, Measure.real, Measure.real,
      measure_toMeasurable]

/-- **The same for runs with draws of their own**, out of which each makes the waits `waits j`.
These have the distribution of the draws of the model, as those have that a run makes out of what it
draws in every step. What each does, `own j`, is what the run with these waits does, but for a
probability that goes to zero. -/
theorem Runs.tendsto_integral_of_steps (sound : model.isSound) (covered : model.isCovered)
    (H_pos : 0 < H) (α_pos : 0 < α) (inRange : ∃ reach, InRange limits reach start)
    {outcome : Draws model.names.Chance → model.State}
    (clean : ∀ᵐ draws ∂Draws.law, ∃ n, Path draws T True start n (outcome draws))
    {now : ℕ → Moment model} (near : Tendsto now atTop (Moment.near limits start))
    {run : ℕ → Draws model.names.Chance → Moment model}
    (runs : ∀ᵐ draws ∂Draws.law, ∀ R, ∀ᶠ j in atTop, ∃ m,
      Runs limits draws lag H R α D₁ T G (now j) m (run j draws))
    {f : Moment model → ℝ} {g : model.State → ℝ} {C : ℝ} (bounded : ∀ now, |f now| ≤ C)
    (measurable : ∀ j, AEStronglyMeasurable (fun draws => f (run j draws)) Draws.law)
    (continuous : ∀ᵐ draws ∂Draws.law,
      Tendsto f (Moment.near limits (outcome draws)) (𝓝 (g (outcome draws))))
    {Ω : ℕ → Type*} [∀ j, MeasurableSpace (Ω j)] {P : ∀ j, Measure (Ω j)}
    {waits : ∀ j, Ω j → Draws model.names.Chance}
    (fair : ∀ j, MeasurePreserving (waits j) (P j) Draws.law)
    {own : ∀ j, Ω j → Moment model}
    (measurable' : ∀ j, AEStronglyMeasurable (fun ω => f (own j ω)) (P j))
    (rare : Tendsto (fun j => P j {ω | own j ω ≠ run j (waits j ω)}) atTop (𝓝 0)) :
    Tendsto (fun j => ∫ ω, f (own j ω) ∂P j) atTop (𝓝 (∫ draws, g (outcome draws) ∂Draws.law)) := by
  have law : IsProbabilityMeasure (Draws.law (η := model.names.Chance)) :=
    inferInstanceAs (IsProbabilityMeasure (Measure.infinitePi fun _ => Draws.lawOfOne))
  have fairly (j : ℕ) : AEStronglyMeasurable (fun ω => f (run j (waits j ω))) (P j) :=
    (measurable j).comp_measurePreserving (fair j)
  have probability (j : ℕ) : IsProbabilityMeasure (P j) :=
    ⟨by simpa using (fair j).measure_preimage nullMeasurableSet_univ⟩
  have waited : Tendsto (fun j => ∫ ω, f (run j (waits j ω)) ∂P j) atTop
      (𝓝 (∫ draws, g (outcome draws) ∂Draws.law)) := by
    refine (Runs.tendsto_integral sound covered H_pos α_pos inRange clean near runs bounded
      measurable continuous).congr fun j => ?_
    have own := measurable j
    rw [← (fair j).map_eq] at own
    rw [← (fair j).map_eq, integral_map (fair j).measurable.aemeasurable own]
  have small : Tendsto (fun j => 2 * C * (P j).real {ω | own j ω ≠ run j (waits j ω)}) atTop
      (𝓝 0) := by
    simpa [Measure.real] using
      ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp rare).const_mul (2 * C)
  have apart : Tendsto (fun j => ∫ ω, f (own j ω) ∂P j - ∫ ω, f (run j (waits j ω)) ∂P j) atTop
      (𝓝 0) :=
    squeeze_zero_norm (fun j => abs_integral_sub_le (measurable' j) (fairly j)
      (fun _ => bounded _) (fun _ => bounded _) fun ω same =>
        congrArg f (not_not.mp same)) small
  simpa using apart.add waited

end MicroSimulator.Model
