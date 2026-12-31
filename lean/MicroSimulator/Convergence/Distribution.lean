module

public import MicroSimulator.Convergence.Events /- Runs -/
public import MicroSimulator.Foundations.StepLaw /- lawAfter -/

/-!
# Runs converge in distribution

The state of a model at a time is random, and its distribution is what a simulation is to find. For
almost all draws a run approaches the state that the model reaches with the same draws, if almost
all histories are clean, `Runs.ae_tendsto`. So the expected value of what is observed of the runs
approaches that of the model, `Runs.tendsto_integral`, for every bounded observation that has no
jump at the states that the model reaches.

An engine draws in every step whether an event happens, and not once for all how long it waits. By
`StepRun.ae_state_eq` a run that draws a wait for each event in every step is one with waits that
are made out of these draws, and those have the law of the draws of the model.

An engine need not draw waits at all. It may let each event come by a trial of its own, or let
several race, and where two come to one cell in the same step it may lose one of them. All of this
has the same law to the first order in the length of a step, and what is of the second order goes to
zero when it is added up over the steps, as long as the rates have a bound. No bound holds for all
runs. But a run near a clean history is calm at some level, `Model.Record.IsCalm`, so all but a few
runs are calm at a high one, and this is enough. `Runs.tendsto_integral_lawAfter` concludes that the
expected values of what the engine itself finds approach those of the model.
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
    (runs : ∀ᵐ draws ∂Draws.law, ∀ R, ∀ᶠ j in atTop, ∃ legs,
      Runs limits draws lag H R α D₁ T G (now j) legs (run j draws)) :
    ∀ᵐ draws ∂Draws.law,
      Tendsto (fun j => run j draws) atTop (Moment.near limits (outcome draws)) := by
  filter_upwards [clean, runs] with draws ⟨n, path⟩ runs V V_mem
  obtain ⟨_, close⟩ :=
    Runs.eventually_near sound covered H_pos α_pos (lag := lag) (D₁ := D₁) inRange path G
  obtain ⟨R, close⟩ := close.exists
  have ends : ∀ᶠ j in atTop, run j draws ∈ V := by
    filter_upwards [near.eventually (close V V_mem), runs R] with j close ⟨legs, runs⟩
    exact (close legs _ runs).2.1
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
    (runs : ∀ᵐ draws ∂Draws.law, ∀ R, ∀ᶠ j in atTop, ∃ legs,
      Runs limits draws lag H R α D₁ T G (now j) legs (run j draws))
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

/-- **The expected values of an engine approach those of the model**, for an engine that draws the
events of each step anew. The law of a step of it is `κ`, and after `N` steps it is in a state with
the law `lawAfter`, of which `see` reads what a run has.

The engine is held against runs by `steps`, which draw a wait for each event in every step, and are
those of the document. The rules by which the engine draws may be others, as long as each step of it
is nearly one of these to the first order. The error `e` of a step and the square of `r`, which
bounds the amounts by which waits go down in it, have to vanish when they are added up over all
steps. The bound is asked for in a set `K` of states for each level, in which a run is if it is
calm. No bound holds for all states, but nearly all runs are calm at some level. -/
theorem Runs.tendsto_integral_lawAfter (sound : model.isSound) (covered : model.isCovered)
    (H_pos : 0 < H) (α_pos : 0 < α) (inRange : ∃ reach, InRange limits reach start)
    {outcome : Draws model.names.Chance → model.State}
    (clean : ∀ᵐ draws ∂Draws.law, ∃ n, Path draws T True start n (outcome draws))
    {now : ℕ → Moment model} (near : Tendsto now atTop (Moment.near limits start))
    -- runs that draw waits in every step
    {S : ℕ → Type*} [∀ j, MeasurableSpace (S j)]
    {steps : ∀ j, StepRun (S j) (Name × Option (model.names.Chance × ℕ)) (ℕ → unitInterval)}
    {spent : ∀ j, S j → Name × Option (model.names.Chance × ℕ) → Prop}
    (uses : ∀ j, (steps j).UsesOnce (spent j)) (marks : ∀ j, (steps j).GoesByMarks)
    {s : ∀ j, S j} {N : ℕ → ℕ} {see : ∀ j, S j → Moment model}
    (runs : ∀ᵐ draws ∂Draws.law, ∀ R, ∀ᶠ j in atTop, ∃ legs,
      Runs limits draws lag H R α D₁ T G (now j) legs (see j ((steps j).once (N j) (s j) draws)))
    -- the engine
    {κ : ∀ j, ProbabilityTheory.Kernel (S j) (S j)} [∀ j, ProbabilityTheory.IsMarkovKernel (κ j)]
    {K : ∀ j, ℕ → Set (S j)} (K_meas : ∀ j B, MeasurableSet (K j B))
    (calm : ∀ᵐ draws ∂Draws.law, ∀ j (B : ℕ) R legs,
      Runs limits draws lag H R α D₁ T G (now j) legs (see j ((steps j).once (N j) (s j) draws)) →
        (∀ leg ∈ legs, leg.record.IsCalm B) → ∀ k < N j, (steps j).once k (s j) draws ∈ K j B)
    {r e : ℕ → ℕ → ℝ} (e_nonneg : ∀ j B, 0 ≤ e j B)
    (nearly : ∀ j B, ∀ t ∈ K j B, (steps j).IsNearlyStep
      (Measure.infinitePi fun _ => volume) t (κ j t) (r j B) (e j B))
    (small : ∀ B, Tendsto (fun j => N j * (e j B + 5 * r j B ^ 2)) atTop (𝓝 0))
    -- what is observed
    {f : Moment model → ℝ} {g : model.State → ℝ} {C : ℝ} (bounded : ∀ now, |f now| ≤ C)
    (measurable : ∀ j, Measurable fun t => f (see j t))
    (continuous : ∀ᵐ draws ∂Draws.law,
      Tendsto f (Moment.near limits (outcome draws)) (𝓝 (g (outcome draws)))) :
    Tendsto (fun j => ∫ t, f (see j t) ∂StepRun.lawAfter (κ j) (N j) (s j)) atTop
      (𝓝 (∫ draws, g (outcome draws) ∂Draws.law)) := by
  set ν : Measure (ℕ → unitInterval) := Measure.infinitePi fun _ => volume
  have law : IsProbabilityMeasure (Draws.law (η := model.names.Chance)) :=
    inferInstanceAs (IsProbabilityMeasure (drawsLaw ν _))
  have C_nonneg : 0 ≤ C := (abs_nonneg _).trans (bounded (now 0))
  have once_meas (j k) : Measurable ((steps j).once k (s j)) :=
    ((steps j).measurable_once k).comp measurable_prodMk_left
  have waited := Runs.tendsto_integral sound covered H_pos α_pos inRange clean near runs bounded
    (fun j => ((measurable j).comp (once_meas j (N j))).aestronglyMeasurable) continuous
  -- the draws for which all runs from some on are calm at all levels from some on
  let D (n : ℕ) : Set (Draws model.names.Chance) :=
    {draws | ∀ m ≥ n, ∀ j ≥ n, ∀ k < N j, (steps j).once k (s j) draws ∈ K j m}
  have D_meas (n) : MeasurableSet (D n) := by
    simp only [D, ofPred_forall]
    exact .iInter fun m => .iInter fun _ => .iInter fun j => .iInter fun _ => .iInter fun k =>
      .iInter fun _ => once_meas j k (K_meas j m)
  have D_mono : Monotone D := fun n n' le draws inside m m_ge j j_ge =>
    inside m (le.trans m_ge) j (le.trans j_ge)
  have all : Draws.law (⋂ n, (D n)ᶜ) = 0 := by
    rw [← compl_iUnion]
    change ∀ᵐ draws ∂Draws.law, draws ∈ ⋃ n, D n
    filter_upwards [clean, runs, calm] with draws ⟨n, path⟩ runs calm
    obtain ⟨B, close⟩ :=
      Runs.eventually_near sound covered H_pos α_pos (lag := lag) (D₁ := D₁) inRange path G
    obtain ⟨R, close⟩ := close.exists
    obtain ⟨j₀, found⟩ := eventually_atTop.mp
      ((near.eventually (close univ univ_mem)).and (runs R))
    refine mem_iUnion.mpr ⟨max ⌈B⌉₊ j₀, fun m m_ge j j_ge => ?_⟩
    obtain ⟨close, legs, run⟩ := found j ((le_max_right _ _).trans j_ge)
    refine calm j m R legs run fun leg mem => ((close legs _ run).2.2 leg mem).mono ?_
    exact (Nat.le_ceil B).trans (Nat.cast_le.mpr ((le_max_left _ _).trans m_ge))
  have rare : Tendsto (fun n => Draws.law.real (D n)ᶜ) atTop (𝓝 0) := by
    have falls := tendsto_measure_iInter_atTop (μ := Draws.law (η := model.names.Chance))
      (s := fun n => (D n)ᶜ) (fun n => (D_meas n).compl.nullMeasurableSet)
        (fun _ _ le => compl_subset_compl.mpr (D_mono le)) ⟨0, measure_ne_top _ _⟩
    rw [all] at falls
    exact (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp falls
  -- the engine is near these runs
  have far (n j : ℕ) (j_ge : n ≤ j) : |∫ t, f (see j t) ∂StepRun.lawAfter (κ j) (N j) (s j) -
      ∫ draws, f (see j ((steps j).once (N j) (s j) draws)) ∂Draws.law| ≤
        C * (N j * (e j n + 5 * r j n ^ 2) + 2 * Draws.law.real (D n)ᶜ) := by
    set P := Measure.infinitePi fun _ : ℕ => drawsLaw ν (Name × Option (model.names.Chance × ℕ))
    have fair := (steps j).measurePreserving_carried ν (N j) (s j)
    have same := StepRun.ae_state_eq ν (uses j) (N j) (s j)
    have means : ∫ draws, f (see j ((steps j).once (N j) (s j) draws)) ∂Draws.law =
        ∫ E, f (see j ((steps j).state (s j) E (N j))) ∂P := by
      change ∫ draws, f (see j ((steps j).once (N j) (s j) draws)) ∂drawsLaw ν _ = _
      have read : Measurable fun draws => f (see j ((steps j).once (N j) (s j) draws)) :=
        (measurable j).comp (once_meas j (N j))
      rw [← fair.map_eq, integral_map fair.measurable.aemeasurable read.aestronglyMeasurable]
      exact integral_congr_ae (same.mono fun E same => by simp only [same (N j) le_rfl])
    have leaves : P.real {E | ∃ k < N j, (steps j).state (s j) E k ∉ K j n} ≤
        Draws.law.real (D n)ᶜ := by
      refine ENNReal.toReal_mono (measure_ne_top _ _) ?_
      refine (measure_mono_ae (same.mono fun E same out => ?_)).trans_eq
        (fair.measure_preimage (D_meas n).compl.nullMeasurableSet)
      obtain ⟨k, k_lt, out⟩ := out
      exact fun inside => out (same k k_lt.le ▸ inside n le_rfl j j_ge k k_lt)
    rw [means]
    refine ((steps j).abs_integral_lawAfter_sub_le ν (K_meas j n)
      (add_nonneg (e_nonneg j n) (by positivity)) (fun t t_mem g C g_meas g_le =>
        (nearly j n t t_mem).abs_sub_le ν (marks j) g_meas g_le) (N j) (s j) (measurable j)
          fun _ => bounded _).trans ?_
    exact mul_le_mul_of_nonneg_left (by linarith) C_nonneg
  have apart : Tendsto (fun j => ∫ t, f (see j t) ∂StepRun.lawAfter (κ j) (N j) (s j) -
      ∫ draws, f (see j ((steps j).once (N j) (s j) draws)) ∂Draws.law) atTop (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr fun ε ε_pos => ?_
    have δ_pos : 0 < ε / (3 * (C + 1)) := by positivity
    obtain ⟨n, rare⟩ := (rare.eventually (gt_mem_nhds δ_pos)).exists
    filter_upwards [eventually_ge_atTop n, (small n).eventually (gt_mem_nhds δ_pos)]
      with j j_ge small
    rw [Real.dist_eq, sub_zero]
    refine (far n j j_ge).trans_lt ?_
    calc C * (N j * (e j n + 5 * r j n ^ 2) + 2 * Draws.law.real (D n)ᶜ)
        ≤ C * (3 * (ε / (3 * (C + 1)))) := mul_le_mul_of_nonneg_left (by linarith) C_nonneg
      _ = ε * (C / (C + 1)) := by field_simp
      _ < ε * 1 := mul_lt_mul_of_pos_left ((div_lt_one (by positivity)).mpr (by linarith)) ε_pos
      _ = ε := mul_one ε
  simpa using apart.add waited

end MicroSimulator.Model
