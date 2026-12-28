module

public import MicroSimulator.Foundations.StepDraws /- StepRun, drawsLaw -/

/-!
# Two events in one step

A run that draws in every step may find that two events come to one cell at once, and take only one
of them. It then differs from the run that takes both. As long as this does not happen the two are
in the same state, `StepRun.state_eq_of_avoids`.

It hardly ever happens if the steps are short. In a step over which the integrals of two rates grow
by `a` and `b`, both events come with a probability of at most `a * b`, `drawsLaw_both_le`. For
rates of at most `r` this is `(r * Δt) ^ 2`, and a run up to the time `T` takes `T / Δt` steps. So
the probability that it ever happens is at most `T * r ^ 2 * Δt` for each two events that may meet.
`StepRun.measure_exists_le` adds up the steps. The rates need this bound only in a set of states,
and nothing is said of a run that has left it.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace MicroSimulator

variable {ι M S : Type*} [MeasurableSpace M] [MeasurableSpace S]
  (ν : Measure M) [IsProbabilityMeasure ν]

/-- An event comes in a step with a probability of at most the amount of the step. -/
theorem drawLaw_early_le (a : ℝ≥0∞) : drawLaw ν {e | ENNReal.ofReal e.1 < a} ≤ a := by
  have probability := isProbabilityMeasure_expMeasure one_pos
  rcases eq_or_ne a ⊤ with rfl | finite
  · exact le_top
  have meas : MeasurableSet {x : ℝ | ENNReal.ofReal x < a} :=
    measurableSet_lt (by fun_prop) (by fun_prop)
  have only : {e : ℝ × M | ENNReal.ofReal e.1 < a} = {x : ℝ | ENNReal.ofReal x < a} ×ˢ univ := by
    ext e
    simp
  have late : {x : ℝ | ENNReal.ofReal x < a}ᶜ ⊇ Ici a.toReal := fun x x_ge =>
    not_lt.mpr ((ENNReal.ofReal_toReal finite).symm.trans_le (ENNReal.ofReal_le_ofReal x_ge))
  rw [only, Measure.prod_prod, measure_univ, mul_one, ← compl_compl {x : ℝ | _},
    prob_compl_eq_one_sub meas.compl]
  refine (tsub_le_tsub_left (measure_mono late) 1).trans ?_
  rw [expMeasure_Ici ENNReal.toReal_nonneg, ← ENNReal.ofReal_one,
    ← ENNReal.ofReal_sub _ (Real.exp_nonneg _)]
  refine (ENNReal.ofReal_le_ofReal ?_).trans_eq (ENNReal.ofReal_toReal finite)
  linarith [Real.add_one_le_exp (-a.toReal)]

/-- **Two events come in one step** with a probability of at most the product of their amounts. -/
theorem drawsLaw_both_le (a : ι → ℝ≥0∞) {i j : ι} (apart : i ≠ j) :
    drawsLaw ν ι {e | ENNReal.ofReal (e i).1 < a i ∧ ENNReal.ofReal (e j).1 < a j} ≤
      a i * a j := by
  classical
  have both : {e : ι → ℝ × M | ENNReal.ofReal (e i).1 < a i ∧ ENNReal.ofReal (e j).1 < a j} =
      Set.pi (({i, j} : Finset ι) : Set ι) fun k => {e | ENNReal.ofReal e.1 < a k} := by
    ext e
    simp
  rw [both, Measure.infinitePi_pi _ fun k _ => measurableSet_lt (by fun_prop) (by fun_prop),
    Finset.prod_pair apart]
  exact mul_le_mul' (drawLaw_early_le ν _) (drawLaw_early_le ν _)

/-- **Any of some pairs of events meet in one step** with a probability of at most the sum of the
products of their amounts. -/
theorem drawsLaw_meet_le (a : ι → ℝ≥0∞) (pairs : Finset (ι × ι))
    (apart : ∀ p ∈ pairs, p.1 ≠ p.2) :
    drawsLaw ν ι {e | ∃ p ∈ pairs, ENNReal.ofReal (e p.1).1 < a p.1 ∧
      ENNReal.ofReal (e p.2).1 < a p.2} ≤ ∑ p ∈ pairs, a p.1 * a p.2 := by
  have union : {e : ι → ℝ × M | ∃ p ∈ pairs, ENNReal.ofReal (e p.1).1 < a p.1 ∧
      ENNReal.ofReal (e p.2).1 < a p.2} = ⋃ p ∈ pairs, {e | ENNReal.ofReal (e p.1).1 < a p.1 ∧
        ENNReal.ofReal (e p.2).1 < a p.2} := by
    ext e
    simp only [mem_iUnion, mem_ofPred_eq, exists_prop]
  rw [union]
  exact (measure_biUnion_finset_le _ _).trans
    (Finset.sum_le_sum fun p p_mem => drawsLaw_both_le ν a (apart p p_mem))

namespace StepRun

variable (run : StepRun S ι M)

/-- **Two runs are in the same state** as long as nothing is drawn on which their steps differ. -/
theorem state_eq_of_avoids {run other : StepRun S ι M} {bad : S → Set (ι → ℝ × M)}
    (agree : ∀ s e, e ∉ bad s → other.next s e = run.next s e) {s : S} {E : ℕ → ι → ℝ × M} {n : ℕ}
    (avoids : ∀ k < n, E k ∉ bad (run.state s E k)) : other.state s E n = run.state s E n := by
  induction n with
  | zero => rfl
  | succ n step =>
    change other.next (other.state s E n) (E n) = run.next (run.state s E n) (E n)
    rw [step fun k k_lt => avoids k (by omega)]
    exact agree _ _ (avoids n n.lt_succ_self)

/-- The state after some steps is measurable in the draws. -/
theorem measurable_state (n : ℕ) :
    Measurable fun p : S × (ℕ → ι → ℝ × M) => run.state p.1 p.2 n := by
  induction n with
  | zero => exact measurable_fst
  | succ n step =>
    exact run.next_meas.comp (step.prodMk ((measurable_pi_apply n).comp measurable_snd))

/-- **What has a probability of at most `q` in a step has one of at most `n * q` in `n` steps**,
where it is counted only in the states of a set `K`. -/
theorem measure_exists_le {bad : S → Set (ι → ℝ × M)}
    (meas : MeasurableSet {p : S × (ι → ℝ × M) | p.2 ∈ bad p.1}) {K : Set S}
    (K_meas : MeasurableSet K) {q : ℝ≥0∞} (rare : ∀ s ∈ K, drawsLaw ν ι (bad s) ≤ q) (n : ℕ)
    (s : S) :
    Measure.infinitePi (fun _ : ℕ => drawsLaw ν ι)
      {E | ∃ k < n, run.state s E k ∈ K ∧ E k ∈ bad (run.state s E k)} ≤ n * q := by
  induction n generalizing s with
  | zero => simp
  | succ n step =>
    let A (n : ℕ) (s : S) : Set (ℕ → ι → ℝ × M) :=
      {E | ∃ k < n, run.state s E k ∈ K ∧ E k ∈ bad (run.state s E k)}
    have whole (n : ℕ) : MeasurableSet {p : S × (ℕ → ι → ℝ × M) | p.2 ∈ A n p.1} := by
      have split : {p : S × (ℕ → ι → ℝ × M) | p.2 ∈ A n p.1} = ⋃ k ∈ Finset.range n,
          (fun p => (run.state p.1 p.2 k, p.2 k)) ⁻¹' (Prod.fst ⁻¹' K ∩ {p | p.2 ∈ bad p.1}) := by
        ext p
        simp only [A, mem_iUnion, mem_ofPred_eq, exists_prop, Finset.mem_range, mem_preimage,
          mem_inter_iff]
      rw [split]
      exact Finset.measurableSet_biUnion _ fun k _ => ((run.measurable_state k).prodMk
        ((measurable_pi_apply k).comp measurable_snd)) ((measurable_fst K_meas).inter meas)
    have A_meas (n : ℕ) (s : S) : MeasurableSet (A n s) := measurable_prodMk_left (whole n)
    have first := measurePreserving_cons (drawsLaw ν ι)
    -- it happens in the first step or in the others
    let now : Set (ι → ℝ × M) := {e | s ∈ K ∧ e ∈ bad s}
    let later : Set ((ι → ℝ × M) × (ℕ → ι → ℝ × M)) := {p | p.2 ∈ A n (run.next s p.1)}
    have later_meas : MeasurableSet later := ((run.next_meas.comp
      (measurable_const.prodMk measurable_fst)).prodMk measurable_snd) (whole n)
    have parts : (fun p : (ι → ℝ × M) × (ℕ → ι → ℝ × M) => fun n => Nat.casesOn n p.1 p.2) ⁻¹'
        A (n + 1) s ⊆ now ×ˢ univ ∪ later := by
      rintro ⟨e, E⟩ ⟨k, k_lt, inside, here⟩
      cases k with
      | zero => exact .inl ⟨⟨inside, here⟩, trivial⟩
      | succ k =>
        rw [← state_succ] at inside here
        exact .inr ⟨k, by omega, inside, here⟩
    have now_le : drawsLaw ν ι now ≤ q := by
      by_cases s_mem : s ∈ K
      · exact (measure_mono fun e e_mem => e_mem.2).trans (rare s s_mem)
      · exact (measure_mono_null (fun e e_mem => absurd e_mem.1 s_mem) measure_empty).trans_le
          zero_le
    have later_le : (drawsLaw ν ι).prod (Measure.infinitePi fun _ => drawsLaw ν ι) later ≤
        n * q := by
      rw [Measure.prod_apply later_meas]
      refine (lintegral_mono fun e => step (run.next s e)).trans_eq ?_
      rw [lintegral_const, measure_univ, mul_one]
    change Measure.infinitePi (fun _ : ℕ => drawsLaw ν ι) (A (n + 1) s) ≤ _
    rw [← first.measure_preimage (A_meas _ s).nullMeasurableSet]
    refine (measure_mono parts).trans ((measure_union_le _ _).trans ?_)
    rw [Measure.prod_prod, measure_univ, mul_one]
    refine (add_le_add now_le later_le).trans_eq ?_
    push_cast
    ring

/-- **A run that differs from another only where rare draws fall is nearly always in its state**,
unless this one has left the set `K`. -/
theorem measure_state_ne_le {run other : StepRun S ι M} {bad : S → Set (ι → ℝ × M)}
    (agree : ∀ s e, e ∉ bad s → other.next s e = run.next s e)
    (meas : MeasurableSet {p : S × (ι → ℝ × M) | p.2 ∈ bad p.1}) {K : Set S}
    (K_meas : MeasurableSet K) {q : ℝ≥0∞} (rare : ∀ s ∈ K, drawsLaw ν ι (bad s) ≤ q) (n : ℕ)
    (s : S) :
    Measure.infinitePi (fun _ : ℕ => drawsLaw ν ι) {E | other.state s E n ≠ run.state s E n} ≤
      Measure.infinitePi (fun _ : ℕ => drawsLaw ν ι) {E | ∃ k < n, run.state s E k ∉ K} +
        n * q := by
  refine (measure_mono fun E differs => ?_).trans ((measure_union_le _ _).trans
    (add_le_add_right (run.measure_exists_le ν meas K_meas rare n s) _))
  by_contra! neither
  obtain ⟨stays, avoids⟩ := not_or.mp neither
  refine differs (state_eq_of_avoids agree fun k k_lt here => avoids ⟨k, k_lt, ?_, here⟩)
  by_contra left
  exact stays ⟨k, k_lt, left⟩

end StepRun

end MicroSimulator
