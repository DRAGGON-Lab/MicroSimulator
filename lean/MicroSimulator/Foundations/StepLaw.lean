module

public import MicroSimulator.Foundations.FirstOrder /- IsNearlyLaw -/
public import MicroSimulator.Foundations.StepDraws /- StepRun -/

/-!
# A run by the law of its steps

A run that draws a wait for each event in every step has the law of `IsNearlyLaw` in each of them,
`StepRun.isNearlyLaw`. An engine may draw its events by other rules. If its steps have that law with
the same amounts, a step of it is nearly one of the run, up to the second order in the amounts.

These errors add up over the steps, `StepRun.abs_integral_lawAfter_sub_le`. With rates of at most
`r` the amounts of a step of length `Δt` are at most `r * Δt`, and `T / Δt` steps have errors of
about `T * r ^ 2 * Δt` together. The bound on the rates is asked for in a set `K` of states. What
the run does once it has left this set counts as an error, by the probability that it does.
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

/-- An event comes in a step with a probability that is the amount, up to the second order. -/
theorem abs_drawLaw_early_sub_le {a : ℝ≥0∞} (finite : a ≠ ⊤) :
    |(drawLaw ν).real {e | ENNReal.ofReal e.1 < a} - a.toReal| ≤ a.toReal ^ 2 := by
  have probability := isProbabilityMeasure_expMeasure one_pos
  have above := ENNReal.toReal_mono finite (drawLaw_early_le ν a)
  change (drawLaw ν).real _ ≤ _ at above
  rcases eq_or_ne a 0 with rfl | positive
  · simp
  have below : 1 - Real.exp (-a.toReal) ≤ (drawLaw ν).real {e | ENNReal.ofReal e.1 < a} := by
    have meas : MeasurableSet {e : ℝ × M | ENNReal.ofReal e.1 < a} :=
      measurableSet_lt (by fun_prop) (by fun_prop)
    have late : (drawLaw ν).real {e | ENNReal.ofReal e.1 < a}ᶜ ≤ Real.exp (-a.toReal) := by
      have only : {e : ℝ × M | ENNReal.ofReal e.1 < a}ᶜ ⊆ Ici a.toReal ×ˢ univ := by
        refine fun e e_ge => ⟨?_, trivial⟩
        have le : a ≤ ENNReal.ofReal e.1 := not_lt.mp e_ge
        have pos : 0 < e.1 := ENNReal.ofReal_pos.mp ((pos_iff_ne_zero.mpr positive).trans_le le)
        exact (ENNReal.le_ofReal_iff_toReal_le finite pos.le).mp le
      have le := measure_mono (μ := drawLaw ν) only
      rw [Measure.prod_prod, measure_univ, mul_one, expMeasure_Ici ENNReal.toReal_nonneg] at le
      exact ENNReal.toReal_le_of_le_ofReal (Real.exp_nonneg _) le
    rw [probReal_compl_eq_one_sub meas] at late
    linarith
  have near := abs_le.mp (abs_one_sub_exp_sub_le (a := a.toReal) ENNReal.toReal_nonneg)
  exact abs_le.mpr ⟨by linarith, by nlinarith [sq_nonneg a.toReal]⟩

/-- The number of ordered pairs of `k ≥ 2` things is at least two thirds of `k + 1`. -/
private theorem succ_le_pairs {k : ℕ} (two_le : 2 ≤ k) : 2 * ((k : ℝ) + 1) ≤ 3 * (k * k - k) := by
  have : (2 : ℝ) ≤ k := by exact_mod_cast two_le
  nlinarith

namespace StepRun

variable (run : StepRun S ι M)

/-- **What a step does depends on which events come in it and on the other numbers of these**, and
not on how long each has waited. -/
def GoesByMarks : Prop :=
  ∀ s e e', (∀ i, ENNReal.ofReal (e i).1 < run.amount s i ↔
    ENNReal.ofReal (e' i).1 < run.amount s i) →
      (∀ i, ENNReal.ofReal (e i).1 < run.amount s i → (e i).2 = (e' i).2) →
        run.next s e = run.next s e'

open Classical in
/-- **The draws of a step without its random events.** What is certain comes with the numbers that
are drawn for it. The amount of such an event is infinite. -/
noncomputable def hushed (s : S) (e : ι → ℝ × M) (i : ι) : ℝ × M :=
  if run.amount s i = ⊤ then e i else ((run.amount s i).toReal, (e i).2)

open Classical in
/-- **The draws of a step with the random event `i` alone.** -/
noncomputable def alone (s : S) (i : ι) (e : ι → ℝ × M) : ι → ℝ × M :=
  Function.update (run.hushed s e) i (0, (e i).2)

variable {run}

/-- What is not certain does not come. -/
theorem not_hushed {s : S} {e : ι → ℝ × M} {i : ι} (finite : run.amount s i ≠ ⊤) :
    ¬ ENNReal.ofReal (run.hushed s e i).1 < run.amount s i := by
  simp [hushed, finite, ENNReal.ofReal_toReal finite]

/-- **A step of a run that draws waits has the law of its amounts**, up to the second order. Those
of the events in `J` are finite. All others are certain or cannot come. -/
theorem isNearlyLaw (marks : run.GoesByMarks) {s : S} {J : Finset ι}
    (finite : ∀ i ∈ J, run.amount s i ≠ ⊤) (others : ∀ i ∉ J, run.amount s i = 0 ∨
      run.amount s i = ⊤) :
    IsNearlyLaw ((drawsLaw ν ι).map (run.next s)) J (fun i => (run.amount s i).toReal)
      ((drawsLaw ν ι).map fun e => run.next s (run.hushed s e))
        (fun i => (drawsLaw ν ι).map fun e => run.next s (run.alone s i e))
          (5 * (∑ i ∈ J, (run.amount s i).toReal) ^ 2) := by
  classical
  have probability := isProbabilityMeasure_expMeasure one_pos
  intro g C g_meas g_le
  set P := drawsLaw ν ι
  let a (i : ι) : ℝ := (run.amount s i).toReal
  have a_nonneg (i) : 0 ≤ a i := ENNReal.toReal_nonneg
  let E (i : ι) : Set (ι → ℝ × M) := {e | ENNReal.ofReal (e i).1 < run.amount s i}
  have E_meas (i) : MeasurableSet (E i) := measurableSet_lt (by fun_prop) (by fun_prop)
  have next_meas : Measurable (run.next s) := run.next_meas.comp measurable_prodMk_left
  have hushed_meas : Measurable (run.hushed s) := by
    refine Measurable.of_eval fun j => ?_
    unfold hushed
    split_ifs <;> fun_prop
  have alone_meas (i) : Measurable (run.alone s i) := by
    refine Measurable.of_eval fun j => ?_
    unfold alone
    by_cases same : j = i
    · subst same
      simp only [Function.update_self]
      fun_prop
    · simp only [Function.update_of_ne same]
      exact (measurable_pi_apply j).comp hushed_meas
  let q (e : ι → ℝ × M) : ℝ := g (run.next s (run.hushed s e))
  let G (i : ι) (e : ι → ℝ × M) : ℝ := g (run.next s (run.alone s i e))
  have q_meas : Measurable q := g_meas.comp (next_meas.comp hushed_meas)
  have G_meas (i) : Measurable (G i) := g_meas.comp (next_meas.comp (alone_meas i))
  have C_nonneg : 0 ≤ C := (abs_nonneg (g s)).trans (g_le _)
  have off_le (i e) : |G i e - q e| ≤ 2 * C := by
    rw [two_mul]
    exact (abs_sub _ _).trans (add_le_add (g_le _) (g_le _))
  -- what each event adds by itself, and the pairs of events
  let X (i : ι) (e : ι → ℝ × M) : ℝ := (E i).indicator (fun e => G i e - q e) e
  let W (p : ι × ι) (e : ι → ℝ × M) : ℝ := (E p.1 ∩ E p.2).indicator (fun _ => (1 : ℝ)) e
  have pointwise (e : ι → ℝ × M) : |g (run.next s e) - (q e + ∑ i ∈ J, X i e)| ≤
      3 * C * ∑ p ∈ J.offDiag, W p e := by
    let F := J.filter fun i => e ∈ E i
    have mem_F {i : ι} (random : run.amount s i ≠ ⊤) (comes : e ∈ E i) : i ∈ F := by
      refine Finset.mem_filter.mpr ⟨?_, comes⟩
      by_contra out
      have comes : ENNReal.ofReal (e i).1 < run.amount s i := comes
      simp [(others i out).resolve_right random] at comes
    have X_eq : ∑ i ∈ J, X i e = ∑ i ∈ F, (G i e - q e) := by
      simp only [X, indicator_apply, F, Finset.sum_filter]
    have W_eq : ∑ p ∈ J.offDiag, W p e = (F.card : ℝ) * F.card - F.card := by
      have same : J.offDiag.filter (fun p => e ∈ E p.1 ∩ E p.2) = F.offDiag := by
        ext p
        simp only [Finset.mem_filter, Finset.mem_offDiag, F, mem_inter_iff]
        tauto
      simp only [W, indicator_apply]
      rw [← Finset.sum_filter, same, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.offDiag_card,
        Nat.cast_sub (Nat.le_mul_self _), Nat.cast_mul]
    rw [X_eq, W_eq]
    rcases lt_or_ge F.card 2 with few | many
    · refine (abs_eq_zero.mpr ?_).trans_le ?_
      · rcases Nat.lt_succ_iff.mp few |>.eq_or_lt with single | empty
        · obtain ⟨i, F_eq⟩ := Finset.card_eq_one.mp single
          have i_mem : i ∈ F := by
            rw [F_eq]
            exact Finset.mem_singleton_self i
          have comes : ENNReal.ofReal (e i).1 < run.amount s i := (Finset.mem_filter.mp i_mem).2
          have same : run.next s e = run.next s (run.alone s i e) := by
            refine marks s _ _ (fun j => ?_) fun j _ => ?_
            · by_cases eq : j = i
              · subst eq
                simpa [alone, comes] using zero_le.trans_lt comes
              · simp only [alone, Function.update_of_ne eq]
                by_cases sure : run.amount s j = ⊤
                · simp [hushed, sure]
                · refine iff_of_false (fun comes => eq ?_) (not_hushed sure)
                  exact Finset.mem_singleton.mp (F_eq ▸ mem_F sure comes)
            · by_cases eq : j = i
              · subst eq
                simp [alone]
              · simp only [alone, Function.update_of_ne eq, hushed]
                split_ifs <;> rfl
          rw [F_eq, Finset.sum_singleton, same]
          simp [G]
        · have F_eq := Finset.card_eq_zero.mp (Nat.lt_one_iff.mp empty)
          have same : run.next s e = run.next s (run.hushed s e) := by
            refine marks s _ _ (fun j => ?_) fun j _ => ?_
            · by_cases sure : run.amount s j = ⊤
              · simp [hushed, sure]
              · refine iff_of_false (fun comes => ?_) (not_hushed sure)
                exact absurd (F_eq ▸ mem_F sure comes) (Finset.notMem_empty _)
            · simp only [hushed]
              split_ifs <;> rfl
          rw [F_eq, Finset.sum_empty, same, add_zero, sub_self]
      · have : (F.card : ℝ) ≤ F.card * F.card := by exact_mod_cast Nat.le_mul_self _
        have := mul_nonneg C_nonneg (sub_nonneg.mpr this)
        linarith
    · have sum_le : |∑ i ∈ F, (G i e - q e)| ≤ F.card * (2 * C) :=
        (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ _
          fun i _ => off_le i _).trans_eq (nsmul_eq_mul _ _))
      have pairs := mul_le_mul_of_nonneg_left (succ_le_pairs many) C_nonneg
      rw [← sub_sub]
      refine (abs_sub _ _).trans ((add_le_add ((abs_sub _ _).trans
        (add_le_add (g_le _) (g_le _))) sum_le).trans ?_)
      linarith
  have X_meas (i) : Measurable (X i) := ((G_meas i).sub q_meas).indicator (E_meas i)
  have X_int (i) : Integrable (X i) P := by
    refine .of_bound (X_meas i).aestronglyMeasurable (2 * C) (.of_forall fun e => ?_)
    refine (norm_indicator_le_norm_self _ _).trans (off_le i _)
  have W_int (p) : Integrable (W p) P :=
    (integrable_const _).indicator ((E_meas p.1).inter (E_meas p.2))
  have g_int : Integrable (fun e => g (run.next s e)) P :=
    integrable_of_abs_le _ (g_meas.comp next_meas) fun _ => g_le _
  -- their expected values
  have q_int : Integrable q P := integrable_of_abs_le _ q_meas fun _ => g_le _
  have G_int (i) : Integrable (G i) P := integrable_of_abs_le _ (G_meas i) fun _ => g_le _
  have X_eq (i) (i_mem : i ∈ J) : ∫ e, X i e ∂P =
      (drawLaw ν).real {x | ENNReal.ofReal x.1 < run.amount s i} *
        (∫ e, G i e ∂P - ∫ e, q e ∂P) := by
    have new := measurePreserving_wait ν i
    -- what follows does not depend on the wait
    have hushed_eq (p : (ι → ℝ × M) × (ι → ℝ × M)) : run.hushed s (fun j =>
        if j = i then ((p.1 j).1, (p.2 j).2) else p.2 j) = run.hushed s p.2 := by
      funext j
      by_cases eq : j = i
      · subst eq
        simp [hushed, finite j i_mem]
      · simp [hushed, eq]
    have through (p : (ι → ℝ × M) × (ι → ℝ × M)) : X i (fun j =>
        if j = i then ((p.1 j).1, (p.2 j).2) else p.2 j) =
          (E i).indicator (fun _ => (1 : ℝ)) p.1 * (G i p.2 - q p.2) := by
      simp only [X, G, q, alone, hushed_eq, E, indicator_apply, mem_ofPred_eq, ite_true, ite_mul,
        one_mul, zero_mul]
    have draw : MeasurePreserving (fun e : ι → ℝ × M => e i) P (drawLaw ν) :=
      measurePreserving_eval_infinitePi (fun _ : ι => drawLaw ν) i
    have chance : P.real (E i) =
        (drawLaw ν).real {x | ENNReal.ofReal x.1 < run.amount s i} := by
      have meas : MeasurableSet {x : ℝ × M | ENNReal.ofReal x.1 < run.amount s i} :=
        measurableSet_lt (by fun_prop) (by fun_prop)
      exact congrArg ENNReal.toReal (draw.measure_preimage meas.nullMeasurableSet)
    have parts : ∫ p, (E i).indicator (fun _ => (1 : ℝ)) p.1 * (G i p.2 - q p.2) ∂P.prod P =
        (∫ e, (E i).indicator (fun _ => (1 : ℝ)) e ∂P) * ∫ e, (G i e - q e) ∂P :=
      integral_prod_mul _ fun e => G i e - q e
    have moved : ∫ e, X i e ∂P = ∫ p, X i (fun j =>
        if j = i then ((p.1 j).1, (p.2 j).2) else p.2 j) ∂P.prod P := by
      rw [← integral_map new.measurable.aemeasurable (X_meas i).aestronglyMeasurable, new.map_eq]
    rw [moved, integral_congr_ae (.of_forall through), parts, integral_indicator_const _ (E_meas i),
      chance, smul_eq_mul, mul_one, integral_sub (G_int i) q_int]
  have W_le : ∫ e, ∑ p ∈ J.offDiag, W p e ∂P ≤ (∑ i ∈ J, a i) ^ 2 := by
    rw [integral_finsetSum _ fun p _ => W_int p, sq, Finset.sum_mul_sum, ← Finset.sum_product']
    refine (Finset.sum_le_sum fun p p_mem => ?_).trans (Finset.sum_le_sum_of_subset_of_nonneg
      (fun p p_mem => Finset.mem_product.mpr ⟨(Finset.mem_offDiag.mp p_mem).1,
        (Finset.mem_offDiag.mp p_mem).2.1⟩) fun p _ _ => mul_nonneg (a_nonneg _) (a_nonneg _))
    rw [integral_indicator_const _ ((E_meas p.1).inter (E_meas p.2)), smul_eq_mul, mul_one]
    have le := ENNReal.toReal_mono (ENNReal.mul_ne_top (finite p.1 (Finset.mem_offDiag.mp p_mem).1)
      (finite p.2 (Finset.mem_offDiag.mp p_mem).2.1))
      (drawsLaw_both_le ν (run.amount s) (Finset.mem_offDiag.mp p_mem).2.2)
    rwa [ENNReal.toReal_mul] at le
  have squares : ∑ i ∈ J, a i ^ 2 ≤ (∑ i ∈ J, a i) ^ 2 :=
    Finset.sum_sq_le_sq_sum_of_nonneg fun i _ => a_nonneg i
  have far : |∫ e, g (run.next s e) ∂P - (∫ e, q e ∂P + ∑ i ∈ J, ∫ e, X i e ∂P)| ≤
      3 * C * (∑ i ∈ J, a i) ^ 2 := by
    have sum_int : Integrable (fun e => ∑ i ∈ J, X i e) P :=
      integrable_finsetSum _ fun i _ => X_int i
    have join : ∫ e, g (run.next s e) ∂P - (∫ e, q e ∂P + ∑ i ∈ J, ∫ e, X i e ∂P) =
        ∫ e, (g (run.next s e) - (q e + ∑ i ∈ J, X i e)) ∂P := by
      have both : Integrable (fun e => q e + ∑ i ∈ J, X i e) P := q_int.add sum_int
      rw [integral_sub g_int both, integral_add q_int sum_int,
        integral_finsetSum _ fun i _ => X_int i]
    have pointwise (e) : ‖g (run.next s e) - (q e + ∑ i ∈ J, X i e)‖ ≤
        3 * C * ∑ p ∈ J.offDiag, W p e := pointwise e
    rw [join]
    refine (norm_integral_le_of_norm_le ((integrable_finsetSum _ fun p _ => W_int p).const_mul
      (3 * C)) (.of_forall pointwise)).trans ?_
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left W_le (by positivity)
  have close : |∑ i ∈ J, ∫ e, X i e ∂P - ∑ i ∈ J, a i * (∫ e, G i e ∂P - ∫ e, q e ∂P)| ≤
      2 * C * (∑ i ∈ J, a i) ^ 2 := by
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i i_mem => ?_).trans
      ((Finset.mul_sum _ _ _).symm.trans_le (mul_le_mul_of_nonneg_left squares (by positivity))))
    rw [X_eq i i_mem, ← sub_mul, abs_mul, mul_comm]
    have mean : |∫ e, G i e ∂P - ∫ e, q e ∂P| ≤ 2 * C := by
      rw [two_mul]
      exact (abs_sub _ _).trans (add_le_add (abs_integral_le _ fun _ => g_le _)
        (abs_integral_le _ fun _ => g_le _))
    exact mul_le_mul mean (abs_drawLaw_early_sub_le ν (finite i i_mem)) (abs_nonneg _)
      (by positivity)
  have q_eq : ∫ t, g t ∂P.map (fun e => run.next s (run.hushed s e)) = ∫ e, q e ∂P :=
    integral_map (next_meas.comp hushed_meas).aemeasurable g_meas.aestronglyMeasurable
  have G_eq (i) : ∫ t, g t ∂P.map (fun e => run.next s (run.alone s i e)) = ∫ e, G i e ∂P :=
    integral_map (next_meas.comp (alone_meas i)).aemeasurable g_meas.aestronglyMeasurable
  rw [integral_map next_meas.aemeasurable g_meas.aestronglyMeasurable, q_eq,
    Finset.sum_congr rfl fun i _ => by rw [G_eq i]]
  have one := abs_le.mp far
  have two := abs_le.mp close
  exact abs_le.mpr ⟨by linarith, by linarith⟩

variable (run) in
/-- **A law is nearly that of a step of the run** from the state `s`: it has the same amounts to the
first order, up to `e`, and those of the random events are at most `r` together. -/
def IsNearlyStep (s : S) (μ : Measure S) (r e : ℝ) : Prop :=
  ∃ J : Finset ι, (∀ i ∈ J, run.amount s i ≠ ⊤) ∧
    (∀ i ∉ J, run.amount s i = 0 ∨ run.amount s i = ⊤) ∧ ∑ i ∈ J, (run.amount s i).toReal ≤ r ∧
      IsNearlyLaw μ J (fun i => (run.amount s i).toReal)
        ((drawsLaw ν ι).map fun e => run.next s (run.hushed s e))
          (fun i => (drawsLaw ν ι).map fun e => run.next s (run.alone s i e)) e

/-- What such a law leaves is nearly what a step of the run does. -/
theorem IsNearlyStep.abs_sub_le (marks : run.GoesByMarks) {s : S} {μ : Measure S} {r e : ℝ}
    (near : run.IsNearlyStep ν s μ r e) {g : S → ℝ} {C : ℝ} (g_meas : Measurable g)
    (g_le : ∀ s, |g s| ≤ C) :
    |∫ t, g t ∂μ - ∫ t, g t ∂(drawsLaw ν ι).map (run.next s)| ≤ C * (e + 5 * r ^ 2) := by
  obtain ⟨J, finite, others, sum_le, near⟩ := near
  have C_nonneg : 0 ≤ C := (abs_nonneg (g s)).trans (g_le _)
  have squares := pow_le_pow_left₀ (Finset.sum_nonneg fun i _ => ENNReal.toReal_nonneg) sum_le 2
  refine (near.abs_sub_le (isNearlyLaw ν marks finite others) g_meas g_le).trans
    (mul_le_mul_of_nonneg_left ?_ C_nonneg)
  linarith

/-- The state after some steps is measurable in the draws. -/
theorem measurable_state (n : ℕ) :
    Measurable fun p : S × (ℕ → ι → ℝ × M) => run.state p.1 p.2 n := by
  induction n with
  | zero => exact measurable_fst
  | succ n step =>
    exact run.next_meas.comp (step.prodMk ((measurable_pi_apply n).comp measurable_snd))

/-- **The law of the state after some steps**, each by the law `κ` of a step. -/
noncomputable def lawAfter (κ : Kernel S S) : ℕ → Kernel S S
  | 0 => Kernel.id
  | n + 1 => lawAfter κ n ∘ₖ κ

/-- It is one of probability. -/
instance (κ : Kernel S S) [IsMarkovKernel κ] (n : ℕ) : IsMarkovKernel (lawAfter κ n) := by
  induction n with
  | zero => exact inferInstanceAs (IsMarkovKernel Kernel.id)
  | succ n _ => exact inferInstanceAs (IsMarkovKernel (lawAfter κ n ∘ₖ κ))

variable (run) in
/-- **The errors of the steps add up.** If a step by the law `κ` is nearly one of the run, up to `q`
in the states of a set `K`, then `n` steps are up to `n * q`, but for the probability that the run
leaves the set. -/
theorem abs_integral_lawAfter_sub_le {κ : Kernel S S} [IsMarkovKernel κ] {K : Set S}
    (K_meas : MeasurableSet K) {q : ℝ} (q_nonneg : 0 ≤ q)
    (near : ∀ s ∈ K, ∀ (g : S → ℝ) (C : ℝ), Measurable g → (∀ s, |g s| ≤ C) →
      |∫ t, g t ∂κ s - ∫ t, g t ∂(drawsLaw ν ι).map (run.next s)| ≤ C * q) (n : ℕ) (s : S)
    {g : S → ℝ} {C : ℝ} (g_meas : Measurable g) (g_le : ∀ s, |g s| ≤ C) :
    |∫ t, g t ∂lawAfter κ n s -
        ∫ E, g (run.state s E n) ∂Measure.infinitePi fun _ : ℕ => drawsLaw ν ι| ≤
      C * (n * q + 2 * (Measure.infinitePi fun _ : ℕ => drawsLaw ν ι).real
        {E | ∃ k < n, run.state s E k ∉ K}) := by
  set P := Measure.infinitePi fun _ : ℕ => drawsLaw ν ι
  induction n generalizing s with
  | zero =>
    have start : ∫ t, g t ∂lawAfter κ 0 s = g s := by
      change ∫ t, g t ∂Kernel.id s = g s
      rw [Kernel.id_apply, integral_dirac' _ _ g_meas.stronglyMeasurable]
    simp [start, state]
  | succ n step =>
    have C_nonneg : 0 ≤ C := (abs_nonneg _).trans (g_le s)
    have next_meas : Measurable (run.next s) := run.next_meas.comp measurable_prodMk_left
    let left (n : ℕ) (s : S) : Set (ℕ → ι → ℝ × M) := {E | ∃ k < n, run.state s E k ∉ K}
    have whole (n : ℕ) : MeasurableSet {p : S × (ℕ → ι → ℝ × M) | p.2 ∈ left n p.1} := by
      have split : {p : S × (ℕ → ι → ℝ × M) | p.2 ∈ left n p.1} = ⋃ k ∈ Finset.range n,
          (fun p => run.state p.1 p.2 k) ⁻¹' Kᶜ := by
        ext p
        simp only [left, mem_iUnion, mem_ofPred_eq, exists_prop, Finset.mem_range, mem_preimage,
          mem_compl_iff]
      rw [split]
      exact Finset.measurableSet_biUnion _ fun k _ => run.measurable_state k K_meas.compl
    have left_meas (n) (s) : MeasurableSet (left n s) := measurable_prodMk_left (whole n)
    have state_meas (n) (s) : Measurable fun E => run.state s E n :=
      (run.measurable_state n).comp measurable_prodMk_left
    have q'_nonneg : 0 ≤ C * (((n + 1 : ℕ) : ℝ) * q) := by positivity
    by_cases s_mem : s ∈ K
    swap
    · have all : left (n + 1) s = univ := eq_univ_of_forall fun E => ⟨0, n.succ_pos, s_mem⟩
      change _ ≤ C * (_ + 2 * P.real (left (n + 1) s))
      rw [all, probReal_univ, two_mul]
      refine (abs_sub _ _).trans ((add_le_add (abs_integral_le _ g_le)
        (abs_integral_le P fun _ => g_le _)).trans ?_)
      linarith
    have first := measurePreserving_cons (drawsLaw ν ι)
    let h (t : S) : ℝ := ∫ x, g x ∂lawAfter κ n t
    let h' (t : S) : ℝ := ∫ E, g (run.state t E n) ∂P
    have h_meas : Measurable h := (g_meas.stronglyMeasurable.integral_kernel).measurable
    have h_le (t) : |h t| ≤ C := abs_integral_le _ g_le
    have h'_meas : Measurable h' :=
      ((g_meas.comp (run.measurable_state n)).stronglyMeasurable.integral_prod_right').measurable
    have h'_le (t) : |h' t| ≤ C := abs_integral_le P fun _ => g_le _
    -- both take their first step and go on
    have own : ∫ t, g t ∂lawAfter κ (n + 1) s = ∫ t, h t ∂κ s :=
      Kernel.integral_comp (integrable_of_abs_le _ g_meas g_le)
    have other : ∫ E, g (run.state s E (n + 1)) ∂P =
        ∫ e, h' (run.next s e) ∂drawsLaw ν ι := by
      have meas : Measurable fun E => g (run.state s E (n + 1)) := g_meas.comp (state_meas _ s)
      change ∫ E, _ ∂Measure.infinitePi (fun _ : ℕ => drawsLaw ν ι) = _
      rw [← first.map_eq, integral_map first.measurable.aemeasurable meas.aestronglyMeasurable,
        integral_prod _ (show Integrable (fun p : (ι → ℝ × M) × (ℕ → ι → ℝ × M) =>
          g (run.state s (fun n => Nat.casesOn n p.1 p.2) (n + 1))) _ from
            integrable_of_abs_le _ (meas.comp first.measurable) fun _ => g_le _)]
      refine integral_congr_ae (.of_forall fun e => integral_congr_ae (.of_forall fun E => ?_))
      exact congrArg g (run.state_succ s (fun n => Nat.casesOn n e E) n).symm
    have leaves : ∫ e, P.real (left n (run.next s e)) ∂drawsLaw ν ι ≤ P.real (left (n + 1) s) := by
      have later_meas : MeasurableSet {p : (ι → ℝ × M) × (ℕ → ι → ℝ × M) |
          p.2 ∈ left n (run.next s p.1)} :=
        ((next_meas.comp measurable_fst).prodMk measurable_snd) (whole n)
      have part : ((drawsLaw ν ι).prod P).real {p | p.2 ∈ left n (run.next s p.1)} =
          ∫ e, P.real (left n (run.next s e)) ∂drawsLaw ν ι := by
        have near (e) : P.real (left n (run.next s e)) =
            (P (Prod.mk e ⁻¹' {p | p.2 ∈ left n (run.next s p.1)})).toReal := rfl
        rw [Measure.real, Measure.prod_apply later_meas, funext near]
        exact (integral_toReal (measurable_measure_prodMk_left later_meas).aemeasurable
          (.of_forall fun e => measure_lt_top _ _)).symm
      rw [← part, Measure.real, Measure.real, ← first.measure_preimage
        (left_meas _ s).nullMeasurableSet]
      refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono ?_)
      rintro ⟨e, E⟩ ⟨k, k_lt, out⟩
      refine ⟨k + 1, by omega, ?_⟩
      rwa [← state_succ]
    have now := near s s_mem h C h_meas h_le
    rw [integral_map next_meas.aemeasurable h_meas.aestronglyMeasurable] at now
    have later : |∫ e, h (run.next s e) ∂drawsLaw ν ι - ∫ e, h' (run.next s e) ∂drawsLaw ν ι| ≤
        C * (n * q + 2 * P.real (left (n + 1) s)) := by
      have left_int : Integrable (fun e => P.real (left n (run.next s e))) (drawsLaw ν ι) := by
        have meas : Measurable fun t => P.real (left n t) :=
          (measurable_measure_prodMk_left (whole n)).ennreal_toReal
        exact integrable_of_abs_le (C := 1) _ (meas.comp next_meas) fun e =>
          (abs_of_nonneg measureReal_nonneg).trans_le measureReal_le_one
      have one : Integrable (fun e => h (run.next s e)) (drawsLaw ν ι) :=
        integrable_of_abs_le _ (h_meas.comp next_meas) fun _ => h_le _
      have two : Integrable (fun e => h' (run.next s e)) (drawsLaw ν ι) :=
        integrable_of_abs_le _ (h'_meas.comp next_meas) fun _ => h'_le _
      have each (e) : ‖h (run.next s e) - h' (run.next s e)‖ ≤
          C * (n * q + 2 * P.real (left n (run.next s e))) := step (run.next s e)
      have most_int : Integrable (fun e => C * (n * q + 2 * P.real (left n (run.next s e))))
          (drawsLaw ν ι) := ((integrable_const (n * q)).add (left_int.const_mul 2)).const_mul C
      rw [← integral_sub one two]
      refine (norm_integral_le_of_norm_le most_int (.of_forall each)).trans ?_
      have total : ∫ e, (n * q + 2 * P.real (left n (run.next s e))) ∂drawsLaw ν ι =
          n * q + 2 * ∫ e, P.real (left n (run.next s e)) ∂drawsLaw ν ι := by
        rw [integral_add (integrable_const _) (left_int.const_mul 2), integral_const_mul,
          integral_const, probReal_univ, one_smul, integral_const_mul]
      rw [integral_const_mul, total]
      exact mul_le_mul_of_nonneg_left (by linarith) C_nonneg
    rw [own, other]
    refine (abs_sub_le _ _ _).trans ((add_le_add now later).trans_eq ?_)
    push_cast
    ring

end StepRun

end MicroSimulator
