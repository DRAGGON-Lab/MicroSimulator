module

public import Mathlib.Probability.Distributions.Exponential /- expMeasure -/
public import Mathlib.Probability.Independence.InfinitePi /- infinitePi -/
public import Mathlib.Probability.Independence.Integration /- products of expectations -/

/-!
# Waits drawn in every step

In a model a random event happens once the integral of its rate reaches a wait, which is drawn once
from the exponential distribution of mean one. A run may draw anew in every step instead. In a step
over which the integral grows by `a`, the event then happens with the probability `1 - exp(-a)`,
whatever came before.

These are the same process, for any number of steps of any lengths, and not just in the limit of
short steps. Let a run draw a wait in every step and let the event happen if the wait is less than
`a`, which has the stated probability. Add the wait of the step in which the event happens to all
the amounts before it. The sum is a wait `W` for the whole run, and the event happens in the first
step in which the integral exceeds `W`. The sum has the exponential distribution, because what is
left of an exponential wait after a time `a` is distributed as a new one, `measurePreserving_carry`.

The amounts may depend on everything that the draws of the steps before have done, and there may be
any number of waits at once. The waits for the whole run are still independent of each other,
`StepRun.measurePreserving_carried`, and `StepRun.carried_eq` says when each one ends. So a run that
draws in every step does what one does that draws each wait once, `StepRun.ae_state_eq`, and the
two reach any state with the same probability, `StepRun.map_state`.

A wait comes with other numbers, which decide what its event does. They are those of the step in
which it happens. An amount may also be infinite. The event then happens in that step for certain,
as one does that depends on a condition and uses only the other numbers.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace MicroSimulator

variable {ι M S : Type*} [MeasurableSpace M] [MeasurableSpace S]

/-- **One wait out of two**: that of a step if it is shorter than the amount `a` of the step, and
else the amount and the wait `w` that is drawn for the time after. -/
noncomputable def carry (a : ℝ≥0∞) (e w : ℝ × M) : ℝ × M :=
  if ENNReal.ofReal e.1 < a then e else (a.toReal + w.1, w.2)

/-- One wait out of two is measurable. -/
theorem measurable_carry : Measurable fun p : ℝ≥0∞ × (ℝ × M) × (ℝ × M) => carry p.1 p.2.1 p.2.2 :=
  Measurable.ite (measurableSet_lt (by fun_prop) (by fun_prop)) (by fun_prop) (by fun_prop)

/-- Nearly all waits are positive. -/
theorem ae_expMeasure_nonneg : ∀ᵐ x ∂expMeasure 1, 0 ≤ x := by
  refine (ae_withDensity_iff (measurable_exponentialPDFReal 1).ennreal_ofReal).mpr
    (.of_forall fun x some => ?_)
  by_contra! negative
  exact some (exponentialPDF_of_neg negative)

/-- **What is left of a wait is distributed as a new one**: to exceed `a` has the probability
`exp(-a)`, and what is left then has the exponential distribution. -/
theorem expMeasure_inter_Ici {a : ℝ} (a_nonneg : 0 ≤ a) {s : Set ℝ} (s_meas : MeasurableSet s) :
    expMeasure 1 (s ∩ Ici a) =
      ENNReal.ofReal (Real.exp (-a)) * expMeasure 1 ((a + ·) ⁻¹' s) := by
  have density {s : Set ℝ} (s_meas : MeasurableSet s) :
      expMeasure 1 s = ∫⁻ x, s.indicator (exponentialPDF 1) x := by
    rw [lintegral_indicator s_meas]
    exact withDensity_apply _ s_meas
  have shift (x : ℝ) : (s ∩ Ici a).indicator (exponentialPDF 1) (a + x) =
      ENNReal.ofReal (Real.exp (-a)) * ((a + ·) ⁻¹' s).indicator (exponentialPDF 1) x := by
    by_cases x_mem : a + x ∈ s
    · rw [indicator_of_mem (show x ∈ (a + ·) ⁻¹' s from x_mem)]
      rcases lt_or_ge x 0 with negative | x_nonneg
      · rw [indicator_of_notMem fun both => by linarith [mem_Ici.mp (mem_of_mem_inter_right both)],
          exponentialPDF_of_neg negative, mul_zero]
      · have both : a + x ∈ s ∩ Ici a := ⟨x_mem, le_add_of_nonneg_right x_nonneg⟩
        rw [indicator_of_mem both, exponentialPDF_of_nonneg (add_nonneg a_nonneg x_nonneg),
          exponentialPDF_of_nonneg x_nonneg, ← ENNReal.ofReal_mul (Real.exp_nonneg _)]
        simp only [one_mul, ← Real.exp_add, neg_add]
    · rw [indicator_of_notMem fun both => x_mem (mem_of_mem_inter_left both),
        indicator_of_notMem (show x ∉ (a + ·) ⁻¹' s from x_mem), mul_zero]
  rw [density (s_meas.inter measurableSet_Ici), density ((measurable_const_add a) s_meas),
    ← lintegral_add_left_eq_self _ a, lintegral_congr shift, lintegral_const_mul' _ _
      ENNReal.ofReal_ne_top]

/-- The probability that a wait is shorter than `a`, as a run draws it. -/
theorem expMeasure_Ici {a : ℝ} (a_nonneg : 0 ≤ a) :
    expMeasure 1 (Ici a) = ENNReal.ofReal (Real.exp (-a)) := by
  have probability := isProbabilityMeasure_expMeasure one_pos
  have whole := expMeasure_inter_Ici a_nonneg MeasurableSet.univ
  rwa [univ_inter, preimage_univ, measure_univ, mul_one] at whole

variable (ν : Measure M) [IsProbabilityMeasure ν]

/-- **The distribution of a draw**: an exponential wait of mean one, and other numbers that are
independent of it. -/
noncomputable abbrev drawLaw : Measure (ℝ × M) :=
  (expMeasure 1).prod ν

/-- The distribution of a draw is one of probability. -/
instance : IsProbabilityMeasure (drawLaw ν) :=
  have := isProbabilityMeasure_expMeasure one_pos
  inferInstance

/-- **One wait out of two is distributed as each of them.** -/
theorem measurePreserving_carry (a : ℝ≥0∞) :
    MeasurePreserving (fun p : (ℝ × M) × (ℝ × M) => carry a p.1 p.2)
      ((drawLaw ν).prod (drawLaw ν)) (drawLaw ν) := by
  have probability := isProbabilityMeasure_expMeasure one_pos
  rcases eq_or_ne a ⊤ with rfl | finite
  · have first : (fun p : (ℝ × M) × (ℝ × M) => carry ⊤ p.1 p.2) = Prod.fst :=
      funext fun p => ite_eq_left ENNReal.ofReal_lt_top
    rw [first]
    exact measurePreserving_fst
  have meas : Measurable fun p : (ℝ × M) × (ℝ × M) => carry a p.1 p.2 :=
    measurable_carry.comp (measurable_const.prodMk measurable_id)
  refine ⟨meas, (Measure.prod_eq fun s t s_meas t_meas => ?_).symm⟩
  set A : Set ℝ := {x | ENNReal.ofReal x < a}
  have A_meas : MeasurableSet A := measurableSet_lt (by fun_prop) (by fun_prop)
  have shifted : MeasurableSet ((a.toReal + ·) ⁻¹' s) := (measurable_const_add _) s_meas
  have late {s : Set ℝ} : expMeasure 1 (s ∩ Aᶜ) = expMeasure 1 (s ∩ Ici a.toReal) := by
    refine measure_congr ?_
    filter_upwards [ae_expMeasure_nonneg] with x x_nonneg
    refine propext (and_congr_right fun _ => ?_)
    change ¬ ENNReal.ofReal x < a ↔ a.toReal ≤ x
    rw [not_lt, ENNReal.le_ofReal_iff_toReal_le finite x_nonneg]
  have parts : (fun p : (ℝ × M) × (ℝ × M) => carry a p.1 p.2) ⁻¹' s ×ˢ t =
      ((s ∩ A) ×ˢ t) ×ˢ univ ∪ (Aᶜ ×ˢ univ) ×ˢ (((a.toReal + ·) ⁻¹' s) ×ˢ t) := by
    ext ⟨⟨x, m⟩, y, m'⟩
    by_cases early : ENNReal.ofReal x < a <;> simp [carry, A, early]
  have apart : Disjoint (((s ∩ A) ×ˢ t) ×ˢ (univ : Set (ℝ × M)))
      ((Aᶜ ×ˢ univ) ×ˢ (((a.toReal + ·) ⁻¹' s) ×ˢ t)) :=
    disjoint_left.mpr fun p first second => second.1.1 first.1.1.2
  rw [Measure.map_apply meas (s_meas.prod t_meas), parts, measure_union apart
    ((A_meas.compl.prod .univ).prod (shifted.prod t_meas))]
  simp only [Measure.prod_prod, measure_univ, mul_one]
  have beyond : expMeasure 1 Aᶜ = ENNReal.ofReal (Real.exp (-a.toReal)) := by
    have := late (s := univ)
    rwa [univ_inter, univ_inter, expMeasure_Ici ENNReal.toReal_nonneg] at this
  rw [beyond, ← mul_assoc, ← expMeasure_inter_Ici ENNReal.toReal_nonneg s_meas, ← late, ← add_mul,
    measure_inter_add_sdiff₀ s A_meas.nullMeasurableSet |>.symm]
  rfl

/-- **The distribution of any number of draws**, which are independent. -/
noncomputable abbrev drawsLaw (ι : Type*) : Measure (ι → ℝ × M) :=
  Measure.infinitePi fun _ => drawLaw ν

/-- What makes one draw out of two makes any number of them out of twice as many. -/
theorem measurePreserving_pi_of_two {f : ι → (ℝ × M) × (ℝ × M) → ℝ × M}
    (each : ∀ i, MeasurePreserving (f i) ((drawLaw ν).prod (drawLaw ν)) (drawLaw ν)) :
    MeasurePreserving (fun p : (ι → ℝ × M) × (ι → ℝ × M) => fun i => f i (p.1 i, p.2 i))
      ((drawsLaw ν ι).prod (drawsLaw ν ι)) (drawsLaw ν ι) := by
  have meas (i : ι) := (each i).measurable
  have meas_pi : Measurable fun p : (ι → ℝ × M) × (ι → ℝ × M) => fun i => f i (p.1 i, p.2 i) :=
    Measurable.of_eval fun i => (meas i).comp (by fun_prop :
      Measurable fun p : (ι → ℝ × M) × (ι → ℝ × M) => (p.1 i, p.2 i))
  refine ⟨meas_pi, Measure.eq_infinitePi _ fun s t t_meas => ?_⟩
  have box : MeasurableSet (Set.pi (s : Set ι) t) :=
    .pi s.countable_toSet fun i _ => t_meas i
  let g (i : ι) (e : ℝ × M) : ℝ≥0∞ := drawLaw ν (Prod.mk e ⁻¹' (f i ⁻¹' t i))
  have g_meas (i) : Measurable (g i) := measurable_measure_prodMk_left ((meas i) (t_meas i))
  have slices (e : ι → ℝ × M) : drawsLaw ν ι (Prod.mk e ⁻¹'
      ((fun p => fun i => f i (p.1 i, p.2 i)) ⁻¹' Set.pi (s : Set ι) t)) =
        ∏ i ∈ s, g i (e i) :=
    Measure.infinitePi_pi _ fun i _ => measurable_prodMk_left ((meas i) (t_meas i))
  rw [Measure.map_apply meas_pi box, Measure.prod_apply (meas_pi box), lintegral_congr slices,
    lintegral_prod_eq_prod_lintegral_of_indepFun s (fun i (e : ι → ℝ × M) => g i (e i))
      (iIndepFun_infinitePi g_meas) fun i => (g_meas i).comp (measurable_pi_apply i)]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [(measurePreserving_eval_infinitePi (fun _ : ι => drawLaw ν) i).lintegral_comp (g_meas i),
    ← Measure.prod_apply ((meas i) (t_meas i)),
    (each i).measure_preimage (t_meas i).nullMeasurableSet]

/-- **Any number of waits at once** out of two each, with an amount for each. -/
theorem measurePreserving_carry_pi (a : ι → ℝ≥0∞) :
    MeasurePreserving (fun p : (ι → ℝ × M) × (ι → ℝ × M) => fun i => carry (a i) (p.1 i) (p.2 i))
      ((drawsLaw ν ι).prod (drawsLaw ν ι)) (drawsLaw ν ι) :=
  measurePreserving_pi_of_two ν fun i => measurePreserving_carry ν (a i)

open Classical in
/-- **A wait is independent of its other numbers and of the other draws**: it may be taken from
draws of their own. -/
theorem measurePreserving_wait (i : ι) :
    MeasurePreserving (fun p : (ι → ℝ × M) × (ι → ℝ × M) => fun j =>
      if j = i then ((p.1 j).1, (p.2 j).2) else p.2 j)
        ((drawsLaw ν ι).prod (drawsLaw ν ι)) (drawsLaw ν ι) := by
  have probability := isProbabilityMeasure_expMeasure one_pos
  refine measurePreserving_pi_of_two ν
    (f := fun j p => if j = i then (p.1.1, p.2.2) else p.2) fun j => ?_
  by_cases same : j = i
  · simp only [same, ite_true]
    exact measurePreserving_fst.prod measurePreserving_snd
  · simp only [same, ite_false]
    exact measurePreserving_snd

/-- **The draws of the first step and of the others** are independent, and each distributed as
before. -/
theorem measurePreserving_cons {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] :
    MeasurePreserving (fun p : X × (ℕ → X) => fun n => Nat.casesOn n p.1 p.2)
      (μ.prod (Measure.infinitePi fun _ => μ)) (Measure.infinitePi fun _ => μ) := by
  have meas : Measurable fun p : X × (ℕ → X) => (fun n => Nat.casesOn n p.1 p.2 : ℕ → X) :=
    Measurable.of_eval fun n => by
      cases n with
      | zero => exact measurable_fst
      | succ n => exact (measurable_pi_apply n).comp measurable_snd
  refine ⟨meas, Measure.eq_infinitePi _ fun s t t_meas => ?_⟩
  classical
  have box : MeasurableSet (Set.pi (s : Set ℕ) t) := .pi s.countable_toSet fun i _ => t_meas i
  let s' := s.preimage Nat.succ Nat.succ_injective.injOn
  have mem (n : ℕ) : n ∈ s' ↔ n + 1 ∈ s := Finset.mem_preimage
  have parts : (fun p : X × (ℕ → X) => (fun n => Nat.casesOn n p.1 p.2 : ℕ → X)) ⁻¹'
      Set.pi (s : Set ℕ) t =
        (if 0 ∈ s then t 0 else univ) ×ˢ Set.pi (s' : Set ℕ) fun n => t (n + 1) := by
    ext ⟨x, E⟩
    constructor
    · intro inside
      refine ⟨?_, fun n n_mem => inside (n + 1) ((mem n).mp n_mem)⟩
      split_ifs with here
      · exact inside 0 here
      · trivial
    · rintro ⟨first, others⟩ (_ | n) n_mem
      · rwa [ite_eq_left (show 0 ∈ s from n_mem)] at first
      · exact others n ((mem n).mpr n_mem)
  have others : ∏ n ∈ s', μ (t (n + 1)) = ∏ n ∈ s.erase 0, μ (t n) := by
    refine Finset.prod_bij (fun n _ => n + 1) (fun n n_mem => ?_) (fun _ _ _ _ => Nat.succ.inj)
      (fun n n_mem => ?_) fun _ _ => rfl
    · exact Finset.mem_erase.mpr ⟨n.succ_ne_zero, (mem n).mp n_mem⟩
    · obtain ⟨positive, n_mem⟩ := Finset.mem_erase.mp n_mem
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero positive
      exact ⟨m, (mem m).mpr n_mem, rfl⟩
  rw [Measure.map_apply meas box, parts, Measure.prod_prod,
    Measure.infinitePi_pi _ fun n _ => t_meas (n + 1), others]
  split_ifs with here
  · exact Finset.mul_prod_erase s (fun n => μ (t n)) here
  · rw [measure_univ, one_mul, Finset.erase_eq_of_notMem here]

/-! ### Runs -/

/-- **A run that draws in every step**, by what it does: the amount by which the integral of each
rate grows in a step, and the state that the step leaves with what is drawn in it. The state holds
all that the run remembers. -/
structure StepRun (S ι M : Type*) [MeasurableSpace S] [MeasurableSpace M] where
  /-- the amount for each wait in a step from a state -/
  amount : S → ι → ℝ≥0∞
  /-- the state after a step -/
  next : S → (ι → ℝ × M) → S
  /-- the amounts are measurable -/
  amount_meas : ∀ i, Measurable fun s => amount s i
  /-- so is the next state -/
  next_meas : Measurable fun p : S × (ι → ℝ × M) => next p.1 p.2

namespace StepRun

variable (run : StepRun S ι M)

/-- **The state after some steps**, from a start and by the draws of the steps. -/
def state (s : S) (E : ℕ → ι → ℝ × M) : ℕ → S
  | 0 => s
  | n + 1 => run.next (state s E n) (E n)

/-- The wait of `i` **ends in the step** `n`: what is drawn there is less than the amount. -/
def Ends (s : S) (E : ℕ → ι → ℝ × M) (i : ι) (n : ℕ) : Prop :=
  ENNReal.ofReal (E n i).1 < run.amount (run.state s E n) i

/-- **The integral of a rate** before the step `n`. -/
noncomputable def total (s : S) (E : ℕ → ι → ℝ × M) (i : ι) (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range n, (run.amount (run.state s E k) i).toReal

/-- **The waits for a whole run** of `n` steps, from what is drawn in each. -/
noncomputable def carried : ℕ → S → (ℕ → ι → ℝ × M) → ι → ℝ × M
  | 0, _, E => E 0
  | n + 1, s, E => fun i =>
    carry (run.amount s i) (E 0 i) (carried n (run.next s (E 0)) (fun k => E (k + 1)) i)

/-- The waits for a whole run are measurable in its start and its draws. -/
theorem measurable_carried (n : ℕ) :
    Measurable fun p : S × (ℕ → ι → ℝ × M) => run.carried n p.1 p.2 := by
  induction n with
  | zero => exact (measurable_pi_apply 0).comp measurable_snd
  | succ n step =>
    have later : Measurable fun p : S × (ℕ → ι → ℝ × M) =>
        (run.next p.1 (p.2 0), fun k => p.2 (k + 1)) :=
      (run.next_meas.comp (measurable_fst.prodMk
        ((measurable_pi_apply 0).comp measurable_snd))).prodMk (by fun_prop)
    refine Measurable.of_eval fun i => measurable_carry.comp
      (((run.amount_meas i).comp measurable_fst).prodMk (Measurable.prodMk (by fun_prop) ?_))
    exact (measurable_pi_apply i).comp (step.comp later)

/-- **The waits for a whole run have the distribution of waits that are drawn once.** They are
independent and exponential, though the amounts depend on what is drawn. -/
theorem measurePreserving_carried (n : ℕ) (s : S) :
    MeasurePreserving (run.carried n s) (Measure.infinitePi fun _ => drawsLaw ν ι)
      (drawsLaw ν ι) := by
  induction n generalizing s with
  | zero => exact measurePreserving_eval_infinitePi (fun _ : ℕ => drawsLaw ν ι) 0
  | succ n step =>
    have meas : Measurable (run.carried (n + 1) s) :=
      (run.measurable_carried (n + 1)).comp (measurable_const.prodMk measurable_id)
    have first := measurePreserving_cons (drawsLaw ν ι)
    refine ⟨meas, ?_⟩
    rw [← first.map_eq, Measure.map_map meas first.measurable]
    -- with the first step given, the others leave waits that are independent of it
    have others : MeasurePreserving (fun p : (ι → ℝ × M) × (ℕ → ι → ℝ × M) =>
        (p.1, run.carried n (run.next s p.1) p.2))
          ((drawsLaw ν ι).prod (Measure.infinitePi fun _ => drawsLaw ν ι))
          ((drawsLaw ν ι).prod (drawsLaw ν ι)) :=
      (MeasurePreserving.id (drawsLaw ν ι)).skew_product
        (g := fun e E => run.carried n (run.next s e) E)
        ((run.measurable_carried n).comp ((run.next_meas.comp
          (measurable_const.prodMk measurable_fst)).prodMk measurable_snd))
        (.of_forall fun e => (step (run.next s e)).map_eq)
    exact ((measurePreserving_carry_pi ν (run.amount s)).comp others).map_eq

/-- The states after a step are those of the run from there. -/
theorem state_succ (s : S) (E : ℕ → ι → ℝ × M) (n : ℕ) :
    run.state (run.next s (E 0)) (fun k => E (k + 1)) n = run.state s E (n + 1) := by
  induction n with
  | zero => rfl
  | succ n step => exact congrArg (run.next · (E (n + 1))) step

/-- The integral of a rate, by its first step and the others. -/
theorem total_succ (s : S) (E : ℕ → ι → ℝ × M) (i : ι) (n : ℕ) :
    run.total s E i (n + 1) = (run.amount s i).toReal +
      run.total (run.next s (E 0)) (fun k => E (k + 1)) i n := by
  unfold total
  rw [Finset.sum_range_succ', add_comm]
  simp only [state_succ]
  rfl

/-- **The event comes when the integral of its rate reaches the wait.** Up to the first step in
which what is drawn is less than the amount, the integral adds up to less than the wait for the
whole run, and with this step it exceeds it. The other numbers are those of this step. -/
theorem carried_eq {s : S} {E : ℕ → ι → ℝ × M} {i : ι} {k n : ℕ}
    (waits : ∀ j < k, ¬ run.Ends s E i j) (ends : k = n ∨ k < n ∧ run.Ends s E i k) :
    run.carried n s E i = (run.total s E i k + (E k i).1, (E k i).2) := by
  induction k generalizing n s E with
  | zero =>
    have none : run.total s E i 0 = 0 := Finset.sum_range_zero _
    rw [none, zero_add]
    cases n with
    | zero => rfl
    | succ n => exact ite_eq_left (ends.resolve_left n.succ_ne_zero.symm).2
  | succ k step =>
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
    have same (j) : run.Ends (run.next s (E 0)) (fun k => E (k + 1)) i j ↔
        run.Ends s E i (j + 1) := by
      unfold Ends
      rw [state_succ]
    have rest := step (s := run.next s (E 0)) (E := fun k => E (k + 1)) (n := n)
      (fun j j_lt => (same j).not.mpr (waits (j + 1) (by omega)))
      (ends.imp (by omega) fun both => ⟨by omega, (same k).mpr both.2⟩)
    change carry _ _ (run.carried n _ _ i) = _
    rw [rest, total_succ, add_assoc]
    exact ite_eq_right (waits 0 k.succ_pos)

/-! ### The same run with each wait drawn once -/

/-- **A run uses each wait once.** What is drawn in a step matters only for the waits that end in
it. Some waits are spent in a state. Their rates are zero from then on, and a wait that ends is
spent. -/
structure UsesOnce (spent : S → ι → Prop) : Prop where
  /-- only what is drawn for the waits that end changes what a step leaves -/
  next_eq : ∀ s e e', (∀ i, ENNReal.ofReal (e i).1 < run.amount s i ∨
    ENNReal.ofReal (e' i).1 < run.amount s i → e i = e' i) → run.next s e = run.next s e'
  /-- a spent wait has no rate -/
  amount_eq : ∀ s i, spent s i → run.amount s i = 0
  /-- it stays spent -/
  stays : ∀ s e i, spent s i → spent (run.next s e) i
  /-- a wait that ends is spent -/
  ends : ∀ s e i, ENNReal.ofReal (e i).1 < run.amount s i → spent (run.next s e) i

/-- **The state after `n` steps, if each wait is drawn once.** In every step the amount is taken off
the waits, and an event happens if less than the amount is left. -/
noncomputable def once : ℕ → S → (ι → ℝ × M) → S
  | 0, s, _ => s
  | n + 1, s, w => once n (run.next s w) fun i => ((w i).1 - (run.amount s i).toReal, (w i).2)

/-- This state is measurable in the start and the waits. -/
theorem measurable_once (n : ℕ) : Measurable fun p : S × (ι → ℝ × M) => run.once n p.1 p.2 := by
  induction n with
  | zero => exact measurable_fst
  | succ n step =>
    have left : Measurable fun p : S × (ι → ℝ × M) => fun i =>
        ((p.2 i).1 - (run.amount p.1 i).toReal, (p.2 i).2) :=
      Measurable.of_eval fun i => by
        have amount : Measurable fun p : S × (ι → ℝ × M) => run.amount p.1 i :=
          (run.amount_meas i).comp measurable_fst
        exact ((by fun_prop : Measurable fun p : S × (ι → ℝ × M) => (p.2 i).1).sub
          amount.ennreal_toReal).prodMk (by fun_prop)
    exact step.comp (run.next_meas.prodMk left)

/-- Waits that are made of positive ones are positive. -/
theorem carried_nonneg {E : ℕ → ι → ℝ × M} (nonneg : ∀ n i, 0 ≤ (E n i).1) (n : ℕ) (s : S) (i : ι) :
    0 ≤ (run.carried n s E i).1 := by
  induction n generalizing s E with
  | zero => exact nonneg 0 i
  | succ n step =>
    change 0 ≤ (carry _ _ _).1
    unfold carry
    split_ifs
    · exact nonneg 0 i
    · exact add_nonneg ENNReal.toReal_nonneg (step (fun k => nonneg (k + 1)) _)

/-- The run that draws in every step is the one that draws each wait once, for the waits that are
not spent. -/
private theorem state_eq_of_agree {run : StepRun S ι M} {spent : S → ι → Prop}
    (uses : run.UsesOnce spent)
    {E : ℕ → ι → ℝ × M} (nonneg : ∀ n i, 0 ≤ (E n i).1) {k n : ℕ} (k_le : k ≤ n)
    (s : S) {w : ι → ℝ × M} (same : ∀ i, ¬ spent s i → w i = run.carried n s E i) :
    run.state s E k = run.once k s w := by
  induction n generalizing k s E w with
  | zero =>
    obtain rfl := Nat.le_zero.mp k_le
    rfl
  | succ n step =>
    rcases k with _ | k
    · rfl
    have k_le := Nat.le_of_succ_le_succ k_le
    have later := fun k => nonneg (k + 1)
    -- a wait ends in this step for both or for neither
    have ends (i) (fresh : ¬ spent s i) (late : ¬ ENNReal.ofReal (E 0 i).1 < run.amount s i) :
        run.amount s i ≠ ⊤ ∧ w i = ((run.amount s i).toReal +
          (run.carried n (run.next s (E 0)) (fun k => E (k + 1)) i).1,
          (run.carried n (run.next s (E 0)) (fun k => E (k + 1)) i).2) :=
      ⟨fun top => late (top ▸ ENNReal.ofReal_lt_top), (same i fresh).trans (ite_eq_right late)⟩
    have now : run.next s w = run.next s (E 0) := by
      refine uses.next_eq _ _ _ fun i either => ?_
      by_cases old : spent s i
      · rw [uses.amount_eq s i old] at either
        exact absurd either (not_or.mpr ⟨not_lt_zero, not_lt_zero⟩)
      by_cases early : ENNReal.ofReal (E 0 i).1 < run.amount s i
      · exact (same i old).trans (ite_eq_left early)
      · obtain ⟨finite, w_eq⟩ := ends i old early
        refine absurd (either.resolve_right early) (not_lt.mpr ?_)
        rw [w_eq, ENNReal.le_ofReal_iff_toReal_le finite (add_nonneg ENNReal.toReal_nonneg
          (run.carried_nonneg later n _ i))]
        exact le_add_of_nonneg_right (run.carried_nonneg later n _ i)
    rw [← state_succ, step later k_le (run.next s (E 0)) (w := fun i =>
      ((w i).1 - (run.amount s i).toReal, (w i).2)) fun i fresh => ?_, ← now]
    · rfl
    have old : ¬ spent s i := fun old => fresh (uses.stays s _ i old)
    have late : ¬ ENNReal.ofReal (E 0 i).1 < run.amount s i := fun early =>
      fresh (uses.ends s _ i early)
    rw [(ends i old late).2, add_sub_cancel_left]

/-- **To draw in every step is to draw each wait once.** The states of a run up to a step are those
of the run with the waits `carried` out of its draws, which are distributed as waits that are drawn
once. -/
theorem ae_state_eq [Countable ι] {run : StepRun S ι M} {spent : S → ι → Prop}
    (uses : run.UsesOnce spent) (n : ℕ) (s : S) :
    ∀ᵐ E ∂Measure.infinitePi fun _ : ℕ => drawsLaw ν ι,
      ∀ k ≤ n, run.state s E k = run.once k s (run.carried n s E) := by
  have positive : ∀ᵐ E ∂Measure.infinitePi fun _ : ℕ => drawsLaw ν ι, ∀ n i, 0 ≤ (E n i).1 :=
    ae_all_iff.mpr fun n => ae_all_iff.mpr fun i =>
      ((measurePreserving_eval_infinitePi (fun _ : ℕ => drawsLaw ν ι) n).quasiMeasurePreserving.ae
        ((measurePreserving_eval_infinitePi (fun _ : ι => drawLaw ν) i).quasiMeasurePreserving.ae
          (Measure.quasiMeasurePreserving_fst.ae ae_expMeasure_nonneg)))
  exact positive.mono fun E nonneg k k_le =>
    state_eq_of_agree uses nonneg k_le s fun _ _ => rfl

/-- **So the two have one distribution.** -/
theorem map_state [Countable ι] {run : StepRun S ι M} {spent : S → ι → Prop}
    (uses : run.UsesOnce spent) (n : ℕ) (s : S) :
    (Measure.infinitePi fun _ : ℕ => drawsLaw ν ι).map (fun E => run.state s E n) =
      (drawsLaw ν ι).map (run.once n s) := by
  have meas : Measurable (run.once n s) :=
    (run.measurable_once n).comp (measurable_const.prodMk measurable_id)
  have carried := run.measurePreserving_carried ν n s
  exact (Measure.map_congr ((ae_state_eq ν uses n s).mono fun E same => same n le_rfl)).trans
    ((Measure.map_map meas carried.measurable).symm.trans (congrArg _ carried.map_eq))

end StepRun

end MicroSimulator
