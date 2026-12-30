module

public import Mathlib.Probability.ProductMeasure /- infinitePi -/

/-!
# Drawing one of many numbers anew

Let the numbers `x i` be drawn independently. To draw one of them again leaves their distribution as
it is, `map_update_infinitePi`. So an event has probability zero if, whatever the others are, it
happens for almost none of the values of that one number, `infinitePi_eq_zero_of_update`.
-/

@[expose] public section

open MeasureTheory Set

namespace MicroSimulator

variable {ι : Type*} [DecidableEq ι] {X : ι → Type*} [∀ i, MeasurableSpace (X i)]
  {μ : ∀ i, Measure (X i)} [∀ i, IsProbabilityMeasure (μ i)]

/-- To exchange one number for another is measurable in both. -/
theorem measurable_exchange (i : ι) :
    Measurable fun p : (∀ i, X i) × X i => Function.update p.1 i p.2 := by
  refine Measurable.of_eval fun j => ?_
  by_cases same : j = i
  · subst same
    simpa using measurable_snd
  · simp only [Function.update_of_ne same]
    exact (measurable_pi_apply j).comp measurable_fst

/-- **A number that is drawn again leaves the distribution of all as it is.** -/
theorem map_update_infinitePi (i : ι) :
    ((Measure.infinitePi μ).prod (μ i)).map (fun p => Function.update p.1 i p.2) =
      Measure.infinitePi μ := by
  refine Measure.eq_infinitePi μ fun s t t_meas => ?_
  rw [Measure.map_apply (measurable_exchange i)
    (.pi s.countable_toSet fun i _ => t_meas i)]
  have box : (fun p : (∀ i, X i) × X i => Function.update p.1 i p.2) ⁻¹' (s : Set ι).pi t =
      ((s.erase i : Finset ι) : Set ι).pi t ×ˢ (if i ∈ s then t i else univ) := by
    ext ⟨x, y⟩
    simp only [mem_preimage, Set.mem_pi, mem_prod, Finset.coe_erase, Finset.mem_coe, mem_sdiff,
      mem_singleton_iff]
    constructor
    · refine fun all => ⟨fun j ⟨j_mem, other⟩ => ?_, ?_⟩
      · simpa [Function.update_of_ne other] using all j j_mem
      · split_ifs with i_mem
        exacts [by simpa using all i i_mem, mem_univ _]
    · rintro ⟨others, own⟩ j j_mem
      by_cases same : j = i
      · subst same
        simpa [j_mem] using own
      · simpa [Function.update_of_ne same] using others j ⟨j_mem, same⟩
  rw [box, Measure.prod_prod, Measure.infinitePi_pi _ fun i _ => t_meas i]
  split_ifs with i_mem
  · exact Finset.prod_erase_mul s (fun i => μ i (t i)) i_mem
  · rw [measure_univ, mul_one, Finset.erase_eq_of_notMem i_mem]

/-- **An event that happens for almost no value of one number has probability zero.** -/
theorem infinitePi_eq_zero_of_update {E : Set (∀ i, X i)} (measurable : MeasurableSet E) (i : ι)
    (rare : ∀ x, μ i {y | Function.update x i y ∈ E} = 0) : Measure.infinitePi μ E = 0 := by
  rw [← map_update_infinitePi (μ := μ) i, Measure.map_apply (measurable_exchange i) measurable,
    Measure.measure_prod_null (measurable_exchange i measurable)]
  exact .of_forall rare

end MicroSimulator
