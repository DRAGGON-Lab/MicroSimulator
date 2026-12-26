module

public import MicroSimulator.Document.Format.Distribution /- Distribution.sample -/
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order /- monotone functions -/

/-!
# Draws from a distribution are measurable

A quantity that a document draws is a function of a number between `0` and `1`, and this function is
measurable. For a normal quantity it is the quantile, which grows with the number.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter

namespace MicroSimulator

/-- **The normal quantile is measurable**: it grows, between the numbers `0` and `1`. -/
theorem measurable_normalQuantile : Measurable normalQuantile := by
  have inside : MeasurableSet (Ioo (0 : unitInterval) 1) := measurableSet_Ioo
  refine measurable_of_restrict_of_restrict_compl inside (Monotone.measurable ?_) ?_
  · rintro ⟨u, u_pos, u_lt⟩ ⟨v, v_pos, v_lt⟩ le
    have le : (u : ℝ) ≤ v := le
    refine csInf_le_csInf ?_ ?_ fun x (above : (v : ℝ) ≤ _) => le.trans above
    · obtain ⟨low, below⟩ := ((tendsto_cdf_atBot (gaussianReal 0 1)).eventually_lt_const
        (show (0 : ℝ) < u from u_pos)).exists
      refine ⟨low, fun x (above : (u : ℝ) ≤ _) => ?_⟩
      by_contra less
      exact not_lt.mpr (above.trans (monotone_cdf _ (not_le.mp less).le)) below
    · obtain ⟨high, above⟩ := ((tendsto_cdf_atTop (gaussianReal 0 1)).eventually_const_lt
        (show (v : ℝ) < 1 from v_lt)).exists
      exact ⟨high, above.le⟩
  · have ends : (Ioo (0 : unitInterval) 1)ᶜ ⊆ {0, 1} := by
      intro u outside
      by_contra other
      simp only [mem_insert_iff, mem_singleton_iff, not_or] at other
      exact outside ⟨unitInterval.pos_iff_ne_zero.mpr other.1,
        unitInterval.lt_one_iff_ne_one.mpr other.2⟩
    have : Countable ↥(Ioo (0 : unitInterval) 1)ᶜ := ((toFinite {0, 1}).subset ends).countable
    exact measurable_of_countable _

/-- **A draw is a measurable function of its number.** -/
theorem Distribution.measurable_sample (distribution : Distribution) :
    Measurable distribution.sample := by
  have spread : Measurable fun u => distribution.spread.sample u := by
    cases distribution.spread with
    | constant value => exact measurable_const
    | uniform lower upper => exact (measurable_subtype_coe.const_mul _).const_add _
    | normal mean deviation => exact (measurable_normalQuantile.const_mul _).const_add _
  unfold sample
  cases distribution.minimum <;> cases distribution.maximum <;> simp only [Option.elim]
  · exact spread
  · exact spread.min measurable_const
  · exact spread.max measurable_const
  · exact (spread.max measurable_const).min measurable_const

end MicroSimulator
