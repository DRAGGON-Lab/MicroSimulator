module

public import Mathlib.Analysis.ODE.Gronwall /- le_gronwallBound_of_liminf_deriv_right_le -/
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus /- d/dt ∫ -/

/-!
# Grönwall's inequality for integrals

A quantity that is at most `a` and `b` times its own integral over the time so far grows no faster
than `a exp(b t)`. Mathlib has the inequality for a quantity with a derivative. The quantities of a
model are integrals of rates that may jump, and the inequality is stated of those here.
-/

@[expose] public section

open MeasureTheory Set

namespace MicroSimulator

/-- **Grönwall's inequality** for a function that need not be continuous. -/
theorem le_mul_exp_of_le_integral {S : ℝ → ℝ} {a b T : ℝ} (b_nonneg : 0 ≤ b)
    (integrable : IntervalIntegrable S volume 0 T)
    (bound : ∀ t ∈ Icc 0 T, S t ≤ a + b * ∫ s in 0..t, S s) :
    ∀ t ∈ Icc 0 T, S t ≤ a * Real.exp (b * t) := by
  intro t₀ t₀_mem
  have T_nonneg : 0 ≤ T := t₀_mem.1.trans t₀_mem.2
  have on : ∀ t ∈ Icc 0 T, IntervalIntegrable S volume 0 t := fun t t_mem =>
    integrable.mono_set (uIcc_subset_uIcc_left (by rwa [uIcc_of_le T_nonneg]))
  -- a continuous bound of `S`
  let M : ℝ → ℝ := fun t => a + b * ∫ s in 0..t, S s
  have M_cont : ContinuousOn M (Icc 0 T) := by
    have := intervalIntegral.continuousOn_primitive_interval (μ := volume)
      ((intervalIntegrable_iff_integrableOn_Icc_of_le T_nonneg).mp integrable |>.mono_set
        (by rw [uIcc_of_le T_nonneg]))
    rw [uIcc_of_le T_nonneg] at this
    exact continuousOn_const.add (continuousOn_const.mul this)
  have M_int : ∀ t ∈ Icc 0 T, IntervalIntegrable M volume 0 t := fun t t_mem =>
    (M_cont.mono (Icc_subset_Icc_right t_mem.2)).intervalIntegrable_of_Icc t_mem.1
  let H : ℝ → ℝ := fun t => a + b * ∫ s in 0..t, M s
  have M_le : ∀ t ∈ Icc 0 T, M t ≤ H t := fun t t_mem =>
    add_le_add_right (mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_on t_mem.1
      (on t t_mem) (M_int t t_mem)
      fun s s_mem => bound s ⟨s_mem.1, s_mem.2.trans t_mem.2⟩) b_nonneg) a
  have H_cont : ContinuousOn H (Icc 0 T) := by
    have := intervalIntegral.continuousOn_primitive_interval (μ := volume) (f := M) (a := 0)
      (b := T) (by rw [uIcc_of_le T_nonneg]; exact M_cont.integrableOn_Icc)
    rw [uIcc_of_le T_nonneg] at this
    exact continuousOn_const.add (continuousOn_const.mul this)
  have derivative : ∀ t ∈ Ico 0 T, HasDerivWithinAt H (b * M t) (Ici t) t := by
    intro t t_mem
    have near : Icc 0 T ∈ nhdsWithin t (Ioi t) :=
      Filter.mem_of_superset (Ioc_mem_nhdsGT t_mem.2)
        fun s s_mem => ⟨t_mem.1.trans s_mem.1.le, s_mem.2⟩
    have right : ContinuousWithinAt M (Ioi t) t :=
      (M_cont t ⟨t_mem.1, t_mem.2.le⟩).mono_of_mem_nhdsWithin near
    have measurable : StronglyMeasurableAtFilter M (nhdsWithin t (Ioi t)) volume :=
      ⟨Icc 0 T, near, (M_cont.aestronglyMeasurable measurableSet_Icc)⟩
    exact ((intervalIntegral.integral_hasDerivWithinAt_right
      (M_int t ⟨t_mem.1, t_mem.2.le⟩) measurable right).const_mul b).const_add a
  have H_le := le_gronwallBound_of_liminf_deriv_right_le (f := H) (f' := fun t => b * M t)
    (δ := a) (K := b) (ε := 0) H_cont
    (fun t t_mem r r_gt => (derivative t t_mem).liminf_right_slope_le r_gt)
    (by simp [H])
    (fun t t_mem => by
      simpa using mul_le_mul_of_nonneg_left (M_le t ⟨t_mem.1, t_mem.2.le⟩) b_nonneg) t₀ t₀_mem
  rw [gronwallBound_ε0, sub_zero] at H_le
  exact ((bound t₀ t₀_mem).trans (M_le t₀ t₀_mem)).trans H_le

end MicroSimulator
