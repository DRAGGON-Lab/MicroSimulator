module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic /- integral_pow -/
public import Mathlib.Topology.Algebra.Order.Floor /- powers over factorials -/
public import Mathlib.Topology.ContinuousMap.Compact /- the norm of C([0, T], E) -/
public import Mathlib.Topology.MetricSpace.Contracting /- fixed points of contractions -/

/-!
# Courses found by iteration

To find a course that decides its own rate, put a guess into the rate and take the course that it
leads to as the next guess. This ends at a course that leads to itself if each round forgets the
past: how far two next guesses are apart at the time `t` depends on how far the guesses were apart
until `t`, and is small for a short time.

`exists_fixed_course` states this with squares, `‖next‖² ≤ A ∫₀ᵗ ‖guess‖²`. After `n` rounds the
square is smaller by the factor `(A t)ⁿ / n!`, and that is small for a large `n`.
-/

@[expose] public section

open MeasureTheory Set
open scoped Nat

namespace MicroSimulator

/-- **A course that leads to itself**, over the times from zero to `T`. -/
theorem exists_fixed_course {E : Type*} [NormedAddCommGroup E] [CompleteSpace E] {T A : ℝ}
    (T_nonneg : 0 ≤ T) (A_nonneg : 0 ≤ A) (step : (ℝ → E) → ℝ → E)
    (continuousOn : ∀ w, Continuous w → ContinuousOn (step w) (Icc 0 T))
    (closer : ∀ w w', Continuous w → Continuous w' → ∀ t ∈ Icc 0 T,
      ‖step w t - step w' t‖ ^ 2 ≤ A * ∫ s in 0..t, ‖w s - w' s‖ ^ 2) :
    ∃ w, Continuous w ∧ ∀ t ∈ Icc 0 T, step w t = w t := by
  let extended (w : C(Icc 0 T, E)) : ℝ → E := IccExtend T_nonneg w
  have extended_continuous (w : C(Icc 0 T, E)) : Continuous (extended w) :=
    w.continuous.Icc_extend'
  have extended_eq (w : C(Icc 0 T, E)) (t) (t_mem : t ∈ Icc 0 T) : extended w t = w ⟨t, t_mem⟩ :=
    IccExtend_of_mem _ _ t_mem
  let next (w : C(Icc 0 T, E)) : C(Icc 0 T, E) := ⟨(Icc 0 T).domRestrict (step (extended w)),
    continuousOn_iff_continuous_domRestrict.mp (continuousOn _ (extended_continuous w))⟩
  -- after `n` rounds
  have after (n : ℕ) (w w' : C(Icc 0 T, E)) : ∀ t (t_mem : t ∈ Icc 0 T),
      ‖(next^[n] w) ⟨t, t_mem⟩ - (next^[n] w') ⟨t, t_mem⟩‖ ^ 2 ≤
        (A * t) ^ n / n ! * dist w w' ^ 2 := by
    induction n with
    | zero =>
      intro t t_mem
      rw [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_mul, ← dist_eq_norm]
      exact pow_le_pow_left₀ dist_nonneg (ContinuousMap.dist_apply_le_dist _) 2
    | succ n known =>
      intro t t_mem
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      set v := next^[n] w
      set v' := next^[n] w'
      refine (closer _ _ (extended_continuous v) (extended_continuous v') t t_mem).trans ?_
      have power : ∫ s in 0..t, (A * s) ^ n / n ! * dist w w' ^ 2 =
          A ^ n * t ^ (n + 1) / (n + 1)! * dist w w' ^ 2 := by
        have each (s : ℝ) : (A * s) ^ n / n ! * dist w w' ^ 2 =
            A ^ n / n ! * dist w w' ^ 2 * s ^ n := by
          rw [mul_pow]
          ring
        simp only [each]
        rw [intervalIntegral.integral_const_mul, integral_pow, Nat.factorial_succ]
        push_cast
        field_simp
        ring
      have less : ∫ s in 0..t, ‖extended v s - extended v' s‖ ^ 2 ≤
          ∫ s in 0..t, (A * s) ^ n / n ! * dist w w' ^ 2 := by
        refine intervalIntegral.integral_mono_on t_mem.1
          ((((extended_continuous v).sub (extended_continuous v')).norm.pow 2).intervalIntegrable
            _ _) (Continuous.intervalIntegrable (by fun_prop) _ _) fun s s_mem => ?_
        have inside : s ∈ Icc 0 T := ⟨s_mem.1, s_mem.2.trans t_mem.2⟩
        rw [extended_eq v s inside, extended_eq v' s inside]
        exact known s inside
      rw [power] at less
      refine (mul_le_mul_of_nonneg_left less A_nonneg).trans_eq ?_
      rw [mul_pow]
      ring
  obtain ⟨n, small⟩ : ∃ n : ℕ, (A * T) ^ n / n ! < 1 / 4 :=
    ((FloorSemiring.tendsto_pow_div_factorial_atTop (A * T)).eventually_lt_const
      (by norm_num)).exists
  have contracts : ContractingWith (1 / 2) (next^[n]) := by
    refine ⟨NNReal.half_lt_self one_ne_zero, LipschitzWith.of_dist_le_mul fun w w' => ?_⟩
    have half : ((1 / 2 : NNReal) : ℝ) = 1 / 2 := by norm_num
    rw [half]
    refine (ContinuousMap.dist_le (by positivity)).mpr fun ⟨t, t_mem⟩ => ?_
    rw [dist_eq_norm]
    refine abs_le_of_sq_le_sq' ((after n w w' t t_mem).trans ?_) (by positivity) |>.2
    have factor : (A * t) ^ n / n ! ≤ 1 / 4 := by
      refine le_trans ?_ small.le
      exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (mul_nonneg A_nonneg t_mem.1)
        (mul_le_mul_of_nonneg_left t_mem.2 A_nonneg) n) (by positivity)
    nlinarith [mul_le_mul_of_nonneg_right factor (sq_nonneg (dist w w'))]
  have : Nonempty C(Icc 0 T, E) := ⟨0⟩
  have fixed := contracts.isFixedPt_fixedPoint_iterate
  set w := ContractingWith.fixedPoint (next^[n]) contracts
  refine ⟨extended w, extended_continuous w, fun t t_mem => ?_⟩
  rw [extended_eq w t t_mem]
  exact DFunLike.congr_fun fixed ⟨t, t_mem⟩

end MicroSimulator
