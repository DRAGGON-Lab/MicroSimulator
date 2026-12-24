module

public import MicroSimulator.Foundations.Integrates /- le_mul_exp_of_le_integral -/
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic /- integral_pow -/
public import Mathlib.MeasureTheory.Function.L2Space /- square-integrable rates -/
public import Mathlib.Topology.Algebra.Order.Floor /- powers over factorials -/
public import Mathlib.Topology.ContinuousMap.Compact /- the norm of C([0, T], E) -/
public import Mathlib.Topology.MetricSpace.Contracting /- fixed points of contractions -/

/-!
# What spreads and reacts

A signal spreads by a law that says what becomes of it while something is added to it at a known
rate. The rate at which cells change the signal is not known beforehand, because it depends on the
signal itself. This file goes from the first law to the second, for states of any kind.

A `SpreadingLaw` relates a rate `g` to the courses `y` that it leads to over the times from zero to
`T`. `IsSpreading` lists what is asked of it: there is a course from every start for every rate, and
two courses are no farther apart than a constant times what they differed by at the start and what
was added differently since. A state then *spreads and reacts* if its course is one for the rate
`F(t, y(t))`, which is `IsMild`.

If the reaction `F` is Lipschitz in the state, there is such a course from every start,
`exists_isMild`, for as long as the law of spreading has courses. Two of them move apart no faster
than an exponential function, `IsMild.norm_sub_le`, so there is one for each start, and it depends
continuously on the start. The rate may jump in time, as it does when it depends on other cells.

The course is found as the limit of iteration: put a guess into the rate, and take the course that
it leads to as the next guess. After `n` rounds two guesses are closer than at first by the factor
`(L t)ⁿ / n!`, for a constant `L`, and that is small for a large `n`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Nat

namespace MicroSimulator

variable {E : Type*} [NormedAddCommGroup E]

/-- **Laws of spreading**: whether `y` is a course over the times from zero to `T` to which the rate
`g` is added. -/
abbrev SpreadingLaw (E : Type*) := ℝ → (ℝ → E) → (ℝ → E) → Prop

/-- **What is asked of a law of spreading**, for times up to `T₀`, with the constant `A`. -/
structure IsSpreading (S : SpreadingLaw E) (T₀ A : ℝ) : Prop where
  /-- the constant is at least one -/
  one_le : 1 ≤ A
  /-- a course is continuous in time -/
  continuousOn : ∀ {T g y}, S T g y → ContinuousOn y (Icc 0 T)
  /-- what is added is square-integrable in time -/
  square : ∀ {T g y}, S T g y → MemLp g 2 (volume.restrict (Icc 0 T))
  /-- there is a course from every start -/
  exists_of : ∀ {T g}, T ∈ Icc 0 T₀ → MemLp g 2 (volume.restrict (Icc 0 T)) → ∀ x,
    ∃ y, S T g y ∧ y 0 = x
  /-- near starts and near rates give near courses -/
  near : ∀ {T g g' y y'}, T ∈ Icc 0 T₀ → S T g y → S T g' y' → ∀ t ∈ Icc 0 T,
    ‖y t - y' t‖ ≤ A * (‖y 0 - y' 0‖ + ∫ s in 0..t, ‖g s - g' s‖)
  /-- a course is one for a shorter time -/
  mono : ∀ {T T' g y}, S T g y → T' ∈ Icc 0 T → S T' g y
  /-- a law is about its times -/
  congr : ∀ {T g g' y y'}, 0 ≤ T → S T g y → (∀ t ∈ Icc 0 T, g t = g' t) →
    (∀ t ∈ Icc 0 T, y t = y' t) → S T g' y'

/-- **A reaction**: a rate that is Lipschitz in the state, and bounded in time where the state is
zero. -/
structure IsReaction (F : ℝ → E → E) (K C : ℝ) : Prop where
  /-- states that are near react at near rates -/
  lipschitz : ∀ t x y, ‖F t x - F t y‖ ≤ K * ‖x - y‖
  /-- the rate along a continuous state can be integrated -/
  measurable : ∀ y : ℝ → E, Continuous y → AEStronglyMeasurable (fun t => F t (y t)) volume
  /-- the rate at zero is bounded -/
  bounded : ∀ t, ‖F t 0‖ ≤ C

/-- **What spreads and reacts** over the times from zero to `T`: `y` starts from `y₀`, spreads by
`S`, and reacts at the rate `F`. -/
structure IsMild (S : SpreadingLaw E) (F : ℝ → E → E) (T : ℝ) (y₀ : E) (y : ℝ → E) : Prop where
  /-- the state is a course for the rate at which it reacts -/
  law : S T (fun t => F t (y t)) y
  /-- it starts as stated -/
  start : y 0 = y₀

/-- The difference of two square-integrable rates can be integrated. -/
theorem intervalIntegrable_norm_sub {T : ℝ} {g g' : ℝ → E}
    (square : MemLp g 2 (volume.restrict (Icc 0 T)))
    (square' : MemLp g' 2 (volume.restrict (Icc 0 T))) {t : ℝ} (t_mem : t ∈ Icc 0 T) :
    IntervalIntegrable (fun s => ‖g s - g' s‖) volume 0 t := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le t_mem.1]
  exact IntegrableOn.mono_set ((square.sub square').integrable one_le_two).norm
    (Icc_subset_Icc_right t_mem.2)

namespace IsReaction

variable {F : ℝ → E → E} {K C : ℝ} (reaction : IsReaction F K C)

include reaction

/-- The rate grows at most linearly with the state. -/
theorem norm_le (t : ℝ) (x : E) : ‖F t x‖ ≤ K * ‖x‖ + C := by
  have := norm_add_le (F t x - F t 0) (F t 0)
  rw [sub_add_cancel] at this
  refine this.trans (add_le_add ?_ (reaction.bounded t))
  simpa using reaction.lipschitz t x 0

/-- The rate along a state that is continuous over a stretch of time can be integrated. -/
theorem intervalIntegrable {T : ℝ} {y : ℝ → E}
    (continuous : ContinuousOn y (Icc 0 T)) {t : ℝ} (t_mem : t ∈ Icc 0 T) :
    IntervalIntegrable (fun s => F s (y s)) volume 0 t := by
  have T_nonneg : 0 ≤ T := t_mem.1.trans t_mem.2
  let extended : ℝ → E := IccExtend T_nonneg ((Icc 0 T).domRestrict y)
  have extended_continuous : Continuous extended :=
    (continuousOn_iff_continuous_domRestrict.mp continuous).Icc_extend'
  have same : ∀ s ∈ Icc 0 T, extended s = y s := fun s s_mem => IccExtend_of_mem _ _ s_mem
  have dominated : IntervalIntegrable (fun s => K * ‖extended s‖ + C) volume 0 t :=
    ((continuous_const.mul extended_continuous.norm).add continuous_const).intervalIntegrable _ _
  have integrable : IntervalIntegrable (fun s => F s (extended s)) volume 0 t := by
    refine dominated.mono_fun (reaction.measurable _ extended_continuous).restrict ?_
    exact .of_forall fun s => (reaction.norm_le s _).trans (le_abs_self _)
  refine integrable.congr fun s s_mem => ?_
  rw [uIoc_of_le t_mem.1] at s_mem
  rw [same s ⟨s_mem.1.le, s_mem.2.trans t_mem.2⟩]

/-- That rate is square-integrable. -/
theorem memLp {T : ℝ} {y : ℝ → E} (T_nonneg : 0 ≤ T) (continuous : ContinuousOn y (Icc 0 T)) :
    MemLp (fun t => F t (y t)) 2 (volume.restrict (Icc 0 T)) := by
  obtain ⟨M, y_le⟩ := isCompact_Icc.exists_bound_of_continuousOn continuous
  have integrable := (intervalIntegrable_iff_integrableOn_Icc_of_le T_nonneg).mp
    (reaction.intervalIntegrable continuous ⟨T_nonneg, le_rfl⟩)
  refine .of_bound integrable.aestronglyMeasurable (|K| * M + C) ?_
  refine (ae_restrict_iff' measurableSet_Icc).mpr (.of_forall fun t t_mem => ?_)
  refine (reaction.norm_le t _).trans (add_le_add_left ?_ _)
  exact mul_le_mul (le_abs_self _) (y_le t t_mem) (norm_nonneg _) (abs_nonneg _)

end IsReaction

namespace IsMild

variable {S : SpreadingLaw E} {F : ℝ → E → E} {K C T T₀ A : ℝ} {y₀ z₀ : E} {y z : ℝ → E}

/-- A solution is one for a shorter time. -/
theorem mono (mild : IsMild S F T y₀ y) (spreading : IsSpreading S T₀ A) {T' : ℝ}
    (T'_mem : T' ∈ Icc 0 T) : IsMild S F T' y₀ y :=
  ⟨spreading.mono mild.law T'_mem, mild.start⟩

/-- What counts is how the state reacts along its course. -/
theorem congr (mild : IsMild S F T y₀ y) (spreading : IsSpreading S T₀ A) (T_nonneg : 0 ≤ T)
    {F' : ℝ → E → E} (same : ∀ t ∈ Icc 0 T, F t (y t) = F' t (y t)) : IsMild S F' T y₀ y :=
  ⟨spreading.congr T_nonneg mild.law same fun _ _ => rfl, mild.start⟩

/-- **Two solutions move apart no faster than an exponential function.** -/
theorem norm_sub_le (y_mild : IsMild S F T y₀ y) (z_mild : IsMild S F T z₀ z)
    (spreading : IsSpreading S T₀ A) (T_mem : T ∈ Icc 0 T₀) (reaction : IsReaction F K C)
    (K_nonneg : 0 ≤ K) :
    ∀ t ∈ Icc 0 T, ‖y t - z t‖ ≤ A * ‖y₀ - z₀‖ * Real.exp (A * K * t) := by
  have A_nonneg : 0 ≤ A := zero_le_one.trans spreading.one_le
  have distance := ((spreading.continuousOn y_mild.law).sub
    (spreading.continuousOn z_mild.law)).norm
  refine le_mul_exp_of_le_integral (mul_nonneg A_nonneg K_nonneg)
    (distance.intervalIntegrable_of_Icc T_mem.1) fun t t_mem => ?_
  have near := spreading.near T_mem y_mild.law z_mild.law t t_mem
  have rate : ∫ s in 0..t, ‖F s (y s) - F s (z s)‖ ≤ ∫ s in 0..t, K * ‖y s - z s‖ :=
    intervalIntegral.integral_mono_on t_mem.1
      (intervalIntegrable_norm_sub (spreading.square y_mild.law) (spreading.square z_mild.law)
        t_mem)
      (((distance.mono (Icc_subset_Icc_right t_mem.2)).intervalIntegrable_of_Icc
        t_mem.1).const_mul K) fun s _ => reaction.lipschitz s _ _
  rw [intervalIntegral.integral_const_mul] at rate
  rw [y_mild.start, z_mild.start] at near
  nlinarith [mul_le_mul_of_nonneg_left rate A_nonneg]

end IsMild

variable [CompleteSpace E]

/-- **What spreads and reacts has a solution** from every start and for every time. -/
theorem exists_isMild {S : SpreadingLaw E} {F : ℝ → E → E} {K C T T₀ A : ℝ}
    (spreading : IsSpreading S T₀ A) (T_mem : T ∈ Icc 0 T₀) (reaction : IsReaction F K C)
    (K_nonneg : 0 ≤ K) (y₀ : E) : ∃ y, IsMild S F T y₀ y := by
  have T_nonneg := T_mem.1
  have A_nonneg : 0 ≤ A := zero_le_one.trans spreading.one_le
  let L : ℝ := A * K
  have L_nonneg : 0 ≤ L := mul_nonneg A_nonneg K_nonneg
  -- one step of the iteration
  let extended (w : C(Icc 0 T, E)) : ℝ → E := IccExtend T_nonneg w
  have extended_continuous (w : C(Icc 0 T, E)) : Continuous (extended w) :=
    w.continuous.Icc_extend'
  have extended_eq (w : C(Icc 0 T, E)) (t) (t_mem : t ∈ Icc 0 T) : extended w t = w ⟨t, t_mem⟩ :=
    IccExtend_of_mem _ _ t_mem
  choose next next_law next_start using fun w : C(Icc 0 T, E) => spreading.exists_of T_mem
    (reaction.memLp T_nonneg (extended_continuous w).continuousOn) y₀
  let step (w : C(Icc 0 T, E)) : C(Icc 0 T, E) :=
    ⟨(Icc 0 T).domRestrict (next w),
      continuousOn_iff_continuous_domRestrict.mp (spreading.continuousOn (next_law w))⟩
  -- after `n` steps
  have closer (n : ℕ) (w w' : C(Icc 0 T, E)) : ∀ t (t_mem : t ∈ Icc 0 T),
      ‖(step^[n] w) ⟨t, t_mem⟩ - (step^[n] w') ⟨t, t_mem⟩‖ ≤ (L * t) ^ n / n ! * dist w w' := by
    induction n with
    | zero =>
      intro t t_mem
      rw [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_mul, ← dist_eq_norm]
      exact ContinuousMap.dist_apply_le_dist _
    | succ n known =>
      intro t t_mem
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      set v := step^[n] w
      set v' := step^[n] w'
      have near := spreading.near T_mem (next_law v) (next_law v') t t_mem
      rw [next_start, next_start, sub_self, norm_zero, zero_add] at near
      have power : ∫ s in 0..t, K * ((L * s) ^ n / n ! * dist w w') =
          K * (L ^ n * t ^ (n + 1) / (n + 1)! * dist w w') := by
        have each (s : ℝ) : K * ((L * s) ^ n / n ! * dist w w') =
            K * (L ^ n / n ! * dist w w') * s ^ n := by
          rw [mul_pow]
          ring
        simp only [each]
        rw [intervalIntegral.integral_const_mul, integral_pow, Nat.factorial_succ]
        push_cast
        field_simp
        ring
      have rate : ∫ s in 0..t, ‖F s (extended v s) - F s (extended v' s)‖ ≤
          ∫ s in 0..t, K * ((L * s) ^ n / n ! * dist w w') := by
        refine intervalIntegral.integral_mono_on t_mem.1 (intervalIntegrable_norm_sub
          (spreading.square (next_law v)) (spreading.square (next_law v')) t_mem)
          (Continuous.intervalIntegrable (by fun_prop) _ _) fun s s_mem => ?_
        have inside : s ∈ Icc 0 T := ⟨s_mem.1, s_mem.2.trans t_mem.2⟩
        refine (reaction.lipschitz s _ _).trans (mul_le_mul_of_nonneg_left ?_ K_nonneg)
        rw [extended_eq v s inside, extended_eq v' s inside]
        exact known s inside
      rw [power] at rate
      refine (near.trans (mul_le_mul_of_nonneg_left rate A_nonneg)).trans_eq ?_
      simp only [L, mul_pow]
      ring
  obtain ⟨n, small⟩ : ∃ n : ℕ, (L * T) ^ n / n ! < 1 :=
    ((FloorSemiring.tendsto_pow_div_factorial_atTop (L * T)).eventually_lt_const one_pos).exists
  have factor_nonneg : 0 ≤ (L * T) ^ n / n ! := by positivity
  have contracts : ContractingWith ((L * T) ^ n / n !).toNNReal (step^[n]) := by
    refine ⟨by rwa [← NNReal.coe_lt_coe, Real.coe_toNNReal _ factor_nonneg],
      LipschitzWith.of_dist_le_mul fun w w' => ?_⟩
    rw [Real.coe_toNNReal _ factor_nonneg]
    refine (ContinuousMap.dist_le (by positivity)).mpr fun ⟨t, t_mem⟩ => ?_
    rw [dist_eq_norm]
    refine (closer n w w' t t_mem).trans (mul_le_mul_of_nonneg_right ?_ dist_nonneg)
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (mul_nonneg L_nonneg t_mem.1)
      (mul_le_mul_of_nonneg_left t_mem.2 L_nonneg) n) (by positivity)
  have : Nonempty C(Icc 0 T, E) := ⟨0⟩
  have fixed := contracts.isFixedPt_fixedPoint_iterate
  set w := ContractingWith.fixedPoint (step^[n]) contracts
  have same (t) (t_mem : t ∈ Icc 0 T) : next w t = extended w t := by
    rw [extended_eq w t t_mem]
    exact DFunLike.congr_fun fixed ⟨t, t_mem⟩
  exact ⟨next w, spreading.congr T_nonneg (next_law w) (fun t t_mem => by rw [same t t_mem])
    fun _ _ => rfl, next_start w⟩

end MicroSimulator
