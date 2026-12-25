module

public import Mathlib.Analysis.Calculus.FDeriv.Measurable /- measurable_deriv -/
public import MicroSimulator.Transport.Signals.Bounded /- fieldValue, solutes, Integrates -/

/-!
# Fields that move with the levels of the ports

The levels of the ports may change, and a signal has to follow them there. What it does elsewhere is
found from what is left of it when a field that stands at the levels is taken away. That field moves
as the levels do, and the rate at which it moves is something taken from the rest.

`Device.IsMoving` says that a field moves at a bounded rate and which levels it stands at. There is
one for all levels that change at a bounded rate, `Device.exists_isMoving`: for each port, a field
that is one there and zero in the others, times the level of the port.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ContDiff Gradient NNReal RealInnerProductSpace

namespace MicroSimulator.Device

variable {σ : Type*} {device : Device σ}

/-- **A field that moves with the levels of the ports**, at the rate `rate` and at most `K`. -/
structure IsMoving (device : Device σ) (level : ℝ → σ → ℝ) (held : ℝ → device.SoluteField)
    (rate : ℝ → Lp ℝ 2 device.volume) (K : ℝ) : Prop where
  /-- it stands at the levels -/
  mem : ∀ t, held t ∈ device.solutes (level t)
  /-- in a time it moves no farther than at the rate `K` -/
  near : ∀ s t, ‖held t - held s‖ ≤ K * |t - s|
  /-- nor does it at any place -/
  near_everywhere : ∀ s t, ∀ᵐ x ∂device.volume, |(held t - held s).fst x| ≤ K * |t - s|
  /-- its rate can be measured -/
  measurable : AEStronglyMeasurable rate MeasureTheory.volume
  /-- its rate is at most `K` -/
  rate_le : ∀ t, ‖rate t‖ ≤ K
  /-- it moves at its rate -/
  moves : ∀ (y : Lp ℝ 2 device.volume) (s t : ℝ),
    ⟪(held t).fst, y⟫ - ⟪(held s).fst, y⟫ = ∫ r in s..t, ⟪rate r, y⟫

namespace IsMoving

variable {level : ℝ → σ → ℝ} {held : ℝ → device.SoluteField} {rate : ℝ → Lp ℝ 2 device.volume}
  {K : ℝ}

/-- The bound of the rate is not negative. -/
theorem nonneg (moving : device.IsMoving level held rate K) : 0 ≤ K :=
  (norm_nonneg _).trans (moving.rate_le 0)

/-- Such a field is continuous in time. -/
theorem continuous (moving : device.IsMoving level held rate K) : Continuous held :=
  (LipschitzWith.of_dist_le_mul (K := K.toNNReal) fun t s => by
    rw [dist_eq_norm, Real.dist_eq, Real.coe_toNNReal K moving.nonneg]
    exact moving.near s t).continuous

/-- Its rate is square-integrable over every time. -/
theorem memLp_rate (moving : device.IsMoving level held rate K) (T : ℝ) :
    MemLp rate 2 (MeasureTheory.volume.restrict (Icc 0 T)) :=
  .of_bound moving.measurable.restrict K (.of_forall moving.rate_le)

/-- What it is tested with changes at its rate. -/
theorem integrates (moving : device.IsMoving level held rate K) (T : ℝ)
    (y : Lp ℝ 2 device.volume) :
    Integrates T (fun t => ⟪(held t).fst, y⟫) fun t => ⟪rate t, y⟫ := by
  refine ⟨?_, fun t _ => by rw [← moving.moves y 0 t, add_sub_cancel]⟩
  refine (intervalIntegrable_const (c := K * ‖y‖)).mono_fun
    ((continuous_id.inner continuous_const).comp_aestronglyMeasurable moving.measurable).restrict
      (.of_forall fun t => ?_)
  rw [Real.norm_of_nonneg (mul_nonneg moving.nonneg (norm_nonneg y))]
  exact (abs_real_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_right (moving.rate_le t) (norm_nonneg y))

/-- By a clock that started at another time it is one as well. -/
theorem later (moving : device.IsMoving level held rate K) (a : ℝ) :
    device.IsMoving (fun t => level (a + t)) (fun t => held (a + t)) (fun t => rate (a + t)) K where
  mem _ := moving.mem _
  near s t := by simpa using moving.near (a + s) (a + t)
  near_everywhere s t := by simpa using moving.near_everywhere (a + s) (a + t)
  measurable := moving.measurable.comp_measurePreserving (measurePreserving_add_left _ a)
  rate_le _ := moving.rate_le _
  moves y s t := by
    rw [intervalIntegral.integral_comp_add_left (fun r => ⟪rate r, y⟫)]
    exact moving.moves y _ _

/-- **It may be another field** at one time, that stands at the levels then. -/
theorem through (moving : device.IsMoving level held rate K) {b : ℝ} {ψ : device.SoluteField}
    (ψ_mem : ψ ∈ device.solutes (level b)) :
    device.IsMoving level (fun t => ψ + (held t - held b)) rate K where
  mem t := by
    have := combine_mem ψ_mem (sub_mem (moving.mem t) (moving.mem b)) 1 1
    simpa using this
  near s t := by simpa using moving.near s t
  near_everywhere s t := by simpa using moving.near_everywhere s t
  measurable := moving.measurable
  rate_le := moving.rate_le
  moves y s t := by
    rw [← moving.moves y s t]
    change ⟪ψ.fst + ((held t).fst - (held b).fst), y⟫ -
      ⟪ψ.fst + ((held s).fst - (held b).fst), y⟫ = _
    simp only [inner_add_left, inner_sub_left]
    ring

end IsMoving

/-- A sum of concentrations stands at the sum of the levels. -/
private theorem sum_smul_mem {F : Finset σ} (r : σ → ℝ) {levels : σ → σ → ℝ}
    {χ : σ → device.SoluteField} (χ_mem : ∀ i, χ i ∈ device.solutes (levels i)) :
    ∑ i ∈ F, r i • χ i ∈ device.solutes (∑ i ∈ F, r i • levels i) := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty]
    exact device.differences.zero_mem
  | insert i F i_notMem known =>
    rw [Finset.sum_insert i_notMem, Finset.sum_insert i_notMem]
    simpa using combine_mem (χ_mem i) known (r i) 1

/-- **There is a field that moves with levels that change at a bounded rate**, where a concentration
stands at any levels and all but finitely many ports stand at zero. How fast it moves depends on the
rate of the levels, and how large it is on how high they are, and neither on what they are. -/
theorem exists_isMoving (allowed : ∀ level, (device.solutes level).Nonempty) (F : Finset σ)
    (C N : ℝ≥0) : ∃ K, ∀ level : ℝ → σ → ℝ, (∀ i ∉ F, ∀ t, level t i = 0) →
      (∀ i, LipschitzWith C fun t => level t i) → ∃ held rate, device.IsMoving level held rate K ∧
        ∀ t, (∀ i, |level t i| ≤ N) →
          ‖held t‖ ≤ K ∧ ∀ᵐ x ∂device.volume, |(held t).fst x| ≤ K := by
  classical
  have some (i : σ) : ∃ χ ∈ device.solutes (Pi.single i 1), ∃ B, ∀ᵐ x ∂device.volume,
      |χ.fst x| ≤ B := by
    obtain ⟨_, φ, test, -⟩ := closure_nonempty_iff.mp (allowed (Pi.single i 1))
    exact ⟨test.pair, test.pair_mem, test.exists_abs_le⟩
  choose χ χ_mem B χ_le using some
  have everywhere : ∀ᵐ x ∂device.volume, ∀ i ∈ F, |(χ i).fst x| ≤ |B i| :=
    (eventually_all_finset F).mpr fun i _ => (χ_le i).mono fun _ le => le.trans (le_abs_self _)
  let S : ℝ := ∑ i ∈ F, (‖χ i‖ + |B i|)
  have S_nonneg : 0 ≤ S := Finset.sum_nonneg fun _ _ => add_nonneg (norm_nonneg _) (abs_nonneg _)
  have total (a b : σ → ℝ) {c : ℝ} (b_nonneg : ∀ i, 0 ≤ b i) (a_le : ∀ i, |a i| ≤ c)
      (b_le : ∀ i, b i ≤ ‖χ i‖ + |B i|) : ∑ i ∈ F, |a i| * b i ≤ c * S := by
    simp only [S, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => mul_le_mul (a_le i) (b_le i) (b_nonneg i)
      ((abs_nonneg _).trans (a_le i))
  have fst_sum (a : σ → ℝ) : (∑ i ∈ F, a i • χ i).fst = ∑ i ∈ F, a i • (χ i).fst := by
    have := map_sum device.fieldValue (fun i => a i • χ i) F
    simp only [map_smul] at this
    exact this
  have size (a : σ → ℝ) {c : ℝ} (a_le : ∀ i, |a i| ≤ c) : ‖∑ i ∈ F, a i • χ i‖ ≤ c * S := by
    refine (norm_sum_le _ _).trans ?_
    simp only [norm_smul, Real.norm_eq_abs]
    exact total _ _ (fun _ => norm_nonneg _) a_le fun i => le_add_of_nonneg_right (abs_nonneg _)
  have size_everywhere (a : σ → ℝ) {c : ℝ} (a_le : ∀ i, |a i| ≤ c) :
      ∀ᵐ x ∂device.volume, |(∑ i ∈ F, a i • χ i).fst x| ≤ c * S := by
    rw [fst_sum]
    have each : ∀ᵐ x ∂device.volume, ∀ i ∈ F, (a i • (χ i).fst) x = a i * (χ i).fst x :=
      (eventually_all_finset F).mpr fun i _ => Lp.coeFn_smul _ _
    filter_upwards [everywhere, each, Lp.coeFn_finsetSum F fun i => a i • (χ i).fst]
      with x le scaled sum
    rw [sum, Finset.sum_apply, Finset.sum_congr rfl scaled]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    simp only [abs_mul]
    refine (Finset.sum_le_sum fun i i_mem => mul_le_mul_of_nonneg_left (le i i_mem)
      (abs_nonneg _)).trans ?_
    exact total _ _ (fun _ => abs_nonneg _) a_le fun i => le_add_of_nonneg_left (norm_nonneg _)
  let K : ℝ := (C + N) * S
  have C_le : C * S ≤ K := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right N.2) S_nonneg
  have N_le : N * S ≤ K := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left C.2) S_nonneg
  refine ⟨K, fun level few lipschitz => ?_⟩
  have moved (s t : ℝ) (i : σ) : |level t i - level s i| ≤ C * |t - s| := by
    simpa [Real.dist_eq] using (lipschitz i).dist_le_mul t s
  have slow (t : ℝ) (i : σ) : |deriv (fun t => level t i) t| ≤ C :=
    norm_deriv_le_of_lipschitz (lipschitz i)
  let held (t : ℝ) : device.SoluteField := ∑ i ∈ F, level t i • χ i
  let rate (t : ℝ) : Lp ℝ 2 device.volume := ∑ i ∈ F, deriv (fun t => level t i) t • (χ i).fst
  have apart (s t : ℝ) : held t - held s = ∑ i ∈ F, (level t i - level s i) • χ i := by
    simp only [held, ← Finset.sum_sub_distrib, sub_smul]
  have less (s t : ℝ) : C * |t - s| * S ≤ K * |t - s| :=
    (by ring : C * |t - s| * S = C * S * |t - s|).trans_le
      (mul_le_mul_of_nonneg_right C_le (abs_nonneg _))
  refine ⟨held, rate, ⟨?_, fun s t => ?_, fun s t => ?_, ?_, fun t => ?_, fun y s t => ?_⟩,
    fun t le => ⟨(size _ le).trans N_le, (size_everywhere _ le).mono fun _ le => le.trans N_le⟩⟩
  · intro t
    have same : ∑ i ∈ F, level t i • (Pi.single i 1 : σ → ℝ) = level t := by
      funext j
      rw [Finset.sum_apply]
      simp only [Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq]
      split_ifs with j_mem
      · rfl
      · exact (few j j_mem t).symm
    exact same ▸ sum_smul_mem (level t) χ_mem
  · rw [apart]
    exact (size _ (moved s t)).trans (less s t)
  · rw [apart]
    exact (size_everywhere _ (moved s t)).mono fun _ le => le.trans (less s t)
  · exact Finset.aestronglyMeasurable_fun_sum F fun i _ =>
      (measurable_deriv _).aestronglyMeasurable.smul_const _
  · have same : rate t = (∑ i ∈ F, deriv (fun t => level t i) t • χ i).fst := (fst_sum _).symm
    rw [same]
    exact ((WithLp.norm_fst_le _ _).trans (size _ (slow t))).trans C_le
  · have course (i : σ) : AbsolutelyContinuousOnInterval (fun t => level t i) s t :=
      (lipschitz i).lipschitzOnWith.absolutelyContinuousOnInterval
    have each (i : σ) : IntervalIntegrable (fun r => deriv (fun t => level t i) r * ⟪(χ i).fst, y⟫)
        MeasureTheory.volume s t := (course i).intervalIntegrable_deriv.mul_const _
    have rate_eq : (fun r => ⟪rate r, y⟫) = fun r =>
        ∑ i ∈ F, deriv (fun t => level t i) r * ⟪(χ i).fst, y⟫ := by
      funext r
      simp only [rate, sum_inner, real_inner_smul_left]
    have value (t : ℝ) : ⟪(held t).fst, y⟫ = ∑ i ∈ F, level t i * ⟪(χ i).fst, y⟫ := by
      simp only [held, fst_sum, sum_inner, real_inner_smul_left]
    rw [rate_eq, intervalIntegral.integral_finsetSum fun i _ => each i, value, value,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [intervalIntegral.integral_mul_const, (course i).integral_deriv_eq_sub]
    ring

end MicroSimulator.Device
