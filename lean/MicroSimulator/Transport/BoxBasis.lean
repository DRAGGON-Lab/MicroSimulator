module

public import MicroSimulator.Transport.BoxModes /- boxMode, integral_boxMode_mul_boxMode -/
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff /- fields seen by tests -/
public import Mathlib.Analysis.InnerProductSpace.l2Space /- HilbertBasis -/
public import Mathlib.MeasureTheory.Function.L2Space /- the inner product of L² -/
public import Mathlib.Topology.ContinuousMap.StoneWeierstrass /- dense algebras -/

/-!
# Every field in a box is a sum of modes

The modes of a box, each divided by the root of `modeSquare`, are an orthonormal basis of the
square-integrable fields on the box, `boxBasis`. So a field is known by the numbers `∫ f e_n`.

The proof is that of Stone and Weierstrass. Sums of modes are closed under multiplication by the
three slowest modes, `cos(π (xᵢ - aᵢ) / ℓᵢ)`, since the product of two cosines is half the sum of
two others. Those three tell any two points of the box apart. So sums of modes come near every
continuous field, and a field that is orthogonal to all modes is orthogonal to all of these, and is
zero.
-/

@[expose] public section

open MeasureTheory Set
open scoped ContDiff RealInnerProductSpace ENNReal

namespace MicroSimulator

variable {a b : Fin 3 → ℝ}

/-! ### Sums of modes come near every continuous field -/

/-- The closed box. -/
def closedBox (a b : Fin 3 → ℝ) : Set ℝ³ :=
  toCoordinates ⁻¹' Icc a b

/-- The closed box is compact. -/
instance compactSpace_closedBox : CompactSpace (closedBox a b) :=
  isCompact_iff_compactSpace.mp (toCoordinates.toHomeomorph.isCompact_preimage.mpr isCompact_Icc)

/-- The box lies in the closed box. -/
theorem boxRegion_subset_closedBox : boxRegion a b ⊆ closedBox a b :=
  fun _ x_mem => ⟨fun i => (x_mem i).1.le, fun i => (x_mem i).2.le⟩

/-- A mode, as a continuous function on the closed box. -/
private noncomputable def modeOn (a b : Fin 3 → ℝ) (n : Fin 3 → ℕ) : C(closedBox a b, ℝ) :=
  ⟨fun x => boxMode a b n x, (contDiff_boxMode n).continuous.comp continuous_subtype_val⟩

/-- The product of a mode with the slowest mode of an axis is a sum of modes. -/
private theorem slowest_mul_mem (i : Fin 3) (n : Fin 3 → ℕ) :
    modeOn a b (Pi.single i 1) * modeOn a b n ∈ Submodule.span ℝ (range (modeOn a b)) := by
  -- the factor of the axis `i`, and the others
  have split (m : Fin 3 → ℕ) (x : ℝ³) : boxMode a b m x =
      Real.cos (waveNumber a b m i * (x i - a i)) *
        ∏ j ∈ Finset.univ.erase i, Real.cos (waveNumber a b m j * (x j - a j)) := by
    unfold boxMode separated
    exact (Finset.mul_prod_erase _ _ (Finset.mem_univ i)).symm
  have alone (x : ℝ³) : boxMode a b (Pi.single i 1) x =
      Real.cos (Real.pi / (b i - a i) * (x i - a i)) := by
    rw [split, Finset.prod_eq_one fun j j_mem => by
      simp [waveNumber, Pi.single_eq_of_ne (Finset.ne_of_mem_erase j_mem)], mul_one]
    simp [waveNumber]
  have others (k : ℕ) (x : ℝ³) : boxMode a b (Function.update n i k) x =
      Real.cos (k * (Real.pi / (b i - a i) * (x i - a i))) *
        ∏ j ∈ Finset.univ.erase i, Real.cos (waveNumber a b n j * (x j - a j)) := by
    rw [split]
    congr 1
    · simp only [waveNumber, Function.update_self]
      congr 1
      ring
    · exact Finset.prod_congr rfl fun j j_mem => by
        simp only [waveNumber, Function.update_of_ne (Finset.ne_of_mem_erase j_mem)]
  have own (x : ℝ³) := others (n i) x
  simp only [Function.update_eq_self] at own
  rcases Nat.eq_zero_or_pos (n i) with zero | positive
  · have same : modeOn a b (Pi.single i 1) * modeOn a b n =
        modeOn a b (Function.update n i 1) := by
      ext x
      change boxMode a b _ x * boxMode a b n x = boxMode a b _ x
      rw [alone, own, others, zero]
      simp
    rw [same]
    exact Submodule.subset_span (mem_range_self _)
  · have same : modeOn a b (Pi.single i 1) * modeOn a b n =
        (1 / 2 : ℝ) • modeOn a b (Function.update n i (n i + 1)) +
          (1 / 2 : ℝ) • modeOn a b (Function.update n i (n i - 1)) := by
      ext x
      change boxMode a b _ x * boxMode a b n x =
        1 / 2 * boxMode a b _ x + 1 / 2 * boxMode a b _ x
      rw [alone, own, others, others, Nat.cast_sub positive, Nat.cast_add, Nat.cast_one, add_mul,
        sub_mul, one_mul, Real.cos_add, Real.cos_sub]
      ring
    rw [same]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (mem_range_self _)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (mem_range_self _)))

/-- **Sums of modes come near every continuous field** on the closed box. -/
private theorem dense_span_modes (ordered : ∀ i, a i < b i) :
    (Submodule.span ℝ (range (modeOn a b))).topologicalClosure = ⊤ := by
  let slowest : Set C(closedBox a b, ℝ) := range fun i => modeOn a b (Pi.single i 1)
  have inside : Subalgebra.toSubmodule (Algebra.adjoin ℝ slowest) ≤
      Submodule.span ℝ (range (modeOn a b)) := by
    rw [Algebra.adjoin_eq_span, Submodule.span_le]
    intro f f_mem
    induction f_mem using Submonoid.closure_induction_left with
    | one =>
      refine Submodule.subset_span ⟨0, ?_⟩
      ext x
      simp [modeOn, boxMode, separated, waveNumber]
    | mul_left g g_mem f _ f_span =>
      obtain ⟨i, rfl⟩ := g_mem
      change _ * f ∈ Submodule.span ℝ (range (modeOn a b))
      have : Submodule.span ℝ (range (modeOn a b)) ≤
          (Submodule.span ℝ (range (modeOn a b))).comap
            (LinearMap.mulLeft ℝ (modeOn a b (Pi.single i 1))) := by
        rw [Submodule.span_le]
        rintro _ ⟨n, rfl⟩
        exact slowest_mul_mem i n
      exact this f_span
  have separates : (Algebra.adjoin ℝ slowest).SeparatesPoints := by
    intro x y different
    have : ∃ i, (x : ℝ³) i ≠ (y : ℝ³) i := by
      by_contra same
      push Not at same
      exact different (Subtype.ext (PiLp.ext same))
    obtain ⟨i, apart⟩ := this
    refine ⟨_, ⟨_, Algebra.subset_adjoin (mem_range_self i), rfl⟩, fun same => apart ?_⟩
    have side := sub_pos.mpr (ordered i)
    have value (x : closedBox a b) : boxMode a b (Pi.single i 1) x =
        Real.cos (Real.pi / (b i - a i) * ((x : ℝ³) i - a i)) := by
      unfold boxMode separated
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), Finset.prod_eq_one fun j j_mem => by
        simp [waveNumber, Pi.single_eq_of_ne (Finset.ne_of_mem_erase j_mem)], mul_one]
      simp [waveNumber]
    have range (x : closedBox a b) :
        Real.pi / (b i - a i) * ((x : ℝ³) i - a i) ∈ Icc 0 Real.pi := by
      have low : a i ≤ (x : ℝ³) i := x.2.1 i
      have high : (x : ℝ³) i ≤ b i := x.2.2 i
      refine ⟨mul_nonneg (by positivity) (by linarith), ?_⟩
      rw [div_mul_eq_mul_div, div_le_iff₀ side]
      exact mul_le_mul_of_nonneg_left (by linarith) Real.pi_pos.le
    change boxMode a b (Pi.single i 1) x = boxMode a b (Pi.single i 1) y at same
    rw [value, value] at same
    have equal := Real.injOn_cos (range x) (range y) same
    have factor : Real.pi / (b i - a i) ≠ 0 := by positivity
    linarith [mul_left_cancel₀ factor equal]
  have dense := ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints
    (Algebra.adjoin ℝ slowest) separates
  refine top_le_iff.mp fun f _ => ?_
  have near : f ∈ (Algebra.adjoin ℝ slowest).topologicalClosure := dense ▸ Algebra.mem_top
  exact closure_mono inside near

/-! ### The basis -/

/-- **The volume** within a box. -/
noncomputable abbrev boxVolume (a b : Fin 3 → ℝ) : Measure ℝ³ :=
  volume.restrict (boxRegion a b)

/-- The fields that are square-integrable over a box. -/
noncomputable abbrev BoxField (a b : Fin 3 → ℝ) :=
  Lp ℝ 2 (boxVolume a b)

/-- A box has finite volume. -/
instance isFiniteMeasure_boxRegion :
    IsFiniteMeasure ((volume : Measure ℝ³).restrict (boxRegion a b)) := by
  refine ⟨?_⟩
  rw [Measure.restrict_apply_univ]
  refine (measure_mono boxRegion_subset_closedBox).trans_lt ?_
  exact (toCoordinates.toHomeomorph.isCompact_preimage.mpr isCompact_Icc).measure_lt_top

/-- A bounded continuous field is square-integrable over a box. -/
theorem memLp_boxRegion {f : ℝ³ → ℝ} (continuous : Continuous f) {C : ℝ} (le : ∀ x, |f x| ≤ C) :
    MemLp f 2 ((volume : Measure ℝ³).restrict (boxRegion a b)) :=
  MemLp.of_bound continuous.aestronglyMeasurable C (.of_forall le)

/-- **A mode as a square-integrable field**, of norm one. -/
noncomputable def unitMode (a b : Fin 3 → ℝ) (n : Fin 3 → ℕ) : BoxField a b :=
  (√(modeSquare a b n))⁻¹ • (memLp_boxRegion (contDiff_boxMode n).continuous
    (abs_boxMode_le n)).toLp (boxMode a b n)

/-- What a unit mode is at a point. -/
theorem coeFn_unitMode (n : Fin 3 → ℕ) :
    unitMode a b n =ᵐ[(volume : Measure ℝ³).restrict (boxRegion a b)]
      fun x => (√(modeSquare a b n))⁻¹ * boxMode a b n x := by
  filter_upwards [Lp.coeFn_smul (√(modeSquare a b n))⁻¹ ((memLp_boxRegion (a := a) (b := b)
    (contDiff_boxMode n).continuous (abs_boxMode_le n)).toLp (boxMode a b n)),
    (memLp_boxRegion (a := a) (b := b) (contDiff_boxMode n).continuous
      (abs_boxMode_le n)).coeFn_toLp] with x scaled same
  unfold unitMode
  rw [scaled, Pi.smul_apply, same, smul_eq_mul]

/-- **The part of a field in a mode**, as an integral. -/
theorem inner_unitMode (n : Fin 3 → ℕ) (f : BoxField a b) :
    ⟪unitMode a b n, f⟫ =
      (√(modeSquare a b n))⁻¹ * ∫ x in boxRegion a b, f x * boxMode a b n x := by
  rw [L2.inner_def, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_unitMode n] with x same
  rw [same]
  simp only [RCLike.inner_apply, conj_trivial]
  ring

/-- The unit modes are orthonormal. -/
theorem orthonormal_unitMode (ordered : ∀ i, a i < b i) : Orthonormal ℝ (unitMode a b) := by
  rw [orthonormal_iff_ite]
  intro n m
  have pair : ∫ x in boxRegion a b, (unitMode a b m) x * boxMode a b n x =
      (√(modeSquare a b m))⁻¹ * if m = n then modeSquare a b m else 0 := by
    rw [← integral_boxMode_mul_boxMode ordered, ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_unitMode m] with x same
    rw [same, mul_assoc]
  rw [inner_unitMode, pair]
  by_cases same : n = m
  · subst same
    have positive := modeSquare_pos ordered n
    rw [ite_eq_left rfl, ite_eq_left rfl, ← mul_assoc, ← mul_inv, Real.mul_self_sqrt positive.le,
      inv_mul_cancel₀ positive.ne']
  · rw [ite_eq_right (Ne.symm same), ite_eq_right same, mul_zero, mul_zero]

/-- **A field that is orthogonal to every mode is zero.** -/
theorem eq_zero_of_inner_unitMode (ordered : ∀ i, a i < b i) {f : BoxField a b}
    (orthogonal : ∀ n, ⟪unitMode a b n, f⟫ = 0) : f = 0 := by
  have f_integrable : Integrable f ((volume : Measure ℝ³).restrict (boxRegion a b)) :=
    (Lp.memLp f).integrable one_le_two
  -- against a sum of modes
  have sums : ∀ s ∈ Submodule.span ℝ (range (modeOn a b)), ∃ h : ℝ³ → ℝ,
      (∀ x : closedBox a b, h x = s x) ∧
        Integrable (fun x => f x * h x) ((volume : Measure ℝ³).restrict (boxRegion a b)) ∧
          ∫ x in boxRegion a b, f x * h x = 0 := by
    intro s s_mem
    induction s_mem using Submodule.span_induction with
    | mem s s_mem =>
      obtain ⟨n, rfl⟩ := s_mem
      refine ⟨boxMode a b n, fun _ => rfl, f_integrable.mul_bdd (c := 1)
        (contDiff_boxMode n).continuous.aestronglyMeasurable (.of_forall (abs_boxMode_le n)), ?_⟩
      have := orthogonal n
      rw [inner_unitMode] at this
      exact (mul_eq_zero.mp this).resolve_left
        (inv_ne_zero (Real.sqrt_pos.mpr (modeSquare_pos ordered n)).ne')
    | zero => exact ⟨0, fun _ => rfl, by simp, by simp⟩
    | add s s' _ _ first second =>
      obtain ⟨h, same, integrable, none⟩ := first
      obtain ⟨h', same', integrable', none'⟩ := second
      refine ⟨h + h', fun x => by simp [same, same'], ?_, ?_⟩
      · exact (integrable.add integrable').congr (.of_forall fun x => by simp [mul_add])
      · simp only [Pi.add_apply, mul_add]
        rw [integral_add integrable integrable', none, none', add_zero]
    | smul c s _ step =>
      obtain ⟨h, same, integrable, none⟩ := step
      refine ⟨c • h, fun x => by simp [same], ?_, ?_⟩
      · simpa only [Pi.smul_apply, smul_eq_mul, mul_left_comm _ c] using integrable.const_mul c
      · simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm _ c]
        rw [integral_const_mul, none, mul_zero]
  -- against any continuous field
  have all : ∀ g : ℝ³ → ℝ, Continuous g → ∫ x in boxRegion a b, f x * g x = 0 := by
    intro g g_continuous
    let onBox : C(closedBox a b, ℝ) := ⟨fun x => g x, g_continuous.comp continuous_subtype_val⟩
    have near : onBox ∈ (Submodule.span ℝ (range (modeOn a b))).topologicalClosure :=
      dense_span_modes ordered ▸ Submodule.mem_top
    have small : ∀ ε > 0, |∫ x in boxRegion a b, f x * g x| ≤
        ε * ∫ x in boxRegion a b, |f x| := by
      intro ε ε_pos
      obtain ⟨s, s_mem, close⟩ := Metric.mem_closure_iff.mp near ε ε_pos
      obtain ⟨h, same, integrable, none⟩ := sums s s_mem
      have g_integrable : Integrable (fun x => f x * g x)
          ((volume : Measure ℝ³).restrict (boxRegion a b)) := by
        obtain ⟨C, le⟩ := (toCoordinates.toHomeomorph.isCompact_preimage.mpr
          (isCompact_Icc (a := a) (b := b))).exists_bound_of_continuousOn g_continuous.continuousOn
        refine f_integrable.mul_bdd (c := C) g_continuous.aestronglyMeasurable ?_
        filter_upwards [ae_restrict_mem isOpen_boxRegion.measurableSet] with x x_mem
        exact le x (boxRegion_subset_closedBox x_mem)
      have difference : ∫ x in boxRegion a b, f x * g x =
          ∫ x in boxRegion a b, (f x * g x - f x * h x) := by
        rw [integral_sub g_integrable integrable, none, sub_zero]
      rw [difference, ← integral_const_mul, ← Real.norm_eq_abs]
      refine norm_integral_le_of_norm_le (f_integrable.abs.const_mul ε) ?_
      filter_upwards [ae_restrict_mem isOpen_boxRegion.measurableSet] with x x_mem
      have inside := boxRegion_subset_closedBox x_mem
      have distance : |g x - h x| ≤ ε := by
        have := (ContinuousMap.dist_apply_le_dist (f := onBox) (g := s) ⟨x, inside⟩).trans close.le
        rwa [Real.dist_eq, ← same ⟨x, inside⟩] at this
      rw [← mul_sub, Real.norm_eq_abs, abs_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right distance (abs_nonneg _)
    refine abs_nonpos_iff.mp (le_of_forall_pos_le_add fun δ δ_pos => ?_)
    set size := ∫ x in boxRegion a b, |f x|
    have size_nonneg : 0 ≤ size := integral_nonneg fun _ => abs_nonneg _
    refine (small (δ / (size + 1)) (by positivity)).trans ?_
    rw [zero_add, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith
  refine Lp.eq_zero_iff_ae_eq_zero.mpr ?_
  refine ae_eq_zero_of_integral_contDiff_smul_eq_zero f_integrable.locallyIntegrable
    fun g smooth _ => ?_
  simpa only [smul_eq_mul, mul_comm] using all g smooth.continuous

/-- **The modes are an orthonormal basis** of the square-integrable fields on a box. -/
noncomputable def boxBasis (ordered : ∀ i, a i < b i) :
    HilbertBasis (Fin 3 → ℕ) ℝ (BoxField a b) :=
  HilbertBasis.mkOfOrthogonalEqBot (orthonormal_unitMode ordered) <|
    (Submodule.eq_bot_iff _).mpr fun _ f_mem => eq_zero_of_inner_unitMode ordered fun n =>
      (Submodule.mem_orthogonal _ _).mp f_mem _ (Submodule.subset_span (mem_range_self n))

/-- The members of the basis are the unit modes. -/
theorem boxBasis_apply (ordered : ∀ i, a i < b i) (n : Fin 3 → ℕ) :
    boxBasis ordered n = unitMode a b n := by
  simp [boxBasis]

end MicroSimulator
