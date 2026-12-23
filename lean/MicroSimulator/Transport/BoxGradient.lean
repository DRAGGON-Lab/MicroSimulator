module

public import MicroSimulator.Device.Fields /- solutes -/
public import MicroSimulator.Transport.Spreading /- unitMode, boxBasis -/
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension /- smooth cutoffs -/

/-!
# The gradient of a field in a box

A concentration that obeys the weak equations has a gradient that is square-integrable. In a box
without ports, `sobolev` is the space of all such concentrations, each paired with its gradient, and
the modes describe it completely. The gradient of a field sees a mode as the field does, but for the
rate of the mode, `⟨∇e_n, ∇f⟩ = λₙ ⟨e_n, f⟩`, which is Green's identity. So the modes with their
gradients, `modePair`, are orthogonal to each other, and the sum

  `Σₙ ⟨e_n, f⟩ (e_n, ∇e_n)`

converges exactly if `Σₙ λₙ ⟨e_n, f⟩²` is finite. It is then the field with its gradient.
`withGradient f` is that pair.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ContDiff Gradient RealInnerProductSpace ENNReal

namespace MicroSimulator

variable {a b : Fin 3 → ℝ}

/-! ### Smooth fields with their gradients -/

/-- Fields on a box paired with fields of vectors, both square-integrable. -/
abbrev BoxPair (a b : Fin 3 → ℝ) :=
  WithLp 2 (BoxField a b × Lp ℝ³ 2 ((volume : Measure ℝ³).restrict (boxRegion a b)))

/-- The gradient of a smooth field is smooth. -/
theorem contDiff_gradient {φ : ℝ³ → ℝ} (smooth : ContDiff ℝ ∞ φ) : ContDiff ℝ ∞ (∇ φ) :=
  (InnerProductSpace.toDual ℝ ℝ³).symm.toContinuousLinearEquiv.contDiff.comp
    (smooth.fderiv_right (by simp))

/-- A continuous field is square-integrable over a box. -/
theorem memLp_of_continuous {E : Type*} [NormedAddCommGroup E] {f : ℝ³ → E}
    (continuous : Continuous f) : MemLp f 2 ((volume : Measure ℝ³).restrict (boxRegion a b)) := by
  have compact : IsCompact (closedBox a b) :=
    toCoordinates.toHomeomorph.isCompact_preimage.mpr isCompact_Icc
  obtain ⟨C, le⟩ := compact.exists_bound_of_continuousOn continuous.continuousOn
  refine MemLp.of_bound (continuous.aestronglyMeasurable) C ?_
  filter_upwards [ae_restrict_mem isOpen_boxRegion.measurableSet] with x x_mem
  exact le x (boxRegion_subset_closedBox x_mem)

/-- **A smooth field with its gradient**, as square-integrable fields on the box. -/
noncomputable def smoothPair (a b : Fin 3 → ℝ) (φ : ℝ³ → ℝ) (smooth : ContDiff ℝ ∞ φ) :
    BoxPair a b :=
  WithLp.toLp 2 ((memLp_of_continuous smooth.continuous).toLp φ,
    (memLp_of_continuous (contDiff_gradient smooth).continuous).toLp (∇ φ))

/-- **The concentrations with a gradient**: limits of smooth fields, each with its gradient. -/
def sobolev (a b : Fin 3 → ℝ) : Set (BoxPair a b) :=
  closure {p | ∃ φ, ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧
    p.fst =ᵐ[(volume : Measure ℝ³).restrict (boxRegion a b)] φ ∧
      p.snd =ᵐ[(volume : Measure ℝ³).restrict (boxRegion a b)] ∇ φ}

/-- In a box without ports, these are the concentrations that the device allows. -/
theorem solutes_box {σ : Type*} [IsEmpty σ] (port : σ → Set ℝ³)
    (on_boundary : ∀ i, port i ⊆ frontier (boxRegion a b)) (level : σ → ℝ) :
    (Device.box a b port on_boundary).solutes level = sobolev a b := by
  unfold Device.solutes sobolev
  congr 1
  ext p
  constructor
  · rintro ⟨φ, test, first, second⟩
    exact ⟨φ, test.smooth, test.compact, first, second⟩
  · rintro ⟨φ, smooth, compact, first, second⟩
    exact ⟨φ, ⟨smooth, compact, isEmptyElim⟩, first, second⟩

/-- **A smooth field can be cut off** outside the box, so that nothing changes within. -/
theorem exists_cutoff {φ : ℝ³ → ℝ} (smooth : ContDiff ℝ ∞ φ) :
    ∃ ψ, ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧ ∀ x ∈ boxRegion a b, ψ =ᶠ[𝓝 x] φ := by
  have compact : IsCompact (closedBox a b) :=
    toCoordinates.toHomeomorph.isCompact_preimage.mpr isCompact_Icc
  obtain ⟨R, R_pos, inside⟩ := compact.isBounded.subset_ball_lt 0 0
  let bump : ContDiffBump (0 : ℝ³) := ⟨R, R + 1, R_pos, lt_add_one R⟩
  refine ⟨fun x => bump x * φ x, bump.contDiff.mul smooth, bump.hasCompactSupport.mul_right,
    fun x x_mem => ?_⟩
  filter_upwards [isOpen_boxRegion.mem_nhds x_mem] with y y_mem
  rw [bump.one_of_mem_closedBall (Metric.ball_subset_closedBall
    (inside (boxRegion_subset_closedBox y_mem))), one_mul]

/-- A smooth field with its gradient is one of the concentrations with a gradient. -/
theorem smoothPair_mem {φ : ℝ³ → ℝ} (smooth : ContDiff ℝ ∞ φ) :
    smoothPair a b φ smooth ∈ sobolev a b := by
  obtain ⟨ψ, ψ_smooth, ψ_compact, same⟩ := exists_cutoff (a := a) (b := b) smooth
  refine subset_closure ⟨ψ, ψ_smooth, ψ_compact, ?_, ?_⟩
  · filter_upwards [(memLp_of_continuous (a := a) (b := b) smooth.continuous).coeFn_toLp,
      ae_restrict_mem isOpen_boxRegion.measurableSet] with x value x_mem
    exact value.trans (same x x_mem).eq_of_nhds.symm
  · filter_upwards [(memLp_of_continuous (a := a) (b := b)
      (contDiff_gradient smooth).continuous).coeFn_toLp,
      ae_restrict_mem isOpen_boxRegion.measurableSet] with x value x_mem
    refine value.trans ?_
    unfold gradient
    rw [(same x x_mem).fderiv_eq]

/-- A property of pairs that is closed and holds for smooth fields holds in all of `sobolev`. -/
theorem sobolev_induction {P : BoxPair a b → Prop} (closed : IsClosed {p | P p})
    (smooth : ∀ φ (smooth : ContDiff ℝ ∞ φ), P (smoothPair a b φ smooth)) {p : BoxPair a b}
    (p_mem : p ∈ sobolev a b) : P p := by
  refine closure_minimal (fun q q_mem => ?_) closed p_mem
  obtain ⟨φ, φ_smooth, -, first, second⟩ := q_mem
  have same : q = smoothPair a b φ φ_smooth := by
    refine (WithLp.equiv 2 _).injective (Prod.ext ?_ ?_)
    · exact Lp.ext (first.trans (memLp_of_continuous φ_smooth.continuous).coeFn_toLp.symm)
    · exact Lp.ext (second.trans
        (memLp_of_continuous (contDiff_gradient φ_smooth).continuous).coeFn_toLp.symm)
  rw [mem_ofPred_eq, same]
  exact smooth φ φ_smooth

/-! ### Modes with their gradients -/

/-- A mode of norm one, as a function. -/
noncomputable def unitWave (a b : Fin 3 → ℝ) (n : Fin 3 → ℕ) (x : ℝ³) : ℝ :=
  (√(modeSquare a b n))⁻¹ * boxMode a b n x

/-- It is smooth. -/
theorem contDiff_unitWave (n : Fin 3 → ℕ) : ContDiff ℝ ∞ (unitWave a b n) :=
  contDiff_const.mul (contDiff_boxMode n)

/-- **A mode with its gradient.** -/
noncomputable def modePair (a b : Fin 3 → ℝ) (n : Fin 3 → ℕ) : BoxPair a b :=
  smoothPair a b (unitWave a b n) (contDiff_unitWave n)

/-- The mode of the pair. -/
theorem modePair_fst (n : Fin 3 → ℕ) : (modePair a b n).fst = unitMode a b n :=
  Lp.ext ((memLp_of_continuous (contDiff_unitWave n).continuous).coeFn_toLp.trans
    (coeFn_unitMode n).symm)

/-- The pair is one of a field with its gradient. -/
theorem modePair_mem (n : Fin 3 → ℕ) : modePair a b n ∈ sobolev a b :=
  smoothPair_mem _

/-- **Green's identity**: the gradient of a field sees a mode as the field does, but for the rate of
the mode. -/
theorem inner_modePair_snd (ordered : ∀ i, a i < b i) (n : Fin 3 → ℕ) {p : BoxPair a b}
    (p_mem : p ∈ sobolev a b) :
    ⟪(modePair a b n).snd, p.snd⟫ = modeRate a b n * ⟪unitMode a b n, p.fst⟫ := by
  refine sobolev_induction (P := fun p => ⟪(modePair a b n).snd, p.snd⟫ =
    modeRate a b n * ⟪unitMode a b n, p.fst⟫) (isClosed_eq ?_ ?_) (fun φ smooth => ?_) p_mem
  · exact continuous_const.inner (WithLp.continuous_snd _ _ _)
  · exact continuous_const.mul (continuous_const.inner (WithLp.continuous_fst _ _ _))
  · have scaled (x : ℝ³) : ∇ (unitWave a b n) x =
        (√(modeSquare a b n))⁻¹ • ∇ (boxMode a b n) x := by
      unfold gradient unitWave
      rw [fderiv_const_mul ((contDiff_boxMode n).differentiable (by simp) x), map_smul]
    have left : ⟪(modePair a b n).snd, (smoothPair a b φ smooth).snd⟫ =
        (√(modeSquare a b n))⁻¹ * ∫ x in boxRegion a b, ⟪∇ φ x, ∇ (boxMode a b n) x⟫ := by
      rw [L2.inner_def, ← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [(memLp_of_continuous (a := a) (b := b)
        (contDiff_gradient smooth).continuous).coeFn_toLp, (memLp_of_continuous (a := a) (b := b)
        (contDiff_gradient (contDiff_unitWave (a := a) (b := b) n)).continuous).coeFn_toLp]
        with x first second
      refine (congrArg₂ (fun u v : ℝ³ => ⟪u, v⟫) second first).trans ?_
      beta_reduce
      rw [scaled, inner_smul_left, real_inner_comm]
      rfl
    have right : ⟪unitMode a b n, (smoothPair a b φ smooth).fst⟫ =
        (√(modeSquare a b n))⁻¹ * ∫ x in boxRegion a b, φ x * boxMode a b n x := by
      rw [inner_unitMode]
      congr 1
      refine integral_congr_ae ?_
      filter_upwards [(memLp_of_continuous (a := a) (b := b) smooth.continuous).coeFn_toLp]
        with x value
      exact congrArg (· * boxMode a b n x) value
    rw [left, right, integral_gradient_boxMode ordered n smooth]
    ring

/-- What a mode with its gradient sees of a field with its gradient. -/
theorem inner_modePair (ordered : ∀ i, a i < b i) (n : Fin 3 → ℕ) {p : BoxPair a b}
    (p_mem : p ∈ sobolev a b) :
    ⟪modePair a b n, p⟫ = (1 + modeRate a b n) * ⟪unitMode a b n, p.fst⟫ := by
  rw [WithLp.prod_inner_apply]
  change ⟪(modePair a b n).fst, p.fst⟫ + ⟪(modePair a b n).snd, p.snd⟫ = _
  rw [inner_modePair_snd ordered n p_mem, modePair_fst]
  ring

/-- Modes with their gradients are orthogonal. -/
theorem inner_modePair_modePair (ordered : ∀ i, a i < b i) (n m : Fin 3 → ℕ) :
    ⟪modePair a b n, modePair a b m⟫ = if n = m then 1 + modeRate a b n else 0 := by
  rw [inner_modePair ordered n (modePair_mem m), modePair_fst,
    orthonormal_iff_ite.mp (orthonormal_unitMode ordered) n m]
  split_ifs <;> simp

/-! ### A field with its gradient -/

/-- Smooth fields with their gradients add and scale. -/
theorem smul_smoothPair_add (c : ℝ) {φ ψ : ℝ³ → ℝ} (φ_smooth : ContDiff ℝ ∞ φ)
    (ψ_smooth : ContDiff ℝ ∞ ψ) :
    c • smoothPair a b φ φ_smooth + smoothPair a b ψ ψ_smooth =
      smoothPair a b (fun x => c * φ x + ψ x) ((contDiff_const.mul φ_smooth).add ψ_smooth) := by
  have sum_smooth := (contDiff_const (c := c)).mul φ_smooth |>.add ψ_smooth
  refine (WithLp.equiv 2 _).injective (Prod.ext ?_ ?_)
  · change c • MemLp.toLp φ (memLp_of_continuous φ_smooth.continuous) +
      MemLp.toLp ψ (memLp_of_continuous ψ_smooth.continuous) =
        MemLp.toLp _ (memLp_of_continuous sum_smooth.continuous)
    rw [← MemLp.toLp_const_smul, ← MemLp.toLp_add]
    rfl
  · change c • MemLp.toLp (∇ φ) (memLp_of_continuous (contDiff_gradient φ_smooth).continuous) +
      MemLp.toLp (∇ ψ) (memLp_of_continuous (contDiff_gradient ψ_smooth).continuous) =
        MemLp.toLp _ (memLp_of_continuous (contDiff_gradient sum_smooth).continuous)
    rw [← MemLp.toLp_const_smul, ← MemLp.toLp_add]
    refine MemLp.toLp_congr _ _ (.of_forall fun x => ?_)
    have φ_at := φ_smooth.differentiable (by simp) x
    have ψ_at := ψ_smooth.differentiable (by simp) x
    change c • ∇ φ x + ∇ ψ x = ∇ (fun x => c * φ x + ψ x) x
    unfold gradient
    rw [fderiv_fun_add (φ_at.const_mul c) ψ_at, fderiv_const_mul φ_at, map_add, map_smul]

/-- A sum of modes with their gradients is a smooth field with its gradient. -/
theorem sum_modePair_mem (s : Finset (Fin 3 → ℕ)) (w : (Fin 3 → ℕ) → ℝ) :
    ∑ n ∈ s, w n • modePair a b n ∈ sobolev a b := by
  have smooth_sum : ∃ φ, ∃ smooth : ContDiff ℝ ∞ φ,
      ∑ n ∈ s, w n • modePair a b n = smoothPair a b φ smooth := by
    induction s using Finset.induction_on with
    | empty =>
      refine ⟨0, contDiff_const, ?_⟩
      have := smul_smoothPair_add (a := a) (b := b) (-1) (contDiff_const (c := (0 : ℝ)))
        (contDiff_const (c := (0 : ℝ)))
      rw [neg_one_smul, neg_add_cancel] at this
      rw [Finset.sum_empty, this]
      congr 1
      ext x
      simp
    | insert n s new step =>
      obtain ⟨φ, smooth, same⟩ := step
      refine ⟨fun x => w n * unitWave a b n x + φ x,
        (contDiff_const.mul (contDiff_unitWave n)).add smooth, ?_⟩
      rw [Finset.sum_insert new, same]
      exact smul_smoothPair_add (w n) (contDiff_unitWave n) smooth
  obtain ⟨φ, smooth, same⟩ := smooth_sum
  rw [same]
  exact smoothPair_mem smooth

/-- **A field with its gradient**, where it has one, and with zero otherwise. -/
noncomputable def withGradient (f : BoxField a b) : BoxPair a b :=
  WithLp.toLp 2 (f, (∑' n, ⟪unitMode a b n, f⟫ • modePair a b n).snd)

/-- **A field has a gradient** if its fast modes are weak enough: `Σₙ (1 + λₙ) ⟨e_n, f⟩²` is
finite. -/
def HasGradient (f : BoxField a b) : Prop :=
  Summable fun n => (1 + modeRate a b n) * ⟪unitMode a b n, f⟫ ^ 2

/-- The square of a mode with its gradient. -/
theorem norm_modePair_sq (ordered : ∀ i, a i < b i) (n : Fin 3 → ℕ) :
    ‖modePair a b n‖ ^ 2 = 1 + modeRate a b n := by
  rw [← real_inner_self_eq_norm_sq, inner_modePair_modePair ordered, ite_eq_left rfl]

/-- The square of a sum of modes with their gradients. -/
theorem norm_sum_modePair_sq (ordered : ∀ i, a i < b i) (s : Finset (Fin 3 → ℕ))
    (w : (Fin 3 → ℕ) → ℝ) :
    ‖∑ n ∈ s, w n • modePair a b n‖ ^ 2 = ∑ n ∈ s, (1 + modeRate a b n) * w n ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  refine Finset.sum_congr rfl fun n n_mem => ?_
  rw [inner_sum]
  simp only [inner_smul_left, inner_smul_right, inner_modePair_modePair ordered, conj_trivial,
    mul_ite, mul_zero, Finset.sum_ite_eq, n_mem, ↓reduceIte]
  ring

/-- **The modes of a field, each with its gradient, sum to the field with its gradient.** -/
theorem HasGradient.hasSum (ordered : ∀ i, a i < b i) {f : BoxField a b} (has : HasGradient f) :
    HasSum (fun n => ⟪unitMode a b n, f⟫ • modePair a b n) (withGradient f) := by
  have size (n : Fin 3 → ℕ) : 0 < 1 + modeRate a b n := by
    linarith [modeRate_nonneg (a := a) (b := b) n]
  have length (n : Fin 3 → ℕ) : ‖modePair a b n‖ = √(1 + modeRate a b n) := by
    rw [← norm_modePair_sq ordered n, Real.sqrt_sq (norm_nonneg _)]
  have unit : Orthonormal ℝ fun n => (√(1 + modeRate a b n))⁻¹ • modePair a b n := by
    rw [orthonormal_iff_ite]
    intro n m
    rw [inner_smul_left, inner_smul_right, inner_modePair_modePair ordered]
    split_ifs with same
    · subst same
      have := Real.mul_self_sqrt (size n).le
      have := (Real.sqrt_pos.mpr (size n)).ne'
      simp only [conj_trivial]
      field_simp
      nlinarith
    · simp
  have summable : Summable fun n => ⟪unitMode a b n, f⟫ • modePair a b n := by
    have := (unit.orthogonalFamily.summable_iff_norm_sq_summable
      fun n => √(1 + modeRate a b n) * ⟪unitMode a b n, f⟫).mpr (has.congr fun n => by
        rw [Real.norm_eq_abs, sq_abs, mul_pow, Real.sq_sqrt (size n).le])
    refine this.congr fun n => ?_
    rw [LinearIsometry.toSpanSingleton_apply, smul_smul]
    congr 1
    have := (Real.sqrt_pos.mpr (size n)).ne'
    field_simp
  have total := summable.hasSum
  have first : (∑' n, ⟪unitMode a b n, f⟫ • modePair a b n).fst = f := by
    have mapped := total.map (WithLp.fstL 2 ℝ _ _ : BoxPair a b →L[ℝ] BoxField a b)
      (ContinuousLinearMap.continuous _)
    have modes := (boxBasis ordered).hasSum_repr f
    refine mapped.unique (modes.congr_fun fun n => ?_)
    rw [HilbertBasis.repr_apply_apply, boxBasis_apply]
    change (⟪unitMode a b n, f⟫ • modePair a b n).fst = _
    rw [WithLp.smul_fst, modePair_fst]
  have same : withGradient f = ∑' n, ⟪unitMode a b n, f⟫ • modePair a b n := by
    refine (WithLp.equiv 2 _).injective (Prod.ext first.symm rfl)
  rw [same]
  exact total

/-- A field with its gradient is one of the concentrations that a box allows. -/
theorem HasGradient.mem_sobolev (ordered : ∀ i, a i < b i) {f : BoxField a b}
    (has : HasGradient f) : withGradient f ∈ sobolev a b :=
  isClosed_closure.mem_of_tendsto (has.hasSum ordered)
    (.of_forall fun s => sum_modePair_mem s _)

/-- **The size of a field with its gradient**, from its modes. -/
theorem HasGradient.hasSum_sq (ordered : ∀ i, a i < b i) {f : BoxField a b}
    (has : HasGradient f) :
    HasSum (fun n => (1 + modeRate a b n) * ⟪unitMode a b n, f⟫ ^ 2) (‖withGradient f‖ ^ 2) := by
  have := (has.hasSum ordered).mapL (innerSL ℝ (withGradient f))
  rw [innerSL_apply_apply, real_inner_self_eq_norm_sq] at this
  refine this.congr_fun fun n => ?_
  rw [innerSL_apply_apply, inner_smul_right, real_inner_comm (modePair a b n),
    inner_modePair ordered n (has.mem_sobolev ordered)]
  change _ = _ * (_ * ⟪unitMode a b n, f⟫)
  ring

end MicroSimulator
