module

public import MicroSimulator.Transport.BoxBasis /- boxBasis -/
public import Mathlib.Analysis.Normed.Group.Tannery /- limits of sums -/
public import Mathlib.MeasureTheory.Function.LpOrder /- the order of L² -/
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt /- sums over the integers -/

/-!
# Diffusion in a box

What diffusion makes of a field in a box after the time `t` takes each mode down at its own rate,

  `diffuse t f = Σₙ exp(-t λₙ) ⟨e_n, f⟩ e_n`,

where `λₙ` is `modeRate` and `t` is the time multiplied by the diffusivity. The same is an average
of `f` with the heat kernel of the box, which is the product of three of `heatKernel`. From the
modes it follows that `diffuse` never increases the norm of a field, that spreading twice is
spreading for longer, and that it is continuous in time. From the kernel it follows that a field
that is not negative stays so, `diffuse_nonneg`.

Together they give what a model of cells needs. Cells read weighted amounts of a signal, so the size
that counts is the amount `∫ |f|`. Diffusion does not increase it: `amount_diffuse_le`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace ENNReal

namespace MicroSimulator

/-! ### Operators that scale the members of a basis -/

section Scaled

variable {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  (basis : HilbertBasis ι ℝ H) (m : ι → ℝ)

/-- The parts of a vector, each scaled by at most one, are those of a vector. -/
theorem memℓp_scaled (small : ∀ n, |m n| ≤ 1) (f : H) :
    Memℓp (fun n => m n * basis.repr f n) 2 := by
  refine (lp.memℓp (basis.repr f)).mono' fun n => ?_
  rw [norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (small n)

/-- **The operator that scales each member of a basis**, by at most one. -/
noncomputable def scaled (small : ∀ n, |m n| ≤ 1) : H →L[ℝ] H :=
  LinearMap.mkContinuous
    { toFun := fun f => basis.repr.symm ⟨_, memℓp_scaled basis m small f⟩
      map_add' := fun f g => by
        rw [← map_add]
        congr 1
        ext n
        simp only [map_add, lp.coeFn_add, Pi.add_apply, mul_add]
      map_smul' := fun c f => by
        rw [RingHom.id_apply, ← map_smul]
        congr 1
        ext n
        simp [mul_left_comm] } 1 fun f => by
    rw [one_mul]
    change ‖basis.repr.symm _‖ ≤ _
    rw [LinearIsometryEquiv.norm_map, ← basis.repr.norm_map f]
    refine lp.norm_mono (by norm_num) fun n => ?_
    change ‖m n * basis.repr f n‖ ≤ _
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (small n)

variable {basis m}

/-- The parts of a scaled vector. -/
theorem inner_scaled (small : ∀ n, |m n| ≤ 1) (f : H) (n : ι) :
    ⟪basis n, scaled basis m small f⟫ = m n * ⟪basis n, f⟫ := by
  rw [← basis.repr_apply_apply, ← basis.repr_apply_apply]
  change basis.repr (basis.repr.symm _) n = _
  rw [LinearIsometryEquiv.apply_symm_apply]

/-- Two vectors with the same parts are the same. -/
theorem _root_.HilbertBasis.ext_inner {f g : H} (same : ∀ n, ⟪basis n, f⟫ = ⟪basis n, g⟫) :
    f = g := by
  refine basis.repr.injective ?_
  ext n
  rw [basis.repr_apply_apply, basis.repr_apply_apply, same]

/-- Scaling by at most one increases no norm. -/
theorem norm_scaled_le (small : ∀ n, |m n| ≤ 1) (f : H) : ‖scaled basis m small f‖ ≤ ‖f‖ := by
  simpa using (scaled basis m small).le_of_opNorm_le
    (LinearMap.mkContinuous_norm_le _ zero_le_one _) f

/-- The square of a norm is the sum of the squares of the parts. -/
theorem _root_.HilbertBasis.hasSum_inner_sq (f : H) :
    HasSum (fun n => ⟪basis n, f⟫ ^ 2) (‖f‖ ^ 2) := by
  have := basis.hasSum_inner_mul_inner f f
  rw [real_inner_self_eq_norm_sq] at this
  refine this.congr_fun fun n => ?_
  rw [real_inner_comm f, sq]

end Scaled

/-! ### Diffusion -/

variable {a b : Fin 3 → ℝ} (ordered : ∀ i, a i < b i)

/-- How much of a mode is left. -/
theorem abs_exp_le (t : ℝ) (n : Fin 3 → ℕ) :
    |Real.exp (-(max t 0 * modeRate a b n))| ≤ 1 := by
  rw [Real.abs_exp]
  exact Real.exp_le_one_iff.mpr
    (neg_nonpos.mpr (mul_nonneg (le_max_right _ _) (modeRate_nonneg n)))

/-- **What diffusion makes of a field** after the time `t`, in units in which the diffusivity is
one. -/
noncomputable def diffuse (t : ℝ) : BoxField a b →L[ℝ] BoxField a b :=
  scaled (boxBasis ordered) (fun n => Real.exp (-(max t 0 * modeRate a b n))) (abs_exp_le t)

/-- **Each mode decays at its own rate.** -/
theorem inner_diffuse {t : ℝ} (t_nonneg : 0 ≤ t) (f : BoxField a b) (n : Fin 3 → ℕ) :
    ⟪unitMode a b n, diffuse ordered t f⟫ =
      Real.exp (-(t * modeRate a b n)) * ⟪unitMode a b n, f⟫ := by
  have := inner_scaled (basis := boxBasis ordered) (abs_exp_le (a := a) (b := b) t) f n
  rw [boxBasis_apply] at this
  refine this.trans ?_
  rw [max_eq_left t_nonneg]

include ordered in
/-- Two fields with the same modes are the same. -/
theorem ext_unitMode {f g : BoxField a b}
    (same : ∀ n, ⟪unitMode a b n, f⟫ = ⟪unitMode a b n, g⟫) : f = g :=
  (boxBasis ordered).ext_inner fun n => by rw [boxBasis_apply, same]

/-- Diffusion increases no norm. -/
theorem norm_diffuse_le (t : ℝ) (f : BoxField a b) : ‖diffuse ordered t f‖ ≤ ‖f‖ :=
  norm_scaled_le _ f

/-- In no time nothing spreads. -/
theorem diffuse_zero (f : BoxField a b) : diffuse ordered 0 f = f :=
  ext_unitMode ordered fun n => by rw [inner_diffuse ordered le_rfl]; simp

/-- Before the start nothing has spread. -/
theorem diffuse_of_nonpos {t : ℝ} (past : t ≤ 0) (f : BoxField a b) : diffuse ordered t f = f := by
  have same : diffuse ordered t f = diffuse ordered 0 f := by
    unfold diffuse
    congr 2
    simp [past]
  rw [same, diffuse_zero]

/-- **Spreading twice is spreading for longer.** -/
theorem diffuse_add {s t : ℝ} (s_nonneg : 0 ≤ s) (t_nonneg : 0 ≤ t) (f : BoxField a b) :
    diffuse ordered (s + t) f = diffuse ordered s (diffuse ordered t f) :=
  ext_unitMode ordered fun n => by
    rw [inner_diffuse ordered (add_nonneg s_nonneg t_nonneg), inner_diffuse ordered s_nonneg,
      inner_diffuse ordered t_nonneg, ← mul_assoc, ← Real.exp_add]
    congr 2
    ring

/-- **Spreading is continuous in time.** -/
theorem continuous_diffuse (f : BoxField a b) : Continuous fun t => diffuse ordered t f := by
  refine continuous_iff_continuousAt.mpr fun t => ?_
  refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
  let left (s : ℝ) (n : Fin 3 → ℕ) : ℝ := Real.exp (-(max s 0 * modeRate a b n))
  have part (s : ℝ) (n) : ⟪boxBasis ordered n, diffuse ordered s f - diffuse ordered t f⟫ ^ 2 =
      (left s n - left t n) ^ 2 * ⟪boxBasis ordered n, f⟫ ^ 2 := by
    rw [inner_sub_right]
    unfold diffuse
    rw [inner_scaled, inner_scaled]
    ring
  have squares (s : ℝ) : ‖diffuse ordered s f - diffuse ordered t f‖ ^ 2 =
      ∑' n, (left s n - left t n) ^ 2 * ⟪boxBasis ordered n, f⟫ ^ 2 := by
    rw [← ((boxBasis ordered).hasSum_inner_sq _).tsum_eq]
    exact tsum_congr (part s)
  have limit : Tendsto (fun s => ∑' n, (left s n - left t n) ^ 2 * ⟪boxBasis ordered n, f⟫ ^ 2)
      (𝓝 t) (𝓝 (∑' _ : Fin 3 → ℕ, (0 : ℝ))) := by
    refine tendsto_tsum_of_dominated_convergence
      (bound := fun n => 4 * ⟪boxBasis ordered n, f⟫ ^ 2)
      (((boxBasis ordered).hasSum_inner_sq f).summable.mul_left 4) (fun n => ?_)
      (.of_forall fun s n => ?_)
    · have continuous : Continuous fun s => (left s n - left t n) ^ 2 *
          ⟪boxBasis ordered n, f⟫ ^ 2 := by
        simp only [left]
        fun_prop
      simpa using continuous.tendsto t
    · have first := abs_exp_le (a := a) (b := b) s n
      have second := abs_exp_le (a := a) (b := b) t n
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _),
        abs_of_nonneg (sq_nonneg _)]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      have := abs_le.mp first
      have := abs_le.mp second
      simp only [left]
      nlinarith
  rw [tsum_zero] at limit
  have root := (limit.congr fun s => (squares s).symm).sqrt
  simpa using root

/-! ### The kernel -/

/-- The heat kernel between two walls as a sum over the whole numbers. -/
private theorem hasSum_heatKernel_nat {ℓ s : ℝ} (ℓ_pos : 0 < ℓ) (s_pos : 0 < s) (x y : ℝ) :
    HasSum (fun n : ℕ => modeDecay ℓ s n * Real.cos (n * Real.pi * x / ℓ) *
      Real.cos (n * Real.pi * y / ℓ) / if n = 0 then ℓ else ℓ / 2) (heatKernel ℓ s x y) := by
  have both := (hasSum_heatKernel ℓ_pos s_pos x y).nat_add_neg
  have first := both.sub (hasSum_ite_eq (0 : ℕ) (1 / ℓ : ℝ))
  have opposite (n : ℕ) (z : ℝ) : Real.cos (((-(n : ℤ) : ℤ) : ℝ) * Real.pi * z / ℓ) =
      Real.cos (n * Real.pi * z / ℓ) := by
    rw [← Real.cos_neg]
    congr 1
    push_cast
    ring
  have decay (n : ℕ) : modeDecay ℓ s (-(n : ℤ)) = modeDecay ℓ s n := by
    unfold modeDecay
    congr 1
    push_cast
    ring
  have start : modeDecay ℓ s 0 * Real.cos ((0 : ℤ) * Real.pi * x / ℓ) *
      Real.cos ((0 : ℤ) * Real.pi * y / ℓ) / ℓ = 1 / ℓ := by simp [modeDecay]
  rw [start, add_sub_cancel_right] at first
  refine first.congr_fun fun n => ?_
  rw [opposite, opposite, decay]
  by_cases zero : n = 0
  · subst zero
    simp [modeDecay]
  · simp only [zero, ↓reduceIte, Int.cast_natCast, sub_zero]
    field_simp
    ring

/-- The heat kernel between two walls, up to the mode `N`. -/
private noncomputable def upTo (ℓ s : ℝ) (N : ℕ) (x y : ℝ) : ℝ :=
  ∑ n ∈ Finset.range N, modeDecay ℓ s n * Real.cos (n * Real.pi * x / ℓ) *
    Real.cos (n * Real.pi * y / ℓ) / if n = 0 then ℓ else ℓ / 2

/-- One bound for all partial sums of the heat kernel. -/
private theorem exists_upTo_le {ℓ s : ℝ} (ℓ_pos : 0 < ℓ) (s_pos : 0 < s) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N x y, |upTo ℓ s N x y| ≤ C := by
  have summable : Summable fun n : ℕ => modeDecay ℓ s n * (2 / ℓ) :=
    ((summable_modeDecay ℓ_pos s_pos).comp_injective Nat.cast_injective).mul_right _
  have term_nonneg (n : ℕ) : 0 ≤ modeDecay ℓ s n * (2 / ℓ) :=
    mul_nonneg (Real.exp_pos _).le (by positivity)
  refine ⟨∑' n : ℕ, modeDecay ℓ s n * (2 / ℓ), tsum_nonneg term_nonneg, fun N x y => ?_⟩
  refine ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun n _ => ?_)).trans
    (summable.sum_le_tsum _ fun n _ => term_nonneg n)
  have decay_pos : 0 < modeDecay ℓ s n := Real.exp_pos _
  have cosines := mul_le_mul (Real.abs_cos_le_one (n * Real.pi * x / ℓ))
    (Real.abs_cos_le_one (n * Real.pi * y / ℓ)) (abs_nonneg _) zero_le_one
  rw [mul_one] at cosines
  have width : (0 : ℝ) < if n = 0 then ℓ else ℓ / 2 := by split_ifs <;> positivity
  have narrow : 1 / (if n = 0 then ℓ else ℓ / 2) ≤ 2 / ℓ := by
    split_ifs
    · exact div_le_div_of_nonneg_right one_le_two ℓ_pos.le
    · rw [one_div_div]
  rw [abs_div, abs_of_pos width, abs_mul, abs_mul, abs_of_pos decay_pos, mul_assoc, mul_div_assoc,
    div_eq_mul_one_div]
  refine mul_le_mul_of_nonneg_left ?_ decay_pos.le
  exact (mul_le_mul cosines narrow (by positivity) zero_le_one).trans_eq (one_mul _)

/-- A partial sum of the modes of the box is a product of three partial sums. -/
private theorem sum_modes (t : ℝ) (N : ℕ) (x y : ℝ³) :
    ∑ n ∈ Fintype.piFinset fun _ : Fin 3 => Finset.range N,
      Real.exp (-(t * modeRate a b n)) * (boxMode a b n x * boxMode a b n y / modeSquare a b n) =
        ∏ i, upTo (b i - a i) t N (x i - a i) (y i - a i) := by
  unfold upTo
  rw [Finset.prod_univ_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  have decay : Real.exp (-(t * modeRate a b n)) = ∏ i, modeDecay (b i - a i) t (n i) := by
    unfold modeDecay modeRate waveNumber
    rw [← Real.exp_sum, Finset.mul_sum, Finset.sum_neg_distrib]
    simp
  rw [decay]
  unfold boxMode separated modeSquare
  rw [← Finset.prod_mul_distrib, ← Finset.prod_div_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  beta_reduce
  have turn (z : ℝ) : waveNumber a b n i * z = n i * Real.pi * z / (b i - a i) := by
    unfold waveNumber
    ring
  rw [turn, turn]
  ring

/-- **What spreads of one field to another** is not negative, for fields that are not. -/
private theorem inner_diffuse_nonneg {t : ℝ} (t_pos : 0 < t) {f g : BoxField a b} (f_nonneg : 0 ≤ f)
    (g_nonneg : 0 ≤ g) : 0 ≤ ⟪g, diffuse ordered t f⟫ := by
  set μ := (volume : Measure ℝ³).restrict (boxRegion a b)
  have f_integrable : Integrable f μ := (Lp.memLp f).integrable one_le_two
  have g_integrable : Integrable g μ := (Lp.memLp g).integrable one_le_two
  -- the sum of the modes
  have sum := (boxBasis ordered).hasSum_inner_mul_inner g (diffuse ordered t f)
  simp only [boxBasis_apply, inner_diffuse ordered t_pos.le] at sum
  have exhausts : Tendsto (fun N => Fintype.piFinset fun _ : Fin 3 => Finset.range N) atTop
      atTop := by
    refine tendsto_atTop_finset_of_monotone (fun N M le => ?_) fun n => ?_
    · exact Fintype.piFinset_subset _ _ fun _ => Finset.range_subset_range.mpr le
    · refine ⟨∑ i, n i + 1, Fintype.mem_piFinset.mpr fun i => Finset.mem_range.mpr ?_⟩
      exact Nat.lt_succ_of_le (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
  have partials := sum.comp exhausts
  -- the same as integrals of the kernel
  let kernel (N : ℕ) (p : ℝ³ × ℝ³) : ℝ :=
    ∏ i, upTo (b i - a i) t N (p.1 i - a i) (p.2 i - a i)
  have pair_integrable : Integrable (fun p : ℝ³ × ℝ³ => g p.1 * f p.2) (μ.prod μ) :=
    g_integrable.mul_prod f_integrable
  have mode_continuous (n : Fin 3 → ℕ) := (contDiff_boxMode (a := a) (b := b) n).continuous
  have as_integral (N : ℕ) : ∑ n ∈ Fintype.piFinset fun _ : Fin 3 => Finset.range N,
      ⟪g, unitMode a b n⟫ * (Real.exp (-(t * modeRate a b n)) * ⟪unitMode a b n, f⟫) =
        ∫ p, g p.1 * f p.2 * kernel N p ∂μ.prod μ := by
    have term (n : Fin 3 → ℕ) :
        ⟪g, unitMode a b n⟫ * (Real.exp (-(t * modeRate a b n)) * ⟪unitMode a b n, f⟫) =
          ∫ p, g p.1 * f p.2 * (Real.exp (-(t * modeRate a b n)) *
            (boxMode a b n p.1 * boxMode a b n p.2 / modeSquare a b n)) ∂μ.prod μ := by
      have positive := modeSquare_pos ordered n
      have root := Real.mul_self_sqrt positive.le
      have double := integral_prod_mul (μ := μ) (ν := μ) (fun x => g x * boxMode a b n x)
        (fun y => f y * boxMode a b n y)
      rw [real_inner_comm, inner_unitMode, inner_unitMode]
      have rearranged (p : ℝ³ × ℝ³) : g p.1 * f p.2 * (Real.exp (-(t * modeRate a b n)) *
          (boxMode a b n p.1 * boxMode a b n p.2 / modeSquare a b n)) =
            Real.exp (-(t * modeRate a b n)) / modeSquare a b n *
              (g p.1 * boxMode a b n p.1 * (f p.2 * boxMode a b n p.2)) := by ring
      simp only [rearranged]
      rw [integral_const_mul, double]
      have inverse : (√(modeSquare a b n))⁻¹ * (√(modeSquare a b n))⁻¹ =
          (modeSquare a b n)⁻¹ := by rw [← mul_inv, root]
      rw [div_eq_mul_inv, ← inverse]
      ring
    rw [Finset.sum_congr rfl fun n _ => term n, ← integral_finsetSum]
    · refine integral_congr_ae (.of_forall fun p => ?_)
      simp only [kernel]
      rw [← sum_modes, Finset.mul_sum]
    · intro n _
      refine pair_integrable.mul_bdd (c := |Real.exp (-(t * modeRate a b n))| *
        (1 / modeSquare a b n)) (Continuous.aestronglyMeasurable ?_) (.of_forall fun p => ?_)
      · exact continuous_const.mul ((((mode_continuous n).comp continuous_fst).mul
          ((mode_continuous n).comp continuous_snd)).div_const _)
      · rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos (modeSquare_pos ordered n), abs_mul]
        refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ?_
          (modeSquare_pos ordered n).le) (abs_nonneg _)
        exact (mul_le_mul (abs_boxMode_le n _) (abs_boxMode_le n _) (abs_nonneg _)
          zero_le_one).trans_eq (one_mul _)
  choose C C_nonneg bound using fun i => exists_upTo_le (sub_pos.mpr (ordered i)) t_pos
  have kernel_continuous (N : ℕ) : Continuous (kernel N) := by
    simp only [kernel, upTo]
    fun_prop
  have limit : Tendsto (fun N => ∫ p, g p.1 * f p.2 * kernel N p ∂μ.prod μ) atTop
      (𝓝 (∫ p, g p.1 * f p.2 *
        ∏ i, heatKernel (b i - a i) t (p.1 i - a i) (p.2 i - a i) ∂μ.prod μ)) := by
    refine tendsto_integral_of_dominated_convergence
      (fun p => ‖g p.1 * f p.2‖ * ∏ i, C i) (fun N => ?_) (pair_integrable.norm.mul_const _)
      (fun N => .of_forall fun p => ?_) (.of_forall fun p => ?_)
    · exact pair_integrable.aestronglyMeasurable.mul (kernel_continuous N).aestronglyMeasurable
    · rw [norm_mul]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      rw [Real.norm_eq_abs, Finset.abs_prod]
      exact Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun i _ => bound i N _ _
    · refine tendsto_const_nhds.mul (tendsto_finsetProd _ fun i _ => ?_)
      exact (hasSum_heatKernel_nat (sub_pos.mpr (ordered i)) t_pos _ _).tendsto_sum_nat
  have same := tendsto_nhds_unique (partials.congr as_integral) limit
  rw [same]
  refine integral_nonneg_of_ae ?_
  have g_ae : ∀ᵐ p ∂μ.prod μ, 0 ≤ g p.1 :=
    Measure.quasiMeasurePreserving_fst.ae ((Lp.coeFn_nonneg g).mpr g_nonneg)
  have f_ae : ∀ᵐ p ∂μ.prod μ, 0 ≤ f p.2 :=
    Measure.quasiMeasurePreserving_snd.ae ((Lp.coeFn_nonneg f).mpr f_nonneg)
  filter_upwards [g_ae, f_ae] with p g_p f_p
  exact mul_nonneg (mul_nonneg g_p f_p) (Finset.prod_nonneg fun i _ =>
    heatKernel_nonneg (sub_pos.mpr (ordered i)) t_pos _ _)

/-- A field that pairs with no field that is not negative to less than zero is not negative. -/
theorem nonneg_of_inner_nonneg {f : BoxField a b} (pairs : ∀ g : BoxField a b, 0 ≤ g → 0 ≤ ⟪g, f⟫) :
    0 ≤ f := by
  have below := Lp.coeFn_negPart f
  have part_nonneg : 0 ≤ Lp.negPart f := by
    refine (Lp.coeFn_nonneg _).mp ?_
    filter_upwards [below] with x same
    rw [same]
    simp
  have pair := pairs _ part_nonneg
  have square : ⟪Lp.negPart f, f⟫ = -⟪Lp.negPart f, Lp.negPart f⟫ := by
    rw [L2.inner_def, L2.inner_def, ← integral_neg]
    refine integral_congr_ae ?_
    filter_upwards [below] with x same
    simp only [RCLike.inner_apply, conj_trivial, same]
    rcases le_total (f x) 0 with low | high
    · rw [min_eq_left low]
      ring
    · rw [min_eq_right high]
      ring
  rw [square, real_inner_self_eq_norm_sq] at pair
  have none : Lp.negPart f = 0 := norm_eq_zero.mp (by nlinarith [norm_nonneg (Lp.negPart f)])
  refine (Lp.coeFn_nonneg f).mp ?_
  filter_upwards [below, Lp.eq_zero_iff_ae_eq_zero.mp none] with x same zero
  rw [zero] at same
  by_contra low
  rw [Pi.zero_apply, not_le] at low
  rw [min_eq_left low.le] at same
  simp only [Pi.zero_apply] at same
  linarith

/-- **A field that is not negative stays so.** -/
theorem diffuse_nonneg (t : ℝ) {f : BoxField a b} (f_nonneg : 0 ≤ f) : 0 ≤ diffuse ordered t f := by
  rcases lt_or_ge 0 t with positive | past
  · exact nonneg_of_inner_nonneg fun g g_nonneg =>
      inner_diffuse_nonneg ordered positive f_nonneg g_nonneg
  · rw [diffuse_of_nonpos ordered past]
    exact f_nonneg

/-! ### The amount of a field -/

/-- **Diffusion conserves the amount** of a field. -/
theorem integral_diffuse {t : ℝ} (t_nonneg : 0 ≤ t) (f : BoxField a b) :
    ∫ x in boxRegion a b, diffuse ordered t f x = ∫ x in boxRegion a b, f x := by
  have amount (h : BoxField a b) : ∫ x in boxRegion a b, h x =
      √(modeSquare a b 0) * ⟪unitMode a b 0, h⟫ := by
    have positive := Real.sqrt_pos.mpr (modeSquare_pos ordered 0)
    rw [inner_unitMode, ← mul_assoc, mul_inv_cancel₀ positive.ne', one_mul]
    simp [boxMode, separated, waveNumber]
  rw [amount, amount, inner_diffuse ordered t_nonneg]
  simp [modeRate, waveNumber]

/-- **Diffusion does not increase the amount** `∫ |f|`. -/
theorem amount_diffuse_le {t : ℝ} (t_nonneg : 0 ≤ t) (f : BoxField a b) :
    ∫ x in boxRegion a b, |diffuse ordered t f x| ≤ ∫ x in boxRegion a b, |f x| := by
  have above : 0 ≤ diffuse ordered t (|f| - f) :=
    diffuse_nonneg ordered t (sub_nonneg.mpr (le_abs_self f))
  have below : 0 ≤ diffuse ordered t (|f| + f) :=
    diffuse_nonneg ordered t (by
      rw [add_comm]
      exact neg_le_iff_add_nonneg.mp (neg_le_of_neg_le (neg_le_abs f)))
  rw [map_sub, sub_nonneg] at above
  rw [map_add, ← neg_le_iff_add_nonneg'] at below
  have size : ∫ x in boxRegion a b, |f x| = ∫ x in boxRegion a b, diffuse ordered t |f| x := by
    rw [integral_diffuse ordered t_nonneg]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_abs f] with x same
    exact same.symm
  rw [size]
  refine integral_mono_ae ((Lp.memLp _).integrable one_le_two).abs
    ((Lp.memLp _).integrable one_le_two) ?_
  filter_upwards [(Lp.coeFn_le _ _).mpr above, (Lp.coeFn_le _ _).mpr below,
    Lp.coeFn_neg (diffuse ordered t |f|)] with x high low negated
  rw [negated] at low
  exact abs_le.mpr ⟨low, high⟩

end MicroSimulator
