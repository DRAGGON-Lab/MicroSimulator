module

public import MicroSimulator.Integrates /- Integrates, integrates_decay_iff -/
public import MicroSimulator.Transport.BoxGradient /- withGradient, sobolev -/
public import MicroSimulator.Transport.Reacting /- IsSpreading -/

/-!
# The equation of a signal, mode by mode

A signal in a box that diffuses at the diffusivity `D`, is lost at the rate `v`, and is made at the
rate `g` obeys

  `∂c/∂t = D Δc - v c + g`.

The law of a model is the weak form of this equation: it gives the rate of `∫ c φ` for each smooth
`φ`, and needs a gradient of `c` for almost every time. Duhamel's equation gives `c` outright, and
needs none. This file proves that they say the same, by way of the modes. Either one holds exactly
if the part of the signal in each mode decays and is fed,

  `⟨e_n, c⟩' = -(D λₙ + v) ⟨e_n, c⟩ + ⟨e_n, g⟩`.

From the weak form this is the test with the mode, `modes_of_weak`. In the other direction the
gradient has to be found. Multiplying the equation of a mode by the part in it and adding up all
modes bounds `∫ Σₙ (D λₙ + v) ⟨e_n, c⟩² dt` by what the signal starts with and what is made, so that
almost every time the sum over the modes is finite and the signal has a gradient,
`ae_hasGradient`. The weak form then follows as a limit of finite sums of modes, `weak_of_modes`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ContDiff Gradient RealInnerProductSpace ENNReal

namespace MicroSimulator

variable {a b : Fin 3 → ℝ} (ordered : ∀ i, a i < b i) {D v T : ℝ}

/-! ### Diffusion with a loss -/

/-- **What diffusion and a loss make of a field** after the time `t`. -/
noncomputable def diffuseLosing (D v : ℝ) (t : ℝ) : BoxField a b →L[ℝ] BoxField a b :=
  Real.exp (-(v * max t 0)) • diffuse ordered (D * t)

/-- It is a way of spreading. -/
theorem isSpreading_diffuseLosing (v_nonneg : 0 ≤ v) :
    IsSpreading (diffuseLosing (a := a) (b := b) ordered D v) :=
  IsSpreading.lossy (S := fun t => diffuse ordered (D * t))
    ⟨fun _ => norm_diffuse_le ordered _, fun f =>
      (continuous_diffuse ordered f).comp (continuous_const.mul continuous_id)⟩ v_nonneg

/-- The rate at which a mode decays. -/
noncomputable def lossRate (a b : Fin 3 → ℝ) (D v : ℝ) (n : Fin 3 → ℕ) : ℝ :=
  D * modeRate a b n + v

/-- Each mode decays at its own rate. -/
theorem inner_diffuseLosing (D_nonneg : 0 ≤ D) {t : ℝ} (t_nonneg : 0 ≤ t) (f : BoxField a b)
    (n : Fin 3 → ℕ) : ⟪unitMode a b n, diffuseLosing ordered D v t f⟫ =
      Real.exp (-(lossRate a b D v n * t)) * ⟪unitMode a b n, f⟫ := by
  unfold diffuseLosing lossRate
  rw [_root_.smul_apply, inner_smul_right, inner_diffuse ordered (mul_nonneg D_nonneg t_nonneg),
    max_eq_left t_nonneg, ← mul_assoc, ← Real.exp_add]
  congr 2
  ring

/-- A field that is not negative stays so. -/
theorem diffuseLosing_nonneg (t : ℝ) {f : BoxField a b} (f_nonneg : 0 ≤ f) :
    0 ≤ diffuseLosing ordered D v t f := by
  have spread := (Lp.coeFn_nonneg _).mpr (diffuse_nonneg ordered (D * t) f_nonneg)
  refine (Lp.coeFn_nonneg _).mp ?_
  filter_upwards [spread, Lp.coeFn_smul (Real.exp (-(v * max t 0)))
    (diffuse ordered (D * t) f)] with x x_nonneg same
  exact (mul_nonneg (Real.exp_pos _).le x_nonneg).trans_eq same.symm

/-! ### Duhamel's equation, mode by mode -/

/-- The parts of a signal in the modes decay and are fed. -/
def ModesDecay (a b : Fin 3 → ℝ) (D v T : ℝ) (c g : ℝ → BoxField a b) : Prop :=
  ∀ n, Integrates T (fun t => ⟪unitMode a b n, c t⟫)
    fun t => -(lossRate a b D v n * ⟪unitMode a b n, c t⟫) + ⟪unitMode a b n, g t⟫

/-- The part of a rate in a mode can be integrated. -/
theorem intervalIntegrable_inner {g : ℝ → BoxField a b} {s t : ℝ}
    (integrable : IntervalIntegrable g volume s t) (f : BoxField a b) :
    IntervalIntegrable (fun t => ⟪f, g t⟫) volume s t :=
  ⟨(innerSL ℝ f).integrable_comp integrable.1, (innerSL ℝ f).integrable_comp integrable.2⟩

/-- A finite sum of rates that can be integrated can be. -/
theorem intervalIntegrable_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} {t u : ℝ}
    (integrable : ∀ n ∈ s, IntervalIntegrable (f n) volume t u) :
    IntervalIntegrable (fun r => ∑ n ∈ s, f n r) volume t u :=
  ⟨integrable_finsetSum s fun n n_mem => (integrable n n_mem).1,
    integrable_finsetSum s fun n n_mem => (integrable n n_mem).2⟩

/-- **Duhamel's equation says that each mode decays and is fed.** -/
theorem modesDecay_iff (D_nonneg : 0 ≤ D) (v_nonneg : 0 ≤ v) (T_nonneg : 0 ≤ T)
    {c g : ℝ → BoxField a b} (integrable : IntervalIntegrable g volume 0 T) :
    ModesDecay a b D v T c g ↔ ∀ t ∈ Icc 0 T, c t = diffuseLosing ordered D v t (c 0) +
      ∫ s in 0..t, diffuseLosing ordered D v (t - s) (g s) := by
  have spreading := isSpreading_diffuseLosing (a := a) (b := b) ordered (D := D) v_nonneg
  have part (n : Fin 3 → ℕ) {t : ℝ} (t_mem : t ∈ Icc 0 T) :
      ⟪unitMode a b n, diffuseLosing ordered D v t (c 0) +
        ∫ s in 0..t, diffuseLosing ordered D v (t - s) (g s)⟫ =
      Real.exp (-(lossRate a b D v n * t)) * ⟪unitMode a b n, c 0⟫ + ∫ s in 0..t,
        Real.exp (-(lossRate a b D v n * (t - s))) * ⟪unitMode a b n, g s⟫ := by
    have up_to : IntervalIntegrable g volume 0 t :=
      integrable.mono_set (uIcc_subset_uIcc_left (by rwa [uIcc_of_le T_nonneg]))
    have inside := (innerSL ℝ (unitMode a b n)).intervalIntegral_comp_comm
      (spreading.intervalIntegrable up_to t)
    simp only [innerSL_apply_apply] at inside
    rw [inner_add_right, inner_diffuseLosing ordered D_nonneg t_mem.1, ← inside]
    congr 1
    refine intervalIntegral.integral_congr fun s s_mem => ?_
    rw [uIcc_of_le t_mem.1] at s_mem
    exact inner_diffuseLosing ordered D_nonneg (sub_nonneg.mpr s_mem.2) _ n
  constructor
  · intro modes t t_mem
    refine ext_unitMode ordered fun n => ?_
    rw [part n t_mem]
    exact (integrates_decay_iff T_nonneg (intervalIntegrable_inner integrable _)).mp (modes n) t
      t_mem
  · intro formula n
    refine (integrates_decay_iff T_nonneg (intervalIntegrable_inner integrable _)).mpr
      fun t t_mem => ?_
    rw [formula t t_mem, part n t_mem]

/-! ### From the weak form -/

/-- **The weak equation of a signal** `p`, given with its gradient. -/
def IsWeak (a b : Fin 3 → ℝ) (D v T : ℝ) (p : ℝ → BoxPair a b) (g : ℝ → BoxField a b) : Prop :=
  ∀ φ, ∀ smooth : ContDiff ℝ ∞ φ, HasCompactSupport φ →
    Integrates T (fun t => ⟪(smoothPair a b φ smooth).fst, (p t).fst⟫) fun t =>
      -(D * ⟪(smoothPair a b φ smooth).snd, (p t).snd⟫) -
        v * ⟪(smoothPair a b φ smooth).fst, (p t).fst⟫ + ⟪(smoothPair a b φ smooth).fst, g t⟫

include ordered in
/-- **A signal that obeys the weak equation obeys that of each mode.** -/
theorem modes_of_weak (T_nonneg : 0 ≤ T) {p : ℝ → BoxPair a b} {g : ℝ → BoxField a b}
    (mem : ∀ᵐ t, t ∈ Icc 0 T → p t ∈ sobolev a b) (weak : IsWeak a b D v T p g) :
    ModesDecay a b D v T (fun t => (p t).fst) g := by
  intro n
  obtain ⟨ψ, ψ_smooth, ψ_compact, same⟩ :=
    exists_cutoff (a := a) (b := b) (contDiff_unitWave (a := a) (b := b) n)
  have pair : smoothPair a b ψ ψ_smooth = modePair a b n := by
    refine (WithLp.equiv 2 _).injective (Prod.ext ?_ ?_)
    · refine MemLp.toLp_congr (memLp_of_continuous ψ_smooth.continuous)
        (memLp_of_continuous (contDiff_unitWave n).continuous) ?_
      filter_upwards [ae_restrict_mem isOpen_boxRegion.measurableSet] with x x_mem
      exact (same x x_mem).eq_of_nhds
    · refine MemLp.toLp_congr (memLp_of_continuous (contDiff_gradient ψ_smooth).continuous)
        (memLp_of_continuous (contDiff_gradient (contDiff_unitWave n)).continuous) ?_
      filter_upwards [ae_restrict_mem isOpen_boxRegion.measurableSet] with x x_mem
      exact (same x x_mem).gradient_eq
  have law := weak ψ ψ_smooth ψ_compact
  rw [pair, modePair_fst] at law
  have rate : ∀ᵐ t, t ∈ Icc 0 T → -(D * ⟪(modePair a b n).snd, (p t).snd⟫) -
      v * ⟪unitMode a b n, (p t).fst⟫ + ⟪unitMode a b n, g t⟫ =
        -(lossRate a b D v n * ⟪unitMode a b n, (p t).fst⟫) + ⟪unitMode a b n, g t⟫ := by
    filter_upwards [mem] with t p_mem t_mem
    rw [inner_modePair_snd ordered n (p_mem t_mem)]
    unfold lossRate
    ring
  refine ⟨law.integrable.congr_ae ?_, fun t t_mem => ?_⟩
  · rw [uIoc_of_le T_nonneg, EventuallyEq, ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [rate] with t same t_mem
    exact same ⟨t_mem.1.le, t_mem.2⟩
  · rw [law.eq t t_mem]
    congr 1
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [rate] with s same s_mem
    rw [uIoc_of_le t_mem.1] at s_mem
    exact same ⟨s_mem.1.le, s_mem.2.trans t_mem.2⟩

/-! ### The gradient -/

include ordered in
/-- The parts of two fields in finitely many modes, multiplied and added up. -/
theorem sum_abs_inner_mul_le (s : Finset (Fin 3 → ℕ)) (f h : BoxField a b) :
    ∑ n ∈ s, |⟪unitMode a b n, f⟫ * ⟪unitMode a b n, h⟫| ≤ (‖f‖ ^ 2 + ‖h‖ ^ 2) / 2 := by
  have bessel (f : BoxField a b) : ∑ n ∈ s, ⟪unitMode a b n, f⟫ ^ 2 ≤ ‖f‖ ^ 2 := by
    have := (boxBasis ordered).hasSum_inner_sq f
    simp only [boxBasis_apply] at this
    exact sum_le_hasSum s (fun _ _ => sq_nonneg _) this
  have term (n : Fin 3 → ℕ) : |⟪unitMode a b n, f⟫ * ⟪unitMode a b n, h⟫| ≤
      (⟪unitMode a b n, f⟫ ^ 2 + ⟪unitMode a b n, h⟫ ^ 2) / 2 := by
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (⟪unitMode a b n, f⟫ + ⟪unitMode a b n, h⟫),
      sq_nonneg (⟪unitMode a b n, f⟫ - ⟪unitMode a b n, h⟫)]
  refine (Finset.sum_le_sum fun n _ => term n).trans ?_
  rw [← Finset.sum_div, Finset.sum_add_distrib]
  linarith [bessel f, bessel h]

section Regular

variable {c g : ℝ → BoxField a b} (D_pos : 0 < D) (v_nonneg : 0 ≤ v) (T_nonneg : 0 ≤ T)
  (c_continuous : ContinuousOn c (Icc 0 T)) (g_integrable : IntervalIntegrable g volume 0 T)
  (g_square : IntervalIntegrable (fun t => ‖g t‖ ^ 2) volume 0 T)
  (modes : ModesDecay a b D v T c g)

include T_nonneg c_continuous

/-- The square of a part of the signal is continuous in time. -/
private theorem continuousOn_sq (n : Fin 3 → ℕ) :
    ContinuousOn (fun t => ⟪unitMode a b n, c t⟫ ^ 2) (uIcc 0 T) := by
  rw [uIcc_of_le T_nonneg]
  exact (continuousOn_const.inner c_continuous).pow 2

include ordered D_pos v_nonneg g_integrable g_square modes

/-- **The bound on the energy.** Over all modes, `∫ (1 + λₙ) ⟨e_n, c⟩²` adds up to a finite
number. -/
theorem exists_energy_le : ∃ M : ℝ, ∀ s : Finset (Fin 3 → ℕ),
    ∑ n ∈ s, ∫ t in 0..T, (1 + modeRate a b n) * ⟪unitMode a b n, c t⟫ ^ 2 ≤ M := by
  have c_square : IntervalIntegrable (fun t => ‖c t‖ ^ 2) volume 0 T :=
    (c_continuous.norm.pow 2).intervalIntegrable_of_Icc T_nonneg
  let made : ℝ := ∫ t in 0..T, (‖c t‖ ^ 2 + ‖g t‖ ^ 2) / 2
  have made_integrable : IntervalIntegrable (fun t => (‖c t‖ ^ 2 + ‖g t‖ ^ 2) / 2) volume 0 T :=
    (c_square.add g_square).div_const 2
  let A (n : Fin 3 → ℕ) (t : ℝ) : ℝ := ⟪unitMode a b n, c t⟫
  let G (n : Fin 3 → ℕ) (t : ℝ) : ℝ := ⟪unitMode a b n, g t⟫
  have A_continuous (n : Fin 3 → ℕ) : ContinuousOn (A n) (uIcc 0 T) := by
    rw [uIcc_of_le T_nonneg]
    exact continuousOn_const.inner c_continuous
  have A_square (n : Fin 3 → ℕ) : IntervalIntegrable (fun t => A n t ^ 2) volume 0 T :=
    ((A_continuous n).pow 2).intervalIntegrable
  have product (n : Fin 3 → ℕ) : IntervalIntegrable (fun t => A n t * G n t) volume 0 T :=
    (intervalIntegrable_inner g_integrable _).continuousOn_mul (A_continuous n)
  -- the energy of one mode
  have one (n : Fin 3 → ℕ) : D * (modeRate a b n * ∫ t in 0..T, A n t ^ 2) ≤
      A n 0 ^ 2 + ∫ t in 0..T, |A n t * G n t| := by
    have law := ((modes n).mul T_nonneg (modes n)).eq T (right_mem_Icc.mpr T_nonneg)
    have rate (t : ℝ) : (-(lossRate a b D v n * A n t) + G n t) * A n t +
        A n t * (-(lossRate a b D v n * A n t) + G n t) =
          2 * (A n t * G n t) - 2 * lossRate a b D v n * A n t ^ 2 := by ring
    have total : A n T * A n T = A n 0 * A n 0 +
        ∫ t in 0..T, (2 * (A n t * G n t) - 2 * lossRate a b D v n * A n t ^ 2) :=
      law.trans (congrArg _ (intervalIntegral.integral_congr fun t _ => rate t))
    rw [intervalIntegral.integral_sub ((product n).const_mul 2) ((A_square n).const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at total
    have energy_nonneg : 0 ≤ ∫ t in 0..T, A n t ^ 2 :=
      intervalIntegral.integral_nonneg T_nonneg fun _ _ => sq_nonneg _
    have abs_le : ∫ t in 0..T, A n t * G n t ≤ ∫ t in 0..T, |A n t * G n t| :=
      intervalIntegral.integral_mono_on T_nonneg (product n) (product n).abs
        fun _ _ => le_abs_self _
    have slower : D * (modeRate a b n * ∫ t in 0..T, A n t ^ 2) ≤
        lossRate a b D v n * ∫ t in 0..T, A n t ^ 2 := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right v_nonneg) energy_nonneg
    nlinarith [mul_self_nonneg (A n T), sq_nonneg (A n 0)]
  have squares (f : BoxField a b) (s : Finset (Fin 3 → ℕ)) :
      ∑ n ∈ s, ⟪unitMode a b n, f⟫ ^ 2 ≤ ‖f‖ ^ 2 := by
    have := sum_abs_inner_mul_le ordered s f f
    simp only [abs_mul_self] at this
    simp only [← sq] at this
    linarith
  refine ⟨(∫ t in 0..T, ‖c t‖ ^ 2) + (‖c 0‖ ^ 2 + made) / D, fun s => ?_⟩
  have amounts : ∑ n ∈ s, ∫ t in 0..T, A n t ^ 2 ≤ ∫ t in 0..T, ‖c t‖ ^ 2 := by
    rw [← intervalIntegral.integral_finsetSum fun n _ => A_square n]
    exact intervalIntegral.integral_mono_on T_nonneg
      (intervalIntegrable_sum _ fun n _ => A_square n) c_square fun t _ => squares (c t) s
  have fed : ∑ n ∈ s, ∫ t in 0..T, |A n t * G n t| ≤ made := by
    rw [← intervalIntegral.integral_finsetSum fun n _ => (product n).abs]
    exact intervalIntegral.integral_mono_on T_nonneg
      (intervalIntegrable_sum _ fun n _ => (product n).abs) made_integrable
      fun t _ => sum_abs_inner_mul_le ordered s (c t) (g t)
  have fast : D * ∑ n ∈ s, modeRate a b n * ∫ t in 0..T, A n t ^ 2 ≤ ‖c 0‖ ^ 2 + made := by
    rw [Finset.mul_sum]
    refine (Finset.sum_le_sum fun n _ => one n).trans ?_
    rw [Finset.sum_add_distrib]
    exact add_le_add (squares (c 0) s) fed
  have divided : ∑ n ∈ s, modeRate a b n * ∫ t in 0..T, A n t ^ 2 ≤ (‖c 0‖ ^ 2 + made) / D := by
    rw [le_div_iff₀ D_pos, mul_comm]
    exact fast
  simp only [intervalIntegral.integral_const_mul]
  simp only [add_mul, one_mul]
  rw [Finset.sum_add_distrib]
  exact add_le_add amounts divided

/-- The bound on the energy, for the sum over all modes. -/
private theorem lintegral_energy_lt :
    ∫⁻ t in Ioc 0 T, ∑' n, ENNReal.ofReal ((1 + modeRate a b n) * ⟪unitMode a b n, c t⟫ ^ 2) <
      (⊤ : ℝ≥0∞) := by
  obtain ⟨M, bound⟩ := exists_energy_le ordered D_pos v_nonneg T_nonneg c_continuous g_integrable
    g_square modes
  have term_nonneg (n : Fin 3 → ℕ) (t : ℝ) :
      0 ≤ (1 + modeRate a b n) * ⟪unitMode a b n, c t⟫ ^ 2 :=
    mul_nonneg (add_nonneg zero_le_one (modeRate_nonneg n)) (sq_nonneg _)
  have integrable (n : Fin 3 → ℕ) : IntegrableOn
      (fun t => (1 + modeRate a b n) * ⟪unitMode a b n, c t⟫ ^ 2) (Ioc 0 T) :=
    ((continuousOn_sq T_nonneg c_continuous n).intervalIntegrable.const_mul _).1
  rw [lintegral_tsum fun n => (integrable n).aestronglyMeasurable.aemeasurable.ennreal_ofReal]
  refine lt_of_le_of_lt ?_ (ENNReal.ofReal_lt_top (r := M))
  rw [ENNReal.tsum_eq_iSup_sum]
  refine iSup_le fun s => ?_
  have each (n : Fin 3 → ℕ) : ∫⁻ t in Ioc 0 T,
      ENNReal.ofReal ((1 + modeRate a b n) * ⟪unitMode a b n, c t⟫ ^ 2) =
        ENNReal.ofReal (∫ t in 0..T, (1 + modeRate a b n) * ⟪unitMode a b n, c t⟫ ^ 2) := by
    rw [intervalIntegral.integral_of_le T_nonneg,
      ofReal_integral_eq_lintegral_ofReal (integrable n) (.of_forall fun t => term_nonneg n t)]
  simp only [each]
  rw [← ENNReal.ofReal_sum_of_nonneg fun n _ =>
    intervalIntegral.integral_nonneg T_nonneg fun t _ => term_nonneg n t]
  exact ENNReal.ofReal_le_ofReal (bound s)

/-- **Almost every time the signal has a gradient.** -/
theorem ae_hasGradient : ∀ᵐ t ∂volume.restrict (Ioc 0 T), HasGradient (c t) := by
  have integrable (n : Fin 3 → ℕ) : AEMeasurable (fun t => ENNReal.ofReal
      ((1 + modeRate a b n) * ⟪unitMode a b n, c t⟫ ^ 2)) (volume.restrict (Ioc 0 T)) :=
    ((continuousOn_sq T_nonneg c_continuous n).intervalIntegrable.const_mul
      _).1.aestronglyMeasurable.aemeasurable.ennreal_ofReal
  have finite := ae_lt_top' (AEMeasurable.tsum integrable) (lintegral_energy_lt ordered D_pos
    v_nonneg T_nonneg c_continuous g_integrable g_square modes).ne
  filter_upwards [finite] with t t_finite
  have := ENNReal.summable_toReal t_finite.ne
  refine this.congr fun n => ?_
  exact ENNReal.toReal_ofReal (mul_nonneg (add_nonneg zero_le_one (modeRate_nonneg n))
    (sq_nonneg _))

/-- **The signal with its gradient is square-integrable in time.** -/
theorem memLp_withGradient :
    MemLp (fun t => withGradient (c t)) 2 (volume.restrict (Ioc 0 T)) := by
  have has := ae_hasGradient ordered D_pos v_nonneg T_nonneg c_continuous g_integrable g_square
    modes
  have measurable : AEStronglyMeasurable (fun t => withGradient (c t))
      (volume.restrict (Ioc 0 T)) := by
    refine aestronglyMeasurable_of_tendsto_ae (atTop : Filter (Finset (Fin 3 → ℕ)))
      (f := fun s t => ∑ n ∈ s, ⟪unitMode a b n, c t⟫ • modePair a b n) (fun s => ?_) ?_
    · have each : ContinuousOn (fun t => ∑ n ∈ s, ⟪unitMode a b n, c t⟫ • modePair a b n)
          (Ioc 0 T) := by
        refine continuousOn_finsetSum _ fun n _ => ?_
        have part : ContinuousOn (fun t => ⟪unitMode a b n, c t⟫) (Ioc 0 T) :=
          continuousOn_const.inner (c_continuous.mono Ioc_subset_Icc_self)
        fun_prop
      exact each.aestronglyMeasurable measurableSet_Ioc
    · filter_upwards [has] with t t_has
      exact t_has.hasSum ordered
  refine (memLp_two_iff_integrable_sq_norm measurable).mpr
    ⟨(measurable.norm.aemeasurable.pow_const 2).aestronglyMeasurable, ?_⟩
  refine lt_of_le_of_lt (lintegral_mono_ae ?_) (lintegral_energy_lt ordered D_pos v_nonneg T_nonneg
    c_continuous g_integrable g_square modes)
  filter_upwards [has] with t t_has
  rw [Real.enorm_eq_ofReal (sq_nonneg _), ← (t_has.hasSum_sq ordered).tsum_eq]
  refine (ENNReal.ofReal_tsum_of_nonneg (fun n => ?_) t_has).le
  exact mul_nonneg (add_nonneg zero_le_one (modeRate_nonneg n)) (sq_nonneg _)

omit ordered D_pos v_nonneg T_nonneg c_continuous g_integrable g_square modes in
/-- The gradient of a pair is no larger than the pair. -/
private theorem norm_snd_le_norm (p : BoxPair a b) : ‖p.snd‖ ≤ ‖p‖ :=
  le_of_sq_le_sq (by rw [WithLp.prod_norm_sq_eq_of_L2]; nlinarith [sq_nonneg ‖p.fst‖])
    (norm_nonneg _)

/-- **A signal whose modes decay and are fed obeys the weak equation.** -/
theorem weak_of_modes : IsWeak a b D v T (fun t => withGradient (c t)) g := by
  intro φ smooth _
  have has := ae_hasGradient ordered D_pos v_nonneg T_nonneg c_continuous g_integrable g_square
    modes
  have square := memLp_withGradient ordered D_pos v_nonneg T_nonneg c_continuous g_integrable
    g_square modes
  have pair_integrable : IntervalIntegrable (fun t => withGradient (c t)) volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le T_nonneg).mpr (square.integrable one_le_two)
  set Φ := smoothPair a b φ smooth with Φ_def
  have Φ_mem : Φ ∈ sobolev a b := smoothPair_mem smooth
  let w (n : Fin 3 → ℕ) : ℝ := ⟪unitMode a b n, Φ.fst⟫
  let A (n : Fin 3 → ℕ) (t : ℝ) : ℝ := ⟪unitMode a b n, c t⟫
  let G (n : Fin 3 → ℕ) (t : ℝ) : ℝ := ⟪unitMode a b n, g t⟫
  let steep (s : Finset (Fin 3 → ℕ)) (t : ℝ) : BoxPair a b := ∑ n ∈ s, A n t • modePair a b n
  let rate (s : Finset (Fin 3 → ℕ)) (t : ℝ) : ℝ :=
    ∑ n ∈ s, w n * (-(lossRate a b D v n * A n t) + G n t)
  have law (n : Fin 3 → ℕ) := modes n
  -- the equation for finitely many modes
  have finite (s : Finset (Fin 3 → ℕ)) {t : ℝ} (t_mem : t ∈ Icc 0 T) :
      ∑ n ∈ s, w n * A n t = ∑ n ∈ s, w n * A n 0 + ∫ r in 0..t, rate s r := by
    rw [intervalIntegral.integral_finsetSum fun n _ =>
      ((law n).integrable_of_mem t_mem).const_mul (w n), ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [intervalIntegral.integral_const_mul, ← mul_add, ← (law n).eq t t_mem]
  have parts (h : BoxField a b) :
      HasSum (fun n => w n * ⟪unitMode a b n, h⟫) ⟪Φ.fst, h⟫ := by
    have := (boxBasis ordered).hasSum_inner_mul_inner Φ.fst h
    simp only [boxBasis_apply] at this
    exact this.congr_fun fun n => by simp only [w]; rw [real_inner_comm]
  have steep_eq (s : Finset (Fin 3 → ℕ)) (t : ℝ) :
      ⟪Φ.snd, (steep s t).snd⟫ = ∑ n ∈ s, w n * (modeRate a b n * A n t) := by
    have expand : (steep s t).snd = ∑ n ∈ s, A n t • (modePair a b n).snd :=
      map_sum (WithLp.sndL 2 ℝ _ _ : BoxPair a b →L[ℝ] _) _ _
    rw [expand, inner_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [inner_smul_right, real_inner_comm, inner_modePair_snd ordered n Φ_mem]
    simp only [w]
    ring
  have rate_eq (s : Finset (Fin 3 → ℕ)) (t : ℝ) : rate s t = -(D * ⟪Φ.snd, (steep s t).snd⟫) -
      v * ∑ n ∈ s, w n * A n t + ∑ n ∈ s, w n * G n t := by
    rw [steep_eq, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib,
      ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n _ => ?_
    unfold lossRate
    ring
  have rate_tendsto : ∀ᵐ t ∂volume.restrict (Ioc 0 T), Tendsto (fun s => rate s t) atTop
      (𝓝 (-(D * ⟪Φ.snd, (withGradient (c t)).snd⟫) - v * ⟪Φ.fst, c t⟫ + ⟪Φ.fst, g t⟫)) := by
    filter_upwards [has] with t t_has
    simp only [rate_eq]
    have slope : Tendsto (fun s => ⟪Φ.snd, (steep s t).snd⟫) atTop
        (𝓝 ⟪Φ.snd, (withGradient (c t)).snd⟫) :=
      ((continuous_const.inner (WithLp.continuous_snd _ _ _)).tendsto _).comp (t_has.hasSum ordered)
    exact (((slope.const_mul D).neg).sub ((parts (c t)).const_mul v)).add (parts (g t))
  -- one bound for all of them
  let bound (t : ℝ) : ℝ := D * (‖Φ.snd‖ * ‖withGradient (c t)‖) +
    v * ((‖Φ.fst‖ ^ 2 + ‖c t‖ ^ 2) / 2) + (‖Φ.fst‖ ^ 2 + ‖g t‖ ^ 2) / 2
  have bound_integrable : IntervalIntegrable bound volume 0 T :=
    (((pair_integrable.norm.const_mul _).const_mul D).add (((intervalIntegrable_const.add
      ((c_continuous.norm.pow 2).intervalIntegrable_of_Icc T_nonneg)).div_const 2).const_mul v)).add
        ((intervalIntegrable_const.add g_square).div_const 2)
  have rate_le : ∀ᵐ t ∂volume.restrict (Ioc 0 T), ∀ s, ‖rate s t‖ ≤ bound t := by
    filter_upwards [has] with t t_has s
    have part (h : BoxField a b) : |∑ n ∈ s, w n * ⟪unitMode a b n, h⟫| ≤
        (‖Φ.fst‖ ^ 2 + ‖h‖ ^ 2) / 2 :=
      (Finset.abs_sum_le_sum_abs _ _).trans (sum_abs_inner_mul_le ordered s Φ.fst h)
    have slope : |⟪Φ.snd, (steep s t).snd⟫| ≤ ‖Φ.snd‖ * ‖withGradient (c t)‖ := by
      refine (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
      refine (norm_snd_le_norm (steep s t)).trans ?_
      refine le_of_sq_le_sq ?_ (norm_nonneg _)
      rw [norm_sum_modePair_sq ordered]
      exact sum_le_hasSum s (fun n _ => mul_nonneg (add_nonneg zero_le_one (modeRate_nonneg n))
        (sq_nonneg _)) (t_has.hasSum_sq ordered)
    rw [rate_eq, Real.norm_eq_abs]
    refine (abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add ?_ ?_)) (part _))
    · rw [abs_neg, abs_mul, abs_of_pos D_pos]
      exact mul_le_mul_of_nonneg_left slope D_pos.le
    · rw [abs_mul, abs_of_nonneg v_nonneg]
      exact mul_le_mul_of_nonneg_left (part _) v_nonneg
  refine ⟨?_, fun t t_mem => ?_⟩
  · let slope : BoxPair a b →L[ℝ] ℝ := (innerSL ℝ Φ.snd).comp (WithLp.sndL 2 ℝ _ _)
    have steepness : IntervalIntegrable (fun t => ⟪Φ.snd, (withGradient (c t)).snd⟫) volume 0 T :=
      ⟨slope.integrable_comp (φ := fun t => withGradient (c t)) pair_integrable.1,
        slope.integrable_comp (φ := fun t => withGradient (c t)) pair_integrable.2⟩
    exact ((steepness.const_mul D).neg.sub ((intervalIntegrable_inner
      (c_continuous.intervalIntegrable_of_Icc T_nonneg) Φ.fst).const_mul v)).add
        (intervalIntegrable_inner g_integrable Φ.fst)
  · have inside : Ioc 0 t ⊆ Ioc 0 T := Ioc_subset_Ioc_right t_mem.2
    have limit : Tendsto (fun s => ∫ r in 0..t, rate s r) atTop (𝓝 (∫ r in 0..t,
        -(D * ⟪Φ.snd, (withGradient (c r)).snd⟫) - v * ⟪Φ.fst, c r⟫ + ⟪Φ.fst, g r⟫)) := by
      refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence bound
        (.of_forall fun s => ?_) (.of_forall fun s => ?_) (bound_integrable.mono_set
          (uIcc_subset_uIcc_left (by rwa [uIcc_of_le T_nonneg]))) ?_
      · rw [uIoc_of_le t_mem.1]
        exact (intervalIntegrable_sum s fun n _ =>
          ((law n).integrable_of_mem t_mem).const_mul (w n)).1.aestronglyMeasurable
      · rw [uIoc_of_le t_mem.1, ← ae_restrict_iff' measurableSet_Ioc]
        filter_upwards [ae_restrict_of_ae_restrict_of_subset inside rate_le] with r le
        exact le s
      · rw [uIoc_of_le t_mem.1, ← ae_restrict_iff' measurableSet_Ioc]
        exact ae_restrict_of_ae_restrict_of_subset inside rate_tendsto
    have left : Tendsto (fun s => ∑ n ∈ s, w n * A n t) atTop (𝓝 ⟪Φ.fst, c t⟫) := parts (c t)
    have start : Tendsto (fun s => ∑ n ∈ s, w n * A n 0) atTop (𝓝 ⟪Φ.fst, c 0⟫) := parts (c 0)
    exact tendsto_nhds_unique left ((start.add limit).congr fun s => (finite s t_mem).symm)

end Regular

end MicroSimulator
