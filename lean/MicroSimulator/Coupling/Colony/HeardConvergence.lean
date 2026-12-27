module

public import MicroSimulator.Coupling.Colony.HeardRun /- IsRun -/
public import MicroSimulator.Coupling.Corners.Burst /- sum_sq_sideVelocity_le -/
public import MicroSimulator.Coupling.Corners.Companion /- exists_companion -/
public import MicroSimulator.Transport.Scheme.Levels /- exists_releveled -/

/-!
# A colony, its flow, and its signals converge together

Cells stir the flow that carries them, and make and take up signals that the flow carries and that
they hear. In a device with corners, a run of all of these approaches the model,
`Hearing.converges`.

Four errors feed each other. That of the cells and that of the signals are known by amount. Each
solve has an error of which the next keeps a share. The companion of each signal, which is fed what
the signal of the model is, has an error in the mean square. The first two grow by the root of the
last, and the last by the square of the others. So they stay small together,
`exists_late_square_le`.

What holds of a step near the course is known only as long as the run stays near it. The bound of
all steps up to one says that the next begins near it.
-/

@[expose] public section

open MeasureTheory Set
open MicroSimulator.Lattice (Direction)
open MicroSimulator.FluidGrid

namespace MicroSimulator.Hearing

variable {J E C κ σ : Type*} [Fintype J] [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype C]
  [Fintype κ] [DecidableEq σ] {device : Device σ} {kernel : J → Kernel device} {T : ℝ}
  {cells : Stirring J E (C → κ → ℝ) device kernel T} {axis : σ → Fin 3}

/-- What a step adds to the errors that are known by amount, where `e` is no less than them. -/
private theorem amounts_step {e b b' E₁ E₁' a s ν Δt L K K₁ K₃ K₄ n h D r L₀ η : ℝ}
    (b_nonneg : 0 ≤ b) (E₁_nonneg : 0 ≤ E₁) (a_nonneg : 0 ≤ a) (s_nonneg : 0 ≤ s) (ν_nonneg : 0 ≤ ν)
    (Δt_nonneg : 0 ≤ Δt) (L_nonneg : 0 ≤ L) (K_nonneg : 0 ≤ K) (K₁_nonneg : 0 ≤ K₁)
    (K₃_nonneg : 0 ≤ K₃) (K₄_nonneg : 0 ≤ K₄) (n_nonneg : 0 ≤ n) (reads : r ≤ K * (a + b) + ν)
    (e_ge : b + E₁ ≤ e) (off : D ≤ K₃ * (e + s + ν)) (hears : h ≤ K₁ * (e + s + ν))
    (first : b' ≤ b + Δt * (L * (b + r + h) + ν))
    (second : E₁' ≤ E₁ + Δt * (n * (K₄ * (b + h + D + 3 * ν) + 2 * ν)))
    (rate_le : L * (2 + K + K₁) + 1 + n * (K₄ * (4 + K₁ + K₃) + 2) ≤ L₀)
    (small : (L * (2 + K + K₁) + 1 + n * (K₄ * (4 + K₁ + K₃) + 2)) * ν ≤ η) :
    b' + E₁' ≤ (1 + L₀ * Δt) * e + L₀ * Δt * (a + s) + Δt * η := by
  have e_nonneg : 0 ≤ e := by linarith
  set X := e + s + ν + a with X_eq
  have h₁ : r ≤ K * X + X := by
    have := mul_le_mul_of_nonneg_left (by linarith : a + b ≤ X) K_nonneg
    linarith
  have h₂ : h ≤ K₁ * X := hears.trans (mul_le_mul_of_nonneg_left (by linarith) K₁_nonneg)
  have h₃ : D ≤ K₃ * X := off.trans (mul_le_mul_of_nonneg_left (by linarith) K₃_nonneg)
  have h₄ := mul_le_mul_of_nonneg_left (by linarith : b + r + h ≤ (2 + K + K₁) * X) L_nonneg
  have h₅ := mul_le_mul_of_nonneg_left
    (by linarith : b + h + D + 3 * ν ≤ (4 + K₁ + K₃) * X) K₄_nonneg
  have h₆ := mul_le_mul_of_nonneg_left (by linarith : K₄ * (b + h + D + 3 * ν) + 2 * ν ≤
    (K₄ * (4 + K₁ + K₃) + 2) * X) n_nonneg
  set K₂ := L * (2 + K + K₁) + 1 + n * (K₄ * (4 + K₁ + K₃) + 2) with K₂_eq
  have h₇ : L * (b + r + h) + ν + n * (K₄ * (b + h + D + 3 * ν) + 2 * ν) ≤ K₂ * X := by
    rw [K₂_eq]
    linarith
  have h₈ : K₂ * X ≤ L₀ * (e + s + a) + η := by
    have := mul_le_mul_of_nonneg_right rate_le (by positivity : 0 ≤ e + s + a)
    rw [X_eq]
    linarith
  linarith [mul_le_mul_of_nonneg_left (h₇.trans h₈) Δt_nonneg]

/-- How near the cells and the signals have to be. -/
private theorem exists_near {r r' ε K K₁ K₃ : ℝ} (r_pos : 0 < r) (r'_pos : 0 < r') (ε_pos : 0 < ε)
    (K_nonneg : 0 ≤ K) (K₁_nonneg : 0 ≤ K₁) (K₃_nonneg : 0 ≤ K₃) :
    ∃ ε' > 0, ε' ≤ r' ∧ 3 * K₁ * ε' ≤ r ∧ ε' ≤ ε ∧ 3 * K₃ * ε' ≤ ε ∧ (2 * K + 1) * ε' ≤ ε ∧
      3 * K₁ * ε' ≤ ε := by
  let ε' : ℝ := min r' (min (r / (3 * K₁ + 1)) (ε / (3 * K₁ + 3 * K₃ + 2 * K + 2)))
  have ε'_pos : 0 < ε' := by positivity
  have hears := mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (min_le_left _ _) :
    ε' ≤ r / (3 * K₁ + 1)) (by positivity : 0 ≤ 3 * K₁ + 1)
  have small := mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (min_le_right _ _) :
    ε' ≤ ε / (3 * K₁ + 3 * K₃ + 2 * K + 2)) (by positivity : 0 ≤ 3 * K₁ + 3 * K₃ + 2 * K + 2)
  rw [mul_div_cancel₀ _ (by positivity)] at hears small
  have h₁ : 0 ≤ K₃ * ε' := by positivity
  have h₂ : 0 ≤ K * ε' := by positivity
  have h₃ : 0 ≤ K₁ * ε' := by positivity
  refine ⟨ε', ε'_pos, min_le_left _ _, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

/-- How small the errors of a run have to be. -/
private theorem exists_small {ε η K m : ℝ} (ε_pos : 0 < ε) (η_pos : 0 < η) (K_nonneg : 0 ≤ K)
    (m_nonneg : 0 ≤ m) :
    ∃ ν > 0, ν ≤ 1 ∧ ν ≤ ε ∧ ν ≤ η ∧ K * ν ≤ η ∧ (1 + 2 * m) * ν ≤ η := by
  let ν : ℝ := min (min 1 ε) (η / (K + 2 * m + 1))
  have ν_pos : 0 < ν := by positivity
  have small := mul_le_mul_of_nonneg_left (min_le_right _ _ : ν ≤ η / (K + 2 * m + 1))
    (by positivity : 0 ≤ K + 2 * m + 1)
  rw [mul_div_cancel₀ _ (by positivity)] at small
  have h₁ : 0 ≤ K * ν := by positivity
  have h₂ : 0 ≤ m * ν := by positivity
  refine ⟨ν, ν_pos, (min_le_left _ _).trans (min_le_left _ _),
    (min_le_left _ _).trans (min_le_right _ _), ?_, ?_, ?_⟩ <;> linarith

/-- The amount of a field that is small in the mean square. -/
private theorem integral_abs_le_of_sq {Ω : Set ℝ³} (finite : volume Ω ≠ ⊤) {f : ℝ³ → ℝ}
    (square : MemLp f 2 (volume.restrict Ω)) {ν : ℝ} (ν_pos : 0 < ν)
    (le : ∫ x in Ω, f x ^ 2 ≤ ν ^ 2 / (volume.real Ω + 1)) : ∫ x in Ω, |f x| ≤ ν := by
  have : IsFiniteMeasure (volume.restrict Ω) := ⟨by simpa using finite.lt_top⟩
  let a : ℝ := (volume.real Ω + 1) / (2 * ν)
  let b : ℝ := ν / (2 * (volume.real Ω + 1))
  have V_pos : 0 < volume.real Ω + 1 := by positivity
  have a_pos : 0 < a := by positivity
  have squares : IntegrableOn (fun x => a * f x ^ 2) Ω := square.integrable_sq.const_mul a
  have constant : IntegrableOn (fun _ : ℝ³ => b) Ω := integrableOn_const finite
  refine (integral_mono (square.integrable one_le_two).abs (squares.add constant)
    fun x => ?_).trans ?_
  · have same : a * f x ^ 2 + b - |f x| = a * (|f x| - ν / (volume.real Ω + 1)) ^ 2 := by
      simp only [a, b]
      rw [← sq_abs (f x)]
      field_simp
      ring
    have := mul_nonneg a_pos.le (sq_nonneg (|f x| - ν / (volume.real Ω + 1)))
    simp only [Pi.add_apply]
    linarith
  · simp only [Pi.add_apply]
    rw [integral_add squares constant, integral_const_mul, setIntegral_const, smul_eq_mul]
    have one := mul_le_mul_of_nonneg_left le a_pos.le
    have two : a * (ν ^ 2 / (volume.real Ω + 1)) = ν / 2 := by
      simp only [a]
      field_simp
    have three : volume.real Ω * b ≤ ν / 2 := by
      have : (volume.real Ω + 1) * b = ν / 2 := by
        simp only [b]
        field_simp
      have : 0 < b := by positivity
      linarith
    linarith

/-- What drives a signal over a short time is near what drives it when that begins. -/
private theorem steady_mean (hearing : Hearing cells)
    (alone : device.reservoirs = .none device.port) (bounded : Bornology.IsBounded device.Ω)
    {ω t t' : ℝ} (t_mem : t ∈ Icc 0 T) (t'_mem : t' ∈ Icc 0 T) (lt : t < t') (k : κ)
    (steady : ∀ s ∈ Icc t t',
      ∫ x in device.Ω, |(hearing.drive k s).fst x - (hearing.drive k t).fst x| ≤ ω) :
    ∫ x in device.Ω, |(hearing.drive k t).fst x -
      (⨍ s in t..t', hearing.drive k s).fst x| ≤ ω := by
  have := device.isFiniteMeasure_volume bounded
  have amount (F G : device.SoluteField) : ∫ x in device.Ω, |F.fst x - G.fst x| =
      ‖toAmount device.volume (F.fst - G.fst)‖ := by
    change _ = ‖(memLp_one _).toLp _‖
    rw [norm_toLp_one]
    refine Eq.trans ?_ (congrArg (fun μ : Measure ℝ³ =>
      ∫ x, |(F.fst - G.fst : Lp ℝ 2 device.volume) x| ∂μ) (device.volume_eq_of_alone alone)).symm
    refine integral_congr_ae ?_
    filter_upwards [ae_mono (device.volume_eq_of_alone alone).ge
      (Lp.coeFn_sub F.fst G.fst)] with x same
    rw [same, Pi.sub_apply]
  have within : Icc t t' ⊆ Icc 0 T := Icc_subset_Icc t_mem.1 t'_mem.2
  have drives : IntegrableOn (hearing.drive k) (Icc t t') := by
    have finite : IsFiniteMeasure (volume.restrict (Icc (0 : ℝ) T)) := ⟨by simp⟩
    exact ((hearing.driven k).drive_square.integrable one_le_two).mono_measure
      (Measure.restrict_mono within le_rfl)
  let A : device.SoluteField →L[ℝ] AmountField device.volume :=
    (toAmount device.volume).comp device.fieldValue
  let near : Set device.SoluteField := A ⁻¹' Metric.closedBall (A (hearing.drive k t)) ω
  have mean : (⨍ s in t..t', hearing.drive k s) ∈ near := by
    rw [uIoc_of_le lt.le]
    refine Convex.set_average_mem ((convex_closedBall _ _).is_linear_preimage
      A.toLinearMap.isLinear) (Metric.isClosed_closedBall.preimage A.continuous) (by simpa using lt)
      (by simp) ?_ (drives.mono_set Ioc_subset_Icc_self)
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s s_mem
    have := steady s ⟨s_mem.1.le, s_mem.2⟩
    rw [amount, map_sub] at this
    exact mem_closedBall_iff_norm.mpr this
  rw [amount, map_sub, norm_sub_rev]
  exact mem_closedBall_iff_norm.mp mean

/-- What a step adds to the errors in the mean square of all signals together. -/
private theorem squares_sum_le {S S' C ω w : κ → ℝ} {Δt K R a b e d ν η : ℝ}
    (S_nonneg : ∀ k, 0 ≤ S k)
    (C_nonneg : ∀ k, 0 ≤ C k) (ω_nonneg : ∀ k, 0 ≤ ω k) (Δt_nonneg : 0 ≤ Δt) (K_nonneg : 0 ≤ K)
    (η_nonneg : 0 ≤ η) (b_nonneg : 0 ≤ b) (b_le : b ≤ e) (d_nonneg : 0 ≤ d)
    (d_le : d ≤ ν) (ν_le : ν ≤ 1) (ν_le_η : ν ≤ η) {L : ℝ} (L_ge : ∑ k, C k * (1 + K) ≤ L)
    (L_ge' : 2 * (R ^ 2 + 1) ≤ L)
    (step : ∀ k, S' k ≤ (1 + C k * Δt) * S k + C k * Δt * (K * a ^ 2) + ω k * (d + R * b) ^ 2 +
      w k) :
    ∑ k, S' k ≤ (1 + L * Δt) * ∑ k, S k + L * Δt * (a ^ 2 + η) +
      L * (∑ k, ω k) * (e ^ 2 + η) + ∑ k, w k := by
  have total := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => step k
  simp only [Finset.sum_add_distrib, ← Finset.sum_mul] at total
  have sum_C : 0 ≤ ∑ k, C k := Finset.sum_nonneg fun k _ => C_nonneg k
  have sum_ω : 0 ≤ ∑ k, ω k := Finset.sum_nonneg fun k _ => ω_nonneg k
  rw [← Finset.sum_mul] at L_ge
  have C_le : ∑ k, C k ≤ L := by linarith [mul_nonneg sum_C K_nonneg]
  have CK_le : (∑ k, C k) * K ≤ L := by linarith
  have L_nonneg : 0 ≤ L := sum_C.trans C_le
  have first : ∑ k, (1 + C k * Δt) * S k ≤ (1 + L * Δt) * ∑ k, S k := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right ?_ (S_nonneg k)
    have := mul_le_mul_of_nonneg_right ((Finset.single_le_sum (fun k _ => C_nonneg k)
      (Finset.mem_univ k)).trans C_le) Δt_nonneg
    linarith
  have second : (∑ k, C k) * Δt * (K * a ^ 2) ≤ L * Δt * (a ^ 2 + η) := by
    have one := mul_le_mul_of_nonneg_right CK_le (by positivity : 0 ≤ Δt * a ^ 2)
    have two : 0 ≤ L * Δt * η := by positivity
    linarith
  have square : (d + R * b) ^ 2 ≤ L * (e ^ 2 + η) := by
    have d_sq : d ^ 2 ≤ η := by nlinarith
    have b_sq : b ^ 2 ≤ e ^ 2 := pow_le_pow_left₀ b_nonneg b_le 2
    have one := mul_le_mul_of_nonneg_left b_sq (sq_nonneg R)
    have two := mul_le_mul_of_nonneg_right L_ge' (by positivity : 0 ≤ e ^ 2 + η)
    have three : 0 ≤ R ^ 2 * η := by positivity
    linarith [sq_nonneg (d - R * b), sq_nonneg e]
  have third := mul_le_mul_of_nonneg_left square sum_ω
  linarith

/-- Finitely many positive numbers have a positive one below them. -/
private theorem exists_least {ι : Type*} [Finite ι] {f : ι → ℝ} (pos : ∀ i, 0 < f i) :
    ∃ a > 0, ∀ i, a ≤ f i := by
  rcases isEmpty_or_nonempty ι with none | some
  · exact ⟨1, one_pos, isEmptyElim⟩
  · obtain ⟨i, le⟩ := Finite.exists_min f
    exact ⟨f i, pos i, le⟩

omit [DecidableEq σ] in
/-- A continuous field is integrable in the device. -/
private theorem integrable_of_continuous (bounded : Bornology.IsBounded device.Ω) {φ : ℝ³ → ℝ}
    (continuous : Continuous φ) : IntegrableOn φ device.Ω :=
  (continuous.continuousOn.integrableOn_compact bounded.isCompact_closure).mono_set subset_closure

/-- What is near the means of a signal is near those of a field near it. -/
private theorem start_le (hearing : Hearing cells) (alone : device.reservoirs = .none device.port)
    (bounded : Bornology.IsBounded device.Ω) {g : FluidGrid ℝ} {o : ℝ³} (h_pos : ∀ a, 0 < g.h a)
    (inside : ∀ t, g.fluid t → g.tile o t ⊆ device.Ω) {φ : ℝ³ → ℝ} (continuous : Continuous φ)
    {t ν : ℝ} {k : κ} (near : ∫ x in device.Ω, |φ x - (hearing.p k t).fst x| ≤ ν)
    (y : g.FluidSite → ℝ) : (∏ a, g.h a) * ∑ i, |y i - g.siteMean o φ i| ≤
      (∏ a, g.h a) * ∑ i, |y i - g.siteMean o (hearing.p k t).fst i| + ν := by
  have p_int := hearing.integrable_p alone bounded t k
  have φ_int := integrable_of_continuous bounded continuous
  have means := sum_abs_siteMean_sub_le h_pos (φ_int.mono_set (filled_subset (o := o) inside))
    (p_int.mono_set (filled_subset inside))
  have part : ∫ x in g.filled o, |φ x - (hearing.p k t).fst x| ≤ ν :=
    (integral_mono_measure (Measure.restrict_mono (filled_subset inside) le_rfl)
      (.of_forall fun _ => abs_nonneg _) (φ_int.sub p_int).abs).trans near
  have each := mul_le_mul_of_nonneg_left (Finset.sum_le_sum
    fun (i : g.FluidSite) (_ : i ∈ Finset.univ) => abs_sub_le (y i)
      (g.siteMean o (hearing.p k t).fst i) (g.siteMean o φ i))
    (Finset.prod_nonneg fun a _ => (h_pos a).le : 0 ≤ ∏ a, g.h a)
  rw [Finset.sum_add_distrib, mul_add] at each
  simp only [abs_sub_comm (g.siteMean o (hearing.p k t).fst _)] at each
  linarith

/-- A field near a signal is near what the signal was a moment before. -/
private theorem shifted_le (hearing : Hearing cells) (alone : device.reservoirs = .none device.port)
    (bounded : Bornology.IsBounded device.Ω) {g : FluidGrid ℝ} {o : ℝ³}
    (inside : ∀ t, g.fluid t → g.tile o t ⊆ device.Ω) {φ : ℝ³ → ℝ} (continuous : Continuous φ)
    {t t' ν : ℝ} {k : κ} (near : ∫ x in device.Ω, |φ x - (hearing.p k t').fst x| ≤ ν)
    (steady : ∫ x in device.Ω, |(hearing.p k t').fst x - (hearing.p k t).fst x| ≤ ν) :
    ∫ x in g.filled o, |φ x - (hearing.p k t).fst x| ≤ 2 * ν := by
  have p_int := hearing.integrable_p alone bounded t k
  have p_int' := hearing.integrable_p alone bounded t' k
  have φ_int := integrable_of_continuous bounded continuous
  have one : IntegrableOn (fun x => |φ x - (hearing.p k t').fst x|) device.Ω :=
    (φ_int.sub p_int').abs
  have two : IntegrableOn (fun x => |(hearing.p k t').fst x - (hearing.p k t).fst x|) device.Ω :=
    (p_int'.sub p_int).abs
  refine (integral_mono_measure (Measure.restrict_mono (filled_subset inside) le_rfl)
    (.of_forall fun _ => abs_nonneg _) (φ_int.sub p_int).abs).trans
      ((integral_mono (φ_int.sub p_int).abs (one.add two) fun x => abs_sub_le _ _ _).trans ?_)
  simp only [Pi.add_apply]
  rw [integral_add one two]
  linarith

/-- How far all signals together are off by amount, where `e` is no less than the amounts `E₁`. -/
private theorem sum_off_le {O E₁ S : κ → ℝ} {v ν e x : ℝ} (S_nonneg : ∀ k, 0 ≤ S k)
    (E₁_le : ∑ k, E₁ k ≤ e) (e_nonneg : 0 ≤ e) (v_nonneg : 0 ≤ v) (ν_nonneg : 0 ≤ ν)
    (x_nonneg : 0 ≤ x) (off : ∀ k, O k ≤ E₁ k + v * √(S k) + 5 * ν + x * e) :
    ∑ k, O k ≤ (1 + Fintype.card κ * v + 5 * Fintype.card κ + Fintype.card κ * x) *
      (e + √(∑ k, S k) + ν) := by
  have each (k : κ) : O k ≤ E₁ k + (v * √(∑ k, S k) + 5 * ν + x * e) := by
    have := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
      (Finset.single_le_sum (fun k _ => S_nonneg k) (Finset.mem_univ k))) v_nonneg
    linarith [off k]
  refine (Finset.sum_le_sum fun k _ => each k).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have root := Real.sqrt_nonneg (∑ k, S k)
  have h₁ : 0 ≤ (Fintype.card κ * v + 5 * Fintype.card κ) * e := by positivity
  have h₂ : 0 ≤ (1 + 5 * Fintype.card κ + Fintype.card κ * x) * √(∑ k, S k) := by positivity
  have h₃ : 0 ≤ (1 + Fintype.card κ * v + Fintype.card κ * x) * ν := by positivity
  linarith

omit [DecidableEq σ] in
/-- What the levels of a run add to a signal, by amount. -/
private theorem amount_relevelled_le {g : FluidGrid ℝ} {o : ℝ³} (h_pos : ∀ a, 0 < g.h a)
    (bounded : Bornology.IsBounded device.Ω) (inside : ∀ t, g.fluid t → g.tile o t ⊆ device.Ω)
    {δ : ℝ} (δ_nonneg : 0 ≤ δ) {y y' : g.FluidSite → ℝ} (near : ∀ i, |y i - y' i| ≤ δ) :
    (∏ a, g.h a) * ∑ i, |y i - y' i| ≤ δ * volume.real device.Ω := by
  have V_nonneg : 0 ≤ ∏ a, g.h a := Finset.prod_nonneg fun a _ => (h_pos a).le
  have sums := Finset.sum_le_card_nsmul Finset.univ _ _ fun i _ => near i
  rw [nsmul_eq_mul, Finset.card_univ] at sums
  have := mul_le_mul_of_nonneg_left sums V_nonneg
  have := mul_le_mul_of_nonneg_right (card_mul_le (o := o) h_pos bounded inside) δ_nonneg
  linarith

/-- How far what is heard is off. -/
private theorem hear_le {x O b X R M V d K : ℝ} (R_nonneg : 0 ≤ R) (M_nonneg : 0 ≤ M)
    (V_nonneg : 0 ≤ V) (off : O ≤ K * X) (own : b + d ≤ X) (b_nonneg : 0 ≤ b) (d_nonneg : 0 ≤ d)
    (le : x ≤ (R + 1) * O + (R * b + d) * M * V + R * M * d) :
    x ≤ ((R + 1) * K + (R + 1) * M * V + R * M) * X := by
  have h₁ := mul_le_mul_of_nonneg_left off (by positivity : 0 ≤ R + 1)
  have h₂ : (R * b + d) * M * V ≤ (R + 1) * M * V * X := by
    have : R * b + d ≤ (R + 1) * X := by
      linarith [mul_le_mul_of_nonneg_left (by linarith : b ≤ X) R_nonneg]
    have := mul_le_mul_of_nonneg_right this (mul_nonneg M_nonneg V_nonneg)
    linarith
  have h₃ := mul_le_mul_of_nonneg_left (by linarith : d ≤ X) (mul_nonneg R_nonneg M_nonneg)
  linarith

/-- **A colony, the flow that it stirs, and the signals that it makes and hears converge together**,
in a device that suits the flow, which may have corners, and between events. There is a share
`q < 1`, and for every `ε` a `d`, such that a run with a spacing, a step, and errors of at most `d`
is near the model at every step. Its cells are within `ε` of those of the model, and so are its
signals by amount and what the cells hear of them. What the cells read of the flow is as near but
for a part that comes from what the first solve was fed, and that falls by the factor `q` with every
solve. None of these readings is greater than `R₀`, and of greater ones nothing is asked. The levels
at the ports are right in every step. The velocities on the sides have a mean square of at most
`Y`. -/
theorem converges [CompleteSpace E] (hearing : Hearing cells)
    (suits : cells.grip.Suits device axis) (tight : device.IsTight)
    (alone : device.reservoirs = .none device.port)
    (allowed : ∀ level, (device.solutes level).Nonempty)
    (bounded : Bornology.IsBounded device.Ω) (few : {i | (device.port i).Nonempty}.Finite)
    (closed : ∀ i, IsCompact (device.port i))
    (apart : ∀ i k, i ≠ k → Disjoint (device.port i) (device.port k))
    (lies : device.LiesAcross axis) (T_pos : 0 < T) {H G α D₁ : ℝ} (H_pos : 0 < H)
    (α_pos : 0 < α) :
    ∃ q ≥ 0, q < 1 ∧ ∃ B ≥ 0, ∃ R₀, ∀ ε > 0, ∃ Y ≥ 0, ∃ d₀ > 0, ∀ {g : FluidGrid ℝ} {o : ℝ³}
      {held : ℕ → g.shape.Face → ℝ} {p : ℕ → J → g.FluidSite → ℝ}
      {behind : g.FluidSite → Direction → Behind g.FluidSite σ} {d Δt : ℝ} {N : ℕ}
      {fed : ℕ → J → ℝ³} {U : ℕ → g.shape.Face → ℝ} {Q : ℕ → g.shape.Sites → ℝ} {Z : ℕ → E}
      {hear : ℕ → C → κ → ℝ} {w : ℕ → C → g.FluidSite → ℝ} {m lam c : ℕ → κ → g.FluidSite → ℝ}
      {grid : ℕ → κ → TransportGrid g.FluidSite} {D : ℕ → κ → g.FluidSite → Direction → ℝ}
      {ℓ : ℕ → κ → σ → ℝ},
        d ≤ d₀ → cells.IsRun axis g o held p H G R₀ d Δt N fed U Q Z hear →
          hearing.IsRun g o behind α D₁ d 0 Δt N U Z hear w m lam c grid D ℓ → ∀ n ≤ N,
            ‖Z n - cells.z (n * Δt)‖ ≤ ε ∧
              (n < N →
                ‖(fun c => g.siteRead (p n c) (U n)) - cells.seen (n * Δt)‖ ≤ ε + B * q ^ n) ∧
                (∀ k, (∏ a, g.h a) * ∑ i,
                  |c n k i - g.siteMean o (hearing.p k (n * Δt)).fst i| ≤ ε) ∧
                  ‖hear n - cells.heard (n * Δt)‖ ≤ ε ∧
                  (n < N → (∏ a, g.h a) * ∑ i, ∑ s, g.sideVelocity (U n) i s ^ 2 ≤ Y) := by
  have T_nonneg := T_pos.le
  have finite : volume device.Ω ≠ ⊤ := bounded.measure_lt_top.ne
  obtain ⟨S₀, S₀_le⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (Stirring.continuousOn_seen (cells := cells) bounded T_nonneg)
  obtain ⟨q, q_nonneg, q_lt, K, K_nonneg, A, A_nonneg, r', r'_pos, r'_le, errors⟩ :=
    cells.exists_solve_errors suits bounded few closed apart lies T_nonneg (G := G) H_pos
  choose C₀ C₀_nonneg Θ Θ_nonneg companions using fun k =>
    (hearing.driven k).exists_companion (axis := axis) (D₁ := D₁) tight alone allowed bounded few
      closed T_pos α_pos
  obtain ⟨K₄, K₄_nonneg, made⟩ := hearing.exists_made_sub_le alone bounded
  have L_nonneg := cells.L_nonneg
  have R_nonneg := hearing.rate_nonneg
  have M_nonneg := hearing.most_nonneg
  have r_pos := cells.r_pos
  set R := hearing.rate with R_eq
  set V := volume.real device.Ω with V_eq
  let m₀ : ℝ := Fintype.card κ
  have m₀_nonneg : 0 ≤ m₀ := Nat.cast_nonneg _
  let X : ℝ := Real.exp (2 * T)
  have X_pos : 0 < X := Real.exp_pos _
  let K₃ : ℝ := 1 + m₀ * √V + 5 * m₀ + m₀ * (R * X * V)
  let K₁ : ℝ := (R + 1) * K₃ + (R + 1) * hearing.most * V + R * hearing.most
  have K₃_nonneg : 0 ≤ K₃ := by positivity
  have K₁_nonneg : 0 ≤ K₁ := by positivity
  let K₂ : ℝ := cells.L * (2 + K + K₁) + 1 + m₀ * (K₄ * (4 + K₁ + K₃) + 2)
  have K₂_ge : 1 ≤ K₂ := by
    have : 0 ≤ cells.L * (2 + K + K₁) + m₀ * (K₄ * (4 + K₁ + K₃) + 2) := by positivity
    simp only [K₂]
    linarith
  have K₂_nonneg : 0 ≤ K₂ := one_pos.le.trans K₂_ge
  have sum_nonneg : 0 ≤ ∑ k, C₀ k * (1 + K) :=
    Finset.sum_nonneg fun k _ => mul_nonneg (C₀_nonneg k) (by positivity)
  let L₀ : ℝ := K₂ + ∑ k, C₀ k * (1 + K) + 2 * (R ^ 2 + 1)
  have squares_nonneg : 0 ≤ 2 * (R ^ 2 + 1) := by positivity
  have L₀_ge : K₂ ≤ L₀ ∧ ∑ k, C₀ k * (1 + K) ≤ L₀ ∧ 2 * (R ^ 2 + 1) ≤ L₀ := by
    refine ⟨?_, ?_, ?_⟩ <;> simp only [L₀] <;> linarith
  obtain ⟨q', q'_nonneg, q'_lt, late⟩ := exists_late_square_le (L := L₀) (Θ := ∑ k, Θ k)
    (K₂_nonneg.trans L₀_ge.1) (by positivity : 0 ≤ K * (1 + K₁)) q_nonneg q_lt T_nonneg A_nonneg
  refine ⟨q', q'_nonneg, q'_lt, K * A, by positivity, S₀ + 1 + K * (A + 2 * r'),
    fun ε ε_pos => ?_⟩
  -- how small the errors have to be
  obtain ⟨ε', ε'_pos, ε'_le_r', ε'_hears, parts⟩ :=
    exists_near r'_pos r'_pos ε_pos K_nonneg K₁_nonneg K₃_nonneg
  obtain ⟨η, η_pos, late⟩ := late ε' ε'_pos
  obtain ⟨ν, ν_pos, ν_le_one, ν_le_ε', ν_parts⟩ := exists_small ε'_pos η_pos
    (by positivity : 0 ≤ K₂ + K * K₁) m₀_nonneg
  let η' : ℝ := min (η / (m₀ + 1)) (ν ^ 2 / (V + 1))
  have η'_pos : 0 < η' := by positivity
  choose e₁ e₁_pos companions using fun k => companions k η' η'_pos
  obtain ⟨e₀, e₀_pos, e₀_le⟩ := exists_least e₁_pos
  obtain ⟨d₁, d₁_pos, Φ, family, errors⟩ := errors (min ν e₀) (by positivity)
  choose φ φ_continuous φ_le φ_near d₂ d₂_pos companions using fun k => companions k family
  obtain ⟨d₃, d₃_pos, d₃_le⟩ := exists_least d₂_pos
  obtain ⟨δ₁, δ₁_pos, step⟩ := cells.exists_step_le (axis := axis) bounded T_nonneg ν_pos
  obtain ⟨δ₂, δ₂_pos, steady⟩ := hearing.exists_drive_steady alone bounded T_nonneg ν_pos
  choose δ₃ δ₃_pos back using fun k => exists_spread_siteMean_le (F := fun t => (hearing.p k t).fst)
    bounded (isCompact_Icc (a := 0) (b := T)) (fun t _ => hearing.integrable_p alone bounded t k)
      (fun t t_mem ω ω_pos => by
        obtain ⟨δ, δ_pos, steady⟩ := hearing.exists_drive_steady alone bounded T_nonneg ω_pos
        filter_upwards [self_mem_nhdsWithin,
          mem_nhdsWithin_of_mem_nhds (Metric.closedBall_mem_nhds t δ_pos)] with t' t'_mem close
        exact (steady t t_mem t' t'_mem (Metric.mem_closedBall.mp close) k).1) ν_pos
  obtain ⟨δ₄, δ₄_pos, δ₄_le⟩ := exists_least δ₃_pos
  let δ₅ : ℝ := min (1 / 2) (ν / (X * (V + 1)))
  have δ₅_pos : 0 < δ₅ := by positivity
  obtain ⟨A₀, A₀_nonneg, Φ_le⟩ := family.bounded
  refine ⟨4 * (K * (A + ε') ^ 2) + 12 * A₀ ^ 2 * V, by positivity,
    min (min (min ν d₁) (min (min d₃ δ₁) (min δ₂ δ₄))) δ₅, by positivity, fun {g o held p
    behind d Δt N fed U Q Z hear w m lam c grid D ℓ} d_le run sound => ?_⟩
  have ⟨d_le, d_le_δ₅⟩ := le_min_iff.mp d_le
  have below := le_min_iff.mp d_le
  have ⟨d_le_ν, d_le_d₁⟩ := le_min_iff.mp below.1
  have ⟨left, right⟩ := le_min_iff.mp below.2
  have ⟨d_le_d₃, d_le_δ₁⟩ := le_min_iff.mp left
  have ⟨d_le_δ₂, d_le_δ₄⟩ := le_min_iff.mp right
  have Δt_pos := run.Δt_pos
  have Δt_le := run.Δt_le
  have d_nonneg : 0 ≤ d := Δt_pos.le.trans Δt_le
  have d_le_one := d_le_ν.trans ν_le_one
  have h_pos := run.h_pos
  have inside : ∀ t, g.fluid t → g.tile o t ⊆ device.Ω := by
    obtain ⟨_, laid, _⟩ := run.laid 0 (Nat.zero_le _)
    exact laid.inside
  have time {n : ℕ} (n_le : n ≤ N) : (n : ℝ) * Δt ∈ Icc 0 T :=
    ⟨by positivity, (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr n_le) Δt_pos.le).trans run.ends⟩
  have later (n : ℕ) : (n : ℝ) * Δt < (n + 1 : ℕ) * Δt := by
    push_cast
    linarith
  have fields (k : κ) {t : ℝ} (t_mem : t ∈ Icc 0 T) :
      ∫ x in device.Ω, |φ k t x - (hearing.p k t).fst x| ≤ ν := by
    have := device.isFiniteMeasure_volume bounded
    have finite_volume : IsFiniteMeasure (volume.restrict device.Ω) :=
      ⟨by simpa using finite.lt_top⟩
    refine integral_abs_le_of_sq finite (MemLp.sub (.of_bound
      (φ_continuous k t).aestronglyMeasurable (C₀ k) (.of_forall (φ_le k t t_mem))) ?_) ν_pos
        ((φ_near k t t_mem).trans (min_le_right _ _))
    exact (Lp.memLp _).mono_measure (device.volume_eq_of_alone alone).ge
  obtain ⟨a, a_nonneg, a_zero, reads, velocities, forgets⟩ := errors d_le_d₁ run
  set b : ℕ → ℝ := fun n => ‖Z n - cells.z (n * Δt)‖ with b_eq
  have b_nonneg (n : ℕ) : 0 ≤ b n := norm_nonneg _
  have most_nonneg (n : ℕ) : 0 ≤ partialSups b n := (b_nonneg n).trans (le_partialSups b n)
  -- what holds of the steps up to one, as long as all before it are near
  have core : ∀ N' ≤ N, (∀ n < N', b n ≤ ε' ∧ a n ≤ q' ^ n * A + ε') →
      ∀ n ≤ N', b n ≤ ε' ∧ a n ≤ q' ^ n * A + ε' ∧
        (∀ k, IsRun.offBy hearing g o (n * Δt) k (c n k) ≤ 3 * K₃ * ε') ∧
          ‖hear n - cells.heard (n * Δt)‖ ≤ 3 * K₁ * ε' := by
    intro N' N'_le before
    have near (n : ℕ) (n_lt : n < N') : b n ≤ ε' := (before n n_lt).1
    have reads_le {n : ℕ} (n_lt : n < N') :
        ‖fun c => g.siteRead (p n c) (U n)‖ ≤ S₀ + 1 + K * (A + 2 * r') := by
      have n_le := n_lt.le.trans N'_le
      have off := reads n (n_lt.trans_le N'_le) ((near n n_lt).trans ε'_le_r')
      have share : q' ^ n * A ≤ A :=
        mul_le_of_le_one_left A_nonneg (pow_le_one₀ q'_nonneg q'_lt.le)
      have sum := mul_le_mul_of_nonneg_left (by
        linarith [(before n n_lt).1, (before n n_lt).2] : a n + b n ≤ A + 2 * r') K_nonneg
      have small : min ν e₀ ≤ 1 := (min_le_left _ _).trans ν_le_one
      change _ ≤ K * (a n + b n) + _ at off
      linarith [norm_le_norm_sub_add (fun c => g.siteRead (p n c) (U n)) (cells.seen (n * Δt)),
        S₀_le _ (time n_le)]
    have near' {n : ℕ} (n_lt : n < N') : b n ≤ cells.r := (near n n_lt).trans (ε'_le_r'.trans r'_le)
    have ends : (N' : ℝ) * Δt ≤ T := (time N'_le).2
    obtain ⟨P', laid, -⟩ := run.laid 0 (Nat.zero_le _)
    choose C' ω v C'_zero ω_nonneg v_nonneg ω_sum v_sum companion using fun k =>
      companions k (Δt := Δt) (N := N') (grid := fun n => grid n k) (D := fun n => D n k) (U := U)
        (lam := fun n => lam n k) (γ := fun n => d + R * b n) (Y := fun n => K * a n ^ 2) h_pos
        (run.h_le.trans (d_le_d₃.trans (d₃_le k))) laid sound.backs Δt_pos
        (Δt_le.trans (d_le_d₃.trans (d₃_le k))) ends
        (fun n n_lt => sound.carries_near h_pos inside (n_lt.trans_le N'_le)
          (time (n_lt.le.trans N'_le)) (near' n_lt) k)
        (fun n n_lt => by
          obtain ⟨ψ, ψ_mem, test, test_near, pace⟩ := velocities n (n_lt.trans_le N'_le)
            ((near n n_lt).trans ε'_le_r')
          have inside : ∀ᵐ x ∂device.volume, x ∈ device.Ω := by
            rw [device.volume_eq_of_alone alone]
            exact ae_restrict_mem device.open_Ω.measurableSet
          rw [Device.inFluid_eq_self (inside.mono fun x x_mem outside =>
            absurd x_mem outside)] at test_near
          exact ⟨ψ, ψ_mem, test, test_near.trans ((min_le_right _ _).trans (e₀_le k)), pace⟩)
    -- the companions at the levels of the run
    choose C'' C''_zero relevelled off_levels using fun k => IsLaid.exists_releveled (c := C' k)
      (f := fun n i => g.siteMean o (⨍ t in (n * Δt)..((n + 1 : ℕ) * Δt), hearing.drive k t).fst i +
        lam n k i * g.siteMean o (φ k ((n + 1 : ℕ) * Δt)) i) (ℓ' := fun n => ℓ n k)
      Δt_pos.le (Δt_le.trans (d_le_δ₅.trans (min_le_left _ _))) ends
      (fun n n_lt => (sound.carries n (n_lt.trans_le N'_le) (near' n_lt) k).laid)
      (fun n n_lt => (sound.carries n (n_lt.trans_le N'_le) (near' n_lt) k).lam_nonneg)
      (fun n n_lt => (sound.carries n (n_lt.trans_le N'_le) (near' n_lt) k).conserves)
      (δ := fun n => d + R * partialSups b n)
      (fun n n_lt p => (sound.levels n (n_lt.trans_le N'_le) (near' n_lt) k p).trans
        ((congrArg _ (ite_self _)).trans (add_zero _) |>.trans_le (add_le_add_right
          (mul_le_mul_of_nonneg_left (le_partialSups b n) R_nonneg) _)))
      (fun n n' le => add_le_add_right (mul_le_mul_of_nonneg_left ((partialSups b).monotone le)
        R_nonneg) _) (add_nonneg d_nonneg (mul_nonneg R_nonneg (most_nonneg 0)))
      fun n n_lt => (companion k n n_lt).1
    have relevelled_near {n : ℕ} (n_le : n ≤ N') (k : κ) :
        (∏ a, g.h a) * ∑ i, |C'' k n i - C' k n i| ≤ ν + R * X * V * partialSups b n := by
      have apart := amount_relevelled_le h_pos bounded inside (mul_nonneg (add_nonneg d_nonneg
        (mul_nonneg R_nonneg (most_nonneg n))) X_pos.le) (off_levels k n n_le)
      have small := d_le_δ₅.trans (min_le_right _ _)
      rw [le_div_iff₀ (by positivity)] at small
      have := mul_nonneg d_nonneg X_pos.le
      linarith
    have cell_nonneg : 0 ≤ ∏ a, g.h a := Finset.prod_nonneg fun a _ => (h_pos a).le
    let E₁ (n : ℕ) (k : κ) : ℝ := (∏ a, g.h a) * ∑ i, |c n k i - C'' k n i|
    let S (n : ℕ) (k : κ) : ℝ :=
      (∏ a, g.h a) * ∑ i, (C' k n i - g.siteMean o (φ k (n * Δt)) i) ^ 2
    have E₁_nonneg (n : ℕ) (k : κ) : 0 ≤ E₁ n k :=
      mul_nonneg cell_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _)
    have S_nonneg (n : ℕ) (k : κ) : 0 ≤ S n k :=
      mul_nonneg cell_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have E_sum (n : ℕ) : 0 ≤ ∑ k, E₁ n k := Finset.sum_nonneg fun k _ => E₁_nonneg n k
    have S_sum (n : ℕ) : 0 ≤ ∑ k, S n k := Finset.sum_nonneg fun k _ => S_nonneg n k
    let e : ℕ → ℝ := partialSups fun n => b n + ∑ k, E₁ n k
    have e_ge (n : ℕ) : b n + ∑ k, E₁ n k ≤ e n :=
      le_partialSups (fun n => b n + ∑ k, E₁ n k) n
    have e_nonneg (n : ℕ) : 0 ≤ e n := (add_nonneg (b_nonneg n) (E_sum n)).trans (e_ge n)
    have most_le (n : ℕ) : partialSups b n ≤ e n :=
      partialSups_mono (fun n => le_add_of_nonneg_right (E_sum n)) n
    have off_nonneg (n : ℕ) (k : κ) : 0 ≤ IsRun.offBy hearing g o (n * Δt) k (c n k) :=
      IsRun.offBy_nonneg _ k _
    have off {n : ℕ} (n_le : n ≤ N') : ∑ k, IsRun.offBy hearing g o (n * Δt) k (c n k) ≤
        K₃ * (e n + √(∑ k, S n k) + ν) := by
      have amounts_le : ∑ k, E₁ n k ≤ e n := (le_add_of_nonneg_left (b_nonneg n)).trans (e_ge n)
      exact sum_off_le (S_nonneg n) amounts_le (e_nonneg n)
        (Real.sqrt_nonneg V) ν_pos.le (by positivity) fun k => by
        have near_field := IsRun.offBy_le alone bounded h_pos inside (φ_continuous k (n * Δt)) k
          (fields k (time (n_le.trans N'_le))) (back k h_pos inside
            (run.h_le.trans (d_le_δ₄.trans (δ₄_le k))) _ (time (n_le.trans N'_le))) (c n k) (C' k n)
        have parts := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) =>
          abs_sub_le (c n k i) (C'' k n i) (C' k n i)) cell_nonneg
        rw [Finset.sum_add_distrib, mul_add] at parts
        have := mul_le_mul_of_nonneg_left (most_le n) (by positivity : 0 ≤ R * X * V)
        linarith [relevelled_near n_le k]
    have hears {n : ℕ} (n_le : n ≤ N') (near : b n ≤ cells.r) : ‖hear n - cells.heard (n * Δt)‖ ≤
        K₁ * (e n + √(∑ k, S n k) + ν) := by
      have root := Real.sqrt_nonneg (∑ k, S n k)
      have E_n := E_sum n
      have e_n := e_ge n
      exact hear_le R_nonneg M_nonneg measureReal_nonneg (off n_le) (by linarith) (b_nonneg n)
        d_nonneg (sound.norm_hear_sub_le alone bounded h_pos inside d_nonneg d_le_one
          (n_le.trans N'_le) (time (n_le.trans N'_le)) near)
    have small {n : ℕ} (e_le : e n ≤ ε') (s_le : ∑ k, S n k ≤ ε' ^ 2) :
        e n + √(∑ k, S n k) + ν ≤ 3 * ε' := by
      have := (Real.sqrt_le_sqrt s_le).trans_eq (Real.sqrt_sq ε'_pos.le)
      linarith
    have heard_small {n : ℕ} (n_lt : n < N') (e_le : e n ≤ ε') (s_le : ∑ k, S n k ≤ ε' ^ 2) :
        ‖hear n - cells.heard (n * Δt)‖ ≤ r' := by
      have := mul_le_mul_of_nonneg_left (small e_le s_le) K₁_nonneg
      linarith [hears n_lt.le (near' n_lt)]
    have start (k : κ) : E₁ 0 k ≤ 2 * ν := by
      have near₀ := fields k (t := 0) ⟨le_rfl, T_nonneg⟩
      have := start_le hearing alone bounded h_pos inside (φ_continuous k 0) near₀ (c 0 k)
      have begun := sound.begins k
      simp only [E₁, C''_zero, C'_zero]
      linarith
    have all := late (Δt := Δt) (N := N') (e := e)
      (s := fun n => ∑ k, S n k) (a := a) (ω := fun n => ∑ k, ω k n) (w := fun n => ∑ k, v k n)
      Δt_pos (Δt_le.trans (d_le_ν.trans ν_parts.1)) ends
      e_nonneg S_sum a_nonneg (fun n => Finset.sum_nonneg fun k _ => ω_nonneg k n)
      (fun n => Finset.sum_nonneg fun k _ => v_nonneg k n) ?_ ?_ ?_ ?_ a_zero
      (fun n n_lt e_le s_le => ?_) (fun n n_lt e_le s_le => ?_) (fun n n_lt e_le s_le e_le' => ?_)
    · intro n n_le
      obtain ⟨e_le, s_le, a_le⟩ := all n n_le
      have b_le := (le_add_of_nonneg_right (E_sum n)).trans ((e_ge n).trans e_le)
      refine ⟨b_le, a_le, fun k => ?_,
        (hears n_le (b_le.trans (ε'_le_r'.trans r'_le))).trans ?_⟩
      · refine (Finset.single_le_sum (fun k _ => off_nonneg n k) (Finset.mem_univ k)).trans
          ((off n_le).trans ?_)
        have := mul_le_mul_of_nonneg_left (small e_le s_le) K₃_nonneg
        linarith
      · have := mul_le_mul_of_nonneg_left (small e_le s_le) K₁_nonneg
        linarith
    · rw [Finset.sum_comm]
      exact Finset.sum_le_sum fun k _ => ω_sum k
    · rw [Finset.sum_comm]
      refine (Finset.sum_le_sum fun k _ => (v_sum k).trans (min_le_left _ _)).trans ?_
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      change m₀ * (η / (m₀ + 1)) ≤ η
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]
      linarith
    · have first : b 0 ≤ ν := by
        have := run.begins.trans d_le_ν
        simpa [b_eq] using this
      have second := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => start k
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at second
      change _ ≤ m₀ * (2 * ν) at second
      change partialSups (fun n => b n + ∑ k, E₁ n k) 0 ≤ η
      rw [partialSups_zero]
      linarith [ν_parts.2.2]
    · have zero (k : κ) : S 0 k = 0 := by
        simp only [S, C'_zero, Nat.cast_zero, zero_mul, sub_self]
        simp
      simp only [zero, Finset.sum_const_zero]
      exact η_pos.le
    · -- the cells and the signals by amount
      have n_lt' := n_lt.trans_le N'_le
      have t_mem := time n_lt'.le
      have t'_mem := time n_lt'
      have heard := hears n_lt.le (near' n_lt)
      have heard_small := (heard_small n_lt e_le s_le).trans r'_le
      have close (t : ℝ) (t_in : t ∈ Icc ((n : ℝ) * Δt) ((n + 1 : ℕ) * Δt)) (k : κ) :=
        steady _ t_mem t ⟨t_mem.1.trans t_in.1, t_in.2.trans t'_mem.2⟩ (by
          rw [abs_of_nonneg (sub_nonneg.mpr t_in.1)]
          have := t_in.2
          push_cast at this
          linarith) k
      have moved := step d_le_δ₁ run n n_lt' (near' n_lt) (reads_le n_lt) heard_small
      have each (k : κ) : E₁ (n + 1) k ≤ E₁ n k + Δt * (K₄ * (b n +
          ‖hear n - cells.heard (n * Δt)‖ + ∑ k, IsRun.offBy hearing g o (n * Δt) k (c n k) +
            3 * ν) + 2 * ν) := by
        have solved := relevelled k n n_lt
        have added := sound.amount_step_le h_pos Δt_pos.le n_lt' (near' n_lt) heard_small k solved
        have means := steady_mean hearing alone bounded t_mem t'_mem (later n) k
          fun t t_in => (close t t_in k).2
        have source := sound.made_sub_le alone bounded made h_pos inside d_nonneg d_le_one n_lt'
          t_mem (near' n_lt) heard_small (φ_continuous k ((n + 1 : ℕ) * Δt)) k means
        have field := shifted_le (g := g) (o := o) hearing alone bounded inside
          (φ_continuous k ((n + 1 : ℕ) * Δt)) (fields k t'_mem)
            (close _ (right_mem_Icc.mpr (later n).le) k).1
        have own := Finset.single_le_sum (fun k _ => off_nonneg n k) (Finset.mem_univ k)
        have bound := mul_le_mul_of_nonneg_left (add_le_add (add_le_add (add_le_add_right d_le_ν
          (b n + ‖hear n - cells.heard (n * Δt)‖)) own) field) K₄_nonneg
        refine added.trans (add_le_add_right (mul_le_mul_of_nonneg_left ?_ Δt_pos.le) _)
        have := add_le_add (source.trans (add_le_add_left bound ν)) d_le_ν
        linarith
      have together := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => each k
      rw [Finset.sum_add_distrib] at together
      change partialSups (fun n => b n + ∑ k, E₁ n k) (n + 1) ≤ _
      rw [partialSups_add_one]
      refine sup_le ?_ ?_
      · change e n ≤ _
        have := mul_nonneg (mul_nonneg (K₂_nonneg.trans L₀_ge.1) Δt_pos.le) (add_nonneg (e_nonneg n)
          (add_nonneg (a_nonneg n) (Real.sqrt_nonneg (∑ k, S n k))))
        have := mul_nonneg Δt_pos.le η_pos.le
        linarith
      exact amounts_step (n := m₀) (s := √(∑ k, S n k)) (b_nonneg n) (E_sum n) (a_nonneg n)
        (Real.sqrt_nonneg _) ν_pos.le Δt_pos.le L_nonneg K_nonneg K₁_nonneg K₃_nonneg K₄_nonneg
        m₀_nonneg ((reads n n_lt' ((near n n_lt).trans ε'_le_r')).trans
          (add_le_add_right (min_le_left _ _) _)) (e_ge n) (off n_lt.le) heard moved
        (together.trans_eq (congrArg _ (by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_left_comm])))
        L₀_ge.1 ((mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity))
          ν_pos.le).trans ν_parts.2.1)
    · -- the companions in the mean square
      exact squares_sum_le (S := S n) (S' := S (n + 1)) (C := C₀) (b := b n) (R := R) (ν := ν)
        (S_nonneg n) C₀_nonneg (fun k => ω_nonneg k n) Δt_pos.le K_nonneg η_pos.le (b_nonneg n)
        ((le_add_of_nonneg_right (E_sum n)).trans (e_ge n)) d_nonneg d_le_ν ν_le_one ν_parts.1
        L₀_ge.2.1 L₀_ge.2.2 fun k => (companion k n n_lt).2
    · -- the solves
      have b_le_e (n : ℕ) : b n ≤ e n := (le_add_of_nonneg_right (E_sum n)).trans (e_ge n)
      have b_le : b n ≤ ε' := (b_le_e n).trans e_le
      have b_le' : b (n + 1) ≤ ε' := (b_le_e _).trans e_le'
      refine (forgets n (n_lt.trans_le N'_le) (b_le.trans ε'_le_r')
        (b_le'.trans ε'_le_r') (heard_small n_lt e_le s_le) (reads_le n_lt)).trans ?_
      have root := Real.sqrt_nonneg (∑ k, S n k)
      have := mul_le_mul_of_nonneg_left (add_le_add (add_le_add (b_le_e n) (b_le_e (n + 1)))
        (hears n_lt.le (near' n_lt))) K_nonneg
      have : 0 ≤ K * (K₁ * e (n + 1)) := by
        have := e_nonneg (n + 1)
        positivity
      have : 0 ≤ K * √(∑ k, S n k) := by positivity
      have : 1 * ν ≤ K₂ * ν := mul_le_mul_of_nonneg_right K₂_ge ν_pos.le
      have := min_le_left ν e₀
      have := ν_parts.2.1
      change _ + K * (b n + b (n + 1) + _) + _ ≤ _
      linarith
  have all : ∀ N' ≤ N, ∀ n ≤ N', b n ≤ ε' ∧ a n ≤ q' ^ n * A + ε' ∧
      (∀ k, IsRun.offBy hearing g o (n * Δt) k (c n k) ≤ 3 * K₃ * ε') ∧
        ‖hear n - cells.heard (n * Δt)‖ ≤ 3 * K₁ * ε' := by
    intro N'
    induction N' with
    | zero => exact fun le => core 0 le fun n n_lt => absurd n_lt (Nat.not_lt_zero n)
    | succ N' before => exact fun le => core (N' + 1) le fun n n_lt =>
        have one := before (by omega) n (by omega)
        ⟨one.1, one.2.1⟩
  intro n n_le
  obtain ⟨b_le, a_le, signals, hears⟩ := all N le_rfl n n_le
  refine ⟨b_le.trans parts.1, fun n_lt => (reads n n_lt (b_le.trans ε'_le_r')).trans ?_,
    fun k => ?_, hears.trans parts.2.2.2, fun n_lt => ?_⟩
  · have one := mul_le_mul_of_nonneg_left (add_le_add a_le b_le) K_nonneg
    have two : min ν e₀ ≤ ε' := (min_le_left _ _).trans ν_le_ε'
    change K * (a n + b n) + _ ≤ _
    linarith [parts.2.2.1]
  · exact (sum_abs_sub_siteMean_le h_pos ((hearing.integrable_p alone bounded _ k).mono_set
      (filled_subset inside))).trans ((signals k).trans parts.2.1)
  · obtain ⟨ψ, ψ_mem, -, -, pace⟩ := velocities n n_lt (b_le.trans ε'_le_r')
    refine sum_sq_sideVelocity_le h_pos bounded inside (Φ_le ψ ψ_mem) (pace.trans ?_)
    have share : q' ^ n * A ≤ A :=
      mul_le_of_le_one_left A_nonneg (pow_le_one₀ q'_nonneg q'_lt.le)
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (a_nonneg n) (a_le.trans (by linarith)) 2) K_nonneg

end MicroSimulator.Hearing
