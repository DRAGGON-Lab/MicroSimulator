module

public import MicroSimulator.Coupling.Corners.CourseMean /- coeFn_mean_drive, norm_mean_sq_le -/
public import MicroSimulator.Flow.Stokes.Viscous /- IsTestVelocity.toMotion -/
public import MicroSimulator.Transport.Signals.Cut /- norm_sq_toLp -/

/-!
# What a course near a signal leaves of the balance

A signal `p` in a flow `u` is driven by what is made of it, together with the flux by which the flow
carries it and diffusion spreads it, `p u - D ∇p`. A smooth course that is near the signal has a
smooth flux that is near this one, but only in the mean square over the places and the times. So
over each step the mean flux of the course misses `φ ψ - D ∇φ`, for the course `φ` at the end of the
step and a smooth velocity `ψ` near the flow, by an amount that need not be small. The sum of these
amounts over all steps is small, `integral_mismatch_sq_le`.
-/

@[expose] public section

open MeasureTheory Set
open scoped Gradient

namespace MicroSimulator

/-- The square of the norm of a square-integrable field. -/
theorem norm_sq_eq_integral {X E : Type*} [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup E] (F : Lp E 2 μ) : ‖F‖ ^ 2 = ∫ x, ‖F x‖ ^ 2 ∂μ := by
  rw [← norm_sq_toLp (Lp.memLp F), Lp.toLp_coeFn]

namespace Device.SmoothCourse

variable {σ ι κ : Type*} [Fintype ι] [Fintype κ] {device : Device σ}
  (course : device.SmoothCourse ι κ) {t₀ t₁ : ℝ}

/-- The square of two vectors together. -/
private theorem sq_norm_add_le {F : Type*} [NormedAddCommGroup F] (a b : F) :
    ‖a + b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
  have := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le a b) 2
  linarith [sq_nonneg (‖a‖ - ‖b‖)]

omit [Fintype κ] in
/-- **At one time** the flux of a signal and that of smooth fields near it differ by little. -/
private theorem norm_flux_add_sq_le {t : ℝ}
    {𝒟 𝒟' : ℝ³ → ℝ} {D₀ ν A M : ℝ} (𝒟_le : ∀ x ∈ device.Ω, |𝒟 x| ≤ D₀)
    (𝒟_near : ∀ x ∈ device.Ω, |𝒟 x - 𝒟' x| ≤ ν) {ψ : ℝ³ → ℝ³} (test : device.IsTestVelocity ψ)
    (ψ_le : ∀ x, ‖ψ x‖ ≤ A) {p E : device.SoluteField} {u : device.VelocityField}
    (p_le : ∀ᵐ x ∂device.volume, |p.fst x| ≤ M)
    (carries : E.snd =ᵐ[MeasureTheory.volume.restrict device.Ω] fun x =>
      p.fst x • u.fst x - 𝒟' x • p.snd x) (level : E ∈ device.levelFields)
    {N : Lp ℝ³ 2 device.volume} (N_eq : N =ᵐ[device.volume] device.Ω.indicator fun x =>
      𝒟 x • ∇ (course.value t) x - course.value t x • ψ x) :
    ‖E.snd + N‖ ^ 2 ≤ 4 * ((D₀ ^ 2 + A ^ 2) * ‖course.state t - p‖ ^ 2 + ν ^ 2 * ‖p‖ ^ 2 +
      M ^ 2 * ‖test.toMotion.fst - u.fst‖ ^ 2) := by
  obtain ⟨field, pair⟩ := course.exists_test_value t
  have square {G : Type _} [NormedAddCommGroup G] (F : Lp G 2 device.volume) :
      Integrable (fun x => ‖F x‖ ^ 2) device.volume :=
    (Lp.memLp F).integrable_norm_pow two_ne_zero
  let r := course.state t - p
  let v := test.toMotion.fst - u.fst
  have pointwise : ∀ᵐ x ∂device.volume, ‖(E.snd + N) x‖ ^ 2 ≤
      4 * (D₀ ^ 2 * ‖r.snd x‖ ^ 2 + ν ^ 2 * ‖p.snd x‖ ^ 2 + A ^ 2 * ‖r.fst x‖ ^ 2 +
        M ^ 2 * ‖v x‖ ^ 2) := by
    refine ae_add_measure_iff.mpr ⟨?_, ?_⟩
    rotate_left
    · filter_upwards [mem_levelFields.mp level, device.ae_reservoirs_notMem,
        ae_mono (Measure.le_add_left le_rfl) N_eq,
        ae_mono (Measure.le_add_left le_rfl) (Lp.coeFn_add E.snd N)] with x flat outside smooth sum
      rw [sum, Pi.add_apply, flat, smooth, indicator_of_notMem outside, add_zero, norm_zero,
        zero_pow two_ne_zero]
      positivity
    have ae {q : ℝ³ → Prop} (all : ∀ᵐ x ∂device.volume, q x) :
        ∀ᵐ x ∂MeasureTheory.volume.restrict device.Ω, q x := ae_mono device.restrict_le_volume all
    filter_upwards [ae_restrict_mem device.open_Ω.measurableSet, ae p_le, carries, ae N_eq,
      ae (Lp.coeFn_add E.snd N), ae field.memLp.coeFn_toLp, ae field.memLp_gradient.coeFn_toLp,
      ae (Lp.coeFn_sub (course.state t).fst p.fst), ae (Lp.coeFn_sub (course.state t).snd p.snd),
      ae (Lp.coeFn_sub test.toMotion.fst u.fst), ae test.coeFn_fst] with
        x x_mem small flux smooth sum value slope r_fst r_snd v_eq pace
    rw [indicator_of_mem x_mem] at smooth
    have value : (course.state t).fst x = course.value t x := by rw [← pair]; exact value
    have slope : (course.state t).snd x = ∇ (course.value t) x := by rw [← pair]; exact slope
    have r_fst : r.fst x = course.value t x - p.fst x := by
      rw [← value]
      exact r_fst
    have r_snd : r.snd x = ∇ (course.value t) x - p.snd x := by
      rw [← slope]
      exact r_snd
    have v_eq : v x = ψ x - u.fst x := by
      refine v_eq.trans ?_
      rw [Pi.sub_apply, pace, indicator_of_mem x_mem]
    have split : (E.snd + N) x = 𝒟 x • r.snd x + (𝒟 x - 𝒟' x) • p.snd x - r.fst x • ψ x -
        p.fst x • v x := by
      rw [sum, Pi.add_apply, flux, smooth, r_fst, r_snd, v_eq]
      module
    have one : ‖𝒟 x • r.snd x‖ ≤ D₀ * ‖r.snd x‖ := by
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_right (𝒟_le x x_mem) (norm_nonneg _)
    have two : ‖(𝒟 x - 𝒟' x) • p.snd x‖ ≤ ν * ‖p.snd x‖ := by
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_right (𝒟_near x x_mem) (norm_nonneg _)
    have three : ‖r.fst x • ψ x‖ ≤ A * ‖r.fst x‖ := by
      rw [norm_smul, mul_comm]
      exact mul_le_mul_of_nonneg_right (ψ_le x) (norm_nonneg _)
    have four : ‖p.fst x • v x‖ ≤ M * ‖v x‖ := by
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_right small (norm_nonneg _)
    have total : ‖(E.snd + N) x‖ ≤
        D₀ * ‖r.snd x‖ + ν * ‖p.snd x‖ + A * ‖r.fst x‖ + M * ‖v x‖ := by
      rw [split]
      exact (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add
        ((norm_add_le _ _).trans (add_le_add one two)) three)) four)
    have squared := pow_le_pow_left₀ (norm_nonneg _) total 2
    set a := D₀ * ‖r.snd x‖
    set b := ν * ‖p.snd x‖
    set c := A * ‖r.fst x‖
    set d := M * ‖v x‖
    rw [← mul_pow, ← mul_pow, ← mul_pow, ← mul_pow]
    linarith [sq_nonneg (a - b), sq_nonneg (a - c), sq_nonneg (a - d), sq_nonneg (b - c),
      sq_nonneg (b - d), sq_nonneg (c - d)]
  rw [norm_sq_eq_integral]
  have one := (square r.snd).const_mul (D₀ ^ 2)
  have two := (square p.snd).const_mul (ν ^ 2)
  have three := (square r.fst).const_mul (A ^ 2)
  have four := (square v).const_mul (M ^ 2)
  refine (integral_mono_ae (square _) ((((one.add two).add three).add four).const_mul 4)
    pointwise).trans ?_
  have sum₁ := integral_add ((one.add two).add three) four
  have sum₂ := integral_add (one.add two) three
  have sum₃ := integral_add one two
  simp only [Pi.add_apply] at sum₁ sum₂ sum₃ ⊢
  rw [integral_const_mul, sum₁, sum₂, sum₃, integral_const_mul, integral_const_mul,
    integral_const_mul, integral_const_mul, ← norm_sq_eq_integral, ← norm_sq_eq_integral,
    ← norm_sq_eq_integral, ← norm_sq_eq_integral]
  have r_sq := WithLp.prod_norm_sq_eq_of_L2 r
  have p_sq := WithLp.prod_norm_sq_eq_of_L2 p
  have h₁ := mul_nonneg (sq_nonneg D₀) (sq_nonneg ‖r.fst‖)
  have h₂ := mul_nonneg (sq_nonneg A) (sq_nonneg ‖r.snd‖)
  have h₃ := mul_nonneg (sq_nonneg ν) (sq_nonneg ‖p.fst‖)
  change _ ≤ 4 * ((D₀ ^ 2 + A ^ 2) * ‖r‖ ^ 2 + ν ^ 2 * ‖p‖ ^ 2 + M ^ 2 * ‖v‖ ^ 2)
  rw [r_sq, p_sq]
  linarith

/-- **What a course leaves of the balance over a step** from `t₀` to `t₁`, by how far it is from the
signal in this time. The diffusivity `𝒟` is that of one time of the step, and the velocity `ψ` is
within `e` of the flow. -/
theorem integral_mismatch_sq_le (later : t₀ < t₁)
    {𝒟 : ℝ³ → ℝ} {𝒟' : ℝ → ℝ³ → ℝ} (continuous : ContinuousOn 𝒟 device.Ω) {D₀ ν A M e : ℝ}
    (𝒟_le : ∀ x ∈ device.Ω, |𝒟 x| ≤ D₀)
    (𝒟_near : ∀ t ∈ Icc t₀ t₁, ∀ x ∈ device.Ω, |𝒟 x - 𝒟' t x| ≤ ν) {ψ : ℝ³ → ℝ³}
    (test : device.IsTestVelocity ψ) (ψ_le : ∀ x, ‖ψ x‖ ≤ A) {p E : ℝ → device.SoluteField}
    {u : ℝ → device.VelocityField}
    (p_square : MemLp p 2 (MeasureTheory.volume.restrict (Icc t₀ t₁)))
    (E_square : MemLp E 2 (MeasureTheory.volume.restrict (Icc t₀ t₁)))
    (drive_square : MemLp (fun t => course.rate t + course.current t) 2
      (MeasureTheory.volume.restrict (Icc t₀ t₁)))
    (p_le : ∀ t ∈ Icc t₀ t₁, ∀ᵐ x ∂device.volume, |(p t).fst x| ≤ M)
    (carries : ∀ᵐ t, t ∈ Icc t₀ t₁ → (E t).snd =ᵐ[MeasureTheory.volume.restrict device.Ω] fun x =>
      (p t).fst x • (u t).fst x - 𝒟' t x • (p t).snd x)
    (levels : ∀ᵐ t, t ∈ Icc t₀ t₁ → E t ∈ device.levelFields)
    (u_near : ∀ t ∈ Icc t₀ t₁, ‖test.toMotion.fst - (u t).fst‖ ≤ e) :
    (t₁ - t₀) * ∫ x in device.Ω,
        ‖FluidGrid.mismatch 𝒟 (course.value t₁) ψ (course.fluxOver t₀ t₁) x‖ ^ 2 ≤
      ∫ t in t₀..t₁, (2 * ‖course.rate t + course.current t - E t‖ ^ 2 +
        8 * ((D₀ ^ 2 + A ^ 2) * ‖course.state t₁ - p t‖ ^ 2 + ν ^ 2 * ‖p t‖ ^ 2 +
          M ^ 2 * e ^ 2)) := by
  have measurable := device.open_Ω.measurableSet
  obtain ⟨field, pair⟩ := course.exists_test_value t₁
  have e_nonneg : 0 ≤ e := (norm_nonneg _).trans (u_near t₀ ⟨le_rfl, later.le⟩)
  have N_mem : MemLp (device.Ω.indicator fun x =>
      𝒟 x • ∇ (course.value t₁) x - course.value t₁ x • ψ x) 2 device.volume := by
    rw [memLp_indicator_iff_restrict measurable.nullMeasurableSet, restrict_volume]
    refine .sub ((field.memLp_gradient.mono_measure device.restrict_le_volume).of_le_mul
      (c := D₀) ?_ ?_) ((field.memLp.mono_measure device.restrict_le_volume).of_le_mul
        (c := A) ?_ ?_)
    · exact (continuous.aestronglyMeasurable measurable).smul
        (contDiff_gradient field.smooth).continuous.aestronglyMeasurable
    · filter_upwards [ae_restrict_mem device.open_Ω.measurableSet] with x x_mem
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_right (𝒟_le x x_mem) (norm_nonneg _)
    · exact (field.smooth.continuous.smul test.smooth.continuous).aestronglyMeasurable
    · filter_upwards with x
      rw [norm_smul, mul_comm]
      exact mul_le_mul_of_nonneg_right (ψ_le x) (norm_nonneg _)
  let N := N_mem.toLp
  let Z (t : ℝ) : Lp ℝ³ 2 device.volume := device.fieldSlope (course.rate t + course.current t) + N
  have finite : IsFiniteMeasure (MeasureTheory.volume.restrict (Icc t₀ t₁)) := inferInstance
  have Z_square : MemLp Z 2 (MeasureTheory.volume.restrict (Icc t₀ t₁)) :=
    (device.fieldSlope.comp_memLp' drive_square).add (memLp_const N)
  have drive_integrable : IntervalIntegrable (fun t => course.rate t + course.current t)
      MeasureTheory.volume t₀ t₁ := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le later.le]
    exact drive_square.integrable one_le_two
  have mean : ⨍ t in t₀..t₁, Z t =
      (⨍ t in t₀..t₁, course.rate t + course.current t).snd + N := by
    have length := (sub_pos.mpr later).ne'
    have first : IntervalIntegrable (fun t => device.fieldSlope (course.rate t + course.current t))
        MeasureTheory.volume t₀ t₁ :=
      ⟨device.fieldSlope.integrable_comp drive_integrable.1,
        device.fieldSlope.integrable_comp drive_integrable.2⟩
    rw [interval_average_eq, interval_average_eq,
      intervalIntegral.integral_add first intervalIntegrable_const,
      device.fieldSlope.intervalIntegral_comp_comm drive_integrable,
      intervalIntegral.integral_const, smul_add, inv_smul_smul₀ length]
    rfl
  have mismatch_eq : (⨍ t in t₀..t₁, Z t) =ᵐ[MeasureTheory.volume.restrict device.Ω]
      FluidGrid.mismatch 𝒟 (course.value t₁) ψ (course.fluxOver t₀ t₁) := by
    rw [mean]
    filter_upwards [ae_restrict_mem measurable, ae_mono device.restrict_le_volume
      (Lp.coeFn_add (⨍ t in t₀..t₁, course.rate t + course.current t).snd N),
      (course.coeFn_mean_drive later).2, ae_mono device.restrict_le_volume N_mem.coeFn_toLp] with
        x x_mem sum flux rest
    rw [sum, Pi.add_apply, flux, rest, indicator_of_mem x_mem, FluidGrid.mismatch, add_comm]
  have within : ∫ x in device.Ω,
      ‖FluidGrid.mismatch 𝒟 (course.value t₁) ψ (course.fluxOver t₀ t₁) x‖ ^ 2 ≤
        ‖⨍ t in t₀..t₁, Z t‖ ^ 2 := by
    rw [norm_sq_eq_integral, integral_congr_ae (g := fun x => ‖(⨍ t in t₀..t₁, Z t) x‖ ^ 2)
      (mismatch_eq.mono fun x same => congrArg (‖·‖ ^ 2) same.symm)]
    exact integral_mono_measure device.restrict_le_volume (.of_forall fun x => sq_nonneg _)
      ((Lp.memLp _).integrable_norm_pow two_ne_zero)
  refine (mul_le_mul_of_nonneg_left within (sub_pos.mpr later).le).trans ?_
  refine (norm_mean_sq_le later Z_square).trans ?_
  have on {f : ℝ → ℝ} (integrable : IntegrableOn f (Icc t₀ t₁)) :
      IntervalIntegrable f MeasureTheory.volume t₀ t₁ := by
    rwa [intervalIntegrable_iff_integrableOn_Icc_of_le later.le]
  have h₁ := (drive_square.sub E_square).integrable_norm_pow two_ne_zero
  have h₂ := ((memLp_const (course.state t₁)).sub p_square).integrable_norm_pow two_ne_zero
  have h₃ := p_square.integrable_norm_pow two_ne_zero
  refine intervalIntegral.integral_mono_ae_restrict later.le
    (on (Z_square.integrable_norm_pow two_ne_zero))
    (on ((h₁.const_mul 2).add ((((h₂.const_mul _).add (h₃.const_mul _)).add
      (integrable_const _)).const_mul 8))) ?_
  filter_upwards [ae_restrict_of_ae carries, ae_restrict_of_ae levels,
    ae_restrict_mem measurableSet_Icc] with t flux level t_mem
  have split : Z t = (course.rate t + course.current t - E t).snd + ((E t).snd + N) := by
    change (course.rate t + course.current t).snd + N = _
    rw [WithLp.sub_snd]
    abel
  rw [split]
  have near := course.norm_flux_add_sq_le 𝒟_le (𝒟_near t t_mem) test ψ_le (p_le t t_mem)
    (flux t_mem) (level t_mem) N_mem.coeFn_toLp
  have first := pow_le_pow_left₀ (norm_nonneg _)
    (WithLp.norm_snd_le _ (course.rate t + course.current t - E t)) 2
  have third := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) (u_near t t_mem) 2) (sq_nonneg M)
  have both := sq_norm_add_le (course.rate t + course.current t - E t).snd ((E t).snd + N)
  linarith

end Device.SmoothCourse

end MicroSimulator
