module

public import MicroSimulator.Coupling.Corners.Mismatch /- integral_mismatch_sq_le -/

/-!
# The error of one step of a signal at corners

A scheme steps a signal on a grid, and a smooth course near the signal of the model is known at the
start and at the end of the step. `sum_sq_error_le` bounds the squares of the errors after the step
by those before it, by how far what is made and lost at the sites is off, by the errors of the
velocities and the diffusivity, and by how far the course is from the signal over the step. Nothing
is asked of the slope of the signal at any one time.
-/

@[expose] public section

open MeasureTheory Set
open MicroSimulator.Lattice (Direction)
open scoped Gradient

namespace MicroSimulator.Device.SmoothCourse

variable {σ ι κ : Type*} [Fintype ι] [Fintype κ] {device : Device σ}
  (course : device.SmoothCourse ι κ) {t₀ t₁ : ℝ} {axis : σ → Fin 3} {g : FluidGrid ℝ} {o : ℝ³}
  {P : σ → ℝ} {held : g.shape.Face → ℝ}

/-- **What the remainder of a course is off** from the mean of what is made and lost of a signal, at
the sites and in the reservoirs. -/
theorem sum_remainder_sub_sq_le (apart : device.reservoirs.AreApart)
    (laid : g.IsLaidOver o device axis P held) (h_pos : ∀ a, 0 < g.h a) (later : t₀ < t₁)
    {E : ℝ → device.SoluteField}
    (E_square : MemLp E 2 (MeasureTheory.volume.restrict (Icc t₀ t₁)))
    (drive_square : MemLp (fun t => course.rate t + course.current t) 2
      (MeasureTheory.volume.restrict (Icc t₀ t₁))) :
    (t₁ - t₀) * ((∏ a, g.h a) * ∑ i : g.FluidSite, (g.siteMean o (course.remainderOver t₀ t₁) i -
      g.siteMean o (⨍ t in t₀..t₁, E t).fst i) ^ 2 + ∑ j ∈ device.reservoirs.held,
        (device.reservoirs.size j : ℝ) * ((course.value t₁ (device.reservoirs.mouth j) -
          course.value t₀ (device.reservoirs.mouth j)) / (t₁ - t₀) -
            (device.reservoirs.size j : ℝ)⁻¹ * device.passes j (course.fluxOver t₀ t₁) -
              (⨍ t in t₀..t₁, E t).fst (device.reservoirs.mouth j)) ^ 2) ≤
        ∫ t in t₀..t₁, ‖course.rate t + course.current t - E t‖ ^ 2 := by
  have finite : IsFiniteMeasure (MeasureTheory.volume.restrict (Icc t₀ t₁)) := inferInstance
  have on {f : ℝ → device.SoluteField}
      (square : MemLp f 2 (MeasureTheory.volume.restrict (Icc t₀ t₁))) :
      IntervalIntegrable f MeasureTheory.volume t₀ t₁ := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le later.le]
    exact square.integrable one_le_two
  let F := (⨍ t in t₀..t₁, (course.rate t + course.current t - E t)).fst
  have split : F = (⨍ t in t₀..t₁, (course.rate t + course.current t)).fst -
      (⨍ t in t₀..t₁, E t).fst := by
    simp only [F]
    rw [interval_average_eq, intervalIntegral.integral_sub (on drive_square) (on E_square),
      smul_sub, ← interval_average_eq, ← interval_average_eq]
    rfl
  have apart_F : F =ᵐ[device.volume] fun x =>
      (⨍ t in t₀..t₁, (course.rate t + course.current t)).fst x - (⨍ t in t₀..t₁, E t).fst x := by
    rw [split]
    exact Lp.coeFn_sub _ _
  have value : F =ᵐ[MeasureTheory.volume.restrict device.Ω] fun x =>
      course.remainderOver t₀ t₁ x - (⨍ t in t₀..t₁, E t).fst x := by
    filter_upwards [ae_mono device.restrict_le_volume apart_F, (course.coeFn_mean_drive later).1]
      with x difference same
    rw [difference, same]
  have square_F : MemLp F 2 (MeasureTheory.volume.restrict device.Ω) :=
    (Lp.memLp F).mono_measure device.restrict_le_volume
  have within (i : g.FluidSite) : MeasureTheory.volume.restrict (g.tile o i.1) ≤
      MeasureTheory.volume.restrict device.Ω := Measure.restrict_mono (laid.inside i.1 i.2) le_rfl
  have finite_tile (i : g.FluidSite) :
      IsFiniteMeasure (MeasureTheory.volume.restrict (g.tile o i.1)) :=
    ⟨by
      rw [Measure.restrict_apply_univ]
      exact (isBounded_boxRegion _ _).measure_lt_top⟩
  have means (i : g.FluidSite) : g.siteMean o F i = g.siteMean o (course.remainderOver t₀ t₁) i -
      g.siteMean o (⨍ t in t₀..t₁, E t).fst i := by
    have E_mem : MemLp (⨍ t in t₀..t₁, E t).fst 2
        (MeasureTheory.volume.restrict (g.tile o i.1)) := by
      exact (Lp.memLp _).mono_measure ((within i).trans device.restrict_le_volume)
    have mean_mem : MemLp (course.remainderOver t₀ t₁) 2
        (MeasureTheory.volume.restrict (g.tile o i.1)) := by
      exact ((memLp_congr_ae (course.coeFn_mean_drive later).1).mp
        ((Lp.memLp _).mono_measure device.restrict_le_volume)).mono_measure (within i)
    have mean (f : ℝ³ → ℝ) : g.siteMean o f i =
        (MeasureTheory.volume.real (g.tile o i.1))⁻¹ • ∫ x in g.tile o i.1, f x :=
      setAverage_eq _ _ _
    rw [mean, mean, mean, integral_congr_ae (ae_mono (within i) value),
      integral_sub (mean_mem.integrable one_le_two) (E_mem.integrable one_le_two), smul_sub]
  have mouths : ∑ j ∈ device.reservoirs.held, (device.reservoirs.size j : ℝ) *
      ((course.value t₁ (device.reservoirs.mouth j) -
        course.value t₀ (device.reservoirs.mouth j)) / (t₁ - t₀) -
          (device.reservoirs.size j : ℝ)⁻¹ * device.passes j (course.fluxOver t₀ t₁) -
            (⨍ t in t₀..t₁, E t).fst (device.reservoirs.mouth j)) ^ 2 =
        ∫ x, F x ^ 2 ∂device.reservoirs.measure := by
    rw [Reservoirs.integral_measure]
    refine Finset.sum_congr rfl fun j j_mem => ?_
    rw [device.reservoirs.of_ae_measure (ae_mono (Measure.le_add_left le_rfl) apart_F) j_mem]
    beta_reduce
    rw [course.mean_drive_mouth apart later j_mem]
  rw [mouths]
  simp only [← means]
  have sums := FluidGrid.sum_siteMean_sq_le h_pos laid.inside square_F
  have whole : (∫ x in device.Ω, F x ^ 2) + ∫ x, F x ^ 2 ∂device.reservoirs.measure =
      ‖F‖ ^ 2 := by
    have integrable := (Lp.memLp F).integrable_sq
    rw [norm_sq_eq_integral]
    simp only [Real.norm_eq_abs, sq_abs]
    exact (integral_add_measure (integrable.mono_measure device.restrict_le_volume)
      (integrable.mono_measure (Measure.le_add_left le_rfl))).symm
  have length : 0 ≤ t₁ - t₀ := (sub_pos.mpr later).le
  have first : ‖F‖ ^ 2 ≤ ‖⨍ t in t₀..t₁, (course.rate t + course.current t - E t)‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (WithLp.norm_fst_le _ _) 2
  exact (mul_le_mul_of_nonneg_left (((add_le_add_left sums _).trans_eq whole).trans first)
    length).trans
    (norm_mean_sq_le later (drive_square.sub E_square))

/-- The square of a number that changes by a little. -/
private theorem sq_add_mul_le {e x y s : ℝ} (s_nonneg : 0 ≤ s) (s_le : s ≤ 1) :
    (e + s * (x - y)) ^ 2 ≤ (1 + s) * e ^ 2 + 4 * s * x ^ 2 + 4 * (s * y ^ 2) := by
  have one := mul_nonneg s_nonneg (sq_nonneg (e - (x - y)))
  have two := mul_nonneg s_nonneg (sq_nonneg (x + y))
  have three : s * (s * (x - y) ^ 2) ≤ s * (x - y) ^ 2 :=
    mul_le_of_le_one_left (by positivity) s_le
  nlinarith

variable {behind : g.FluidSite → Direction → Behind g.FluidSite σ} {level : σ → ℝ}
  {𝒟 : ℝ³ → ℝ} {ψ : ℝ³ → ℝ³} {B A D₁ τ η : ℝ}

/-- What a scheme makes of a reservoir in a step, by its parts. -/
private theorem sq_restAt_le {kept made : ℕ → ℝ} {j : ℕ}
    (kept_mem : kept j ∈ Icc (0 : ℝ) 1) (E₀ : ℝ) :
    course.restAt g o behind t₀ t₁ kept made j ^ 2 ≤
      3 * (kept j * (made j - E₀) -
        (1 - kept j) / (t₁ - t₀) * course.value t₁ (device.reservoirs.mouth j)) ^ 2 +
      3 * ((course.value t₁ (device.reservoirs.mouth j) -
        course.value t₀ (device.reservoirs.mouth j)) / (t₁ - t₀) -
          (device.reservoirs.size j : ℝ)⁻¹ * device.passes j (course.fluxOver t₀ t₁) - E₀) ^ 2 +
      3 * ((device.reservoirs.size j : ℝ)⁻¹ * (device.passes j (course.fluxOver t₀ t₁) -
        g.passesOnto device.reservoirs.behind behind
          (g.faceMean o fun a x => course.fluxOver t₀ t₁ x a) j)) ^ 2 := by
  unfold restAt
  set a := kept j * (made j - E₀) -
    (1 - kept j) / (t₁ - t₀) * course.value t₁ (device.reservoirs.mouth j) with a_eq
  set y := (course.value t₁ (device.reservoirs.mouth j) -
    course.value t₀ (device.reservoirs.mouth j)) / (t₁ - t₀) -
      (device.reservoirs.size j : ℝ)⁻¹ * device.passes j (course.fluxOver t₀ t₁) - E₀ with y_eq
  set z := (device.reservoirs.size j : ℝ)⁻¹ * (device.passes j (course.fluxOver t₀ t₁) -
    g.passesOnto device.reservoirs.behind behind
      (g.faceMean o fun a x => course.fluxOver t₀ t₁ x a) j) with z_eq
  have split : ∀ w, w = a - kept j * y - kept j * z →
      w ^ 2 ≤ 3 * a ^ 2 + 3 * y ^ 2 + 3 * z ^ 2 := by
    rintro w rfl
    have small (r : ℝ) : (kept j * r) ^ 2 ≤ r ^ 2 := by
      rw [mul_pow]
      exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ kept_mem.1 kept_mem.2)
    linarith [small y, small z, sq_nonneg (a + kept j * y), sq_nonneg (a + kept j * z),
      sq_nonneg (kept j * y - kept j * z)]
  exact split _ (by rw [a_eq, y_eq, z_eq]; ring)

/-- **The errors after a step** from `t₀` to `t₁`. What is made and lost at the sites and in the
reservoirs is off by `X` in the sum of the squares, the velocities by `Y`, and the diffusivity by
`γ` at each side. A flux between the sites comes with the step, whose squares have the sum `Z` by
volume. What the grid carries of the mean flux into the reservoirs is off by `ζ`, and the
course changes there by `μ`. -/
theorem sqError_le (apart : device.reservoirs.AreApart)
    (bounded : Bornology.IsBounded device.Ω) (laid : g.IsLaidOver o device axis P held)
    (h_pos : ∀ a, 0 < g.h a) (backs : g.Backs o device behind)
    (flux_still : g.IsStillBeside device (course.fluxOver t₀ t₁)) (later : t₀ < t₁)
    (short : t₁ - t₀ ≤ 1 / 32)
    (fine : g.IsFineFor device (portLevel device.reservoirs.behind level fun j =>
      course.value t₁ (device.reservoirs.mouth j)) 𝒟 (course.value t₁) ψ (course.fluxOver t₀ t₁)
        B A τ η)
    (τ_le : τ ≤ 1) (continuous_𝒟 : ContinuousOn 𝒟 (closure device.Ω))
    (continuous_ψ : Continuous ψ) {E : ℝ → device.SoluteField}
    (E_square : MemLp E 2 (MeasureTheory.volume.restrict (Icc t₀ t₁)))
    (drive_square : MemLp (fun t => course.rate t + course.current t) 2
      (MeasureTheory.volume.restrict (Icc t₀ t₁)))
    {grid : TransportGrid g.FluidSite} {D : g.FluidSite → Direction → ℝ} {U : g.shape.Face → ℝ}
    {lam : g.FluidSite → ℝ} (laid' : IsLaid grid behind D g.h (g.sideVelocity U) lam) {α : ℝ}
    (α_pos : 0 < α) (D_ge : ∀ i d, α ≤ D i d) (D_le : ∀ i d, D i d ≤ D₁)
    (lam_nonneg : ∀ i, 0 ≤ lam i) {δ : ℝ} (δ_nonneg : 0 ≤ δ)
    (conserves : ∀ i, -δ ≤ ∑ d, g.sideVelocity U i d / g.h d.1) {γ : ℝ}
    (D_near : ∀ i d, behind i d ≠ .wall →
      |D i d - 𝒟 (g.onFace o (g.sideFace i d) FluidGrid.middle)| ≤ γ)
    (still : ∀ i d, behind i d = .wall → g.sideVelocity U i d = 0)
    {C₀ : ℝ} (C₀_nonneg : 0 ≤ C₀) (short' : C₀ * (t₁ - t₀) ≤ 1 / 8) {kept made b b' : ℕ → ℝ}
    {c c' m f : g.FluidSite → ℝ} {F : g.FluidSite → Direction → ℝ} (passed : IsBetween behind F)
    (exchanged : IsExchanged device.reservoirs.behind behind device.reservoirs.held
      (fun j => device.reservoirs.size j) (∏ a, g.h a) C₀ D g.h (g.sideVelocity U) (t₁ - t₀) kept
        made c' b b')
    (step : ∀ i, (c' i - c i) / (t₁ - t₀) = grid.rate c' (fun j => m j +
      ∑ d, sideFeed (D j) g.h (g.sideVelocity U j) (portLevel device.reservoirs.behind level b)
        (behind j) d) i + (f i + ∑ d, F i d / g.h d.1)) {X Y Z ζ μ : ℝ}
    (extra : (∏ a, g.h a) * ∑ i, ∑ d, F i d ^ 2 ≤ Z)
    (source : (∏ a, g.h a) * ∑ i, (m i - lam i * g.siteMean o (course.value t₁) i + f i -
        g.siteMean o (⨍ t in t₀..t₁, E t).fst i) ^ 2 +
      ∑ j ∈ device.reservoirs.held, (device.reservoirs.size j : ℝ) *
        (kept j * (made j - (⨍ t in t₀..t₁, E t).fst (device.reservoirs.mouth j)) -
          (1 - kept j) / (t₁ - t₀) * course.value t₁ (device.reservoirs.mouth j)) ^ 2 ≤ X)
    (pace : (∏ a, g.h a) * ∑ x, (U x - g.faceMean o (fun a x => ψ x a) x) ^ 2 ≤ Y)
    (passing : ∑ j ∈ device.reservoirs.held, (device.reservoirs.size j : ℝ) *
      ((device.reservoirs.size j : ℝ)⁻¹ * (device.passes j (course.fluxOver t₀ t₁) -
        g.passesOnto device.reservoirs.behind behind
          (g.faceMean o fun a x => course.fluxOver t₀ t₁ x a) j)) ^ 2 ≤ ζ)
    (moved : ∑ j ∈ device.reservoirs.held, (device.reservoirs.size j : ℝ) *
      (course.value t₁ (device.reservoirs.mouth j) -
        course.value t₀ (device.reservoirs.mouth j)) ^ 2 ≤ μ) :
    (1 - (t₁ - t₀) * δ) * g.sqError o device (course.value t₁) c' b' ≤
      (1 + (10 + 2 * C₀ + 2 * C₀ ^ 2) * (t₁ - t₀)) * g.sqError o device (course.value t₀) c b +
        6 * (t₁ - t₀) * X +
        6 * (∫ t in t₀..t₁, ‖course.rate t + course.current t - E t‖ ^ 2) +
        6 * (t₁ - t₀) * ζ + (10 + 2 * C₀ + 2 * C₀ ^ 2) * μ +
        64 * α⁻¹ * (48 * ((t₁ - t₀) * ∫ x in device.Ω,
            ‖FluidGrid.mismatch 𝒟 (course.value t₁) ψ (course.fluxOver t₀ t₁) x‖ ^ 2) +
          (t₁ - t₀) * (48 * η * MeasureTheory.volume.real device.Ω +
            48 * γ ^ 2 * (∫ x in device.Ω, ‖∇ (course.value t₁) x‖ ^ 2 + η) +
              (8 * (B + 1) ^ 2 * Y + Z) +
                24 * ((D₁ + A + B + 1) * τ) ^ 2 * MeasureTheory.volume.real device.Ω)) := by
  set V := ∏ a, g.h a
  set s := t₁ - t₀
  set K := ∫ t in t₀..t₁, ‖course.rate t + course.current t - E t‖ ^ 2
  set level' := portLevel device.reservoirs.behind level fun j =>
    course.value t₁ (device.reservoirs.mouth j)
  have V_pos : 0 < V := Finset.prod_pos fun a _ => h_pos a
  have s_pos : 0 < s := sub_pos.mpr later
  have smooth : ContDiff ℝ 1 (course.value t₁) :=
    (course.exists_test_value t₁).choose.smooth.of_le (by simp)
  have flux := course.isTestFlux_fluxOver t₀ t₁
  have base := course.sqError_step_le apart laid h_pos backs laid' α_pos D_ge lam_nonneg flux_still
    later short δ_nonneg conserves C₀_nonneg short' passed exchanged step
  have sides := FluidGrid.sum_sideDefect_sq_le laid bounded h_pos backs fine τ_le continuous_𝒟
    smooth continuous_ψ flux.smooth.continuous (fun i d => α_pos.le.trans (D_ge i d)) D_le D_near U
      still
  have off := course.sum_remainder_sub_sq_le apart laid h_pos later E_square drive_square
  -- the sites
  have sites := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) =>
    sq_add_mul_le (e := c i - g.siteMean o (course.value t₀) i)
      (x := m i - lam i * g.siteMean o (course.value t₁) i + f i -
        g.siteMean o (⨍ t in t₀..t₁, E t).fst i)
      (y := g.siteMean o (course.remainderOver t₀ t₁) i -
        g.siteMean o (⨍ t in t₀..t₁, E t).fst i) s_pos.le (short.trans (by norm_num))) V_pos.le
  simp only [sub_sub_sub_cancel_right, Finset.sum_add_distrib, ← Finset.mul_sum] at sites
  -- the reservoirs
  have mouths := Finset.sum_le_sum fun j (j_mem : j ∈ device.reservoirs.held) =>
    mul_le_mul_of_nonneg_left (course.sq_restAt_le (g := g) (o := o) (behind := behind)
      (t₀ := t₀) (t₁ := t₁) (made := made) (exchanged.kept_mem j j_mem)
        ((⨍ t in t₀..t₁, E t).fst (device.reservoirs.mouth j)))
          (NNReal.coe_nonneg (device.reservoirs.size j))
  simp only [mul_add, mul_left_comm _ (3 : ℝ), Finset.sum_add_distrib, ← Finset.mul_sum] at mouths
  have mouths := mul_le_mul_of_nonneg_left mouths (by positivity : 0 ≤ 2 * s)
  have fed := mul_le_mul_of_nonneg_left source (by positivity : 0 ≤ 6 * s)
  have crossed := mul_le_mul_of_nonneg_left passing (by positivity : 0 ≤ 6 * s)
  have changed := mul_le_mul_of_nonneg_left moved (by positivity : 0 ≤ 10 + 2 * C₀ + 2 * C₀ ^ 2)
  -- the balance over the fluid
  have continuous_slope : Continuous (∇ (course.value t₁)) :=
    (InnerProductSpace.toDual ℝ ℝ³).symm.continuous.comp (smooth.continuous_fderiv one_ne_zero)
  have continuous_rest : ContinuousOn
      (FluidGrid.mismatch 𝒟 (course.value t₁) ψ (course.fluxOver t₀ t₁)) (closure device.Ω) :=
    ((continuous_𝒟.smul continuous_slope.continuousOn).sub
      (smooth.continuous.smul continuous_ψ).continuousOn).add flux.smooth.continuous.continuousOn
  have integrable : IntegrableOn (fun x =>
      ‖FluidGrid.mismatch 𝒟 (course.value t₁) ψ (course.fluxOver t₀ t₁) x‖ ^ 2) device.Ω :=
    ((continuous_rest.norm.pow 2).integrableOn_compact bounded.isCompact_closure).mono_set
      subset_closure
  have constant : IntegrableOn (fun _ => η) device.Ω :=
    integrableOn_const bounded.measure_lt_top.ne
  rw [integral_add integrable constant, setIntegral_const, smul_eq_mul] at sides
  have velocities := mul_le_mul_of_nonneg_left pace (by positivity : 0 ≤ 8 * (B + 1) ^ 2)
  have scaled := mul_le_mul_of_nonneg_left (add_le_add (sides.trans (add_le_add_left
    (add_le_add_right velocities _) _)) extra) (by positivity : 0 ≤ 64 * α⁻¹ * s)
  have both := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) =>
    Finset.sum_le_sum fun d (_ : d ∈ Finset.univ) =>
      add_sq_le (a := g.sideDefect o behind level' D (course.value t₁)
        (course.fluxOver t₀ t₁) U i d) (b := F i d)
  simp only [← Finset.mul_sum, Finset.sum_add_distrib] at both
  have both := mul_le_mul_of_nonneg_left both (by positivity : 0 ≤ 32 * α⁻¹ * s * V)
  have split (r : ℝ) : 32 * s * (V * r / α) = 32 * α⁻¹ * s * V * r := by ring
  rw [split] at base
  -- all of them together
  set Q := V * ∑ i, ∑ d, g.sideDefect o behind level' D (course.value t₁)
    (course.fluxOver t₀ t₁) U i d ^ 2
  set S₀ := V * ∑ i, (c i - g.siteMean o (course.value t₀) i) ^ 2 with S₀_eq
  set R₀ := ∑ j ∈ device.reservoirs.held, (device.reservoirs.size j : ℝ) *
    (b j - course.value t₀ (device.reservoirs.mouth j)) ^ 2
  have S₀_nonneg : 0 ≤ S₀ := by positivity
  have more : 0 ≤ (9 + 2 * C₀ + 2 * C₀ ^ 2) * s * S₀ := by positivity
  have total : g.sqError o device (course.value t₀) c b = S₀ + R₀ := rfl
  have off' : 0 ≤ ∑ j ∈ device.reservoirs.held, (device.reservoirs.size j : ℝ) *
      ((course.value t₁ (device.reservoirs.mouth j) -
        course.value t₀ (device.reservoirs.mouth j)) / s -
          (device.reservoirs.size j : ℝ)⁻¹ * device.passes j (course.fluxOver t₀ t₁) -
            (⨍ t in t₀..t₁, E t).fst (device.reservoirs.mouth j)) ^ 2 := by positivity
  have source_nonneg : 0 ≤ V * ∑ i, (m i - lam i * g.siteMean o (course.value t₁) i + f i -
      g.siteMean o (⨍ t in t₀..t₁, E t).fst i) ^ 2 := by positivity
  have off'' : 0 ≤ V * ∑ i : g.FluidSite, (g.siteMean o (course.remainderOver t₀ t₁) i -
      g.siteMean o (⨍ t in t₀..t₁, E t).fst i) ^ 2 := by positivity
  have h₁ := mul_nonneg s_pos.le off'
  have h₂ := mul_nonneg s_pos.le source_nonneg
  have h₃ := mul_nonneg s_pos.le off''
  rw [total]
  linarith

end MicroSimulator.Device.SmoothCourse
