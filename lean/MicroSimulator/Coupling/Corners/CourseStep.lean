module

public import MicroSimulator.Coupling.Corners.FaceDefect /- sideDefect -/
public import MicroSimulator.Coupling.Corners.SmoothCourse /- SmoothCourse -/
public import MicroSimulator.Transport.Scheme.SideDefect /- IsLaid.sum_sq_le -/

/-!
# One step beside a smooth course

A smooth course is a sum of test fields with weights in time, and its flux a sum of test fluxes with
shares. Over a step from `t₀` to `t₁` the means of its value over the sites change by what the mean
flux of the step brings through their sides, and by the mean of the *remainder*, which is the rate
of the course and the divergence of the flux together. Both hold without an error, whatever the
grid (`siteMean_value_sub`).

The scheme lets in what the same means and the velocities of a solve make of the sides. The errors
of a step of the scheme against the course are therefore those of the step before, what the
remainder is off from what is made and lost, and the defects of the sides, `sum_sq_step_le`.
-/

@[expose] public section

open MeasureTheory Set Matrix
open MicroSimulator.Lattice (Direction)
open scoped ContDiff Gradient RealInnerProductSpace

namespace MicroSimulator.Device.SmoothCourse

variable {σ ι κ : Type*} [Fintype ι] [Fintype κ] {device : Device σ}
  (course : device.SmoothCourse ι κ)

/-- **The mean flux of a step** from `t₀` to `t₁`. -/
noncomputable def fluxOver (t₀ t₁ : ℝ) : ℝ³ → ℝ³ :=
  ∑ b, ((∫ t in t₀..t₁, course.share b t) / (t₁ - t₀)) • course.flux b

/-- **What the course fails its flux by** in the mean of a step: its rate and the divergence of the
flux. -/
noncomputable def remainderOver (t₀ t₁ : ℝ) (x : ℝ³) : ℝ :=
  (course.value t₁ x - course.value t₀ x) / (t₁ - t₀) + div (course.fluxOver t₀ t₁) x

omit [Fintype ι] in
/-- The mean flux is a test flux. -/
theorem isTestFlux_fluxOver (t₀ t₁ : ℝ) : device.IsTestFlux (course.fluxOver t₀ t₁) :=
  Finset.sum_induction _ device.IsTestFlux (fun _ _ => .add) .zero
    fun b _ => (course.testFlux b).const_smul _

omit [Fintype κ] in
/-- **The value of the course is a test field**, and the state is the field with its gradient. -/
theorem exists_test_value (t : ℝ) :
    ∃ test : device.IsTestSolute (∑ a, course.weight a t • course.stand a) (course.value t),
      test.pair = course.state t := by
  classical
  have none : device.IsTestSolute 0 0 :=
    .of_const (c := 0) contDiff_const .zero fun _ => .of_forall fun _ => rfl
  have all (s : Finset ι) :
      ∃ test : device.IsTestSolute (∑ a ∈ s, course.weight a t • course.stand a)
        (∑ a ∈ s, course.weight a t • course.field a),
          test.pair = ∑ a ∈ s, course.weight a t • (course.test a).pair := by
    refine Finset.induction_on s ⟨none, (none.eq_pair (c := 0) (Lp.coeFn_zero _ _ _) ?_).symm⟩
      fun a s a_notMem ⟨test, same⟩ => ?_
    · refine (Lp.coeFn_zero _ _ _).trans (.of_forall fun x => ?_)
      simp [gradient]
    · simp only [Finset.sum_insert a_notMem, ← same]
      have both := (course.test a).combine test (course.weight a t) 1
      have pair := (course.test a).pair_combine test (course.weight a t) 1
      simp only [one_smul] at both pair
      exact ⟨both, pair⟩
  have same : course.value t = ∑ a, course.weight a t • course.field a := by
    funext x
    simp [value, Finset.sum_apply]
  rw [same]
  exact all Finset.univ

omit [Fintype κ] in
/-- It is continuous. -/
theorem continuous_value (t : ℝ) : Continuous (course.value t) :=
  (course.exists_test_value t).choose.smooth.continuous

variable {axis : σ → Fin 3} {g : FluidGrid ℝ} {o : ℝ³} {P : σ → ℝ} {held : g.shape.Face → ℝ}

/-- **The means over the sites change by the mean flux** and the mean of the remainder. -/
theorem siteMean_value_sub (laid : g.IsLaidOver o device axis P held) (h_pos : ∀ a, 0 < g.h a)
    (t₀ t₁ : ℝ) (i : g.FluidSite) :
    (g.siteMean o (course.value t₁) i - g.siteMean o (course.value t₀) i) / (t₁ - t₀) =
      ∑ d, -g.sideVelocity (g.faceMean o fun a x => course.fluxOver t₀ t₁ x a) i d / g.h d.1 +
        g.siteMean o (course.remainderOver t₀ t₁) i := by
  have test := course.isTestFlux_fluxOver t₀ t₁
  have carried : ∑ d, g.sideVelocity (g.faceMean o fun a x => course.fluxOver t₀ t₁ x a) i d /
      g.h d.1 = g.siteMean o (div (course.fluxOver t₀ t₁)) i := by
    rw [FluidGrid.sum_sideVelocity_div (fun x idle => by simp [FluidGrid.faceMean, idle]),
      laid.D_mulVec_faceMean_apply h_pos (test.smooth.of_le (by simp)) test.compact
        (fun _ => test.eq_zero) i.2, FluidGrid.siteMean_eq h_pos _ test.continuous_div]
  have integrable {f : ℝ³ → ℝ} (continuous : Continuous f) : IntegrableOn f (g.tile o i.1) :=
    (continuous.continuousOn.integrableOn_compact
      (isBounded_boxRegion _ _).isCompact_closure).mono_set subset_closure
  have parts : g.siteMean o (course.remainderOver t₀ t₁) i =
      (g.siteMean o (course.value t₁) i - g.siteMean o (course.value t₀) i) / (t₁ - t₀) +
        g.siteMean o (div (course.fluxOver t₀ t₁)) i := by
    have one := integrable (course.continuous_value t₁)
    have zero := integrable (course.continuous_value t₀)
    have split := integral_add ((one.sub zero).div_const (t₁ - t₀))
      (integrable test.continuous_div)
    simp only [Pi.sub_apply] at split
    simp only [FluidGrid.siteMean, setAverage_eq, remainderOver, smul_eq_mul]
    rw [split, integral_div, integral_sub one zero]
    ring
  rw [parts, ← carried, Finset.sum_congr rfl fun d _ => neg_div _ _, Finset.sum_neg_distrib]
  ring

/-- **The errors of a step of the scheme against the course**, by the sums of their squares. -/
theorem sum_sq_step_le (laid : g.IsLaidOver o device axis P held) (h_pos : ∀ a, 0 < g.h a)
    {behind : g.FluidSite → Direction → Behind g.FluidSite σ} (backs : g.Backs o device behind)
    {grid : TransportGrid g.FluidSite} {D : g.FluidSite → Direction → ℝ} {U : g.shape.Face → ℝ}
    {lam : g.FluidSite → ℝ} (laid' : IsLaid grid behind D g.h (g.sideVelocity U) lam) {α : ℝ}
    (α_pos : 0 < α) (D_ge : ∀ i d, α ≤ D i d) (lam_nonneg : ∀ i, 0 ≤ lam i) {t₀ t₁ δ : ℝ}
    (later : t₀ < t₁) (conserves : ∀ i, -δ ≤ ∑ d, g.sideVelocity U i d / g.h d.1)
    {level : σ → ℝ} {c c' m f : g.FluidSite → ℝ} (step : ∀ i, (c' i - c i) / (t₁ - t₀) =
      grid.rate c' (fun j => m j +
        ∑ d, sideFeed (D j) g.h (g.sideVelocity U j) level (behind j) d) i + f i) :
    (1 - (t₁ - t₀) * δ) * ∑ i, (c' i - g.siteMean o (course.value t₁) i) ^ 2 ≤
      ∑ i, (c i - g.siteMean o (course.value t₀) i + (t₁ - t₀) *
        (m i - lam i * g.siteMean o (course.value t₁) i + f i -
          g.siteMean o (course.remainderOver t₀ t₁) i)) ^ 2 +
        (t₁ - t₀) * ((∑ i, ∑ d, g.sideDefect o behind level D (course.value t₁)
          (course.fluxOver t₀ t₁) U i d ^ 2) / α) := by
  have all := laid'.sum_sq_le α_pos D_ge lam_nonneg (sub_pos.mpr later) conserves step
    (φ := fun i => g.siteMean o (course.value t₀) i)
    (φ' := fun i => g.siteMean o (course.value t₁) i)
    (r := fun i => g.siteMean o (course.remainderOver t₀ t₁) i)
    (y := fun i d => -g.sideVelocity (g.faceMean o fun a x => course.fluxOver t₀ t₁ x a) i d)
    (course.siteMean_value_sub laid h_pos t₀ t₁) (fun i j d there => ?_) fun i d here => ?_
  · simpa only [FluidGrid.sideDefect, sub_neg_eq_add] using all
  · have sign : Difference.sign (d.1, !d.2) = -Difference.sign d := by
      rcases d with ⟨a, _ | _⟩ <;> simp [Difference.sign]
    simp only [FluidGrid.sideVelocity, backs.meet i j d there, sign]
    ring
  · simp [FluidGrid.sideVelocity, FluidGrid.faceMean, (backs.carries i d).mpr here]

end MicroSimulator.Device.SmoothCourse
