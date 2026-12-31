module

public import MicroSimulator.Coupling.Corners.Passing /- passesOnto, sideDefect -/
public import MicroSimulator.Coupling.Corners.SmoothCourse /- SmoothCourse -/
public import MicroSimulator.Transport.Scheme.SideDefect /- IsLaid.sum_sq_le -/

/-!
# One step beside a smooth course

A smooth course is a sum of test fields with weights in time, and its flux a sum of test fluxes with
shares. Over a step from `t₀` to `t₁` the means of its value over the sites change by what the mean
flux of the step brings through their sides, and by the mean of the *remainder*, which is the rate
of the course and the divergence of the flux together. Both hold without an error on every grid so
fine that the fluxes are nothing beside its walls (`siteMean_value_sub`).

The scheme lets in what the same means and the velocities of a solve make of the sides. The errors
of a step of the scheme against the course are therefore those of the step before, what the
remainder is off from what is made and lost, and the defects of the sides, `sqError_step_le`. The
errors are those at the sites and in the reservoirs together, `FluidGrid.sqError`.
-/

@[expose] public section

open MeasureTheory Set Matrix
open MicroSimulator.Lattice (Direction)
open scoped ContDiff Gradient RealInnerProductSpace

namespace MicroSimulator

/-- **The square of the error** of the concentrations `c` at the sites and `b` in the reservoirs
against a field `φ`, by volume. -/
noncomputable def FluidGrid.sqError {σ : Type*} (g : FluidGrid ℝ) (o : ℝ³) (device : Device σ)
    (φ : ℝ³ → ℝ) (c : g.FluidSite → ℝ) (b : ℕ → ℝ) : ℝ :=
  (∏ a, g.h a) * ∑ i, (c i - g.siteMean o φ i) ^ 2 +
    ∑ j ∈ device.reservoirs.held,
      (device.reservoirs.size j : ℝ) * (b j - φ (device.reservoirs.mouth j)) ^ 2

/-- **The amount** of the concentrations `c` at the sites and `b` in the reservoirs, whatever their
sign. -/
noncomputable def FluidGrid.amount {σ : Type*} (g : FluidGrid ℝ) (device : Device σ)
    (c : g.FluidSite → ℝ) (b : ℕ → ℝ) : ℝ :=
  (∏ a, g.h a) * ∑ i, |c i| +
    ∑ j ∈ device.reservoirs.held, (device.reservoirs.size j : ℝ) * |b j|

/-- It is not negative. -/
theorem FluidGrid.sqError_nonneg {σ : Type*} {g : FluidGrid ℝ} {o : ℝ³} {device : Device σ}
    (h_pos : ∀ a, 0 < g.h a) (φ : ℝ³ → ℝ) (c : g.FluidSite → ℝ) (b : ℕ → ℝ) :
    0 ≤ g.sqError o device φ c b := by
  have := Finset.prod_nonneg fun a (_ : a ∈ Finset.univ) => (h_pos a).le
  unfold sqError
  positivity

/-- An amount is not negative. -/
theorem FluidGrid.amount_nonneg {σ : Type*} {g : FluidGrid ℝ} {device : Device σ}
    (h_pos : ∀ a, 0 < g.h a) (c : g.FluidSite → ℝ) (b : ℕ → ℝ) : 0 ≤ g.amount device c b := by
  have := Finset.prod_nonneg fun a (_ : a ∈ Finset.univ) => (h_pos a).le
  unfold amount
  positivity

/-- Where no concentration is of a size above `e`, the amount is at most what `e` would be. -/
theorem FluidGrid.amount_le {σ : Type*} {g : FluidGrid ℝ} {device : Device σ}
    (h_pos : ∀ a, 0 < g.h a) {c : g.FluidSite → ℝ} {b : ℕ → ℝ} {e : ℝ} (sites : ∀ i, |c i| ≤ e)
    (tanks : ∀ j ∈ device.reservoirs.held, |b j| ≤ e) : g.amount device c b ≤
      ((∏ a, g.h a) * Fintype.card g.FluidSite +
        ∑ j ∈ device.reservoirs.held, (device.reservoirs.size j : ℝ)) * e := by
  have V_nonneg := Finset.prod_nonneg fun a (_ : a ∈ Finset.univ) => (h_pos a).le
  have fluid := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) =>
    sites i) V_nonneg
  have held := Finset.sum_le_sum fun j (mem : j ∈ device.reservoirs.held) =>
    mul_le_mul_of_nonneg_left (tanks j mem) (NNReal.coe_nonneg (device.reservoirs.size j))
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc] at fluid
  rw [← Finset.sum_mul] at held
  rw [add_mul]
  exact add_le_add fluid held

/-- The amount of a difference is no more than by way of a third. -/
theorem FluidGrid.amount_sub_le {σ : Type*} {g : FluidGrid ℝ} {device : Device σ}
    (h_pos : ∀ a, 0 < g.h a) (c c' c'' : g.FluidSite → ℝ) (b b' b'' : ℕ → ℝ) :
    g.amount device (fun i => c i - c'' i) (fun j => b j - b'' j) ≤
      g.amount device (fun i => c i - c' i) (fun j => b j - b' j) +
        g.amount device (fun i => c' i - c'' i) (fun j => b' j - b'' j) := by
  have sites := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) =>
    abs_sub_le (c i) (c' i) (c'' i)) (Finset.prod_nonneg fun a (_ : a ∈ Finset.univ) =>
      (h_pos a).le)
  have tanks := Finset.sum_le_sum fun j (_ : j ∈ device.reservoirs.held) =>
    mul_le_mul_of_nonneg_left (abs_sub_le (b j) (b' j) (b'' j))
      (NNReal.coe_nonneg (device.reservoirs.size j))
  simp only [mul_add, Finset.sum_add_distrib] at sites tanks
  unfold amount
  linarith

namespace Device.SmoothCourse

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

omit [Fintype ι] in
/-- **The mean fluxes are still beside the walls** of every fine grid, whatever the step. -/
theorem exists_isStillBeside_fluxOver : ∃ δ > 0, ∀ g : FluidGrid ℝ, ∑ a, g.h a ≤ δ →
    ∀ t₀ t₁, g.IsStillBeside device (course.fluxOver t₀ t₁) := by
  obtain ⟨δ, δ_pos, still⟩ := FluidGrid.exists_isStillBeside (device := device)
    (fun b => (course.testFlux b).compact) fun b => (course.testFlux b).sealed
  refine ⟨δ, δ_pos, fun g h_le t₀ t₁ x near => ⟨?_, ?_⟩⟩
  · simp only [fluxOver, Finset.sum_apply, Pi.smul_apply]
    exact Finset.sum_eq_zero fun b _ => by rw [(still g h_le b x near).1, smul_zero]
  · have each (b : κ) := ((course.testFlux b).smooth.differentiable (by simp) x).hasFDerivAt
    rw [fluxOver, (HasFDerivAt.sum fun b _ => (each b).const_smul
      ((∫ t in t₀..t₁, course.share b t) / (t₁ - t₀))).fderiv]
    exact Finset.sum_eq_zero fun b _ => by rw [(still g h_le b x near).2, smul_zero]

omit [Fintype κ] in
/-- **The value of the course is a test field**, and the state is the field with its gradient. -/
theorem exists_test_value (t : ℝ) :
    ∃ test : device.IsTestSolute (∑ a, course.weight a t • course.stand a) (course.value t),
      test.pair = course.state t := by
  have same : course.value t = ∑ a, course.weight a t • course.field a := by
    funext x
    simp [value, Finset.sum_apply]
  rw [same]
  exact IsTestSolute.exists_sum _ _ course.test

omit [Fintype κ] in
/-- It is continuous. -/
theorem continuous_value (t : ℝ) : Continuous (course.value t) :=
  (course.exists_test_value t).choose.smooth.continuous

variable {axis : σ → Fin 3} {g : FluidGrid ℝ} {o : ℝ³} {P : σ → ℝ} {held : g.shape.Face → ℝ}

/-- **The means over the sites change by the mean flux** and the mean of the remainder. -/
theorem siteMean_value_sub (laid : g.IsLaidOver o device axis P held) (h_pos : ∀ a, 0 < g.h a)
    {t₀ t₁ : ℝ} (still : g.IsStillBeside device (course.fluxOver t₀ t₁)) (i : g.FluidSite) :
    (g.siteMean o (course.value t₁) i - g.siteMean o (course.value t₀) i) / (t₁ - t₀) =
      ∑ d, -g.sideVelocity (g.faceMean o fun a x => course.fluxOver t₀ t₁ x a) i d / g.h d.1 +
        g.siteMean o (course.remainderOver t₀ t₁) i := by
  have test := course.isTestFlux_fluxOver t₀ t₁
  have carried : ∑ d, g.sideVelocity (g.faceMean o fun a x => course.fluxOver t₀ t₁ x a) i d /
      g.h d.1 = g.siteMean o (div (course.fluxOver t₀ t₁)) i := by
    rw [FluidGrid.sum_sideVelocity_div (fun x idle => by simp [FluidGrid.faceMean, idle]),
      laid.D_mulVec_faceMean_apply h_pos (test.smooth.of_le (by simp)) test.compact
        still i.2, FluidGrid.siteMean_eq h_pos _ test.continuous_div]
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

/-- **What a scheme makes of a reservoir** in a step, against what the course does. The reservoir is
fed `made` and keeps the share `kept`, and the course changes there by what its mean flux brings on
the grid and by a rest. -/
noncomputable def restAt (g : FluidGrid ℝ) (o : ℝ³)
    (behind : g.FluidSite → Direction → Behind g.FluidSite σ) (t₀ t₁ : ℝ) (kept made : ℕ → ℝ)
    (j : ℕ) : ℝ :=
  kept j * (made j - ((course.value t₁ (device.reservoirs.mouth j) -
      course.value t₀ (device.reservoirs.mouth j)) / (t₁ - t₀) -
    (device.reservoirs.size j : ℝ)⁻¹ * g.passesOnto device.reservoirs.behind behind
      (g.faceMean o fun a x => course.fluxOver t₀ t₁ x a) j)) -
    (1 - kept j) / (t₁ - t₀) * course.value t₁ (device.reservoirs.mouth j)

/-- **The errors of a step of the scheme against the course**, by the sums of their squares. A flux
`F` between the sites may come with the step. -/
theorem sqError_step_le (apart : device.reservoirs.AreApart)
    (laid : g.IsLaidOver o device axis P held) (h_pos : ∀ a, 0 < g.h a)
    {behind : g.FluidSite → Direction → Behind g.FluidSite σ} (backs : g.Backs o device behind)
    {grid : TransportGrid g.FluidSite} {D : g.FluidSite → Direction → ℝ} {U : g.shape.Face → ℝ}
    {lam : g.FluidSite → ℝ} (laid' : IsLaid grid behind D g.h (g.sideVelocity U) lam) {α : ℝ}
    (α_pos : 0 < α) (D_ge : ∀ i d, α ≤ D i d) (lam_nonneg : ∀ i, 0 ≤ lam i) {t₀ t₁ δ : ℝ}
    (flux_still : g.IsStillBeside device (course.fluxOver t₀ t₁)) (later : t₀ < t₁)
    (short : t₁ - t₀ ≤ 1 / 32) (δ_nonneg : 0 ≤ δ)
    (conserves : ∀ i, -δ ≤ ∑ d, g.sideVelocity U i d / g.h d.1) {C₀ : ℝ} (C₀_nonneg : 0 ≤ C₀)
    (short' : C₀ * (t₁ - t₀) ≤ 1 / 8) {kept made b b' : ℕ → ℝ}
    {level : σ → ℝ} {c c' m f : g.FluidSite → ℝ} {F : g.FluidSite → Direction → ℝ}
    (passed : IsBetween behind F)
    (exchanged : IsExchanged device.reservoirs.behind behind device.reservoirs.held
      (fun j => device.reservoirs.size j) (∏ a, g.h a) C₀ D g.h (g.sideVelocity U) (t₁ - t₀) kept
        made c' b b')
    (step : ∀ i, (c' i - c i) / (t₁ - t₀) = grid.rate c' (fun j => m j +
      ∑ d, sideFeed (D j) g.h (g.sideVelocity U j) (portLevel device.reservoirs.behind level b)
        (behind j) d) i + (f i + ∑ d, F i d / g.h d.1)) :
    (1 - (t₁ - t₀) * δ) * g.sqError o device (course.value t₁) c' b' ≤
      (∏ a, g.h a) * ∑ i, (c i - g.siteMean o (course.value t₀) i + (t₁ - t₀) *
        (m i - lam i * g.siteMean o (course.value t₁) i + f i -
          g.siteMean o (course.remainderOver t₀ t₁) i)) ^ 2 +
        (1 + (10 + 2 * C₀ + 2 * C₀ ^ 2) * (t₁ - t₀)) * ∑ j ∈ device.reservoirs.held,
          (device.reservoirs.size j : ℝ) *
            (b j - course.value t₀ (device.reservoirs.mouth j)) ^ 2 +
        (10 + 2 * C₀ + 2 * C₀ ^ 2) * ∑ j ∈ device.reservoirs.held,
          (device.reservoirs.size j : ℝ) * (course.value t₁ (device.reservoirs.mouth j) -
            course.value t₀ (device.reservoirs.mouth j)) ^ 2 +
        2 * (t₁ - t₀) * ∑ j ∈ device.reservoirs.held,
          (device.reservoirs.size j : ℝ) * course.restAt g o behind t₀ t₁ kept made j ^ 2 +
        32 * (t₁ - t₀) * (((∏ a, g.h a) * ∑ i, ∑ d, (g.sideDefect o behind
          (portLevel device.reservoirs.behind level fun j =>
            course.value t₁ (device.reservoirs.mouth j)) D (course.value t₁)
              (course.fluxOver t₀ t₁) U i d + F i d) ^ 2) / α) := by
  have idle (x) (none : g.carries x = false) :
      g.faceMean o (fun a x => course.fluxOver t₀ t₁ x a) x = 0 := by
    simp [FluidGrid.faceMean, none]
  have all := laid'.sum_sq_le α_pos D_ge lam_nonneg (sub_pos.mpr later) short conserves apart.1
    (Finset.prod_pos fun a _ => h_pos a) C₀_nonneg short' exchanged step
    (φ := fun i => g.siteMean o (course.value t₀) i)
    (φ' := fun i => g.siteMean o (course.value t₁) i)
    (ψ := fun j => course.value t₀ (device.reservoirs.mouth j))
    (ψ' := fun j => course.value t₁ (device.reservoirs.mouth j))
    (r := fun i => g.siteMean o (course.remainderOver t₀ t₁) i + ∑ d, F i d / g.h d.1)
    (R := fun j => (course.value t₁ (device.reservoirs.mouth j) -
        course.value t₀ (device.reservoirs.mouth j)) / (t₁ - t₀) -
      (device.reservoirs.size j : ℝ)⁻¹ * g.passesOnto device.reservoirs.behind behind
        (g.faceMean o fun a x => course.fluxOver t₀ t₁ x a) j)
    (y := fun i d =>
      -g.sideVelocity (g.faceMean o fun a x => course.fluxOver t₀ t₁ x a) i d - F i d)
    (fun i => by
      rw [course.siteMean_value_sub laid h_pos flux_still i]
      simp only [sub_div, Finset.sum_sub_distrib]
      ring) (fun j _ => ?_)
    (fun i j d there => by
      simp only [backs.sideVelocity_back _ there, passed.back i j d there]
      ring)
    fun i d here => by
      simp only [backs.sideVelocity_wall idle here, passed.only i d (by simp [here]), neg_zero,
        sub_zero]
  · have less := mul_nonneg (sub_pos.mpr later).le δ_nonneg
    have reservoirs_nonneg : 0 ≤ ∑ j ∈ device.reservoirs.held, (device.reservoirs.size j : ℝ) *
        (b' j - course.value t₁ (device.reservoirs.mouth j)) ^ 2 := by positivity
    have := mul_nonneg less reservoirs_nonneg
    refine le_trans ?_ (all.trans_eq ?_)
    · unfold FluidGrid.sqError
      linarith
    · have side (a b f : ℝ) : a - (-b - f) = a + b + f := by ring
      have site (a b f r : ℝ) : a + (b + f) - (r + f) = a + b - r := by ring
      simp only [FluidGrid.sideDefect, restAt, side, site]
  · have none : ∑ t ∈ sidesOnto device.reservoirs.behind behind j, F t.1 t.2 / g.h t.2.1 = 0 :=
      Finset.sum_eq_zero fun t t_mem => by
        classical
        unfold sidesOnto at t_mem
        obtain ⟨p, there, -⟩ := (Finset.mem_filter.mp t_mem).2
        rw [passed.only t.1 t.2 (by simp [there]), zero_div]
    simp only [FluidGrid.passesOnto, sub_div, neg_div, Finset.sum_neg_distrib,
      Finset.sum_sub_distrib, none]
    ring

end Device.SmoothCourse

end MicroSimulator
