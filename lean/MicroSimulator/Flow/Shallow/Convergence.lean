module

public import MicroSimulator.Flow.Resolved.Corners /- leak -/
public import MicroSimulator.Flow.Resolved.Extend /- extend -/
public import MicroSimulator.Flow.Shallow.Pressure /- exists_pressure -/
public import MicroSimulator.Flow.Shallow.System /- shallowVelocity -/
public import MicroSimulator.Flow.Shallow.WeakFlow /- IsShallowFlow -/
public import MicroSimulator.Flow.Stokes.Blend /- blends -/
public import MicroSimulator.Flow.Stokes.Carriers /- exists_shares, IsApproached -/
public import MicroSimulator.Flow.Stokes.Snug /- setIntegral_norm_sq_le -/
public import MicroSimulator.Flow.Stokes.WeakFlow /- entering_toMotion -/

/-!
# The shallow solver converges to the shallow flow

The shallow solver finds a velocity on each face of a grid. This module proves that these
velocities, extended over the sites, approach the flow of the model in the mean square as the grid
is refined, `converges_to_shallow_flows`. The resistance may jump, as it does where the depth steps,
and so may the flow.

Let `u` be the flow of the model, `φ` a test velocity near it, and `E` the velocities of the solver
less the means of `φ` over the faces. The flow has a pressure, and there is a smooth one, `q`, whose
slope is near what the cells push with less what resists the fluid,
`Device.IsShallowFlow.exists_pressure`. The slope of `q` does on `E`, extended over the sites, what
the ports do by its levels. The solver has a law of its own against `E`. The two differ in what a
site makes of the resistance and of the force, in `u` less `φ`, in the slope of `q`, and in the
volume that the solver loses, so the resistance takes no more of `E` than these do,
`IsShallowSolve.size_sq_le`. Here a face stands for the half site on each side of it. Two halves
resist in series, which is why the mobility of a face is the harmonic mean of those of its sites.

A solve stops when it leaks little, not when it leaks nothing. The volume that it loses counts with
the pressure at which it is lost, `FluidGrid.leak`, since that is the work that it does.

A port may state a speed in place of a pressure. Then `φ` is made to bring in what the flow does,
with small shares of a few other test velocities, `Device.exists_shares`, so that `E` brings in next
to nothing there and the unknown pressure does next to no work.

The theorem asks one thing of the device: that test velocities come near every velocity that
conserves volume, `Device.IsApproached`. It holds wherever the walls can be drawn off the fluid,
`Device.isApproached_of_drawsOff`.
-/

@[expose] public section

open Filter MeasureTheory Set Topology Matrix
open MicroSimulator.Lattice (Direction)
open scoped ContDiff Gradient RealInnerProductSpace

/-- The unit interval. -/
local notation "I" => unitInterval

namespace MicroSimulator

variable {σ : Type*} {device : Device σ}

namespace FluidGrid

/-- **A solve of the shallow flow** on a grid that fills a device whose ports hold the pressures
`P`. The fluid is resisted by `r` and pushed by `s`, and a site by the inverse of its mobility `m`
and by `pushes`, which differ from these by at most `e` within the site. -/
structure IsShallowSolve (g : FluidGrid ℝ) (o : ℝ³) (device : Device σ) (P : σ → ℝ) (r : ℝ³ → ℝ)
    (s : ℝ³ → ℝ³) (m : g.shape.Sites → ℝ) (held : g.shape.Face → ℝ)
    (pushes : Fin 3 → g.shape.Sites → ℝ) (e : ℝ) (Q : g.shape.Sites → ℝ) : Prop where
  /-- every spacing is positive -/
  h_pos : ∀ a, 0 < g.h a
  /-- the grid fills the device -/
  fills : g.Fills o device P held
  /-- the fluid can move in every site -/
  m_pos : ∀ t, g.fluid t → 0 < m t
  /-- the resistance is that of the flow -/
  resists : ∀ t, g.fluid t → ∀ x ∈ g.tile o t, |r x - (m t)⁻¹| ≤ e
  /-- so is the force -/
  pushed : ∀ t, g.fluid t → ∀ a, ∀ x ∈ g.tile o t, |s x a - pushes a t| ≤ e
  /-- what enters a site leaves it, but for little -/
  leaks : g.leak (g.shallowVelocity m Q held pushes) Q ≤ e

variable {g : FluidGrid ℝ} {o : ℝ³} {P P' : σ → ℝ} {r : ℝ³ → ℝ} {s : ℝ³ → ℝ³}
  {m Q : g.shape.Sites → ℝ} {held : g.shape.Face → ℝ} {pushes : Fin 3 → g.shape.Sites → ℝ} {e : ℝ}

/-- **The half sites beside the faces** fill the device three times, once for each axis. -/
theorem Fills.prod_mul_sum_halvesBeside_le (fills : g.Fills o device P held)
    (h_pos : ∀ a, 0 < g.h a) (bounded : Bornology.IsBounded device.Ω) :
    (∏ a, g.h a) * ∑ x, g.halvesBeside 1 x ≤ 3 * volume.real device.Ω := by
  have total := sum_halvesBeside_mul (g := g) (fun _ => 1) 1
  simp only [Pi.one_apply, mul_one, add_self_div_two, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul] at total
  change (∏ a, g.h a) * ∑ x, g.halvesBeside 1 x ≤ _
  rw [total]
  have within : ⋃ t ∈ Finset.univ.filter (g.fluid ·), g.tile o t ⊆ device.Ω :=
    iUnion₂_subset fun t t_mem => fills.inside t (Finset.mem_filter.mp t_mem).2
  have filled := measureReal_mono (μ := volume) within bounded.measure_lt_top.ne
  rw [measureReal_biUnion_finset (fun t _ t' _ other => disjoint_tile h_pos other)
    (fun t _ => isOpen_boxRegion.measurableSet)
    fun t _ => (isBounded_boxRegion _ _).measure_lt_top.ne] at filled
  simp only [volume_tile h_pos, Finset.sum_const, nsmul_eq_mul] at filled
  push_cast
  linarith

/-- No half site is negative. -/
theorem halvesBeside_nonneg {f : g.shape.Sites → ℝ} (nonneg : ∀ t, g.fluid t → 0 ≤ f t)
    (x : g.shape.Face) : 0 ≤ g.halvesBeside f x := by
  have each (side : Option g.shape.Sites) : 0 ≤ (side.filter g.fluid).elim 0 f := by
    cases side with
    | none => simp
    | some t => by_cases fluid : g.fluid t <;> simp [Option.filter, fluid, nonneg]
  exact div_nonneg (add_nonneg (each _) (each _)) zero_le_two

/-- **The size of velocities**, each counted by the half sites beside its face: the root of what
their squares add up to by volume. -/
noncomputable def size (g : FluidGrid ℝ) (E : g.shape.Face → ℝ) : ℝ :=
  √((∏ a, g.h a) * ∑ x, g.halvesBeside 1 x * E x ^ 2)

/-- **What the velocities add up to** is bounded by their size. -/
theorem Fills.sum_abs_le_size (fills : g.Fills o device P held) (h_pos : ∀ a, 0 < g.h a)
    (bounded : Bornology.IsBounded device.Ω) (E : g.shape.Face → ℝ) :
    (∏ a, g.h a) * ∑ x, g.halvesBeside 1 x * |E x| ≤ √(3 * volume.real device.Ω) * g.size E := by
  have V_nonneg : 0 ≤ ∏ a, g.h a := Finset.prod_nonneg fun a _ => (h_pos a).le
  have half (x : g.shape.Face) : 0 ≤ g.halvesBeside 1 x :=
    halvesBeside_nonneg (fun _ _ => zero_le_one) x
  have schwarz := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun x => √(g.halvesBeside 1 x)) fun x => √(g.halvesBeside 1 x) * |E x|
  simp only [← mul_assoc, Real.mul_self_sqrt (half _), mul_pow, Real.sq_sqrt (half _), sq_abs]
    at schwarz
  rw [size, ← Real.sqrt_mul (by positivity)]
  refine Real.le_sqrt_of_sq_le ?_
  have wide := fills.prod_mul_sum_halvesBeside_le h_pos bounded
  have energy : 0 ≤ (∏ a, g.h a) * ∑ x, g.halvesBeside 1 x * E x ^ 2 :=
    mul_nonneg V_nonneg (Finset.sum_nonneg fun x _ => mul_nonneg (half x) (sq_nonneg _))
  calc _ = (∏ a, g.h a) ^ 2 * (∑ x, g.halvesBeside 1 x * |E x|) ^ 2 := mul_pow _ _ _
    _ ≤ (∏ a, g.h a) ^ 2 * ((∑ x, g.halvesBeside 1 x) * ∑ x, g.halvesBeside 1 x * E x ^ 2) :=
      mul_le_mul_of_nonneg_left schwarz (sq_nonneg _)
    _ = ((∏ a, g.h a) * ∑ x, g.halvesBeside 1 x) *
        ((∏ a, g.h a) * ∑ x, g.halvesBeside 1 x * E x ^ 2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right wide energy

/-- **The velocities extended over the sites are no larger** than their size. -/
theorem Fills.sqrt_extend_le (fills : g.Fills o device P held) (h_pos : ∀ a, 0 < g.h a)
    (E : g.shape.Face → ℝ) : √(∫ x in device.Ω, ‖g.extend o E x‖ ^ 2) ≤ g.size E :=
  Real.sqrt_le_sqrt (fills.setIntegral_norm_extend_sq_le h_pos)

/-- **The mean of a steady velocity over a side of a site** is near its value in the site. -/
theorem Fills.abs_sub_faceMean_le (fills : g.Fills o device P held) (h_pos : ∀ a, 0 < g.h a)
    {φ : ℝ³ → ℝ³} (test : device.IsTestVelocity φ) {η : ℝ}
    (steady : ∀ x y, dist x y ≤ ∑ a, g.h a → ‖φ x - φ y‖ ≤ η) {t : g.shape.Sites}
    (fluid : g.fluid t) (d : Direction) {x : ℝ³} (x_mem : x ∈ g.tile o t) :
    |φ x d.1 - g.faceMean o (fun a x => φ x a) (g.sideOf t d)| ≤ η := by
  have change (θ : Fin 3 → I) : ‖φ x - φ (g.onFace o (g.sideOf t d) θ)‖ ≤ η :=
    steady _ _ (dist_le_of_mem_closure_tile h_pos (subset_closure x_mem)
      (onFace_sideOf_mem h_pos t d θ))
  by_cases carries : g.carries (g.sideOf t d)
  · have path : Continuous fun θ => φ (g.onFace o (g.sideOf t d) θ) d.1 :=
      (PiLp.continuous_apply 2 _ d.1).comp (test.smooth.continuous.comp
        ((continuous_placeIn _ _ _).comp (by fun_prop)))
    have same : φ x d.1 - g.faceMean o (fun a x => φ x a) (g.sideOf t d) =
        ∫ θ, (φ x d.1 - φ (g.onFace o (g.sideOf t d) θ) d.1) := by
      rw [integral_sub (integrable_const _)
        (path.integrable_of_hasCompactSupport (.of_compactSpace _))]
      simp only [faceMean, ite_eq_left carries, integral_const, probReal_univ, one_smul]
      rfl
    rw [same]
    exact Cube.abs_integral_le (.of_forall fun θ =>
      (PiLp.norm_apply_le (φ x - φ _) d.1).trans (change θ))
  · have wall := fills.closed t d fluid (by simpa using carries) middle
    have near := change middle
    rw [test.eq_zero wall, sub_zero] at near
    simpa [faceMean, carries] using (PiLp.norm_apply_le (φ x) d.1).trans near

/-- **So the means, extended over the sites, are near the velocity.** -/
theorem Fills.ae_norm_extend_faceMean_sub_le (fills : g.Fills o device P held)
    (h_pos : ∀ a, 0 < g.h a) {φ : ℝ³ → ℝ³} (test : device.IsTestVelocity φ) {η : ℝ}
    (steady : ∀ x y, dist x y ≤ ∑ a, g.h a → ‖φ x - φ y‖ ≤ η) :
    ∀ᵐ x ∂volume.restrict device.Ω,
      ‖g.extend o (g.faceMean o fun a x => φ x a) x - φ x‖ ≤ 3 * η := by
  rw [← Measure.restrict_congr_set fills.iUnion_tile_ae_eq]
  filter_upwards [ae_restrict_mem (Finset.measurableSet_biUnion _ fun t _ =>
    isOpen_boxRegion.measurableSet)] with x x_mem
  obtain ⟨t, t_mem, x_mem⟩ := mem_iUnion₂.mp x_mem
  have fluid := (Finset.mem_filter.mp t_mem).2
  have η_nonneg : 0 ≤ η := (abs_nonneg _).trans
    (fills.abs_sub_faceMean_le h_pos test steady fluid (0, false) x_mem)
  have each (a : Fin 3) : ‖(g.extend o (g.faceMean o fun a x => φ x a) x - φ x) a‖ ≤ η := by
    obtain ⟨nonneg, le_one⟩ := shareIn_mem h_pos x_mem a
    have low := abs_le.mp (fills.abs_sub_faceMean_le h_pos test steady fluid (a, false) x_mem)
    have high := abs_le.mp (fills.abs_sub_faceMean_le h_pos test steady fluid (a, true) x_mem)
    simp only [sideOf, ↓reduceIte, Bool.false_eq_true] at low high
    rw [extend_eq h_pos fluid x_mem, Real.norm_eq_abs, abs_le]
    simp only [acrossSite, PiLp.sub_apply]
    constructor <;> nlinarith
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  rw [EuclideanSpace.norm_sq_eq]
  refine (Finset.sum_le_sum fun a _ => pow_le_pow_left₀ (norm_nonneg _) (each a) 2).trans ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  nlinarith [sq_nonneg η]

/-- **The law of the solver** against other velocities: the resistance of the half sites does on
them what the pressures of the ports and the pushes of the cells do, and what its own pressure does
on the volume that they lose. -/
theorem IsShallowSolve.balance (solve : g.IsShallowSolve o device P r s m held pushes e Q)
    {E : g.shape.Face → ℝ} (idle : ∀ x, g.carries x = false → E x = 0) :
    ∑ x, g.halvesBeside (fun t => (m t)⁻¹) x * g.shallowVelocity m Q held pushes x * E x =
      ∑ x, E x * g.force 0 held 0 x + ∑ x, g.halvesBeside (pushes x.1) x * E x +
        ∑ t, Q t * (g.D *ᵥ E) t := by
  have lost : (g.G *ᵥ Q) ⬝ᵥ E = -∑ t, Q t * (g.D *ᵥ E) t := by
    rw [G, neg_mulVec, mulVec_transpose, neg_dotProduct, ← dotProduct_mulVec]
    rfl
  have each (x : g.shape.Face) :
      g.halvesBeside (fun t => (m t)⁻¹) x * g.shallowVelocity m Q held pushes x * E x =
        E x * g.force 0 held 0 x + g.halvesBeside (pushes x.1) x * E x - (g.G *ᵥ Q) x * E x := by
    by_cases carries : g.carries x
    · rw [halvesBeside_inv_mul_shallowVelocity solve.m_pos carries (solve.fills.clear x carries),
        force_eq g Q held 0 carries (solve.fills.clear x carries)]
      ring
    · simp [idle x (by simpa using carries)]
  rw [Finset.sum_congr rfl fun x _ => each x, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  change _ - (g.G *ᵥ Q) ⬝ᵥ E = _
  rw [lost, sub_neg_eq_add]

/-- The two laws and the bounds on what each leaves, put together. -/
private theorem gather {F W C J K L l N Y a b c d : ℝ} (law : J = -W - l) (told : K - C ≤ Y)
    (split : K = -N - J) (first : |N| ≤ a) (second : Y ≤ b) (third : F - W ≤ c)
    (fourth : L + |l| ≤ d) : F + L - C ≤ a + b + c + d := by
  have := (abs_le.mp first).2
  have := neg_abs_le l
  linarith

/-- **The square-integrable field in the fluid** is no larger than the field. -/
private theorem sqrt_setIntegral_le_norm (f : Lp ℝ³ 2 device.volume) :
    √(∫ x in device.Ω, ‖f x‖ ^ 2) ≤ ‖f‖ := by
  refine (Real.sqrt_le_left (norm_nonneg _)).mpr ?_
  exact Device.setIntegral_norm_sq_le f

variable {least most A η : ℝ}

/-- **The mean square of three errors.** -/
private theorem setIntegral_norm_add_add_sq_le {Ω : Set ℝ³} {f₁ f₂ f₃ : ℝ³ → ℝ³}
    (first : MemLp f₁ 2 (volume.restrict Ω)) (second : MemLp f₂ 2 (volume.restrict Ω))
    (third : MemLp f₃ 2 (volume.restrict Ω)) {c : ℝ} (le₁ : ∫ x in Ω, ‖f₁ x‖ ^ 2 ≤ c ^ 2)
    (le₂ : ∫ x in Ω, ‖f₂ x‖ ^ 2 ≤ c ^ 2) (le₃ : ∫ x in Ω, ‖f₃ x‖ ^ 2 ≤ c ^ 2) :
    ∫ x in Ω, ‖f₁ x + f₂ x + f₃ x‖ ^ 2 ≤ 9 * c ^ 2 := by
  have square₁ := first.integrable_norm_pow two_ne_zero
  have square₂ := second.integrable_norm_pow two_ne_zero
  have square₃ := third.integrable_norm_pow two_ne_zero
  have two : Integrable (fun x => ‖f₁ x‖ ^ 2 + ‖f₂ x‖ ^ 2) (volume.restrict Ω) :=
    square₁.add square₂
  have most : ∫ x in Ω, ‖f₁ x + f₂ x + f₃ x‖ ^ 2 ≤
      ∫ x in Ω, 3 * (‖f₁ x‖ ^ 2 + ‖f₂ x‖ ^ 2 + ‖f₃ x‖ ^ 2) := by
    refine integral_mono_of_nonneg (.of_forall fun x => sq_nonneg _)
      ((two.add square₃).const_mul 3) (.of_forall fun x => ?_)
    have whole := (norm_add_le (f₁ x + f₂ x) (f₃ x)).trans
      (add_le_add_left (norm_add_le (f₁ x) (f₂ x)) _)
    have := pow_le_pow_left₀ (norm_nonneg _) whole 2
    simp only
    nlinarith [sq_nonneg (‖f₁ x‖ - ‖f₂ x‖), sq_nonneg (‖f₁ x‖ - ‖f₃ x‖),
      sq_nonneg (‖f₂ x‖ - ‖f₃ x‖)]
  refine most.trans ?_
  rw [integral_const_mul, integral_add two square₃, integral_add square₁ square₂]
  linarith

/-- What holds in the device holds in its fluid. -/
private theorem ae_in_fluid {p : ℝ³ → Prop} (holds : ∀ᵐ x ∂device.volume, p x) :
    ∀ᵐ x ∂volume.restrict device.Ω, p x := by
  rw [← device.restrict_volume]
  exact ae_restrict_of_ae holds

/-- A field of finite energy has one in the fluid. -/
private theorem memLp_in_fluid (v : Lp ℝ³ 2 device.volume) :
    MemLp v 2 (volume.restrict device.Ω) := by
  rw [← device.restrict_volume]
  exact (Lp.memLp v).restrict _

/-- A flow less a test velocity, in the fluid. -/
private theorem ae_sub_test_eq (u : Lp ℝ³ 2 device.volume) {φ : ℝ³ → ℝ³}
    (test : device.IsTestVelocity φ) : ∀ᵐ x ∂volume.restrict device.Ω,
      (device.inFluid u - test.toMotion.fst) x = u x - φ x := by
  filter_upwards [ae_in_fluid test.coeFn_fst, ae_in_fluid (Lp.coeFn_sub (device.inFluid u)
    test.toMotion.fst), Device.inFluid_ae_eq u, ae_restrict_mem device.open_Ω.measurableSet]
    with x x_eq less cut x_mem
  rw [less, Pi.sub_apply, x_eq, cut, indicator_of_mem x_mem]

section Forces

variable {u f : Lp ℝ³ 2 device.volume} (measurable : Measurable r)
  (r_le : ∀ᵐ x ∂volume.restrict device.Ω, ‖r x‖ ≤ most) (most_nonneg : 0 ≤ most)
include measurable r_le most_nonneg

/-- What resists a velocity of finite energy is one. -/
private theorem memLp_resisted {v : ℝ³ → ℝ³} (mem : MemLp v 2 (volume.restrict device.Ω)) :
    MemLp (fun x => r x • v x) 2 (volume.restrict device.Ω) := by
  refine (mem.const_smul most).mono
    (measurable.aestronglyMeasurable.smul mem.aestronglyMeasurable) ?_
  filter_upwards [r_le] with x le
  rw [norm_smul, Pi.smul_apply, norm_smul, Real.norm_of_nonneg most_nonneg]
  exact mul_le_mul_of_nonneg_right le (norm_nonneg _)

variable (left : ∀ᵐ x ∂volume.restrict device.Ω, f x = s x - r x • u x)
include left

/-- So is what the cells push with. -/
private theorem memLp_push : MemLp s 2 (volume.restrict device.Ω) := by
  refine ((memLp_in_fluid f).add (memLp_resisted measurable r_le most_nonneg
    (memLp_in_fluid u))).ae_eq (left.mono fun x x_eq => ?_)
  rw [Pi.add_apply, x_eq, sub_add_cancel]

/-- **What a smooth pressure leaves over** of the forces on a test velocity. -/
private theorem sqrt_unbalanced_le {φ : ℝ³ → ℝ³} (test : device.IsTestVelocity φ) {q : ℝ³ → ℝ}
    {e : Lp ℝ³ 2 device.volume} (e_eq : e =ᵐ[device.volume] ∇ q) (f₀ : Lp ℝ³ 2 device.volume) :
    √(∫ x in device.Ω, ‖s x - r x • φ x - ∇ q x‖ ^ 2) ≤ ‖f - f₀‖ + ‖device.inFluid f₀ - e‖ +
      most * ‖device.inFluid u - test.toMotion.fst‖ := by
  let v := device.inFluid u - test.toMotion.fst
  have slowed : ∀ᵐ x ∂device.volume, ‖device.Ω.indicator r x • v x‖ ≤ most * ‖v x‖ := by
    rw [← device.restrict_volume, ae_restrict_iff' device.open_Ω.measurableSet] at r_le
    filter_upwards [r_le] with x le
    rw [norm_smul]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    by_cases x_mem : x ∈ device.Ω
    · rw [indicator_of_mem x_mem]
      exact le x_mem
    · rwa [indicator_of_notMem x_mem, norm_zero]
  have slowed_mem : MemLp (fun x => device.Ω.indicator r x • v x) 2 device.volume :=
    (Lp.memLp v).of_le_mul ((measurable.indicator device.open_Ω.measurableSet).aestronglyMeasurable
      |>.smul (Lp.aestronglyMeasurable v)) slowed
  let z := slowed_mem.toLp
  have z_le : ‖z‖ ≤ most * ‖v‖ := by
    refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
    filter_upwards [slowed, slowed_mem.coeFn_toLp] with x le x_eq
    rwa [x_eq]
  let N := device.inFluid (f - f₀) + (device.inFluid f₀ - e) + z
  have N_eq : ∀ᵐ x ∂volume.restrict device.Ω, N x = s x - r x • φ x - ∇ q x := by
    filter_upwards [
      ae_in_fluid (Lp.coeFn_add (device.inFluid (f - f₀) + (device.inFluid f₀ - e)) z),
      ae_in_fluid (Lp.coeFn_add (device.inFluid (f - f₀)) (device.inFluid f₀ - e)),
      ae_in_fluid (Lp.coeFn_sub (device.inFluid f₀) e), ae_in_fluid (Lp.coeFn_sub f f₀),
      Device.inFluid_ae_eq (f - f₀), Device.inFluid_ae_eq f₀, ae_in_fluid e_eq,
      ae_in_fluid slowed_mem.coeFn_toLp, ae_sub_test_eq u test, left,
      ae_restrict_mem device.open_Ω.measurableSet] with x h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ x_eq x_mem
    rw [h₁, Pi.add_apply, h₂, Pi.add_apply, h₃, Pi.sub_apply, h₅, h₄, Pi.sub_apply, h₆, h₇, h₈,
      indicator_of_mem x_mem, h₉, x_eq, smul_sub]
    abel
  have same : ∫ x in device.Ω, ‖s x - r x • φ x - ∇ q x‖ ^ 2 = ∫ x in device.Ω, ‖N x‖ ^ 2 :=
    integral_congr_ae (N_eq.mono fun x x_eq => by simp only [x_eq])
  rw [same]
  refine (sqrt_setIntegral_le_norm N).trans ((norm_add_le _ _).trans (add_le_add
    ((norm_add_le _ _).trans (add_le_add_left (Device.norm_inFluid_le _) _)) z_le))

end Forces

/-- **A solve is near a flow** if it is near the means of a test velocity that is near the flow. -/
private theorem Fills.setIntegral_extend_sub_sq_le (fills : g.Fills o device P held)
    (h_pos : ∀ a, 0 < g.h a) (bounded : Bornology.IsBounded device.Ω) {u : Lp ℝ³ 2 device.volume}
    {φ : ℝ³ → ℝ³} (test : device.IsTestVelocity φ)
    (steady : ∀ x y, dist x y ≤ ∑ a, g.h a → ‖φ x - φ y‖ ≤ η) {U : g.shape.Face → ℝ} {c : ℝ}
    (small : g.size (U - g.faceMean o fun a x => φ x a) ≤ c)
    (change : η * (3 * √(3 * volume.real device.Ω)) ≤ c)
    (near : ‖device.inFluid u - test.toMotion.fst‖ ≤ c) :
    ∫ x in device.Ω, ‖g.extend o U x - u x‖ ^ 2 ≤ 9 * c ^ 2 := by
  have c_nonneg : 0 ≤ c := (norm_nonneg _).trans near
  have η_nonneg : 0 ≤ η := (norm_nonneg _).trans (steady 0 0 (by
    rw [dist_self]
    exact Finset.sum_nonneg fun a _ => (h_pos a).le))
  set E := U - g.faceMean o fun a x => φ x a
  have split (x : ℝ³) : g.extend o U x - u x = g.extend o E x +
      (g.extend o (g.faceMean o fun a x => φ x a) x - φ x) + (φ x - u x) := by
    have whole := extend_add (o := o) E (g.faceMean o fun a x => φ x a) x
    rw [sub_add_cancel] at whole
    rw [whole]
    abel
  have finite : IsFiniteMeasure (volume.restrict device.Ω) :=
    ⟨by simpa using bounded.measure_lt_top⟩
  have fields (V : g.shape.Face → ℝ) : MemLp (g.extend o V) 2 (volume.restrict device.Ω) :=
    memLp_extend bounded
  have smooth : MemLp φ 2 (volume.restrict device.Ω) :=
    (test.smooth.continuous.memLp_of_hasCompactSupport test.compact).restrict _
  simp only [split]
  refine setIntegral_norm_add_add_sq_le (fields E) ((fields _).sub smooth)
    (smooth.sub (memLp_in_fluid u)) ?_ ?_ ?_
  · exact (fills.setIntegral_norm_extend_sq_le h_pos).trans ((Real.sqrt_le_left c_nonneg).mp small)
  · refine (integral_mono_ae (((fields _).sub smooth).integrable_norm_pow two_ne_zero)
      (integrable_const ((3 * η) ^ 2)) ((fills.ae_norm_extend_faceMean_sub_le h_pos test
        steady).mono fun x le => pow_le_pow_left₀ (norm_nonneg _) le 2)).trans ?_
    rw [setIntegral_const, smul_eq_mul]
    have square := pow_le_pow_left₀ (by positivity) change 2
    have root : √(3 * volume.real device.Ω) ^ 2 = 3 * volume.real device.Ω :=
      Real.sq_sqrt (by positivity)
    rw [mul_pow, mul_pow, root] at square
    have : 0 ≤ volume.real device.Ω * η ^ 2 := by positivity
    nlinarith
  · refine le_trans (le_of_eq (integral_congr_ae ?_))
      ((Device.setIntegral_norm_sq_le _).trans (pow_le_pow_left₀ (norm_nonneg _) near 2))
    filter_upwards [ae_sub_test_eq u test] with x x_eq
    rw [x_eq, Pi.sub_apply, norm_sub_rev]

variable [DecidableEq σ] {T : Finset σ}

/-- **A solve is near the means of a test velocity** `φ`, if the slope of a smooth pressure `q`
nearly balances the forces on it. The test velocity brings in what is asked where a port states a
speed, changes by at most `η` over a site, and is at most `A` large. The pressure is at most `M`,
and the ports of the solve hold its levels `θ` up to `l`. What velocities bring in is bounded by
their size and by what they lose, with the factor `C`. -/
theorem IsShallowSolve.size_sq_le (solve : g.IsShallowSolve o device P' r s m held pushes e Q)
    (bounded : Bornology.IsBounded device.Ω) {F : Finset σ}
    (none : ∀ i ∉ F, device.port i = ∅)
    (apart : ∀ i k, i ≠ k → Disjoint (device.port i) (device.port k))
    (measurable : Measurable r) (r_mem : ∀ x ∈ device.Ω, r x ∈ Icc least most)
    (least_pos : 0 < least) (most_nonneg : 0 ≤ most) (e_le : e ≤ least / 2) (e_nonneg : 0 ≤ e)
    (s_mem : MemLp s 2 (volume.restrict device.Ω)) {φ : ℝ³ → ℝ³} (test : device.IsTestVelocity φ)
    (A_nonneg : 0 ≤ A) (φ_le : ∀ x, ‖φ x‖ ≤ A)
    (steady : ∀ x y, dist x y ≤ ∑ a, g.h a → ‖φ x - φ y‖ ≤ η) {q : ℝ³ → ℝ} {θ : σ → ℝ}
    (stands : device.untied.IsTestSolute θ q) {M : ℝ} (q_le : ∀ x, |q x| ≤ M)
    (θ_le : ∀ i ∈ T, |θ i| ≤ M) {κ : ℝ}
    (near : √(∫ x in device.Ω, ‖s x - r x • φ x - ∇ q x‖ ^ 2) ≤ κ) {C l : ℝ} (C_nonneg : 0 ≤ C)
    (reaches : ∀ i ∈ F, ∀ {E : g.shape.Face → ℝ}, (∀ x, g.carries x = false → E x = 0) →
      |g.inflow o device i E| ≤ C * (√(∫ x in device.Ω, ‖g.extend o E x‖ ^ 2) +
        (∏ a, g.h a) * ∑ t, |(g.D *ᵥ E) t|)) (l_nonneg : 0 ≤ l)
    (holds : ∀ i ∈ F, i ∉ T → |P' i - θ i| ≤ l)
    (brings : ∀ i ∈ T, |g.inflow o device i (g.shallowVelocity m Q held pushes) -
      device.entering i test.toMotion.fst| * (1 + |P' i|) ≤ e)
    (some : ∀ i, ∃ χ, device.untied.IsTestSolute (Pi.single i 1) χ) :
    least / 2 * g.size (g.shallowVelocity m Q held pushes - g.faceMean o fun a x => φ x a) ^ 2 ≤
      (κ + (most * η + e * (A + 1)) * √(3 * volume.real device.Ω) + F.card * (l * C)) *
        g.size (g.shallowVelocity m Q held pushes - g.faceMean o fun a x => φ x a) +
          e * (F.card * (l * C + (1 + M)) + (1 + M)) := by
  have finite : IsFiniteMeasure (volume.restrict device.Ω) :=
    ⟨by simpa using bounded.measure_lt_top⟩
  set U := g.shallowVelocity m Q held pushes
  set V := g.faceMean o fun a x => φ x a
  set E := U - V
  have h_pos := solve.h_pos
  have fills := solve.fills
  have H_pos : 0 < ∏ a, g.h a := Finset.prod_pos fun a _ => h_pos a
  have M_nonneg : 0 ≤ M := (abs_nonneg _).trans (q_le 0)
  have size_nonneg : 0 ≤ g.size E := Real.sqrt_nonneg _
  have idle (x : g.shape.Face) (still : g.carries x = false) : E x = 0 := by
    simp [E, U, V, shallowVelocity, faceMean, still]
  have same : g.D *ᵥ E = g.D *ᵥ U := by
    rw [mulVec_sub, fills.D_mulVec_faceMean h_pos test, sub_zero]
  have small := fills.sqrt_extend_le h_pos E
  -- what is lost
  have lost : (∏ a, g.h a) * ∑ t, |(g.D *ᵥ E) t| ≤ e := by
    refine le_trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t _ => ?_) H_pos.le)
      solve.leaks
    rw [same]
    exact le_mul_of_one_le_right (abs_nonneg _) (by linarith [abs_nonneg (Q t)])
  have worked_out : (∏ a, g.h a) * ∑ t, Q t * (g.D *ᵥ E) t +
      M * ((∏ a, g.h a) * ∑ t, |(g.D *ᵥ E) t|) ≤ e * (1 + M) := by
    have whole : (∏ a, g.h a) * ∑ t, Q t * (g.D *ᵥ E) t ≤ e := by
      refine le_trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t _ => ?_) H_pos.le)
        solve.leaks
      rw [same]
      refine (le_abs_self _).trans ?_
      rw [abs_mul, mul_comm]
      exact mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
    have := mul_le_mul_of_nonneg_left lost M_nonneg
    linarith
  -- the pressures of the ports are nearly the levels of the smooth one
  obtain ⟨held', fills', -⟩ := fills.relevel apart none θ
  have amiss (i : σ) (i_mem : i ∈ T) : g.inflow o device i E =
      g.inflow o device i U - device.entering i test.toMotion.fst := by
    obtain ⟨χ, one⟩ := some i
    have split : E = U + (-1 : ℝ) • V := by rw [neg_one_smul, ← sub_eq_add_neg]
    rw [split, inflow_add, inflow_smul, fills.inflow_faceMean h_pos one test,
      test.entering_toMotion one]
    ring
  have driven : (∏ a, g.h a) * ∑ x, E x * g.force 0 held 0 x -
      (∏ a, g.h a) * ∑ x, E x * g.force 0 held' 0 x ≤
        F.card * (l * C * (g.size E + e) + e * (1 + M)) := by
    rw [fills.work_held apart none, fills'.work_held apart none, ← Finset.sum_sub_distrib,
      ← nsmul_eq_mul]
    refine Finset.sum_le_card_nsmul _ _ _ fun i i_mem => ?_
    rw [← sub_mul]
    refine (le_abs_self _).trans ((abs_mul _ _).trans_le ?_)
    have first : 0 ≤ l * C * (g.size E + e) := by positivity
    have second : 0 ≤ e * (1 + M) := by positivity
    by_cases stated : i ∈ T
    · rw [amiss i stated]
      have own := brings i stated
      have level := θ_le i stated
      set y := |g.inflow o device i U - device.entering i test.toMotion.fst|
      have y_nonneg : 0 ≤ y := abs_nonneg _
      have off : |P' i - θ i| ≤ (1 + |P' i|) * (1 + M) := by
        refine (abs_sub _ _).trans ?_
        nlinarith [abs_nonneg (P' i), mul_nonneg (abs_nonneg (P' i)) M_nonneg]
      have := mul_le_mul_of_nonneg_right off y_nonneg
      have := mul_le_mul_of_nonneg_right own (by linarith : 0 ≤ 1 + M)
      nlinarith
    · have reach := (reaches i i_mem idle).trans
        (mul_le_mul_of_nonneg_left (add_le_add small lost) C_nonneg)
      have := mul_le_mul (holds i i_mem stated) reach (abs_nonneg _) l_nonneg
      linarith
  -- what the sites make of the resistance and the force
  have continuous_φ : Continuous φ := test.smooth.continuous
  have r_le : ∀ᵐ x ∂volume.restrict device.Ω, ‖r x‖ ≤ most :=
    (ae_restrict_mem device.open_Ω.measurableSet).mono fun x x_mem =>
      (Real.norm_of_nonneg (least_pos.le.trans (r_mem x x_mem).1)).trans_le (r_mem x x_mem).2
  have φ_mem : MemLp φ 2 (volume.restrict device.Ω) :=
    (continuous_φ.memLp_of_hasCompactSupport test.compact).restrict _
  have moved : MemLp (fun x => r x • φ x) 2 (volume.restrict device.Ω) := by
    refine (φ_mem.const_smul most).mono
      (measurable.aestronglyMeasurable.smul φ_mem.aestronglyMeasurable) ?_
    filter_upwards [r_le] with x le
    rw [norm_smul, Pi.smul_apply, norm_smul, Real.norm_of_nonneg most_nonneg]
    exact mul_le_mul_of_nonneg_right le (norm_nonneg _)
  let c (t : g.shape.Sites) (x : g.shape.Face) : ℝ := (m t)⁻¹ * V x - pushes x.1 t
  have even (t : g.shape.Sites) (fluid : g.fluid t) (d : Direction) (x : ℝ³)
      (x_mem : x ∈ g.tile o t) :
      |(r x • φ x - s x) d.1 - c t (g.sideOf t d)| ≤ most * η + e * (A + 1) := by
    have inside := fills.inside t fluid x_mem
    have mean_le : |V (g.sideOf t d)| ≤ A := by
      simp only [V, faceMean]
      split_ifs
      · exact Cube.abs_integral_le (.of_forall fun θ =>
          (PiLp.norm_apply_le (φ _) d.1).trans (φ_le _))
      · simpa using A_nonneg
    have mean_near : |φ x d.1 - V (g.sideOf t d)| ≤ η :=
      fills.abs_sub_faceMean_le h_pos test steady fluid d x_mem
    have split : (r x • φ x - s x) d.1 - c t (g.sideOf t d) = r x * (φ x d.1 - V (g.sideOf t d)) +
        (r x - (m t)⁻¹) * V (g.sideOf t d) - (s x d.1 - pushes d.1 t) := by
      simp only [c, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      change _ - ((m t)⁻¹ * V (g.sideOf t d) - pushes d.1 t) = _
      ring
    have r_nonneg := least_pos.le.trans (r_mem x inside).1
    have first : |r x * (φ x d.1 - V (g.sideOf t d))| ≤ most * η := by
      rw [abs_mul, abs_of_nonneg r_nonneg]
      exact mul_le_mul (r_mem x inside).2 mean_near (abs_nonneg _) most_nonneg
    have second : |(r x - (m t)⁻¹) * V (g.sideOf t d)| ≤ e * A := by
      rw [abs_mul]
      exact mul_le_mul (solve.resists t fluid x x_mem) mean_le (abs_nonneg _) e_nonneg
    have third := solve.pushed t fluid d.1 x x_mem
    rw [split]
    refine (abs_sub _ _).trans ((add_le_add_left (abs_add_le _ _) _).trans ?_)
    linarith
  have told : (∫ x in device.Ω, ⟪r x • φ x - s x, g.extend o E x⟫) -
      (∏ a, g.h a) * ∑ t with g.fluid t, ∑ a,
        (c t (g.sideOf t (a, false)) * E (g.sideOf t (a, false)) +
          c t (g.sideOf t (a, true)) * E (g.sideOf t (a, true))) / 2 ≤
        (most * η + e * (A + 1)) * ((∏ a, g.h a) * ∑ x, g.halvesBeside 1 x * |E x|) :=
    (abs_le.mp (fills.abs_setIntegral_inner_extend_sub_le h_pos (E := E)
    ((moved.sub s_mem).integrable one_le_two) even)).2
  -- the energy of the difference, by the two laws
  have spent : (∏ a, g.h a) * ∑ x, g.halvesBeside (fun t => (m t)⁻¹) x * E x ^ 2 =
      (∏ a, g.h a) * ∑ x, E x * g.force 0 held 0 x +
        (∏ a, g.h a) * ∑ t, Q t * (g.D *ᵥ E) t - (∏ a, g.h a) * ∑ t with g.fluid t, ∑ a,
        (c t (g.sideOf t (a, false)) * E (g.sideOf t (a, false)) +
          c t (g.sideOf t (a, true)) * E (g.sideOf t (a, true))) / 2 := by
    have own := solve.balance idle
    have resisted := sum_halvesBeside_mul (g := g) (fun _ t => (m t)⁻¹) fun x => V x * E x
    have driven := sum_halvesBeside_mul (g := g) pushes E
    have split (x : g.shape.Face) : g.halvesBeside (fun t => (m t)⁻¹) x * E x ^ 2 =
        g.halvesBeside (fun t => (m t)⁻¹) x * U x * E x -
          g.halvesBeside (fun t => (m t)⁻¹) x * (V x * E x) := by
      simp only [E, Pi.sub_apply]
      ring
    rw [Finset.sum_congr rfl fun x _ => split x, Finset.sum_sub_distrib, own, resisted, driven]
    have turned : ∑ t with g.fluid t, ∑ a, pushes a t *
        ((E ⟨a, g.shape.lowerFace a t⟩ + E ⟨a, g.shape.upperFace a t⟩) / 2) -
          ∑ t with g.fluid t, ∑ a, (m t)⁻¹ * ((V ⟨a, g.shape.lowerFace a t⟩ *
            E ⟨a, g.shape.lowerFace a t⟩ + V ⟨a, g.shape.upperFace a t⟩ *
              E ⟨a, g.shape.upperFace a t⟩) / 2) =
        -∑ t with g.fluid t, ∑ a, (c t (g.sideOf t (a, false)) * E (g.sideOf t (a, false)) +
          c t (g.sideOf t (a, true)) * E (g.sideOf t (a, true))) / 2 := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      simp only [c, sideOf, ↓reduceIte, Bool.false_eq_true]
      ring
    linear_combination (∏ a, g.h a) * turned
  have resisted : least / 2 * g.size E ^ 2 ≤
      (∏ a, g.h a) * ∑ x, g.halvesBeside (fun t => (m t)⁻¹) x * E x ^ 2 := by
    have energy : 0 ≤ (∏ a, g.h a) * ∑ x, g.halvesBeside 1 x * E x ^ 2 :=
      mul_nonneg H_pos.le (Finset.sum_nonneg fun x _ => mul_nonneg
        (halvesBeside_nonneg (fun _ _ => zero_le_one) x) (sq_nonneg _))
    rw [size, Real.sq_sqrt energy, mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ H_pos.le
    have ones := sum_halvesBeside_mul (g := g) (fun _ => 1) fun x => E x ^ 2
    have all := sum_halvesBeside_mul (g := g) (fun _ t => (m t)⁻¹) fun x => E x ^ 2
    rw [ones, all, Finset.mul_sum]
    refine Finset.sum_le_sum fun t t_mem => ?_
    have fluid := (Finset.mem_filter.mp t_mem).2
    have center : placeIn g.h o (Lattice.coordinate t) middle ∈ g.tile o t := by
      intro a
      have := h_pos a
      simp only [placeIn, middle, PiLp.add_apply]
      constructor <;> norm_num <;> nlinarith
    have least_le : least / 2 ≤ (m t)⁻¹ := by
      have off := (abs_le.mp (solve.resists t fluid _ center)).2
      have := (r_mem _ (fills.inside t fluid center)).1
      linarith
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun a _ => ?_
    simp only [Pi.one_apply, one_mul]
    exact mul_le_mul_of_nonneg_right least_le (by positivity)
  -- the smooth pressure works on the difference as the ports do, but for what is lost
  have slope : Continuous (∇ q) := (contDiff_gradient stands.smooth).continuous
  have slope_mem : MemLp (∇ q) 2 (volume.restrict device.Ω) :=
    (slope.memLp_of_hasCompactSupport ((stands.compact.fderiv (𝕜 := ℝ)).comp_left
      (g := (InnerProductSpace.toDual ℝ ℝ³).symm) (by simp))).restrict _
  have E_mem : MemLp (g.extend o E) 2 (volume.restrict device.Ω) := memLp_extend bounded
  have rest_mem : MemLp (fun x => s x - r x • φ x - ∇ q x) 2 (volume.restrict device.Ω) :=
    (s_mem.sub moved).sub slope_mem
  have against {f : ℝ³ → ℝ³} (mem : MemLp f 2 (volume.restrict device.Ω)) :
      IntegrableOn (fun x => ⟪f x, g.extend o E x⟫) device.Ω := by
    refine (L2.integrable_inner (𝕜 := ℝ) mem.toLp E_mem.toLp).congr ?_
    filter_upwards [mem.coeFn_toLp, E_mem.coeFn_toLp] with x x_eq x_eq'
    rw [x_eq, x_eq']
  have split : ∫ x in device.Ω, ⟪r x • φ x - s x, g.extend o E x⟫ =
      -(∫ x in device.Ω, ⟪s x - r x • φ x - ∇ q x, g.extend o E x⟫) -
        ∫ x in device.Ω, ⟪∇ q x, g.extend o E x⟫ := by
    have turned : IntegrableOn (fun x => -⟪s x - r x • φ x - ∇ q x, g.extend o E x⟫) device.Ω :=
      (against rest_mem).neg
    rw [← integral_neg, ← integral_sub turned (against slope_mem)]
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp only [inner_sub_left]
    ring
  have rest := (abs_setIntegral_inner_le rest_mem E_mem).trans
    (mul_le_mul near small (Real.sqrt_nonneg _) ((Real.sqrt_nonneg _).trans near))
  have ω_nonneg : 0 ≤ most * η + e * (A + 1) := by
    have : 0 ≤ η := (norm_nonneg _).trans (steady 0 0 (by
      rw [dist_self]
      exact Finset.sum_nonneg fun a _ => (h_pos a).le))
    positivity
  have whole := gather (fills'.setIntegral_slope_extend h_pos idle stands) told split rest
    (mul_le_mul_of_nonneg_left (fills.sum_abs_le_size h_pos bounded E) ω_nonneg) driven
      ((add_le_add_right (abs_sum_D_mul_setIntegral_le h_pos q_le) _).trans worked_out)
  refine resisted.trans (spent.trans_le (whole.trans_eq ?_))
  ring

/-- A number so small that it makes little of another. -/
private theorem exists_small {q c : ℝ} (q_nonneg : 0 ≤ q) (c_pos : 0 < c) :
    ∃ x > 0, ∀ y, 0 ≤ y → y ≤ x → y * q ≤ c := by
  refine ⟨c / (q + 1), by positivity, fun y _ le => ?_⟩
  refine (mul_le_mul_of_nonneg_right le q_nonneg).trans ?_
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  exact mul_le_mul_of_nonneg_left (by linarith) c_pos.le

/-- What a small error leaves of a square. -/
private theorem le_of_sq_le {a b c S : ℝ} (least_pos : 0 < least) (c_pos : 0 < c)
    (S_nonneg : 0 ≤ S) (le : least / 2 * S ^ 2 ≤ a * S + b) (a_le : a ≤ least * c / 4)
    (b_le : b ≤ least * c ^ 2 / 4) : S ≤ c := by
  by_contra! more
  have first := mul_le_mul_of_nonneg_right a_le S_nonneg
  have S_pos : 0 < S := c_pos.trans more
  have second : 0 < least * (S * (S - c)) := by
    have := sub_pos.mpr more
    positivity
  have third : 0 < least * (c * (S - c)) := by
    have := sub_pos.mpr more
    positivity
  have fourth : 0 < least * (S - c) ^ 2 := by
    have := sub_pos.mpr more
    positivity
  nlinarith

variable (device least most T) in
/-- **Every solve that is fine and exact up to `δ`** is within `ε` of the flow `u` in the mean
square, where the ports hold the pressures `P` and `f` is what the cells push with less what resists
the fluid. -/
private def IsNear (ε δ : ℝ) (P : σ → ℝ) (u f : Lp ℝ³ 2 device.volume) : Prop :=
  ∀ (r : ℝ³ → ℝ) (s : ℝ³ → ℝ³), Measurable r → (∀ x ∈ device.Ω, r x ∈ Icc least most) →
    (∀ᵐ x ∂volume.restrict device.Ω, f x = s x - r x • u x) → ∀ (g : FluidGrid ℝ) (o : ℝ³)
      (P' : σ → ℝ) (m Q : g.shape.Sites → ℝ) (held : g.shape.Face → ℝ)
      (pushes : Fin 3 → g.shape.Sites → ℝ), ∑ a, g.h a ≤ δ →
      g.IsShallowSolve o device P' r s m held pushes δ Q →
      g.IsDriven o device T P (fun i => device.entering i u) P' δ
        (g.shallowVelocity m Q held pushes) →
        ∫ x in device.Ω, ‖g.extend o (g.shallowVelocity m Q held pushes) x - u x‖ ^ 2 ≤ ε

/-- Finer and more exact solves are among them. -/
private theorem IsNear.mono {ε δ δ' : ℝ} {P : σ → ℝ} {u f : Lp ℝ³ 2 device.volume}
    (near : IsNear device least most T ε δ P u f) (le : δ' ≤ δ) :
    IsNear device least most T ε δ' P u f :=
  fun r s measurable r_mem left g o P' m Q held pushes fine solve driven =>
    near r s measurable r_mem left g o P' m Q held pushes (fine.trans le)
      { solve with
        resists := fun t fluid x x_mem => (solve.resists t fluid x x_mem).trans le
        pushed := fun t fluid a x x_mem => (solve.pushed t fluid a x x_mem).trans le
        leaks := solve.leaks.trans le } (driven.mono le)

/-- **One `δ` serves for all flows that are near one**, with ports and forces near those of it. -/
private theorem exists_isNear (approached : device.IsApproached)
    (bounded : Bornology.IsBounded device.Ω) {F : Finset σ} (none : ∀ i ∉ F, device.port i = ∅)
    (closed : ∀ i, IsCompact (device.port i))
    (apart : ∀ i k, i ≠ k → Disjoint (device.port i) (device.port k))
    (least_pos : 0 < least) (most_nonneg : 0 ≤ most) {ε : ℝ} (ε_pos : 0 < ε) {P₀ : σ → ℝ}
    {r₀ : ℝ³ → ℝ} {s₀ : ℝ³ → ℝ³} {u₀ f₀ : Lp ℝ³ 2 device.volume}
    (flow₀ : device.IsShallowFlow T P₀ r₀ s₀ u₀)
    (left₀ : ∀ᵐ x ∂volume.restrict device.Ω, f₀ x = s₀ x - r₀ x • u₀ x) :
    ∃ ρ > 0, ∃ δ > 0, ∀ P u f, u ∈ device.boundedFlows.topologicalClosure → ‖u - u₀‖ < ρ →
      ‖f - f₀‖ < ρ → (∀ i ∈ F, |P i - P₀ i| < ρ) → IsNear device least most T ε δ P u f := by
  have finite := device.isFiniteMeasure_volume bounded
  have some (i : σ) : ∃ χ, device.untied.IsTestSolute (Pi.single i 1) χ :=
    (device.untied.exists_isTestSolute F none (fun i => subset_rfl) closed
      (fun i _ k _ ne => apart i k ne) (Pi.single i 1)).imp fun _ found => found.1
  obtain ⟨C, C_nonneg, reaches⟩ := exists_abs_inflow_le apart none bounded some
  obtain ⟨n, w, tests, Cₛ, Cₛ_nonneg, shared⟩ := Device.exists_shares (device := device) T
  let W : ℝ := ∑ j, ‖(tests j).toMotion.fst‖
  let S : ℝ := ∑ i ∈ T, ‖device.entering i‖
  let R : ℝ := √(3 * volume.real device.Ω)
  have W_nonneg : 0 ≤ W := by positivity
  have S_nonneg : 0 ≤ S := by positivity
  have R_nonneg : 0 ≤ R := Real.sqrt_nonneg _
  let c : ℝ := √ε / 3
  have c_pos : 0 < c := by positivity
  have c_sq : 9 * c ^ 2 = ε := by
    simp only [c, div_pow, Real.sq_sqrt ε_pos.le]
    ring
  let b : ℝ := least * c / 32
  have b_pos : 0 < b := by positivity
  -- a smooth pressure near the force that is left over
  obtain ⟨q, θ, stands, levels, e, e_eq, e_near⟩ := flow₀.exists_pressure approached left₀ b_pos
  obtain ⟨M₀, M₀_le⟩ := stands.compact.exists_bound_of_continuous stands.smooth.continuous
  have M₀_nonneg : 0 ≤ M₀ := (norm_nonneg _).trans (M₀_le 0)
  let M : ℝ := M₀ + ∑ i ∈ T, |θ i|
  have M_nonneg : 0 ≤ M := by positivity
  have q_le (x : ℝ³) : |q x| ≤ M := (M₀_le x).trans (le_add_of_nonneg_right (by positivity))
  have θ_le (i : σ) (i_mem : i ∈ T) : |θ i| ≤ M :=
    (Finset.single_le_sum (f := fun i => |θ i|) (fun i _ => abs_nonneg _) i_mem).trans
      (le_add_of_nonneg_left M₀_nonneg)
  -- how near the test velocity has to be
  obtain ⟨d₀, d₀_pos, d_small⟩ := exists_small most_nonneg b_pos
  let d : ℝ := min d₀ c
  have d_pos : 0 < d := by positivity
  obtain ⟨ρ₁, ρ₁_pos, ρ₁_small⟩ := exists_small (q := 2 + 2 * Cₛ * S * W) (by positivity) d_pos
  obtain ⟨ρ₂, ρ₂_pos, ρ₂_small⟩ := exists_small (q := 2 * Cₛ * S) (by positivity) one_pos
  obtain ⟨ρ₃, ρ₃_pos, ρ₃_small⟩ := exists_small (q := 1 + F.card * C) (by positivity) b_pos
  let ρ : ℝ := min (min ρ₁ ρ₂) (min ρ₃ 1)
  have ρ_pos : 0 < ρ := by positivity
  have near₁ := ρ₁_small ρ ρ_pos.le ((min_le_left _ _).trans (min_le_left _ _))
  have near₂ := ρ₂_small ρ ρ_pos.le ((min_le_left _ _).trans (min_le_right _ _))
  have near₃ := ρ₃_small ρ ρ_pos.le ((min_le_right _ _).trans (min_le_left _ _))
  have near₄ : ρ ≤ 1 := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨_, ⟨_, ⟨φ, test, rfl⟩, rfl⟩, φ_near⟩ := Metric.mem_closure_iff.mp
    (approached u₀ (Device.Flow.passes ⟨u₀, flow₀.flows⟩)) ρ ρ_pos
  rw [dist_eq_norm] at φ_near
  change ‖device.inFluid u₀ - test.toMotion.fst‖ < ρ at φ_near
  -- how little the blends may change over a site
  have family := Device.IsTestFamily.blends test tests
  obtain ⟨A, A_nonneg, A_le⟩ := family.bounded
  obtain ⟨η₁, η₁_pos, η₁_small⟩ := exists_small (q := most * R) (by positivity) b_pos
  obtain ⟨η₂, η₂_pos, η₂_small⟩ := exists_small (q := 3 * R) (by positivity) c_pos
  let η : ℝ := min η₁ η₂
  have η_pos : 0 < η := by positivity
  have change₁ := η₁_small η η_pos.le (min_le_left _ _)
  have change₂ := η₂_small η η_pos.le (min_le_right _ _)
  obtain ⟨δ₀, δ₀_pos, steady⟩ := family.steady η η_pos
  obtain ⟨δ₁, δ₁_pos, δ₁_small⟩ := exists_small (q := (A + 1) * R + F.card * C) (by positivity)
    b_pos
  obtain ⟨δ₂, δ₂_pos, δ₂_small⟩ := exists_small
    (q := F.card * (2 * C + (1 + M)) + (1 + M)) (by positivity)
    (by positivity : 0 < least * c ^ 2 / 4)
  let δ : ℝ := min (min δ₀ δ₁) (min (min δ₂ 1) (least / 2))
  have δ_pos : 0 < δ := by positivity
  have fine₀ : δ ≤ δ₀ := (min_le_left _ _).trans (min_le_left _ _)
  have fine₁ := δ₁_small δ δ_pos.le ((min_le_left _ _).trans (min_le_right _ _))
  have fine₂ := δ₂_small δ δ_pos.le
    ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
  have fine₃ : δ ≤ 1 := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have fine₄ : δ ≤ least / 2 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨ρ, ρ_pos, δ, δ_pos, fun P u f flows u_near f_near P_near r s measurable r_mem left g o P'
    m Q held pushes fine solve driven => ?_⟩
  set U := g.shallowVelocity m Q held pushes
  have h_pos := solve.h_pos
  have fills := solve.fills
  have beside : ‖device.inFluid u - test.toMotion.fst‖ ≤ 2 * ρ := by
    have first := (Device.norm_inFluid_le (u - u₀)).trans_lt u_near
    rw [map_sub] at first
    have := norm_sub_le_norm_sub_add_norm_sub (device.inFluid u) (device.inFluid u₀)
      test.toMotion.fst
    linarith
  -- the blend that brings in what the flow does
  obtain ⟨a, a_le, same⟩ := shared (device.inFluid u - test.toMotion.fst)
    (Submodule.sub_mem _ (approached u (Device.Flow.passes ⟨u, flows⟩))
      (Submodule.le_topologicalClosure _ ⟨_, ⟨φ, test, rfl⟩, rfl⟩))
  have a_le := a_le (S * (2 * ρ)) (by positivity) fun i i_mem =>
    ((device.entering i).le_opNorm _).trans (mul_le_mul (Finset.single_le_sum
      (f := fun i => ‖device.entering i‖) (fun i _ => norm_nonneg _) i_mem) beside
        (norm_nonneg _) S_nonneg)
  have a_le_one : ‖a‖ ≤ 1 := by linarith
  have blended : device.IsTestVelocity (blend φ w a) := Blend.isTestVelocity test tests a
  have motion : blended.toMotion.fst =
      test.toMotion.fst + ∑ j, a j • (tests j).toMotion.fst := by
    have whole := congrArg Device.pace (Blend.toMotion_blend test tests a)
    simp only [map_add, map_sum, map_smul] at whole
    exact whole
  have φ_brings (i : σ) (i_mem : i ∈ T) :
      device.entering i blended.toMotion.fst = device.entering i u := by
    have rest := same i i_mem
    rw [map_sub, Device.entering_inFluid] at rest
    rw [motion, map_add, map_sum]
    simp only [map_smul, smul_eq_mul]
    linarith
  have D_le : ‖device.inFluid u - blended.toMotion.fst‖ ≤ d := by
    have added : ‖∑ j, a j • (tests j).toMotion.fst‖ ≤ ‖a‖ * W := by
      rw [Finset.mul_sum]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_right (norm_le_pi_norm a j) (norm_nonneg _)
    have scaled := mul_le_mul_of_nonneg_right a_le W_nonneg
    rw [motion, ← sub_sub]
    refine (norm_sub_le _ _).trans ?_
    linarith
  have r_le : ∀ᵐ x ∂volume.restrict device.Ω, ‖r x‖ ≤ most :=
    (ae_restrict_mem device.open_Ω.measurableSet).mono fun x x_mem =>
      (Real.norm_of_nonneg (least_pos.le.trans (r_mem x x_mem).1)).trans_le (r_mem x x_mem).2
  have member : blend φ w a ∈ {ψ | ∃ a : Fin n → ℝ, ‖a‖ ≤ 1 ∧ ψ = blend φ w a} :=
    ⟨a, a_le_one, rfl⟩
  have changes (x y : ℝ³) (near : dist x y ≤ ∑ a, g.h a) :
      ‖blend φ w a x - blend φ w a y‖ ≤ η :=
    steady _ member x y (near.trans (fine.trans fine₀))
  have s_mem := memLp_push measurable r_le most_nonneg left
  have balanced : √(∫ x in device.Ω, ‖s x - r x • blend φ w a x - ∇ q x‖ ^ 2) ≤
      ρ + b + most * d := by
    refine (sqrt_unbalanced_le measurable r_le most_nonneg left blended e_eq f₀).trans ?_
    have := mul_le_mul_of_nonneg_left D_le most_nonneg
    linarith
  have bound := solve.size_sq_le bounded none apart measurable r_mem least_pos most_nonneg fine₄
    δ_pos.le s_mem blended A_nonneg (A_le _ member) changes stands q_le θ_le balanced C_nonneg
      (fun i i_mem E idle => reaches i i_mem fills h_pos idle) (by positivity : 0 ≤ δ + ρ)
        (fun i i_mem i_notMem => by
          rw [levels i i_notMem]
          exact (abs_sub_le _ (P i) _).trans (add_le_add (driven.holds i i_notMem)
            (P_near i i_mem).le))
          (fun i i_mem => by
            rw [φ_brings i i_mem]
            exact driven.brings i i_mem) some
  set E := U - g.faceMean o fun a' x => blend φ w a x a'
  have small : g.size E ≤ c := by
    refine le_of_sq_le least_pos c_pos (Real.sqrt_nonneg _) bound ?_ ?_
    · have one := d_small d d_pos.le (min_le_left _ _)
      have : 8 * b = least * c / 4 := by
        simp only [b]
        ring
      change ρ + b + most * d + (most * η + δ * (A + 1)) * R + F.card * ((δ + ρ) * C) ≤ _
      linarith
    · refine le_trans ?_ fine₂
      refine mul_le_mul_of_nonneg_left ?_ δ_pos.le
      have : (δ + ρ) * C ≤ 2 * C := mul_le_mul_of_nonneg_right (by linarith) C_nonneg
      gcongr
  exact c_sq ▸ fills.setIntegral_extend_sub_sq_le h_pos bounded blended changes small change₂
    (D_le.trans (min_le_right _ _))

/-- **The shallow solver converges to the shallow flows** of a device whose flows test velocities
come near, at one rate for a family of flows over a compact set, such as the times of a run. The
flows, the pressures of the ports, and what the cells push with less what resists the fluid have to
follow the set continuously, the last in the mean square alone. For every `ε` there is a `δ` such
that every solve on a grid with spacings of at most `δ` is within `ε` of its flow in the mean
square, if the sites resist and push as the device does up to `δ`, the solve leaks no more than `δ`,
and it is driven as the device asks up to `δ`. The resistances lie between two bounds and need not
be continuous. -/
theorem converges_to_shallow_flows {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (approached : device.IsApproached) (bounded : Bornology.IsBounded device.Ω)
    (few : {i | (device.port i).Nonempty}.Finite) (closed : ∀ i, IsCompact (device.port i))
    (apart : ∀ i k, i ≠ k → Disjoint (device.port i) (device.port k)) {P : X → σ → ℝ}
    {r : X → ℝ³ → ℝ} {s : X → ℝ³ → ℝ³} {u f : X → Lp ℝ³ 2 device.volume}
    (continuous_P : ∀ i, Continuous fun t => P t i) (continuous_u : Continuous u)
    (continuous_f : Continuous f) (measurable : ∀ t, Measurable (r t)) (least_pos : 0 < least)
    (most_nonneg : 0 ≤ most) (r_mem : ∀ t, ∀ x ∈ device.Ω, r t x ∈ Icc least most)
    (flow : ∀ t, device.IsShallowFlow T (P t) (r t) (s t) (u t))
    (left : ∀ t, ∀ᵐ x ∂volume.restrict device.Ω, f t x = s t x - r t x • u t x) {ε : ℝ}
    (ε_pos : 0 < ε) :
    ∃ δ > 0, ∀ t, ∀ {g : FluidGrid ℝ} {o : ℝ³} {P' : σ → ℝ} {m Q : g.shape.Sites → ℝ}
      {held : g.shape.Face → ℝ} {pushes : Fin 3 → g.shape.Sites → ℝ}, ∑ a, g.h a ≤ δ →
      g.IsShallowSolve o device P' (r t) (s t) m held pushes δ Q →
      g.IsDriven o device T (P t) (fun i => device.entering i (u t)) P' δ
        (g.shallowVelocity m Q held pushes) →
        ∫ x in device.Ω, ‖g.extend o (g.shallowVelocity m Q held pushes) x - u t x‖ ^ 2 ≤ ε := by
  have none (i : σ) (i_notMem : i ∉ few.toFinset) : device.port i = ∅ :=
    not_nonempty_iff_eq_empty.mp (by simpa using i_notMem)
  suffices all : ∃ δ > 0, ∀ t ∈ (univ : Set X),
      IsNear device least most T ε δ (P t) (u t) (f t) by
    obtain ⟨δ, δ_pos, near⟩ := all
    exact ⟨δ, δ_pos, fun t g o P' m Q held pushes => near t (mem_univ t) (r t) (s t)
      (measurable t) (r_mem t) (left t) g o P' m Q held pushes⟩
  refine isCompact_univ.induction_on ⟨1, one_pos, fun t t_mem => t_mem.elim⟩
    (fun S S' subset ⟨δ, δ_pos, all⟩ => ⟨δ, δ_pos, fun t t_mem => all t (subset t_mem)⟩)
    (fun S S' ⟨δ, δ_pos, all⟩ ⟨δ', δ'_pos, all'⟩ => ⟨min δ δ', by positivity, fun t t_mem =>
      t_mem.elim (fun t_mem => (all t t_mem).mono (min_le_left _ _))
        fun t_mem => (all' t t_mem).mono (min_le_right _ _)⟩) fun k _ => ?_
  obtain ⟨ρ, ρ_pos, δ, δ_pos, near⟩ := exists_isNear approached bounded none closed apart least_pos
    most_nonneg ε_pos (flow k) (left k)
  have close {v : X → Lp ℝ³ 2 device.volume} (continuous : Continuous v) :
      ∀ᶠ t in 𝓝 k, ‖v t - v k‖ < ρ := by
    have whole : Continuous fun t => ‖v t - v k‖ := (continuous.sub continuous_const).norm
    exact whole.continuousAt.eventually (gt_mem_nhds (by simpa using ρ_pos))
  have levels : ∀ᶠ t in 𝓝 k, ∀ i ∈ few.toFinset, |P t i - P k i| < ρ :=
    (Finset.eventually_all _).mpr fun i _ => by
      have whole := ((continuous_P i).sub continuous_const).abs (f := fun t => P t i - P k i)
      exact whole.continuousAt.eventually (gt_mem_nhds (by simpa using ρ_pos))
  exact ⟨_, nhdsWithin_le_nhds (((close continuous_u).and (close continuous_f)).and levels), δ,
    δ_pos, fun t t_near => near _ _ _ (flow t).flows t_near.1.1 t_near.1.2 t_near.2⟩

end FluidGrid

end MicroSimulator
