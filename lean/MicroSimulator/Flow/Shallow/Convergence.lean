module

public import MicroSimulator.Flow.Resolved.Extend /- extendFlow -/
public import MicroSimulator.Flow.Shallow.System /- shallowVelocity -/
public import MicroSimulator.Flow.Shallow.WeakFlow /- IsShallowFlow -/
public import MicroSimulator.Flow.Stokes.Blend /- blends -/
public import MicroSimulator.Flow.Stokes.Carriers /- exists_shares, IsApproached -/
public import MicroSimulator.Flow.Stokes.WeakFlow /- entering_toMotion -/

/-!
# The shallow solver converges to the shallow flow

The shallow solver finds a velocity on each face of a grid. This module proves that these
velocities, extended over the sites, approach the flow of the model in the mean square as the grid
is refined, `converges_to_shallow_flows`. The resistance may jump, as it does where the depth steps,
and so may the flow.

Let `u` be the flow of the model, `φ` a test velocity near it, and `E` the velocities of the solver
less the means of `φ` over the faces. Both conserve volume on the grid, so `E` extended over the
sites is itself a flow through the device, and the law of the model holds against it. The solver has
a law of its own against `E`. The two differ in what a site makes of the resistance and of the
force, and in `u` less `φ`, so the resistance takes no more of `E` than these do,
`IsShallowSolve.size_le`.
Here a face stands for the half site on each side of it. Two halves resist in series, which is why
the mobility of a face is the harmonic mean of those of its sites.

A port may state a speed in place of a pressure. Then `φ` is made to bring in what the solver does,
with small shares of a few other test velocities, `Device.exists_shares`, so that `E` brings in
nothing there and the unknown pressure does no work.

The theorem asks one thing of the device: that test velocities come near all of its flows,
`Device.IsApproached`. It holds wherever the walls can be drawn off the fluid,
`Device.isApproached_of_drawsOff`.
-/

@[expose] public section

open MeasureTheory Set Matrix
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
  /-- what enters a site leaves it -/
  conserves : g.D *ᵥ g.shallowVelocity m Q held pushes = 0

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

/-- **The velocities as a flow are no larger** than their size. -/
theorem Fills.norm_extendFlow_le [IsFiniteMeasure device.volume] (fills : g.Fills o device P held)
    (h_pos : ∀ a, 0 < g.h a) (E : g.shape.Face → ℝ) :
    ‖g.extendFlow o E device‖ ≤ g.size E := by
  refine Real.le_sqrt_of_sq_le ?_
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  refine le_of_eq_of_le ?_ (fills.setIntegral_norm_extend_sq_le h_pos)
  rw [← device.integral_volume fun x outside => ?_]
  · refine integral_congr_ae ?_
    filter_upwards [coeFn_extendFlow (g := g) (o := o) (E := E) (device := device)] with x x_eq
    rw [x_eq, real_inner_self_eq_norm_sq]
  · rw [extend_eq_zero fun t fluid x_mem => outside (fills.inside t fluid x_mem)]
    simp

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

/-- **The law of the solver** against other velocities that conserve volume: the resistance of the
half sites does on them what the pressures of the ports and the pushes of the cells do. -/
theorem IsShallowSolve.balance (solve : g.IsShallowSolve o device P r s m held pushes e Q)
    {E : g.shape.Face → ℝ} (idle : ∀ x, g.carries x = false → E x = 0)
    (conserves : g.D *ᵥ E = 0) :
    ∑ x, g.halvesBeside (fun t => (m t)⁻¹) x * g.shallowVelocity m Q held pushes x * E x =
      ∑ x, E x * g.force 0 held 0 x + ∑ x, g.halvesBeside (pushes x.1) x * E x := by
  have still : (g.G *ᵥ Q) ⬝ᵥ E = 0 := by
    rw [G, neg_mulVec, mulVec_transpose, neg_dotProduct, ← dotProduct_mulVec, conserves,
      dotProduct_zero, neg_zero]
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
  rw [still, sub_zero]

/-- The two laws and the bounds on what each leaves, put together. -/
private theorem gather {F C J K Y D p a b c : ℝ} (worked : F ≤ -J + p)
    (told : K - C ≤ Y) (last : -J - K ≤ D) (first : D ≤ a) (second : Y ≤ b) (third : p ≤ c) :
    F - C ≤ a + b + c := by
  linarith

variable [DecidableEq σ] {T : Finset σ} {u : Lp ℝ³ 2 device.volume} {least most A η : ℝ}

/-- **A solve is near the means of a test velocity** `φ` that brings in the same where a port states
a speed: as near as `φ` is to the flow, as the site is to the device, and as the pressures of the
other ports are to theirs. The test velocity changes by at most `η` over a site and is at most `A`
large. -/
theorem IsShallowSolve.size_le [IsFiniteMeasure device.volume]
    (solve : g.IsShallowSolve o device P' r s m held pushes e Q)
    (bounded : Bornology.IsBounded device.Ω) {F : Finset σ}
    (none : ∀ i ∉ F, device.port i = ∅) (closed : ∀ i, IsCompact (device.port i))
    (apart : ∀ i k, i ≠ k → Disjoint (device.port i) (device.port k))
    (measurable : Measurable r) (r_mem : ∀ x ∈ device.Ω, r x ∈ Icc least most)
    (least_pos : 0 < least) (most_nonneg : 0 ≤ most) (e_le : e ≤ least / 2) (e_nonneg : 0 ≤ e)
    (integrable : IntegrableOn s device.Ω)
    (flow : device.IsShallowFlow T P r s u) (holds : ∀ i ∉ T, |P' i - P i| ≤ e) {φ : ℝ³ → ℝ³}
    (test : device.IsTestVelocity φ) (A_nonneg : 0 ≤ A) (φ_le : ∀ x, ‖φ x‖ ≤ A)
    (steady : ∀ x y, dist x y ≤ ∑ a, g.h a → ‖φ x - φ y‖ ≤ η)
    (brings : ∀ i ∈ T, device.entering i test.toMotion.fst =
      g.inflow o device i (g.shallowVelocity m Q held pushes)) :
    least / 2 * g.size (g.shallowVelocity m Q held pushes - g.faceMean o fun a x => φ x a) ≤
      most * ‖u - test.toMotion.fst‖ + (most * η + e * (A + 1)) * √(3 * volume.real device.Ω) +
        e * ∑ i ∈ F, ‖device.entering i‖ := by
  set U := g.shallowVelocity m Q held pushes
  set V := g.faceMean o fun a x => φ x a
  set E := U - V
  have h_pos := solve.h_pos
  have fills := solve.fills
  have H_pos : 0 < ∏ a, g.h a := Finset.prod_pos fun a _ => h_pos a
  have idle (x : g.shape.Face) (still : g.carries x = false) : E x = 0 := by
    simp [E, U, V, shallowVelocity, faceMean, still]
  have conserves : g.D *ᵥ E = 0 := by
    rw [mulVec_sub, solve.conserves, fills.D_mulVec_faceMean h_pos test, sub_zero]
  have one (i : σ) := device.untied.exists_isTestSolute F none (fun i => subset_rfl) closed
    (fun i _ k _ ne => apart i k ne) (Pi.single i 1)
  -- the difference is a flow that brings in nothing where a speed is stated
  let w := g.extendFlow o E device
  have w_mem := fills.extendFlow_mem apart none h_pos idle conserves
  have entering (i : σ) : device.entering i w = g.inflow o device i E := by
    obtain ⟨χ, test_χ, -⟩ := one i
    exact fills.entering_extendFlow apart none h_pos idle conserves test_χ
  have leaves (i : σ) (i_mem : i ∈ T) : g.inflow o device i E = 0 := by
    obtain ⟨χ, test_χ, -⟩ := one i
    have split : E = U + (-1 : ℝ) • V := by
      rw [neg_one_smul, ← sub_eq_add_neg]
    rw [split, inflow_add, inflow_smul, fills.inflow_faceMean h_pos test_χ test,
      ← brings i i_mem, test.entering_toMotion test_χ]
    ring
  have w_eq := coeFn_extendFlow (g := g) (o := o) (E := E) (device := device)
  have outside (x : ℝ³) (x_notMem : x ∉ device.Ω) : g.extend o E x = 0 :=
    extend_eq_zero fun t fluid x_mem => x_notMem (fills.inside t fluid x_mem)
  obtain ⟨ψ, stands, law⟩ := flow.balance
  have law := law w w_mem (fun i i_mem => (entering i).trans (leaves i i_mem))
    (w_eq.mono fun x x_eq x_notMem => x_eq.trans (outside x x_notMem))
  -- the ports work on it by their pressures, which are nearly those of the flow
  obtain ⟨held', fills', -⟩ := fills.relevel apart none P
  have worked : (∏ a, g.h a) * ∑ x, E x * g.force 0 held 0 x ≤
      -(∫ x in device.Ω, ⟪∇ ψ x, g.extend o E x⟫) + e * (∑ i ∈ F, ‖device.entering i‖) * ‖w‖ := by
    rw [fills'.setIntegral_slope_extend h_pos idle conserves stands, neg_neg,
      fills.work_held apart none, fills'.work_held apart none, ← sub_le_iff_le_add',
      ← Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← sub_mul]
    by_cases i_mem : i ∈ T
    · rw [leaves i i_mem, mul_zero]
      positivity
    · rw [← entering, mul_assoc]
      refine (le_abs_self _).trans ((abs_mul _ _).trans_le ?_)
      exact mul_le_mul (holds i i_mem) ((device.entering i).le_opNorm w) (abs_nonneg _) e_nonneg
  -- what the sites make of the resistance and the force
  have continuous_φ : Continuous φ := test.smooth.continuous
  have r_le : ∀ᵐ x ∂volume.restrict device.Ω, ‖r x‖ ≤ most :=
    (ae_restrict_mem device.open_Ω.measurableSet).mono fun x x_mem =>
      (Real.norm_of_nonneg (least_pos.le.trans (r_mem x x_mem).1)).trans_le (r_mem x x_mem).2
  have moved : IntegrableOn (fun x => r x • φ x) device.Ω :=
    ((continuous_φ.integrable_of_hasCompactSupport test.compact).integrableOn
      (s := device.Ω)).bdd_smul most measurable.aestronglyMeasurable r_le
  let c (t : g.shape.Sites) (x : g.shape.Face) : ℝ := (m t)⁻¹ * V x - pushes x.1 t
  have near (t : g.shape.Sites) (fluid : g.fluid t) (d : Direction) (x : ℝ³)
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
    (moved.sub integrable) near)).2
  -- the energy of the difference, by the two laws
  have spent : (∏ a, g.h a) * ∑ x, g.halvesBeside (fun t => (m t)⁻¹) x * E x ^ 2 =
      (∏ a, g.h a) * ∑ x, E x * g.force 0 held 0 x - (∏ a, g.h a) * ∑ t with g.fluid t, ∑ a,
        (c t (g.sideOf t (a, false)) * E (g.sideOf t (a, false)) +
          c t (g.sideOf t (a, true)) * E (g.sideOf t (a, true))) / 2 := by
    have own := solve.balance idle conserves
    have resisted := sum_halvesBeside_mul (g := g) (fun _ t => (m t)⁻¹) fun x => V x * E x
    have driven := sum_halvesBeside_mul (g := g) pushes E
    have split (x : g.shape.Face) : g.halvesBeside (fun t => (m t)⁻¹) x * E x ^ 2 =
        g.halvesBeside (fun t => (m t)⁻¹) x * U x * E x -
          g.halvesBeside (fun t => (m t)⁻¹) x * (V x * E x) := by
      simp only [E, Pi.sub_apply]
      ring
    rw [Finset.sum_congr rfl fun x _ => split x, Finset.sum_sub_distrib, own, resisted, driven,
      ← mul_sub, add_sub_assoc, ← Finset.sum_sub_distrib]
    rw [sub_eq_add_neg _ (∑ t with g.fluid t, _), ← Finset.sum_neg_distrib]
    congr 2
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [c, sideOf, ↓reduceIte, Bool.false_eq_true]
    ring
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
  -- the law of the flow is one between its velocity and the difference
  have w_eq' : ∀ᵐ x ∂volume.restrict device.Ω, w x = g.extend o E x := by
    rw [← device.restrict_volume]
    exact ae_restrict_of_ae w_eq
  have φ_eq : ∀ᵐ x ∂volume.restrict device.Ω, test.toMotion.fst x = φ x := by
    rw [← device.restrict_volume]
    filter_upwards [ae_restrict_of_ae test.coeFn_fst,
      ae_restrict_mem device.open_Ω.measurableSet] with x x_eq x_mem
    rw [x_eq, indicator_of_mem x_mem]
  obtain ⟨B, w_le⟩ := exists_norm_extend_le (g := g) (o := o) (E := E)
  have against {f : ℝ³ → ℝ³} (summable : IntegrableOn f device.Ω) :
      IntegrableOn (fun x => ⟪f x, g.extend o E x⟫) device.Ω := by
    refine Integrable.mono' (summable.norm.mul_const B) (summable.aestronglyMeasurable.inner
      measurable_extend.aestronglyMeasurable) (.of_forall fun x => ?_)
    exact (norm_inner_le_norm (𝕜 := ℝ) (f x) _).trans
      (mul_le_mul_of_nonneg_left (w_le x) (norm_nonneg _))
  have slope : IntegrableOn (∇ ψ) device.Ω := by
    rw [IntegrableOn, ← device.restrict_volume]
    exact (stands.memLp_gradient.integrable one_le_two).restrict
  have pace_u : IntegrableOn (fun x => r x • u x) device.Ω := by
    have summable : IntegrableOn u device.Ω := by
      rw [IntegrableOn, ← device.restrict_volume]
      exact ((Lp.memLp u).integrable one_le_two).restrict
    exact summable.bdd_smul most measurable.aestronglyMeasurable r_le
  have between : ∫ x in device.Ω, r x * ⟪(u - test.toMotion.fst) x, w x⟫ ≤
      most * ‖u - test.toMotion.fst‖ * ‖w‖ := by
    set v := u - test.toMotion.fst
    let f (x : ℝ³) : ℝ³ := device.Ω.indicator r x • v x
    have f_le (x : ℝ³) : ‖f x‖ ≤ most * ‖v x‖ := by
      rw [norm_smul]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      by_cases x_mem : x ∈ device.Ω
      · rw [indicator_of_mem x_mem, Real.norm_of_nonneg (least_pos.le.trans (r_mem x x_mem).1)]
        exact (r_mem x x_mem).2
      · rw [indicator_of_notMem x_mem, norm_zero]
        exact most_nonneg
    have f_memLp : MemLp f 2 device.volume :=
      (Lp.memLp v).of_le_mul ((measurable.indicator
        device.open_Ω.measurableSet).aestronglyMeasurable.smul (Lp.aestronglyMeasurable v))
          (.of_forall f_le)
    have size : ‖f_memLp.toLp f‖ ≤ most * ‖v‖ :=
      Lp.norm_le_mul_norm_of_ae_le_mul (f_memLp.coeFn_toLp.mono fun x x_eq => x_eq ▸ f_le x)
    have same : ∫ x in device.Ω, r x * ⟪v x, w x⟫ = ⟪f_memLp.toLp f, w⟫ := by
      rw [L2.inner_def, ← setIntegral_congr_fun (f := fun x => ⟪f x, w x⟫)
        device.open_Ω.measurableSet fun x x_mem => ?_, ← device.integral_volume fun x x_mem => ?_]
      · exact integral_congr_ae (f_memLp.coeFn_toLp.mono fun x x_eq => by
          change _ = ⟪f_memLp.toLp f x, w x⟫
          rw [x_eq])
      · simp [f, indicator_of_notMem x_mem]
      · simp only [f, indicator_of_mem x_mem, real_inner_smul_left]
    rw [same]
    exact (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right size (norm_nonneg _))
  have joined : -(∫ x in device.Ω, ⟪∇ ψ x, g.extend o E x⟫) -
      ∫ x in device.Ω, ⟪r x • φ x - s x, g.extend o E x⟫ =
        ∫ x in device.Ω, r x * ⟪(u - test.toMotion.fst) x, w x⟫ := by
    have told : ∫ x in device.Ω, (⟪r x • u x, g.extend o E x⟫ + ⟪∇ ψ x, g.extend o E x⟫ -
        ⟪s x, g.extend o E x⟫) = 0 := by
      rw [← law]
      refine integral_congr_ae ?_
      filter_upwards [w_eq'] with x x_eq
      rw [x_eq, real_inner_smul_left]
    have three : IntegrableOn (fun x => ⟪r x • u x, g.extend o E x⟫ + ⟪∇ ψ x, g.extend o E x⟫ -
        ⟪s x, g.extend o E x⟫) device.Ω :=
      ((against pace_u).add (against slope)).sub (against integrable)
    have two : IntegrableOn (fun x => ⟪r x • u x, g.extend o E x⟫ + ⟪∇ ψ x, g.extend o E x⟫ -
        ⟪s x, g.extend o E x⟫ - ⟪∇ ψ x, g.extend o E x⟫) device.Ω := three.sub (against slope)
    have last : IntegrableOn (fun x => ⟪r x • φ x - s x, g.extend o E x⟫) device.Ω :=
      against (moved.sub integrable)
    rw [← zero_sub, ← told, ← integral_sub three (against slope), ← integral_sub two last]
    refine integral_congr_ae ?_
    have less : ∀ᵐ x ∂volume.restrict device.Ω,
        (u - test.toMotion.fst) x = u x - test.toMotion.fst x := by
      rw [← device.restrict_volume]
      exact ae_restrict_of_ae (Lp.coeFn_sub _ _)
    filter_upwards [w_eq', φ_eq, less] with x w_x φ_x less_x
    rw [less_x, w_x, φ_x]
    simp only [inner_sub_left, real_inner_smul_left]
    ring
  have w_size : ‖w‖ ≤ g.size E := fills.norm_extendFlow_le h_pos E
  have sums := fills.sum_abs_le_size h_pos bounded E
  have ω_nonneg : 0 ≤ most * η + e * (A + 1) := by
    have : 0 ≤ η := (norm_nonneg _).trans (steady 0 0 (by
      rw [dist_self]
      exact Finset.sum_nonneg fun a _ => (h_pos a).le))
    positivity
  have S_nonneg : 0 ≤ e * ∑ i ∈ F, ‖device.entering i‖ := by positivity
  have first := mul_le_mul_of_nonneg_left w_size
    (mul_nonneg most_nonneg (norm_nonneg (u - test.toMotion.fst)))
  have second := mul_le_mul_of_nonneg_left sums ω_nonneg
  have third := mul_le_mul_of_nonneg_left w_size S_nonneg
  have whole : least / 2 * g.size E * g.size E ≤
      (most * ‖u - test.toMotion.fst‖ + (most * η + e * (A + 1)) * √(3 * volume.real device.Ω) +
        e * ∑ i ∈ F, ‖device.entering i‖) * g.size E := by
    have last := joined.trans_le between
    calc least / 2 * g.size E * g.size E = least / 2 * g.size E ^ 2 := by ring
      _ ≤ most * ‖u - test.toMotion.fst‖ * g.size E + (most * η + e * (A + 1)) *
          (√(3 * volume.real device.Ω) * g.size E) +
            e * (∑ i ∈ F, ‖device.entering i‖) * g.size E := by
        exact resisted.trans (spent.trans_le (gather worked told last first second third))
      _ = _ := by ring
  rcases (show 0 ≤ g.size E from Real.sqrt_nonneg _).eq_or_lt with zero | positive
  · rw [show g.size E = 0 from zero.symm, mul_zero]
    positivity
  · exact le_of_mul_le_mul_right whole positive

/-- A number so small that it makes little of another. -/
private theorem exists_small {q c : ℝ} (q_nonneg : 0 ≤ q) (c_pos : 0 < c) :
    ∃ x > 0, ∀ y, 0 ≤ y → y ≤ x → y * q ≤ c := by
  refine ⟨c / (q + 1), by positivity, fun y _ le => ?_⟩
  refine (mul_le_mul_of_nonneg_right le q_nonneg).trans ?_
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  exact mul_le_mul_of_nonneg_left (by linarith) c_pos.le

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

variable (device T least most) in
/-- **Every solve that is fine and exact up to `δ`** is within `ε` of the flow `u` in the mean
square, whatever resistance and force the flow is under. -/
private def IsNear (ε δ : ℝ) (u : Lp ℝ³ 2 device.volume) : Prop :=
  ∀ (P : σ → ℝ) (r : ℝ³ → ℝ) (s : ℝ³ → ℝ³), Measurable r →
    (∀ x ∈ device.Ω, r x ∈ Icc least most) → IntegrableOn s device.Ω →
    device.IsShallowFlow T P r s u → ∀ (g : FluidGrid ℝ) (o : ℝ³) (P' : σ → ℝ)
      (m Q : g.shape.Sites → ℝ) (held : g.shape.Face → ℝ) (pushes : Fin 3 → g.shape.Sites → ℝ),
      g.IsShallowSolve o device P' r s m held pushes δ Q → ∑ a, g.h a ≤ δ →
      (∀ i ∉ T, |P' i - P i| ≤ δ) →
      (∀ i ∈ T, |g.inflow o device i (g.shallowVelocity m Q held pushes) -
        device.entering i u| ≤ δ) →
        ∫ x in device.Ω, ‖g.extend o (g.shallowVelocity m Q held pushes) x - u x‖ ^ 2 ≤ ε

/-- Finer and more exact solves are among them. -/
private theorem IsNear.mono {ε δ δ' : ℝ} (near : IsNear device T least most ε δ u) (le : δ' ≤ δ) :
    IsNear device T least most ε δ' u :=
  fun P r s measurable r_mem integrable flow g o P' m Q held pushes solve fine holds brings =>
    near P r s measurable r_mem integrable flow g o P' m Q held pushes
      { solve with
        resists := fun t fluid x x_mem => (solve.resists t fluid x x_mem).trans le
        pushed := fun t fluid a x x_mem => (solve.pushed t fluid a x x_mem).trans le }
      (fine.trans le) (fun i i_mem => (holds i i_mem).trans le)
      fun i i_mem => (brings i i_mem).trans le

/-- One `δ` serves for all flows that are near one. -/
private theorem exists_isNear (approached : device.IsApproached)
    (bounded : Bornology.IsBounded device.Ω) (few : {i | (device.port i).Nonempty}.Finite)
    (closed : ∀ i, IsCompact (device.port i))
    (apart : ∀ i k, i ≠ k → Disjoint (device.port i) (device.port k))
    (least_pos : 0 < least) (most_nonneg : 0 ≤ most) {ε : ℝ} (ε_pos : 0 < ε)
    {k : Lp ℝ³ 2 device.volume} (k_mem : k ∈ device.testFlows.topologicalClosure) :
    ∃ ρ > 0, ∃ δ > 0, ∀ u, ‖u - k‖ < ρ → IsNear device T least most ε δ u := by
  have finite := device.isFiniteMeasure_volume bounded
  have none (i : σ) (i_notMem : i ∉ few.toFinset) : device.port i = ∅ :=
    not_nonempty_iff_eq_empty.mp (by simpa using i_notMem)
  obtain ⟨n, w, tests, C, C_nonneg, shared⟩ := Device.exists_shares (device := device) T
  let W : ℝ := ∑ j, ‖(tests j).toMotion.fst‖
  let S : ℝ := ∑ i ∈ T, ‖device.entering i‖
  let S' : ℝ := ∑ i ∈ few.toFinset, ‖device.entering i‖
  let R : ℝ := √(3 * volume.real device.Ω)
  have W_nonneg : 0 ≤ W := by positivity
  have S_nonneg : 0 ≤ S := by positivity
  have S'_nonneg : 0 ≤ S' := by positivity
  have R_nonneg : 0 ≤ R := Real.sqrt_nonneg _
  let c : ℝ := √ε / 3
  have c_pos : 0 < c := by positivity
  have c_sq : 9 * c ^ 2 = ε := by
    simp only [c, div_pow, Real.sq_sqrt ε_pos.le]
    ring
  -- how near the test velocity has to be
  obtain ⟨d₀, d₀_pos, d_small⟩ := exists_small most_nonneg (by positivity : 0 < least / 2 * c / 3)
  let d : ℝ := min d₀ c
  have d_pos : 0 < d := by positivity
  obtain ⟨ρ₁, ρ₁_pos, ρ₁_small⟩ := exists_small (q := 1 + C * S * W) (by positivity)
    (by positivity : 0 < d / 4)
  obtain ⟨ρ₂, ρ₂_pos, ρ₂_small⟩ := exists_small (q := C * S) (by positivity)
    (by norm_num : (0 : ℝ) < 1 / 4)
  let ρ : ℝ := min ρ₁ ρ₂
  have ρ_pos : 0 < ρ := by positivity
  have near₁ := ρ₁_small ρ ρ_pos.le (min_le_left _ _)
  have near₂ := ρ₂_small ρ ρ_pos.le (min_le_right _ _)
  obtain ⟨_, ⟨_, ⟨φ, test, rfl⟩, rfl⟩, φ_near⟩ :=
    Metric.mem_closure_iff.mp k_mem ρ ρ_pos
  rw [dist_eq_norm] at φ_near
  change ‖k - test.toMotion.fst‖ < ρ at φ_near
  -- how little the blends may change over a site
  have family := Device.IsTestFamily.blends test tests
  obtain ⟨A, A_nonneg, A_le⟩ := family.bounded
  obtain ⟨η₁, η₁_pos, η₁_small⟩ := exists_small (q := most * R) (by positivity)
    (by positivity : 0 < least / 2 * c / 3)
  obtain ⟨η₂, η₂_pos, η₂_small⟩ := exists_small (q := 3 * R) (by positivity) c_pos
  let η : ℝ := min η₁ η₂
  have η_pos : 0 < η := by positivity
  have change₁ := η₁_small η η_pos.le (min_le_left _ _)
  have change₂ := η₂_small η η_pos.le (min_le_right _ _)
  obtain ⟨δ₀, δ₀_pos, steady⟩ := family.steady η η_pos
  obtain ⟨δ₁, δ₁_pos, δ₁_small⟩ := exists_small (q := (A + 1) * R + S') (by positivity)
    (by positivity : 0 < least / 2 * c / 3)
  obtain ⟨δ₂, δ₂_pos, δ₂_small⟩ := exists_small (q := C * W) (by positivity)
    (by positivity : 0 < d / 2)
  obtain ⟨δ₃, δ₃_pos, δ₃_small⟩ := exists_small (q := C) C_nonneg (by norm_num : (0 : ℝ) < 1 / 2)
  let δ : ℝ := min (min δ₀ δ₁) (min (min δ₂ δ₃) (least / 2))
  have δ_pos : 0 < δ := by positivity
  have fine₀ : δ ≤ δ₀ := (min_le_left _ _).trans (min_le_left _ _)
  have fine₁ := δ₁_small δ δ_pos.le ((min_le_left _ _).trans (min_le_right _ _))
  have fine₂ := δ₂_small δ δ_pos.le
    ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
  have fine₃ := δ₃_small δ δ_pos.le
    ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
  have fine₄ : δ ≤ least / 2 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨ρ, ρ_pos, δ, δ_pos, fun u u_near P r s measurable r_mem integrable flow g o P' m Q held
    pushes solve fine holds brings => ?_⟩
  set U := g.shallowVelocity m Q held pushes
  have idle (x : g.shape.Face) (still : g.carries x = false) : U x = 0 := by
    simp [U, shallowVelocity, still]
  have h_pos := solve.h_pos
  have fills := solve.fills
  have beside : ‖u - test.toMotion.fst‖ ≤ 2 * ρ := by
    have := norm_sub_le_norm_sub_add_norm_sub u k test.toMotion.fst
    linarith
  -- the blend that brings in what the solve does
  have found := fills.extendFlow_mem apart none h_pos idle solve.conserves
  have entering (i : σ) : device.entering i (g.extendFlow o U device) = g.inflow o device i U := by
    obtain ⟨χ, one, -⟩ := device.untied.exists_isTestSolute few.toFinset none
      (fun i => subset_rfl) closed (fun i _ k _ ne => apart i k ne) (Pi.single i 1)
    exact fills.entering_extendFlow apart none h_pos idle solve.conserves one
  have near_found : g.extendFlow o U device ∈ device.testFlows.topologicalClosure := by
    have whole := approached _ found
    rwa [Device.inFluid_eq_self (coeFn_extendFlow.mono fun x x_eq x_notMem => x_eq.trans
      (extend_eq_zero fun t fluid x_mem => x_notMem (fills.inside t fluid x_mem)))] at whole
  obtain ⟨a, a_le, same⟩ := shared (g.extendFlow o U device - test.toMotion.fst)
    (Submodule.sub_mem _ near_found
      (Submodule.le_topologicalClosure _ ⟨_, ⟨φ, test, rfl⟩, rfl⟩))
  have a_le := a_le (δ + S * (2 * ρ)) (by positivity) fun i i_mem => by
    have split : device.entering i (g.extendFlow o U device - test.toMotion.fst) =
        (g.inflow o device i U - device.entering i u) +
          device.entering i (u - test.toMotion.fst) := by
      rw [map_sub, map_sub, entering]
      ring
    rw [split]
    refine (abs_add_le _ _).trans (add_le_add (brings i i_mem) ?_)
    exact ((device.entering i).le_opNorm _).trans (mul_le_mul (Finset.single_le_sum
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
      device.entering i blended.toMotion.fst = g.inflow o device i U := by
    have rest := same i i_mem
    rw [map_sub, entering] at rest
    rw [motion, map_add, map_sum]
    simp only [map_smul, smul_eq_mul]
    linarith
  have D_le : ‖u - blended.toMotion.fst‖ ≤ d := by
    have added : ‖∑ j, a j • (tests j).toMotion.fst‖ ≤ ‖a‖ * W := by
      rw [Finset.mul_sum]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_right (norm_le_pi_norm a j) (norm_nonneg _)
    have scaled := mul_le_mul_of_nonneg_right a_le W_nonneg
    rw [motion, ← sub_sub]
    refine (norm_sub_le _ _).trans ?_
    linarith
  have member : blend φ w a ∈ {ψ | ∃ a : Fin n → ℝ, ‖a‖ ≤ 1 ∧ ψ = blend φ w a} :=
    ⟨a, a_le_one, rfl⟩
  have changes (x y : ℝ³) (near : dist x y ≤ ∑ a, g.h a) :
      ‖blend φ w a x - blend φ w a y‖ ≤ η :=
    steady _ member x y (near.trans (fine.trans fine₀))
  have bound := solve.size_le bounded none closed apart measurable r_mem least_pos most_nonneg fine₄
    δ_pos.le integrable flow holds blended A_nonneg (A_le _ member) changes φ_brings
  set E := U - g.faceMean o fun a' x => blend φ w a x a'
  have small : g.size E ≤ c := by
    have one := d_small _ (norm_nonneg (u - blended.toMotion.fst)) (D_le.trans (min_le_left _ _))
    refine le_of_mul_le_mul_left ?_ (by positivity : 0 < least / 2)
    refine bound.trans ?_
    linarith
  -- the three errors
  have E_split (x : ℝ³) : g.extend o U x - u x = g.extend o E x +
      (g.extend o (g.faceMean o fun a' x => blend φ w a x a') x - blend φ w a x) +
        (blend φ w a x - u x) := by
    have whole := extend_add (o := o) E (g.faceMean o fun a' x => blend φ w a x a') x
    rw [sub_add_cancel] at whole
    rw [whole]
    abel
  have finite' : IsFiniteMeasure (volume.restrict device.Ω) :=
    ⟨by simpa using bounded.measure_lt_top⟩
  have fields (V : g.shape.Face → ℝ) : MemLp (g.extend o V) 2 (volume.restrict device.Ω) := by
    obtain ⟨B, le⟩ := exists_norm_extend_le (g := g) (o := o) (E := V)
    exact .of_bound measurable_extend.aestronglyMeasurable B (.of_forall le)
  have smooth : MemLp (blend φ w a) 2 (volume.restrict device.Ω) :=
    (blended.smooth.continuous.memLp_of_hasCompactSupport blended.compact).restrict _
  have limit : MemLp u 2 (volume.restrict device.Ω) := by
    rw [← device.restrict_volume]
    exact (Lp.memLp u).restrict _
  simp only [E_split]
  rw [← c_sq]
  refine setIntegral_norm_add_add_sq_le (fields E) ((fields _).sub smooth) (smooth.sub limit)
    ?_ ?_ ?_
  · refine (fills.setIntegral_norm_extend_sq_le h_pos).trans ?_
    exact (Real.sqrt_le_left c_pos.le).mp small
  · have near := fills.ae_norm_extend_faceMean_sub_le h_pos blended changes
    refine (integral_mono_ae (((fields _).sub smooth).integrable_norm_pow two_ne_zero)
      (integrable_const ((3 * η) ^ 2)) (near.mono fun x le =>
        pow_le_pow_left₀ (norm_nonneg _) le 2)).trans ?_
    have R_sq : R ^ 2 = 3 * volume.real device.Ω := Real.sq_sqrt (by positivity)
    rw [setIntegral_const, smul_eq_mul]
    have := pow_le_pow_left₀ (by positivity) change₂ 2
    have : 0 ≤ volume.real device.Ω * η ^ 2 := by positivity
    nlinarith
  · have φ_eq : ∀ᵐ x ∂volume.restrict device.Ω,
        (u - blended.toMotion.fst) x = u x - blend φ w a x := by
      rw [← device.restrict_volume]
      filter_upwards [ae_restrict_of_ae blended.coeFn_fst, ae_restrict_of_ae (Lp.coeFn_sub u
        blended.toMotion.fst), ae_restrict_mem device.open_Ω.measurableSet] with x x_eq less x_mem
      rw [less, Pi.sub_apply, x_eq, indicator_of_mem x_mem]
    have part : ∫ x in device.Ω, ‖(u - blended.toMotion.fst) x‖ ^ 2 ≤
        ‖u - blended.toMotion.fst‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq (u - blended.toMotion.fst), L2.inner_def,
        ← device.restrict_volume]
      simp only [real_inner_self_eq_norm_sq]
      exact setIntegral_le_integral ((Lp.memLp _).integrable_norm_pow two_ne_zero)
        (.of_forall fun x => sq_nonneg _)
    refine le_trans (le_of_eq (integral_congr_ae ?_)) (part.trans
      (pow_le_pow_left₀ (norm_nonneg _) (D_le.trans (min_le_right _ _)) 2))
    filter_upwards [φ_eq] with x x_eq
    rw [x_eq, Pi.sub_apply, norm_sub_rev]

/-- **The shallow solver converges to the shallow flows** of a device whose flows test velocities
come near, at one rate for a compact family of flows, such as those of a run at all of its times.
For every `ε` there is a `δ` such that every solve on a grid with spacings of at most `δ` is within
`ε` of its flow in the mean square, where the sites resist and push as the device does up to `δ`,
the ports hold their pressures up to `δ`, and those of `T` bring in what the flow does up to `δ`,
whatever pressure they hold. The resistances and the forces of the family lie between two bounds
and need not be continuous. -/
theorem converges_to_shallow_flows (approached : device.IsApproached)
    (bounded : Bornology.IsBounded device.Ω) (few : {i | (device.port i).Nonempty}.Finite)
    (closed : ∀ i, IsCompact (device.port i))
    (apart : ∀ i k, i ≠ k → Disjoint (device.port i) (device.port k))
    {K : Set (Lp ℝ³ 2 device.volume)} (compact : IsCompact K) (least_pos : 0 < least)
    (most_nonneg : 0 ≤ most) {ε : ℝ} (ε_pos : 0 < ε) :
    ∃ δ > 0, ∀ u ∈ K, ∀ {P : σ → ℝ} {r : ℝ³ → ℝ} {s : ℝ³ → ℝ³}, Measurable r →
      (∀ x ∈ device.Ω, r x ∈ Icc least most) → IntegrableOn s device.Ω →
      device.IsShallowFlow T P r s u → ∀ {g : FluidGrid ℝ} {o : ℝ³} {P' : σ → ℝ}
        {m Q : g.shape.Sites → ℝ} {held : g.shape.Face → ℝ} {pushes : Fin 3 → g.shape.Sites → ℝ},
        g.IsShallowSolve o device P' r s m held pushes δ Q → ∑ a, g.h a ≤ δ →
        (∀ i ∉ T, |P' i - P i| ≤ δ) →
        (∀ i ∈ T, |g.inflow o device i (g.shallowVelocity m Q held pushes) -
          device.entering i u| ≤ δ) →
          ∫ x in device.Ω, ‖g.extend o (g.shallowVelocity m Q held pushes) x - u x‖ ^ 2 ≤ ε := by
  suffices all : ∃ δ > 0, ∀ u ∈ device.inFluid '' K ∩ device.testFlows.topologicalClosure,
      IsNear device T least most ε δ u by
    obtain ⟨δ, δ_pos, near⟩ := all
    refine ⟨δ, δ_pos, fun u u_mem P r s measurable r_mem integrable flow g o P' m Q held pushes
      solve fine holds brings => ?_⟩
    have cut := near _ ⟨mem_image_of_mem _ u_mem, approached u flow.flows⟩ P r s measurable r_mem
      integrable flow.inFluid g o P' m Q held pushes solve fine holds
        (by simpa only [Device.entering_inFluid] using brings)
    refine le_trans (le_of_eq (integral_congr_ae ?_)) cut
    filter_upwards [Device.inFluid_ae_eq u] with x same
    rw [same]
  refine ((compact.image device.inFluid.continuous).inter_right
    (Submodule.isClosed_topologicalClosure _)).induction_on
    ⟨1, one_pos, fun u u_mem => u_mem.elim⟩
    (fun S S' subset ⟨δ, δ_pos, all⟩ => ⟨δ, δ_pos, fun u u_mem => all u (subset u_mem)⟩)
    (fun S S' ⟨δ, δ_pos, all⟩ ⟨δ', δ'_pos, all'⟩ => ⟨min δ δ', by positivity, fun u u_mem =>
      u_mem.elim (fun u_mem => (all u u_mem).mono (min_le_left _ _))
        fun u_mem => (all' u u_mem).mono (min_le_right _ _)⟩) fun k k_mem => ?_
  obtain ⟨ρ, ρ_pos, δ, δ_pos, near⟩ := exists_isNear approached bounded few closed apart least_pos
    most_nonneg ε_pos k_mem.2
  exact ⟨Metric.ball k ρ, nhdsWithin_le_nhds (Metric.ball_mem_nhds k ρ_pos), δ, δ_pos,
    fun u u_near => near u (by simpa [dist_eq_norm] using u_near)⟩

end FluidGrid

end MicroSimulator
