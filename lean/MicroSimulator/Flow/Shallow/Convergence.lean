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
velocities approach the flow of the model as the grid is refined, `converges_to_shallow_flows`, and
that, extended over the sites, they do so in the mean square, `converges_in_mean_square`. The
resistance may jump, as it does where the depth steps, and so may the flow.

Let `u` be the flow of the model, `φ` a test velocity near it, and `E` the velocities of the solver
less the means of `φ` over the faces. The flow has a pressure, and there is a smooth one, `q`, whose
slope is near what the cells push with less what resists the fluid,
`Device.IsShallowFlow.exists_pressure`. The slope of `q` does on `E`, extended over the sites, what
the ports do by its levels. The solver has a law of its own against `E`. The two differ in what a
site makes of the resistance and of the force, in `u` less `φ`, in the slope of `q`, and in the
volume that the solver loses, so the resistance takes no more of `E` than these do,
`IsShallowSolve.energy_le`. Here a face stands for the half site on each side of it. Two halves
resist in series, which is why the mobility of a face is the harmonic mean of those of its sites,
and why the velocities that the solver forms of its pressures balance exactly,
`balance_shallowVelocity`.

A solve stops when it leaks little, not when it leaks nothing. The volume that it loses counts with
the pressure at which it is lost, `FluidGrid.leak`, since that is the work that it does.

Two kinds of errors are told apart. How fine the grid is, how much a solve leaks, and how nearly the
ports do what is asked are small together, at most `δ`. The resistance and the pushes may be off by
an `e` that is not small, as they are where the cells of a run are off their course, and a force may
drive the solve that is none of the model's. Both add to the error by factors that do not depend on
how near `φ` is to the flow.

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

/-- **The sites follow a field** `f` with the numbers `γ`: each has nearly a value that the field
takes in it, up to `e`, and the places where the field has another one fill a volume of at most `v`.
So the field may jump within a few sites. -/
structure Follows (g : FluidGrid ℝ) (o : ℝ³) (f : ℝ³ → ℝ) (γ : g.shape.Sites → ℝ) (e v : ℝ) :
    Prop where
  /-- a site has nearly a value that the field takes in it -/
  somewhere : ∀ t, g.fluid t → ∃ x ∈ g.tile o t, |f x - γ t| ≤ e
  /-- in most of the volume the field is near the number of the site -/
  mostly : volume.real {x | ∃ t, g.fluid t ∧ x ∈ g.tile o t ∧ e < |f x - γ t|} ≤ v

namespace Follows

variable {g : FluidGrid ℝ} {o : ℝ³} {f f' : ℝ³ → ℝ} {γ γ' : g.shape.Sites → ℝ} {e e' v v' : ℝ}

/-- The places where the numbers are off have a finite volume. -/
theorem measure_off_lt_top (g : FluidGrid ℝ) (o : ℝ³) (f : ℝ³ → ℝ) (γ : g.shape.Sites → ℝ)
    (e : ℝ) : volume {x | ∃ t, g.fluid t ∧ x ∈ g.tile o t ∧ e < |f x - γ t|} < ⊤ := by
  have finite (t : g.shape.Sites) : volume (g.tile o t) < ⊤ := by
    rw [tile, volume_boxRegion]
    exact ENNReal.prod_lt_top fun _ _ => ENNReal.ofReal_lt_top
  refine (measure_mono (t := ⋃ t, g.tile o t) ?_).trans_lt ((measure_iUnion_le _).trans_lt ?_)
  · rintro x ⟨t, -, x_mem, -⟩
    exact mem_iUnion.mpr ⟨t, x_mem⟩
  · rw [tsum_fintype]
    exact ENNReal.sum_lt_top.mpr fun t _ => finite t

/-- They can be measured if the field can. -/
theorem measurableSet_off (measurable : Measurable f) :
    MeasurableSet {x | ∃ t, g.fluid t ∧ x ∈ g.tile o t ∧ e < |f x - γ t|} := by
  have same : {x | ∃ t, g.fluid t ∧ x ∈ g.tile o t ∧ e < |f x - γ t|} =
      ⋃ t, ⋃ _ : g.fluid t = true, g.tile o t ∩ {x | e < |f x - γ t|} := by
    ext x
    simp only [mem_ofPred_eq, mem_iUnion, mem_inter_iff, exists_prop]
  rw [same]
  refine .iUnion fun t => .iUnion fun _ => isOpen_boxRegion.measurableSet.inter ?_
  exact measurableSet_lt measurable_const (measurable_norm.comp (measurable.sub_const _))

/-- **If the numbers and the field both change by little**, they still follow it. -/
theorem trans (follows : g.Follows o f γ e v) {c : ℝ}
    (near : ∀ t, g.fluid t → ∀ x ∈ g.tile o t, |(f' x - γ' t) - (f x - γ t)| ≤ c)
    (e_le : e + c ≤ e') (v_le : v ≤ v') : g.Follows o f' γ' e' v' := by
  have le (t) (fluid : g.fluid t) (x) (x_mem : x ∈ g.tile o t) :
      |f' x - γ' t| ≤ |f x - γ t| + c := by
    have := abs_sub_abs_le_abs_sub (f' x - γ' t) (f x - γ t)
    linarith [near t fluid x x_mem]
  refine ⟨fun t fluid => ?_, (ENNReal.toReal_mono (measure_off_lt_top g o f γ e).ne
    (measure_mono ?_)).trans (follows.mostly.trans v_le)⟩
  · obtain ⟨x, x_mem, close⟩ := follows.somewhere t fluid
    exact ⟨x, x_mem, (le t fluid x x_mem).trans (by linarith)⟩
  · rintro x ⟨t, fluid, x_mem, far⟩
    exact ⟨t, fluid, x_mem, by linarith [le t fluid x x_mem]⟩

/-- Numbers that follow a field closely follow it loosely. -/
theorem mono (follows : g.Follows o f γ e v) (e_le : e ≤ e') (v_le : v ≤ v') :
    g.Follows o f γ e' v' :=
  follows.trans (c := 0) (fun _ _ _ _ => by simp) (by simpa using e_le) v_le

/-- Only the field within the sites counts. -/
theorem congr (follows : g.Follows o f γ e v)
    (same : ∀ t, g.fluid t → ∀ x ∈ g.tile o t, f' x = f x) : g.Follows o f' γ e v :=
  follows.trans (c := 0) (fun t fluid x x_mem => by simp [same t fluid x x_mem]) (by simp) le_rfl

end Follows

/-- **A solve of the shallow flow** on a grid that fills a device whose ports hold the pressures
`P`. The fluid is resisted by `r` and pushed by `s`, and a site by `rough` and by `pushes`. The
pushes differ from `s` by at most `e` within the site, and so does the resistance from `r` but in a
volume of at most `δ`. A force `lag` drives the solve besides, and not the flow. The balance of a
face counts the half site on each side of it. Its residual is at most `e`, and the solve leaks at
most `δ`. -/
structure IsShallowSolve (g : FluidGrid ℝ) (o : ℝ³) (device : Device σ) (P : σ → ℝ) (r : ℝ³ → ℝ)
    (s : ℝ³ → ℝ³) (rough : g.shape.Sites → ℝ) (held : g.shape.Face → ℝ)
    (pushes : Fin 3 → g.shape.Sites → ℝ) (lag : g.shape.Face → ℝ) (δ e : ℝ)
    (U : g.shape.Face → ℝ) (Q : g.shape.Sites → ℝ) : Prop where
  /-- every spacing is positive -/
  h_pos : ∀ a, 0 < g.h a
  /-- the grid is fine -/
  h_le : ∑ a, g.h a ≤ δ
  /-- it fills the device -/
  fills : g.Fills o device P held
  /-- it has sites along every axis -/
  wide : ∀ a, 0 < g.shape.dim a
  /-- the resistance is that of the flow -/
  resists : g.Follows o r rough e δ
  /-- so is the force -/
  pushed : ∀ t, g.fluid t → ∀ a, ∀ x ∈ g.tile o t, |s x a - pushes a t| ≤ e
  /-- the solve finds no flow where the grid carries none -/
  idle : ∀ x, g.carries x = false → U x = 0
  /-- the forces balance but for a small residual -/
  balance : ∀ x, g.carries x → |g.halvesBeside rough x * U x + (g.G *ᵥ Q) x -
    g.force 0 held 0 x - g.halvesBeside (pushes x.1) x - lag x| ≤ e
  /-- what enters a site leaves it, but for little -/
  leaks : g.leak U Q ≤ δ

/-- A solve that meets the conditions meets looser ones. -/
theorem IsShallowSolve.mono {g : FluidGrid ℝ} {o : ℝ³} {P : σ → ℝ} {r : ℝ³ → ℝ} {s : ℝ³ → ℝ³}
    {rough : g.shape.Sites → ℝ} {held : g.shape.Face → ℝ} {pushes : Fin 3 → g.shape.Sites → ℝ}
    {lag : g.shape.Face → ℝ} {δ δ' e : ℝ} {U : g.shape.Face → ℝ} {Q : g.shape.Sites → ℝ}
    (solve : g.IsShallowSolve o device P r s rough held pushes lag δ e U Q) (le : δ ≤ δ') :
    g.IsShallowSolve o device P r s rough held pushes lag δ' e U Q :=
  { solve with
    h_le := solve.h_le.trans le
    resists := solve.resists.mono le_rfl le
    leaks := solve.leaks.trans le }

/-- **The velocities that the pressures of the solver drive** balance exactly, where the sites have
the mobilities `m`. -/
theorem balance_shallowVelocity {g : FluidGrid ℝ} {m : g.shape.Sites → ℝ}
    (m_pos : ∀ t, g.fluid t → 0 < m t) (Q : g.shape.Sites → ℝ) (held : g.shape.Face → ℝ)
    (pushes : Fin 3 → g.shape.Sites → ℝ) {x : g.shape.Face} (carries : g.carries x)
    (clear : g.isClear x) :
    g.halvesBeside (fun t => (m t)⁻¹) x * g.shallowVelocity m Q held pushes x + (g.G *ᵥ Q) x -
      g.force 0 held 0 x - g.halvesBeside (pushes x.1) x = 0 := by
  rw [halvesBeside_inv_mul_shallowVelocity m_pos carries clear, force_eq g Q held 0 carries clear]
  ring

variable {g : FluidGrid ℝ} {o : ℝ³} {P P' : σ → ℝ} {r : ℝ³ → ℝ} {s : ℝ³ → ℝ³}
  {rough Q : g.shape.Sites → ℝ} {held lag U : g.shape.Face → ℝ}
  {pushes : Fin 3 → g.shape.Sites → ℝ} {δ e : ℝ}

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
    (steady : ∀ x y, dist x y ≤ ∑ a, g.h a → ‖φ x - φ y‖ ≤ η)
    (still : g.IsStillBeside device φ) {t : g.shape.Sites} (fluid : g.fluid t)
    (d : Direction) {x : ℝ³} (x_mem : x ∈ g.tile o t) :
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
    rw [(still _ wall).1, sub_zero] at near
    simpa [faceMean, carries] using (PiLp.norm_apply_le (φ x) d.1).trans near

/-- **So the means, extended over the sites, are near the velocity.** -/
theorem Fills.ae_norm_extend_faceMean_sub_le (fills : g.Fills o device P held)
    (h_pos : ∀ a, 0 < g.h a) {φ : ℝ³ → ℝ³} (test : device.IsTestVelocity φ) {η : ℝ}
    (steady : ∀ x y, dist x y ≤ ∑ a, g.h a → ‖φ x - φ y‖ ≤ η)
    (still : g.IsStillBeside device φ) : ∀ᵐ x ∂volume.restrict device.Ω,
      ‖g.extend o (g.faceMean o fun a x => φ x a) x - φ x‖ ≤ 3 * η := by
  have η_nonneg : 0 ≤ η := (norm_nonneg _).trans (steady 0 0 (by
    rw [dist_self]
    exact Finset.sum_nonneg fun a _ => (h_pos a).le))
  filter_upwards [fills.ae_mem_tile_or_near] with x either
  by_cases inside : ∃ t, g.fluid t ∧ x ∈ g.tile o t
  swap
  · rw [extend_eq_zero fun t fluid x_mem => inside ⟨t, fluid, x_mem⟩,
      (still x (either.resolve_left inside)).1]
    simpa using η_nonneg
  obtain ⟨t, fluid, x_mem⟩ := inside
  have each (a : Fin 3) : ‖(g.extend o (g.faceMean o fun a x => φ x a) x - φ x) a‖ ≤ η := by
    obtain ⟨nonneg, le_one⟩ := shareIn_mem h_pos x_mem a
    have low := abs_le.mp (fills.abs_sub_faceMean_le h_pos test steady still fluid (a, false) x_mem)
    have high := abs_le.mp (fills.abs_sub_faceMean_le h_pos test steady still fluid (a, true) x_mem)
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

/-- A face that carries fluid has a site beside it, half of which is its own. -/
theorem half_le_halvesBeside (wide : ∀ a, 0 < g.shape.dim a) {x : g.shape.Face}
    (clear : g.isClear x) : 1 / 2 ≤ g.halvesBeside 1 x := by
  have each (side : Option g.shape.Sites) :
      0 ≤ (side.filter g.fluid).elim (0 : ℝ) (1 : g.shape.Sites → ℝ) := by
    cases side.filter g.fluid <;> simp
  have low := each (g.shape.lowerSite x.1 x.2)
  have high := each (g.shape.upperSite x.1 x.2)
  obtain ⟨t, ⟨a, up⟩, fluid, rfl⟩ := exists_side wide clear
  unfold halvesBeside
  cases up
  · have own : g.shape.upperSite a (g.shape.lowerFace a t) = some t :=
      (Shape.upperSite_eq_some g.shape).mpr rfl
    simp only [sideOf, Bool.false_eq_true, ↓reduceIte] at low ⊢
    simp only [own, Option.filter_some, fluid, ↓reduceIte, Option.elim_some, Pi.one_apply]
    linarith
  · have own : g.shape.lowerSite a (g.shape.upperFace a t) = some t :=
      (Shape.lowerSite_eq_some g.shape).mpr rfl
    simp only [sideOf, ↓reduceIte] at high ⊢
    simp only [own, Option.filter_some, fluid, ↓reduceIte, Option.elim_some, Pi.one_apply]
    linarith

/-- **Velocities are no greater than twice their size**, by their squares, if there are none where
the grid carries no flow. -/
theorem Fills.sum_sq_le_size (fills : g.Fills o device P held) (h_pos : ∀ a, 0 < g.h a)
    (wide : ∀ a, 0 < g.shape.dim a) {E : g.shape.Face → ℝ}
    (idle : ∀ x, g.carries x = false → E x = 0) :
    (∏ a, g.h a) * ∑ x, E x ^ 2 ≤ 2 * g.size E ^ 2 := by
  have V_nonneg : 0 ≤ ∏ a, g.h a := Finset.prod_nonneg fun a _ => (h_pos a).le
  have energy : 0 ≤ (∏ a, g.h a) * ∑ x, g.halvesBeside 1 x * E x ^ 2 :=
    mul_nonneg V_nonneg (Finset.sum_nonneg fun x _ => mul_nonneg
      (halvesBeside_nonneg (fun _ _ => zero_le_one) x) (sq_nonneg _))
  rw [size, Real.sq_sqrt energy, mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ V_nonneg
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  by_cases carries : g.carries x
  · have := mul_le_mul_of_nonneg_right (half_le_halvesBeside wide (fills.clear x carries))
      (sq_nonneg (E x))
    linarith
  · simp [idle x (by simpa using carries)]

/-- On each site the squares of the means are no more than those of the velocity there. -/
private theorem Fills.sum_faceMean_sq_le (fills : g.Fills o device P held) (h_pos : ∀ a, 0 < g.h a)
    {φ : ℝ³ → ℝ³} (test : device.IsTestVelocity φ) {η : ℝ}
    (steady : ∀ x y, dist x y ≤ ∑ a, g.h a → ‖φ x - φ y‖ ≤ η)
    (still : g.IsStillBeside device φ) {t : g.shape.Sites} (fluid : g.fluid t)
    {x : ℝ³} (x_mem : x ∈ g.tile o t) {v : g.shape.Face → ℝ}
    (v_eq : v = g.faceMean o fun a x => φ x a) :
    ∑ a, (v ⟨a, g.shape.lowerFace a t⟩ ^ 2 + v ⟨a, g.shape.upperFace a t⟩ ^ 2) / 2 ≤
      6 * (‖φ x‖ ^ 2 + η ^ 2) := by
  have each (d : Direction) : v (g.sideOf t d) ^ 2 ≤ 2 * ‖φ x‖ ^ 2 + 2 * η ^ 2 := by
    have near := fills.abs_sub_faceMean_le h_pos test steady still fluid d x_mem
    have own := PiLp.norm_apply_le (φ x) d.1
    rw [← v_eq] at near
    rw [Real.norm_eq_abs] at own
    have one := pow_le_pow_left₀ (abs_nonneg _) near 2
    have two := pow_le_pow_left₀ (abs_nonneg _) own 2
    rw [sq_abs] at one two
    linarith [sq_nonneg (2 * φ x d.1 - v (g.sideOf t d))]
  refine (Finset.sum_le_card_nsmul _ _ (2 * ‖φ x‖ ^ 2 + 2 * η ^ 2) fun a _ => ?_).trans_eq ?_
  · have low := each (a, false)
    have high := each (a, true)
    simp only [sideOf, ↓reduceIte, Bool.false_eq_true] at low high
    linarith
  · rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring

/-- **The size of the means of a steady velocity** is bounded by the velocity in the mean square. -/
theorem Fills.size_faceMean_sq_le (fills : g.Fills o device P held) (h_pos : ∀ a, 0 < g.h a)
    (bounded : Bornology.IsBounded device.Ω) {φ : ℝ³ → ℝ³} (test : device.IsTestVelocity φ) {η : ℝ}
    (steady : ∀ x y, dist x y ≤ ∑ a, g.h a → ‖φ x - φ y‖ ≤ η)
    (still : g.IsStillBeside device φ) : g.size (g.faceMean o fun a x => φ x a) ^ 2 ≤
      6 * ((∫ x in device.Ω, ‖φ x‖ ^ 2) + η ^ 2 * volume.real device.Ω) := by
  obtain ⟨v, v_eq⟩ : ∃ v, v = g.faceMean o fun a x => φ x a := ⟨_, rfl⟩
  have V_nonneg : 0 ≤ ∏ a, g.h a := Finset.prod_nonneg fun a _ => (h_pos a).le
  have energy : 0 ≤ (∏ a, g.h a) * ∑ x, g.halvesBeside 1 x * v x ^ 2 :=
    mul_nonneg V_nonneg (Finset.sum_nonneg fun x _ => mul_nonneg
      (halvesBeside_nonneg (fun _ _ => zero_le_one) x) (sq_nonneg _))
  have finite : volume device.Ω ≠ ⊤ := bounded.measure_lt_top.ne
  have squares : IntegrableOn (fun x => ‖φ x‖ ^ 2) device.Ω :=
    ((test.smooth.continuous.memLp_of_hasCompactSupport (p := 2)
      test.compact).integrable_norm_pow two_ne_zero).integrableOn
  have constant : IntegrableOn (fun _ : ℝ³ => η ^ 2) device.Ω := integrableOn_const finite
  obtain ⟨f, f_eq⟩ : ∃ f : ℝ³ → ℝ, f = fun x => 6 * (‖φ x‖ ^ 2 + η ^ 2) := ⟨_, rfl⟩
  have integrable : IntegrableOn f device.Ω := f_eq ▸ (squares.add constant).const_mul 6
  have site (t : g.shape.Sites) (fluid : g.fluid t) :
      (∏ a, g.h a) * ∑ a, (v ⟨a, g.shape.lowerFace a t⟩ ^ 2 +
        v ⟨a, g.shape.upperFace a t⟩ ^ 2) / 2 ≤ ∫ x in g.tile o t, f x := by
    obtain ⟨c, c_eq⟩ : ∃ c, c = ∑ a, (v ⟨a, g.shape.lowerFace a t⟩ ^ 2 +
      v ⟨a, g.shape.upperFace a t⟩ ^ 2) / 2 := ⟨_, rfl⟩
    have inside := fills.inside t fluid
    have small : volume (g.tile o t) ≠ ⊤ :=
      ((measure_mono inside).trans_lt bounded.measure_lt_top).ne
    have least := setIntegral_mono_on (μ := volume) (f := fun _ => c) (g := f)
      (integrableOn_const small) (integrable.mono_set inside) isOpen_boxRegion.measurableSet
        fun x x_mem => by
          rw [c_eq, f_eq]
          exact fills.sum_faceMean_sq_le h_pos test steady still fluid x_mem v_eq
    rw [setIntegral_const, smul_eq_mul, volume_tile h_pos] at least
    rwa [← c_eq]
  have whole := sum_halvesBeside_mul (g := g) (fun _ => 1) fun x => v x ^ 2
  simp only [Pi.one_apply, one_mul] at whole
  have total : ∫ x in device.Ω, f x =
      6 * ((∫ x in device.Ω, ‖φ x‖ ^ 2) + η ^ 2 * volume.real device.Ω) := by
    rw [f_eq, integral_const_mul, integral_add squares constant, setIntegral_const, smul_eq_mul,
      mul_comm (volume.real _)]
  have tiles := integral_biUnion_finset (μ := volume) (f := f)
    (Finset.univ.filter fun t => g.fluid t) (s := g.tile o)
    (fun t _ => isOpen_boxRegion.measurableSet) (fun t _ t' _ other => disjoint_tile h_pos other)
      fun t t_mem => integrable.mono_set (fills.inside t (Finset.mem_filter.mp t_mem).2)
  have within : ⋃ t ∈ Finset.univ.filter (g.fluid ·), g.tile o t ⊆ device.Ω :=
    iUnion₂_subset fun t t_mem => fills.inside t (Finset.mem_filter.mp t_mem).2
  have part := setIntegral_mono_set integrable (.of_forall fun x => by
    rw [f_eq]
    positivity) within.eventuallyLE
  rw [← v_eq, size, Real.sq_sqrt energy, whole, Finset.mul_sum, ← total]
  refine le_trans ?_ (tiles.symm.trans_le part)
  exact Finset.sum_le_sum fun t t_mem => site t (Finset.mem_filter.mp t_mem).2

/-- **The law of the solver** against other velocities: the resistance of the half sites does on
them what the pressures of the ports and the pushes of the cells do, and what its own pressure does
on the volume that they lose, but for the residual. -/
theorem IsShallowSolve.sum_le
    (solve : g.IsShallowSolve o device P r s rough held pushes lag δ e U Q)
    {E : g.shape.Face → ℝ} (idle : ∀ x, g.carries x = false → E x = 0) :
    ∑ x, g.halvesBeside rough x * U x * E x ≤ ∑ x, E x * g.force 0 held 0 x +
      ∑ x, g.halvesBeside (pushes x.1) x * E x + ∑ t, Q t * (g.D *ᵥ E) t + ∑ x, E x * lag x +
        2 * e * ∑ x, g.halvesBeside 1 x * |E x| := by
  have lost : (g.G *ᵥ Q) ⬝ᵥ E = -∑ t, Q t * (g.D *ᵥ E) t := by
    rw [G, neg_mulVec, mulVec_transpose, neg_dotProduct, ← dotProduct_mulVec]
    rfl
  have each (x : g.shape.Face) : g.halvesBeside rough x * U x * E x ≤
      E x * g.force 0 held 0 x + g.halvesBeside (pushes x.1) x * E x - (g.G *ᵥ Q) x * E x +
        E x * lag x + 2 * e * (g.halvesBeside 1 x * |E x|) := by
    by_cases carries : g.carries x
    · have residual := solve.balance x carries
      set y := g.halvesBeside rough x * U x + (g.G *ᵥ Q) x - g.force 0 held 0 x -
        g.halvesBeside (pushes x.1) x - lag x with y_eq
      have e_nonneg : 0 ≤ e := (abs_nonneg _).trans residual
      have worked : y * E x ≤ e * |E x| := (le_abs_self _).trans ((abs_mul _ _).trans_le
        (mul_le_mul_of_nonneg_right residual (abs_nonneg _)))
      have := mul_le_mul_of_nonneg_left
        (half_le_halvesBeside solve.wide (solve.fills.clear x carries))
        (mul_nonneg (mul_nonneg zero_le_two e_nonneg) (abs_nonneg (E x)))
      have split : g.halvesBeside rough x * U x * E x = E x * g.force 0 held 0 x +
          g.halvesBeside (pushes x.1) x * E x - (g.G *ᵥ Q) x * E x + E x * lag x + y * E x := by
        rw [y_eq]
        ring
      rw [split]
      linarith
    · simp [idle x (by simpa using carries)]
  refine (Finset.sum_le_sum fun x _ => each x).trans_eq ?_
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, ← Finset.mul_sum]
  change _ - (g.G *ᵥ Q) ⬝ᵥ E + _ + _ = _
  rw [lost, sub_neg_eq_add]

/-- **Numbers of the sites as a function of the place**, zero where no site is. -/
noncomputable def onTiles (g : FluidGrid ℝ) (o : ℝ³) (f : g.shape.Sites → ℝ) (x : ℝ³) : ℝ :=
  ∑ t with g.fluid t, (g.tile o t).indicator (fun _ => f t) x

/-- It is measurable. -/
theorem measurable_onTiles {f : g.shape.Sites → ℝ} : Measurable (g.onTiles o f) :=
  Finset.measurable_sum _ fun _ _ => measurable_const.indicator isOpen_boxRegion.measurableSet

/-- Outside the sites it is nothing. -/
theorem onTiles_eq_zero {f : g.shape.Sites → ℝ} {x : ℝ³}
    (outside : ∀ t, g.fluid t → x ∉ g.tile o t) : g.onTiles o f x = 0 :=
  Finset.sum_eq_zero fun t t_mem =>
    indicator_of_notMem (outside t (Finset.mem_filter.mp t_mem).2) _

/-- In a site it is the number of the site. -/
theorem onTiles_eq (h_pos : ∀ a, 0 < g.h a) {f : g.shape.Sites → ℝ} {t : g.shape.Sites}
    (fluid : g.fluid t) {x : ℝ³} (x_mem : x ∈ g.tile o t) : g.onTiles o f x = f t := by
  rw [onTiles, Finset.sum_eq_single t (fun t' _ other => indicator_of_notMem (fun x_mem' =>
    disjoint_left.mp (disjoint_tile h_pos other) x_mem' x_mem) _)
    fun t_notMem => absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ t, fluid⟩) t_notMem,
    indicator_of_mem x_mem]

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
    (steady : ∀ x y, dist x y ≤ ∑ a, g.h a → ‖φ x - φ y‖ ≤ η) (still : g.IsStillBeside device φ)
    {U : g.shape.Face → ℝ} {c : ℝ}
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
        steady still).mono fun x le => pow_le_pow_left₀ (norm_nonneg _) le 2)).trans ?_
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

/-- What resists the fluid as the sites are resists a velocity of finite energy by one. -/
theorem memLp_onTiles_smul (h_pos : ∀ a, 0 < g.h a)
    (most_nonneg : 0 ≤ most) (rough_mem : ∀ t, g.fluid t → rough t ∈ Icc 0 most) {v : ℝ³ → ℝ³}
    (mem : MemLp v 2 (volume.restrict device.Ω)) :
    MemLp (fun x => g.onTiles o rough x • v x) 2 (volume.restrict device.Ω) := by
  refine mem.of_le_mul (c := most)
    (measurable_onTiles.aestronglyMeasurable.smul mem.aestronglyMeasurable) ?_
  refine .of_forall fun x => ?_
  by_cases inside : ∃ t, g.fluid t ∧ x ∈ g.tile o t
  swap
  · rw [onTiles_eq_zero fun t fluid x_mem => inside ⟨t, fluid, x_mem⟩, zero_smul, norm_zero]
    positivity
  obtain ⟨t, fluid, x_mem⟩ := inside
  rw [onTiles_eq h_pos fluid x_mem, norm_smul, Real.norm_of_nonneg (rough_mem t fluid).1]
  exact mul_le_mul_of_nonneg_right (rough_mem t fluid).2 (norm_nonneg _)

/-- **A field that is off from another** by at most `e` times a third, and in a small set by at most
`c`, is no larger than all of them. -/
private theorem sqrt_setIntegral_le_add {Ω : Set ℝ³} {f f' h : ℝ³ → ℝ³}
    (f_mem : MemLp f 2 (volume.restrict Ω)) (f'_mem : MemLp f' 2 (volume.restrict Ω))
    (h_mem : MemLp h 2 (volume.restrict Ω)) {e : ℝ}
    (e_nonneg : 0 ≤ e) {S : Set ℝ³} (S_measurable : MeasurableSet S) (S_finite : volume S ≠ ⊤)
    {c : ℝ} (c_nonneg : 0 ≤ c) (off : ∀ᵐ x ∂volume.restrict Ω, ‖f x - f' x‖ ≤ e * ‖h x‖ ∨
      x ∈ S ∧ ‖f x - f' x‖ ≤ c) :
    √(∫ x in Ω, ‖f x‖ ^ 2) ≤ √(∫ x in Ω, ‖f' x‖ ^ 2) + e * √(∫ x in Ω, ‖h x‖ ^ 2) +
      c * √(volume.real S) := by
  have small : volume.restrict Ω S ≠ ⊤ :=
    ((Measure.restrict_apply_le _ _).trans_lt S_finite.lt_top).ne
  let k : Lp ℝ³ 2 (volume.restrict Ω) :=
    indicatorConstLp 2 S_measurable small (c • EuclideanSpace.single 0 1)
  have k_le : ‖k‖ ≤ c * √(volume.real S) := by
    have size : ‖k‖ = c * (volume.restrict Ω).real S ^ (1 / 2 : ℝ) := by
      rw [norm_indicatorConstLp two_ne_zero ENNReal.ofNat_ne_top, norm_smul,
        Real.norm_of_nonneg c_nonneg]
      simp
    rw [size, ← Real.sqrt_eq_rpow]
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (ENNReal.toReal_mono S_finite
      (Measure.restrict_apply_le _ _))) c_nonneg
  rw [sqrt_setIntegral_norm_sq f_mem, sqrt_setIntegral_norm_sq f'_mem,
    sqrt_setIntegral_norm_sq h_mem]
  have parts : ‖f_mem.toLp - f'_mem.toLp‖ ≤ ‖e • h_mem.norm.toLp + (Lp.memLp k).norm.toLp‖ := by
    refine Lp.norm_le_norm_of_ae_le ?_
    filter_upwards [Lp.coeFn_sub f_mem.toLp f'_mem.toLp, f_mem.coeFn_toLp, f'_mem.coeFn_toLp,
      Lp.coeFn_add (e • h_mem.norm.toLp) (Lp.memLp k).norm.toLp, Lp.coeFn_smul e h_mem.norm.toLp,
      h_mem.norm.coeFn_toLp, (Lp.memLp k).norm.coeFn_toLp,
      indicatorConstLp_coeFn (p := 2) (hs := S_measurable) (hμs := small)
        (c := (c • EuclideanSpace.single 0 1 : ℝ³)), off] with
        x less x_eq x_eq' whole scaled x_eq'' own k_eq either
    rw [less, Pi.sub_apply, x_eq, x_eq', whole, Pi.add_apply, scaled, Pi.smul_apply, x_eq'', own,
      smul_eq_mul, Real.norm_of_nonneg (by positivity : 0 ≤ e * ‖h x‖ + ‖k x‖)]
    rcases either with le | ⟨x_mem, le⟩
    · exact le.trans (le_add_of_nonneg_right (norm_nonneg _))
    · refine le.trans ((le_of_eq ?_).trans (le_add_of_nonneg_left (by positivity)))
      rw [show k x = _ from k_eq, indicator_of_mem x_mem, norm_smul, Real.norm_of_nonneg c_nonneg]
      simp
  have sum := parts.trans (norm_add_le _ _)
  have same {u : ℝ³ → ℝ³} (u_mem : MemLp u 2 (volume.restrict Ω)) :
      ‖u_mem.norm.toLp‖ = ‖u_mem.toLp‖ := by
    rw [Lp.norm_toLp, Lp.norm_toLp, eLpNorm_norm _ u_mem.aestronglyMeasurable]
  rw [norm_smul, Real.norm_of_nonneg e_nonneg, same h_mem, same (Lp.memLp k), Lp.toLp_coeFn] at sum
  refine (norm_le_norm_add_norm_sub' f_mem.toLp f'_mem.toLp).trans ?_
  rw [add_assoc]
  exact add_le_add_right (sum.trans (add_le_add_right k_le _)) _

/-- No site resists by more than the device does at most, but for the error. -/
theorem IsShallowSolve.rough_le
    (solve : g.IsShallowSolve o device P r s rough held pushes lag δ e U Q)
    (r_mem : ∀ x ∈ device.Ω, r x ∈ Icc 0 most) {t : g.shape.Sites} (fluid : g.fluid t) :
    rough t ≤ most + e := by
  obtain ⟨x, x_mem, near⟩ := solve.resists.somewhere t fluid
  have off := (abs_le.mp near).1
  have := (r_mem _ (solve.fills.inside t fluid x_mem)).2
  linarith

/-- **What a smooth pressure leaves over where the fluid is resisted as the sites are** is little
more than where it is resisted as in the device, for a velocity `φ` of a speed of at most `A`. -/
theorem IsShallowSolve.sqrt_unbalanced_le
    (solve : g.IsShallowSolve o device P r s rough held pushes lag δ e U Q) {M : ℝ}
    (measurable : Measurable r) (r_le : ∀ᵐ x ∂volume.restrict device.Ω, ‖r x‖ ≤ most)
    (most_nonneg : 0 ≤ most) (M_nonneg : 0 ≤ M) (rough_mem : ∀ t, g.fluid t → rough t ∈ Icc 0 M)
    (s_mem : MemLp s 2 (volume.restrict device.Ω)) {φ : ℝ³ → ℝ³} (test : device.IsTestVelocity φ)
    (still : g.IsStillBeside device φ) {θ : σ → ℝ} {q : ℝ³ → ℝ}
    (stands : device.untied.IsTestSolute θ q) (e_nonneg : 0 ≤ e) {A : ℝ} (φ_le : ∀ x, ‖φ x‖ ≤ A) :
    √(∫ x in device.Ω, ‖s x - g.onTiles o rough x • φ x - ∇ q x‖ ^ 2) ≤
      √(∫ x in device.Ω, ‖s x - r x • φ x - ∇ q x‖ ^ 2) + e * √(∫ x in device.Ω, ‖φ x‖ ^ 2) +
        (most + M) * A * √δ := by
  have A_nonneg : 0 ≤ A := (norm_nonneg _).trans (φ_le 0)
  have φ_mem : MemLp φ 2 (volume.restrict device.Ω) :=
    (test.smooth.continuous.memLp_of_hasCompactSupport test.compact).restrict _
  have slope_mem : MemLp (∇ q) 2 (volume.restrict device.Ω) :=
    ((contDiff_gradient stands.smooth).continuous.memLp_of_hasCompactSupport
      ((stands.compact.fderiv (𝕜 := ℝ)).comp_left
        (g := (InnerProductSpace.toDual ℝ ℝ³).symm) (by simp))).restrict _
  have ρ_mem : MemLp (fun x => g.onTiles o rough x • φ x) 2 (volume.restrict device.Ω) :=
    memLp_onTiles_smul solve.h_pos M_nonneg rough_mem φ_mem
  refine (sqrt_setIntegral_le_add ((s_mem.sub ρ_mem).sub slope_mem)
    ((s_mem.sub (memLp_resisted measurable r_le most_nonneg φ_mem)).sub slope_mem) φ_mem e_nonneg
      (Follows.measurableSet_off (g := g) (o := o) (γ := rough) (e := e) measurable)
        (Follows.measure_off_lt_top g o r rough e).ne
          (by positivity : 0 ≤ (most + M) * A) ?_).trans (add_le_add_right
            (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt solve.resists.mostly) (by positivity)) _)
  filter_upwards [solve.fills.ae_mem_tile_or_near, r_le] with x either r_le
  by_cases inside : ∃ t, g.fluid t ∧ x ∈ g.tile o t
  swap
  · exact .inl (by simp [(still x (either.resolve_left inside)).1])
  obtain ⟨t, fluid, x_mem⟩ := inside
  have split : s x - g.onTiles o rough x • φ x - ∇ q x - (s x - r x • φ x - ∇ q x) =
      (r x - rough t) • φ x := by
    rw [onTiles_eq solve.h_pos fluid x_mem, sub_smul]
    abel
  change ‖s x - g.onTiles o rough x • φ x - ∇ q x - (s x - r x • φ x - ∇ q x)‖ ≤ _ ∨
    _ ∧ ‖s x - g.onTiles o rough x • φ x - ∇ q x - (s x - r x • φ x - ∇ q x)‖ ≤ _
  rw [split, norm_smul]
  rcases le_or_gt |r x - rough t| e with near | far
  · exact .inl (mul_le_mul_of_nonneg_right near (norm_nonneg _))
  · refine .inr ⟨⟨t, fluid, x_mem, far⟩, mul_le_mul ((norm_sub_le _ _).trans (add_le_add r_le ?_))
      (φ_le x) (norm_nonneg _) (by positivity)⟩
    exact (Real.norm_of_nonneg (rough_mem t fluid).1).trans_le (rough_mem t fluid).2

/-- **What the sites resist takes the least of their resistances** times the square of the size. -/
theorem mul_size_sq_le (h_pos : ∀ a, 0 < g.h a) (least_le : ∀ t, g.fluid t → least ≤ rough t)
    (E : g.shape.Face → ℝ) :
    least * g.size E ^ 2 ≤ (∏ a, g.h a) * ∑ x, g.halvesBeside rough x * E x ^ 2 := by
  have H_pos : 0 < ∏ a, g.h a := Finset.prod_pos fun a _ => h_pos a
  have energy : 0 ≤ (∏ a, g.h a) * ∑ x, g.halvesBeside 1 x * E x ^ 2 :=
    mul_nonneg H_pos.le (Finset.sum_nonneg fun x _ => mul_nonneg
      (halvesBeside_nonneg (fun _ _ => zero_le_one) x) (sq_nonneg _))
  rw [size, Real.sq_sqrt energy, mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ H_pos.le
  have ones := sum_halvesBeside_mul (g := g) (fun _ => 1) fun x => E x ^ 2
  have all := sum_halvesBeside_mul (g := g) (fun _ => rough) fun x => E x ^ 2
  rw [ones, all, Finset.mul_sum]
  refine Finset.sum_le_sum fun t t_mem => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ => ?_
  simp only [Pi.one_apply, one_mul]
  exact mul_le_mul_of_nonneg_right (least_le t (Finset.mem_filter.mp t_mem).2) (by positivity)

variable [DecidableEq σ] {T : Finset σ}

/-- **What a solve is off from the means of a test velocity** `φ`, if the slope of a smooth pressure
`q` nearly balances the forces on it where the fluid is resisted as the sites are. The test velocity
brings in what is asked where a port states a speed, and changes by at most `η` over a site. The
pressure is at most `M`, and the ports of the solve hold its levels `θ` up to `l`. What velocities
bring in is bounded by their size and by what they lose, with the factor `C`. -/
theorem IsShallowSolve.energy_le
    (solve : g.IsShallowSolve o device P' r s rough held pushes lag δ e U Q)
    (bounded : Bornology.IsBounded device.Ω) {F : Finset σ}
    (none : ∀ i ∉ F, device.port i = ∅)
    (apart : ∀ i k, i ≠ k → Disjoint (device.port i) (device.port k))
    (rough_mem : ∀ t, g.fluid t → rough t ∈ Icc 0 most) (most_nonneg : 0 ≤ most) (e_nonneg : 0 ≤ e)
    (s_mem : MemLp s 2 (volume.restrict device.Ω)) {φ : ℝ³ → ℝ³} (test : device.IsTestVelocity φ)
    (steady : ∀ x y, dist x y ≤ ∑ a, g.h a → ‖φ x - φ y‖ ≤ η)
    (still : g.IsStillBeside device φ) {q : ℝ³ → ℝ} {θ : σ → ℝ}
    (stands : device.untied.IsTestSolute θ q) {M : ℝ} (q_le : ∀ x, |q x| ≤ M)
    (θ_le : ∀ i ∈ T, |θ i| ≤ M) {κ : ℝ}
    (near : √(∫ x in device.Ω, ‖s x - g.onTiles o rough x • φ x - ∇ q x‖ ^ 2) ≤ κ) {C l : ℝ}
    (C_nonneg : 0 ≤ C)
    (reaches : ∀ i ∈ F, ∀ {E : g.shape.Face → ℝ}, (∀ x, g.carries x = false → E x = 0) →
      |g.inflow o device i E| ≤ C * (√(∫ x in device.Ω, ‖g.extend o E x‖ ^ 2) +
        (∏ a, g.h a) * ∑ t, |(g.D *ᵥ E) t|)) (l_nonneg : 0 ≤ l)
    (holds : ∀ i ∈ F, i ∉ T → |P' i - θ i| ≤ l)
    (brings : ∀ i ∈ T, |g.inflow o device i U - device.entering i test.toMotion.fst| *
      (1 + |P' i|) ≤ δ)
    (some : ∀ i, ∃ χ, device.untied.IsTestSolute (Pi.single i 1) χ) :
    (∏ a, g.h a) * ∑ x, g.halvesBeside rough x * (U - g.faceMean o fun a x => φ x a) x ^ 2 ≤
      (∏ a, g.h a) * ∑ x, (U - g.faceMean o fun a x => φ x a) x * lag x +
        (κ + (most * η + 3 * e) * √(3 * volume.real device.Ω) + F.card * (l * C)) *
          g.size (U - g.faceMean o fun a x => φ x a) +
            δ * (F.card * (l * C + (1 + M)) + (1 + M)) := by
  have finite : IsFiniteMeasure (volume.restrict device.Ω) :=
    ⟨by simpa using bounded.measure_lt_top⟩
  set V := g.faceMean o fun a x => φ x a
  set E := U - V
  have h_pos := solve.h_pos
  have fills := solve.fills
  have H_pos : 0 < ∏ a, g.h a := Finset.prod_pos fun a _ => h_pos a
  have M_nonneg : 0 ≤ M := (abs_nonneg _).trans (q_le 0)
  have δ_nonneg : 0 ≤ δ := (Finset.sum_nonneg fun a _ => (h_pos a).le).trans solve.h_le
  have size_nonneg : 0 ≤ g.size E := Real.sqrt_nonneg _
  have idle (x : g.shape.Face) (still : g.carries x = false) : E x = 0 := by
    simp [E, V, solve.idle x still, faceMean, still]
  have same : g.D *ᵥ E = g.D *ᵥ U := by
    rw [mulVec_sub, fills.D_mulVec_faceMean h_pos test still, sub_zero]
  have small := fills.sqrt_extend_le h_pos E
  -- what is lost
  have lost : (∏ a, g.h a) * ∑ t, |(g.D *ᵥ E) t| ≤ δ := by
    refine le_trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t _ => ?_) H_pos.le)
      solve.leaks
    rw [same]
    exact le_mul_of_one_le_right (abs_nonneg _) (by linarith [abs_nonneg (Q t)])
  have worked_out : (∏ a, g.h a) * ∑ t, Q t * (g.D *ᵥ E) t +
      M * ((∏ a, g.h a) * ∑ t, |(g.D *ᵥ E) t|) ≤ δ * (1 + M) := by
    have whole : (∏ a, g.h a) * ∑ t, Q t * (g.D *ᵥ E) t ≤ δ := by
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
    rw [split, inflow_add, inflow_smul, fills.inflow_faceMean h_pos one test still,
      test.entering_toMotion one]
    ring
  have driven : (∏ a, g.h a) * ∑ x, E x * g.force 0 held 0 x -
      (∏ a, g.h a) * ∑ x, E x * g.force 0 held' 0 x ≤
        F.card * (l * C * (g.size E + δ) + δ * (1 + M)) := by
    rw [fills.work_held apart none, fills'.work_held apart none, ← Finset.sum_sub_distrib,
      ← nsmul_eq_mul]
    refine Finset.sum_le_card_nsmul _ _ _ fun i i_mem => ?_
    rw [← sub_mul]
    refine (le_abs_self _).trans ((abs_mul _ _).trans_le ?_)
    have first : 0 ≤ l * C * (g.size E + δ) := by positivity
    have second : 0 ≤ δ * (1 + M) := by positivity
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
  let ρ : ℝ³ → ℝ := g.onTiles o rough
  have moved : MemLp (fun x => ρ x • φ x) 2 (volume.restrict device.Ω) :=
    memLp_onTiles_smul h_pos most_nonneg rough_mem
      ((continuous_φ.memLp_of_hasCompactSupport test.compact).restrict _)
  let c (t : g.shape.Sites) (x : g.shape.Face) : ℝ := rough t * V x - pushes x.1 t
  have even (t : g.shape.Sites) (fluid : g.fluid t) (d : Direction) (x : ℝ³)
      (x_mem : x ∈ g.tile o t) :
      |(ρ x • φ x - s x) d.1 - c t (g.sideOf t d)| ≤ most * η + e := by
    have mean_near : |φ x d.1 - V (g.sideOf t d)| ≤ η :=
      fills.abs_sub_faceMean_le h_pos test steady still fluid d x_mem
    have split : (ρ x • φ x - s x) d.1 - c t (g.sideOf t d) =
        rough t * (φ x d.1 - V (g.sideOf t d)) - (s x d.1 - pushes d.1 t) := by
      simp only [c, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, ρ, onTiles_eq h_pos fluid x_mem]
      change _ - (rough t * V (g.sideOf t d) - pushes d.1 t) = _
      ring
    rw [split]
    refine (abs_sub _ _).trans (add_le_add ?_ (solve.pushed t fluid d.1 x x_mem))
    rw [abs_mul, abs_of_nonneg (rough_mem t fluid).1]
    exact mul_le_mul (rough_mem t fluid).2 mean_near (abs_nonneg _) most_nonneg
  have told : (∫ x in device.Ω, ⟪ρ x • φ x - s x, g.extend o E x⟫) -
      (∏ a, g.h a) * ∑ t with g.fluid t, ∑ a,
        (c t (g.sideOf t (a, false)) * E (g.sideOf t (a, false)) +
          c t (g.sideOf t (a, true)) * E (g.sideOf t (a, true))) / 2 ≤
        (most * η + e) * ((∏ a, g.h a) * ∑ x, g.halvesBeside 1 x * |E x|) :=
    (abs_le.mp (fills.abs_setIntegral_inner_extend_sub_le h_pos (E := E)
    ((moved.sub s_mem).integrable one_le_two) even)).2
  -- the energy of the difference, by the two laws
  have spent : (∏ a, g.h a) * ∑ x, g.halvesBeside rough x * E x ^ 2 ≤
      (∏ a, g.h a) * ∑ x, E x * g.force 0 held 0 x +
        (∏ a, g.h a) * ∑ t, Q t * (g.D *ᵥ E) t - (∏ a, g.h a) * ∑ t with g.fluid t, ∑ a,
        (c t (g.sideOf t (a, false)) * E (g.sideOf t (a, false)) +
          c t (g.sideOf t (a, true)) * E (g.sideOf t (a, true))) / 2 +
        ((∏ a, g.h a) * ∑ x, E x * lag x +
          2 * e * ((∏ a, g.h a) * ∑ x, g.halvesBeside 1 x * |E x|)) := by
    have own := mul_le_mul_of_nonneg_left (solve.sum_le idle) H_pos.le
    have resisted := sum_halvesBeside_mul (g := g) (fun _ => rough) fun x => V x * E x
    have driven := sum_halvesBeside_mul (g := g) pushes E
    have split (x : g.shape.Face) : g.halvesBeside rough x * E x ^ 2 =
        g.halvesBeside rough x * U x * E x - g.halvesBeside rough x * (V x * E x) := by
      simp only [E, Pi.sub_apply]
      ring
    rw [Finset.sum_congr rfl fun x _ => split x, Finset.sum_sub_distrib, resisted]
    rw [driven] at own
    have turned : ∑ t with g.fluid t, ∑ a, pushes a t *
        ((E ⟨a, g.shape.lowerFace a t⟩ + E ⟨a, g.shape.upperFace a t⟩) / 2) -
          ∑ t with g.fluid t, ∑ a, rough t * ((V ⟨a, g.shape.lowerFace a t⟩ *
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
    have turned := congrArg ((∏ a, g.h a) * ·) turned
    simp only [mul_sub, mul_neg] at turned
    simp only [mul_add, mul_sub] at own ⊢
    linarith
  -- the smooth pressure works on the difference as the ports do, but for what is lost
  have slope : Continuous (∇ q) := (contDiff_gradient stands.smooth).continuous
  have slope_mem : MemLp (∇ q) 2 (volume.restrict device.Ω) :=
    (slope.memLp_of_hasCompactSupport ((stands.compact.fderiv (𝕜 := ℝ)).comp_left
      (g := (InnerProductSpace.toDual ℝ ℝ³).symm) (by simp))).restrict _
  have E_mem : MemLp (g.extend o E) 2 (volume.restrict device.Ω) := memLp_extend bounded
  have rest_mem : MemLp (fun x => s x - ρ x • φ x - ∇ q x) 2 (volume.restrict device.Ω) :=
    (s_mem.sub moved).sub slope_mem
  have against {f : ℝ³ → ℝ³} (mem : MemLp f 2 (volume.restrict device.Ω)) :
      IntegrableOn (fun x => ⟪f x, g.extend o E x⟫) device.Ω := by
    refine (L2.integrable_inner (𝕜 := ℝ) mem.toLp E_mem.toLp).congr ?_
    filter_upwards [mem.coeFn_toLp, E_mem.coeFn_toLp] with x x_eq x_eq'
    rw [x_eq, x_eq']
  have split : ∫ x in device.Ω, ⟪ρ x • φ x - s x, g.extend o E x⟫ =
      -(∫ x in device.Ω, ⟪s x - ρ x • φ x - ∇ q x, g.extend o E x⟫) -
        ∫ x in device.Ω, ⟪∇ q x, g.extend o E x⟫ := by
    have turned : IntegrableOn (fun x => -⟪s x - ρ x • φ x - ∇ q x, g.extend o E x⟫) device.Ω :=
      (against rest_mem).neg
    rw [← integral_neg, ← integral_sub turned (against slope_mem)]
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp only [inner_sub_left]
    ring
  have rest := (abs_setIntegral_inner_le rest_mem E_mem).trans
    (mul_le_mul near small (Real.sqrt_nonneg _) ((Real.sqrt_nonneg _).trans near))
  have ω_nonneg : 0 ≤ most * η + e := by
    have : 0 ≤ η := (norm_nonneg _).trans (steady 0 0 (by
      rw [dist_self]
      exact Finset.sum_nonneg fun a _ => (h_pos a).le))
    positivity
  have whole := gather (fills'.setIntegral_slope_extend h_pos idle stands) told split rest
    (mul_le_mul_of_nonneg_left (fills.sum_abs_le_size h_pos bounded E) ω_nonneg) driven
      ((add_le_add_right (abs_sum_D_mul_setIntegral_le h_pos q_le) _).trans worked_out)
  have rest := mul_le_mul_of_nonneg_left (fills.sum_abs_le_size h_pos bounded E)
    (by positivity : 0 ≤ 2 * e)
  linarith

/-- A number so small that it makes little of another. -/
private theorem exists_small {q c : ℝ} (q_nonneg : 0 ≤ q) (c_pos : 0 < c) :
    ∃ x > 0, ∀ y, 0 ≤ y → y ≤ x → y * q ≤ c := by
  refine ⟨c / (q + 1), by positivity, fun y y_nonneg y_le => ?_⟩
  refine (mul_le_mul y_le (by linarith : q ≤ q + 1) q_nonneg (by positivity)).trans_eq ?_
  field_simp

/-- What errors that are linear in the size leave to its square. -/
private theorem young {least S a b G c ε : ℝ} (least_pos : 0 < least) (S_nonneg : 0 ≤ S)
    (a_le : a ≤ c + b * G) (c_sq : c ^ 2 = least * ε / 2) :
    a * S ≤ least / 2 * S ^ 2 + ε / 2 + G ^ 2 / least * b ^ 2 := by
  have one := mul_le_mul_of_nonneg_right a_le S_nonneg
  have two : c * S ≤ least / 4 * S ^ 2 + ε / 2 := by
    have : c ^ 2 / least = ε / 2 := by
      rw [c_sq]
      field_simp
    have square : 0 ≤ (least / 2 * S - c) ^ 2 / least := by positivity
    have same : (least / 2 * S - c) ^ 2 / least = least / 4 * S ^ 2 - c * S + c ^ 2 / least := by
      field_simp
      ring
    linarith
  have three : b * G * S ≤ least / 4 * S ^ 2 + G ^ 2 / least * b ^ 2 := by
    have square : 0 ≤ (least / 2 * S - b * G) ^ 2 / least := by positivity
    have same : (least / 2 * S - b * G) ^ 2 / least =
        least / 4 * S ^ 2 - b * G * S + G ^ 2 / least * b ^ 2 := by
      field_simp
      ring
    linarith
  linarith

variable (device least most T) in
/-- **Every solve that is fine and exact up to `δ`** is near the means of the test velocity `φ`, but
for what the errors `e` that it takes from elsewhere and the force that drives it besides make of
it. The ports hold the pressures `P` or bring in what `v` does, and `f` is what the cells push with
less what resists the flow `u`. -/
private def IsNear (F ε δ : ℝ) (P : σ → ℝ) (u v f : Lp ℝ³ 2 device.volume) (φ : ℝ³ → ℝ³) : Prop :=
  ∀ {r : ℝ³ → ℝ} {s : ℝ³ → ℝ³}, Measurable r → (∀ x ∈ device.Ω, r x ∈ Icc 0 most) →
    (∀ᵐ x ∂volume.restrict device.Ω, f x = s x - r x • u x) → ∀ {g : FluidGrid ℝ} {o : ℝ³}
      {P' : σ → ℝ} {rough Q : g.shape.Sites → ℝ} {held lag U : g.shape.Face → ℝ}
      {pushes : Fin 3 → g.shape.Sites → ℝ} {e : ℝ}, 0 ≤ e → (∀ t, g.fluid t → 0 ≤ rough t) →
      g.IsDriven o device T P (fun i => device.entering i v) P' δ U →
      g.IsShallowSolve o device P' r s rough held pushes lag δ e U Q →
        (∏ a, g.h a) * ∑ x, g.halvesBeside rough x * (U - g.faceMean o fun a x => φ x a) x ^ 2 ≤
          least / 2 * g.size (U - g.faceMean o fun a x => φ x a) ^ 2 + ε + F * e ^ 2 +
            (∏ a, g.h a) * ∑ x, (U - g.faceMean o fun a x => φ x a) x * lag x

/-- Finer and more exact solves are among them. -/
private theorem IsNear.mono {F ε δ δ' : ℝ} {P : σ → ℝ} {u v f : Lp ℝ³ 2 device.volume}
    {φ : ℝ³ → ℝ³} (near : IsNear device least most T F ε δ P u v f φ) (le : δ' ≤ δ) :
    IsNear device least most T F ε δ' P u v f φ :=
  fun measurable r_mem left _ _ _ _ _ _ _ _ _ _ e_nonneg rough_nonneg driven solve =>
    near measurable r_mem left e_nonneg rough_nonneg (driven.mono le) (solve.mono le)

/-- **One `δ` serves for all flows that are near one**, with ports and forces near those of it. -/
private theorem exists_isNear (approached : device.IsApproached)
    (bounded : Bornology.IsBounded device.Ω) {F : Finset σ} (none : ∀ i ∉ F, device.port i = ∅)
    (closed : ∀ i, IsCompact (device.port i))
    (apart : ∀ i k, i ≠ k → Disjoint (device.port i) (device.port k))
    (least_pos : 0 < least) (most_nonneg : 0 ≤ most) {B ε : ℝ}
    (ε_pos : 0 < ε) {P₀ : σ → ℝ}
    {r₀ : ℝ³ → ℝ} {s₀ : ℝ³ → ℝ³} {u₀ f₀ : Lp ℝ³ 2 device.volume}
    (flow₀ : device.IsShallowFlow T P₀ r₀ s₀ u₀)
    (left₀ : ∀ᵐ x ∂volume.restrict device.Ω, f₀ x = s₀ x - r₀ x • u₀ x) :
    ∃ ρ > 0, ∃ δ > 0, ∃ Φ : Set (ℝ³ → ℝ³), device.IsTestFamily Φ ∧
      ∀ P u v f, device.Passes v → ‖u - u₀‖ < ρ → ‖v - u‖ ≤ δ → ‖u‖ ≤ B → ‖f - f₀‖ < ρ →
        (∀ i ∈ F, |P i - P₀ i| < ρ) → ∃ φ ∈ Φ, ∃ test : device.IsTestVelocity φ,
          ‖device.inFluid u - test.toMotion.fst‖ ≤ ε ∧ IsNear device least most T
            ((B + 2 + 4 * √(3 * volume.real device.Ω)) ^ 2 / least) ε δ P u v f φ := by
  have finite := device.isFiniteMeasure_volume bounded
  have some (i : σ) : ∃ χ, device.untied.IsTestSolute (Pi.single i 1) χ :=
    (device.untied.exists_isTestSolute F none (fun i => subset_rfl) closed
      (fun i _ k _ ne => apart i k ne) (Pi.single i 1)).imp fun _ found => found.1
  obtain ⟨C, C_nonneg, reaches⟩ := exists_abs_inflow_le apart none bounded some
  obtain ⟨n, w, tests, Cₛ, Cₛ_nonneg, shared⟩ := Device.exists_shares (device := device) T
  let W : ℝ := ∑ j, ‖(tests j).toMotion.fst‖
  let S : ℝ := ∑ i ∈ T, ‖device.entering i‖
  set R : ℝ := √(3 * volume.real device.Ω)
  have W_nonneg : 0 ≤ W := by positivity
  have S_nonneg : 0 ≤ S := by positivity
  have R_nonneg : 0 ≤ R := Real.sqrt_nonneg _
  let c : ℝ := √(least * ε / 2)
  have c_pos : 0 < c := by positivity
  have c_sq : c ^ 2 = least * ε / 2 := Real.sq_sqrt (by positivity)
  let b : ℝ := c / 8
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
  obtain ⟨d₀, d₀_pos, d_small⟩ := exists_small (q := 2 * most) (by positivity) b_pos
  let d : ℝ := min d₀ (min (ε / 2) (1 / 2))
  have d_pos : 0 < d := by positivity
  have d_ε : d ≤ ε / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have d_half : d ≤ 1 / 2 := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨ρ₁, ρ₁_pos, ρ₁_small⟩ := exists_small (q := 3 + 3 * Cₛ * S * W) (by positivity) d_pos
  obtain ⟨ρ₂, ρ₂_pos, ρ₂_small⟩ := exists_small (q := 3 * Cₛ * S) (by positivity) one_pos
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
  obtain ⟨η₀, η₀_pos, η_small⟩ := exists_small (q := most * R) (by positivity) b_pos
  let η : ℝ := min η₀ 1
  have η_pos : 0 < η := by positivity
  have change := η_small η η_pos.le (min_le_left _ _)
  have η_le : η ≤ 1 := min_le_right _ _
  obtain ⟨δ₀₀, δ₀₀_pos, steady⟩ := family.steady η η_pos
  obtain ⟨δ₀₁, δ₀₁_pos, stills⟩ := family.exists_isStillBeside
  let δ₀ : ℝ := min δ₀₀ δ₀₁
  -- and how small the volume is in which the sites do not resist as the device does
  obtain ⟨A, A_nonneg, A_le⟩ := family.bounded
  obtain ⟨κ₁, κ₁_pos, κ₁_small⟩ := exists_small (q := 2 * most * A) (by positivity) b_pos
  obtain ⟨κ₂, κ₂_pos, κ₂_small⟩ := exists_small (q := A) A_nonneg one_pos
  obtain ⟨δ₁, δ₁_pos, δ₁_small⟩ := exists_small (q := F.card * C) (by positivity) b_pos
  obtain ⟨δ₂, δ₂_pos, δ₂_small⟩ := exists_small
    (q := F.card * (2 * C + (1 + M)) + (1 + M)) (by positivity) (half_pos ε_pos)
  let δ' : ℝ := min (min δ₀ δ₁) (min (min δ₂ 1) (min ρ d))
  let δ : ℝ := min δ' (min κ₁ κ₂ ^ 2)
  have δ_pos : 0 < δ := by positivity
  have root : √δ ≤ min κ₁ κ₂ := Real.sqrt_le_left (by positivity) |>.mpr (min_le_right _ _)
  have fine₆ := κ₁_small (√δ) (Real.sqrt_nonneg _) (root.trans (min_le_left _ _))
  have fine₇ := κ₂_small (√δ) (Real.sqrt_nonneg _) (root.trans (min_le_right _ _))
  have fine₀ : δ ≤ δ₀ := (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have fine₁ := δ₁_small δ δ_pos.le
    ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
  have rest : δ ≤ min (min δ₂ 1) (min ρ d) := (min_le_left _ _).trans (min_le_right _ _)
  have fine₂ := δ₂_small δ δ_pos.le (rest.trans ((min_le_left _ _).trans (min_le_left _ _)))
  have fine₃ : δ ≤ 1 := rest.trans ((min_le_left _ _).trans (min_le_right _ _))
  have fine₄ : δ ≤ ρ := rest.trans ((min_le_right _ _).trans (min_le_left _ _))
  have fine₅ : δ ≤ d := rest.trans ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨ρ, ρ_pos, δ, δ_pos, _, family, fun P u v f passes u_near v_near u_le f_near P_near => ?_⟩
  have beside : ‖device.inFluid v - test.toMotion.fst‖ ≤ 3 * ρ := by
    have first := (Device.norm_inFluid_le (v - u₀)).trans
      (norm_sub_le_norm_sub_add_norm_sub v u u₀)
    rw [map_sub] at first
    have := norm_sub_le_norm_sub_add_norm_sub (device.inFluid v) (device.inFluid u₀)
      test.toMotion.fst
    linarith
  -- the blend that brings in what is asked
  obtain ⟨a, a_le, same⟩ := shared (device.inFluid v - test.toMotion.fst)
    (Submodule.sub_mem _ (approached v passes)
      (Submodule.le_topologicalClosure _ ⟨_, ⟨φ, test, rfl⟩, rfl⟩))
  have a_le := a_le (S * (3 * ρ)) (by positivity) fun i i_mem =>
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
      device.entering i blended.toMotion.fst = device.entering i v := by
    have rest := same i i_mem
    rw [map_sub, Device.entering_inFluid] at rest
    rw [motion, map_add, map_sum]
    simp only [map_smul, smul_eq_mul]
    linarith
  have D_le : ‖device.inFluid v - blended.toMotion.fst‖ ≤ d := by
    have added : ‖∑ j, a j • (tests j).toMotion.fst‖ ≤ ‖a‖ * W := by
      rw [Finset.mul_sum]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_right (norm_le_pi_norm a j) (norm_nonneg _)
    have scaled := mul_le_mul_of_nonneg_right a_le W_nonneg
    rw [motion, ← sub_sub]
    refine (norm_sub_le _ _).trans ?_
    linarith
  have close : ‖device.inFluid u - blended.toMotion.fst‖ ≤ 2 * d := by
    have moved := Device.norm_inFluid_le (u - v)
    rw [map_sub, norm_sub_rev u] at moved
    have := norm_sub_le_norm_sub_add_norm_sub (device.inFluid u) (device.inFluid v)
      blended.toMotion.fst
    linarith
  have member : blend φ w a ∈ {ψ | ∃ a : Fin n → ℝ, ‖a‖ ≤ 1 ∧ ψ = blend φ w a} :=
    ⟨a, a_le_one, rfl⟩
  refine ⟨_, member, blended, by linarith, ?_⟩
  intro r s measurable r_mem left g o P' rough Q held lag U pushes e' e'_nonneg rough_nonneg driven
    solve
  have h_pos := solve.h_pos
  have fills := solve.fills
  have r_le : ∀ᵐ x ∂volume.restrict device.Ω, ‖r x‖ ≤ most :=
    (ae_restrict_mem device.open_Ω.measurableSet).mono fun x x_mem =>
      (Real.norm_of_nonneg (r_mem x x_mem).1).trans_le (r_mem x x_mem).2
  have changes (x y : ℝ³) (near : dist x y ≤ ∑ a, g.h a) :
      ‖blend φ w a x - blend φ w a y‖ ≤ η :=
    steady _ member x y (near.trans (solve.h_le.trans (fine₀.trans (min_le_left _ _))))
  have still : g.IsStillBeside device (blend φ w a) :=
    stills _ member g (solve.h_le.trans (fine₀.trans (min_le_right _ _)))
  have s_mem := memLp_push measurable r_le most_nonneg left
  have rough_mem (t : g.shape.Sites) (fluid : g.fluid t) : rough t ∈ Icc 0 (most + e') :=
    ⟨rough_nonneg t fluid, solve.rough_le r_mem fluid⟩
  -- the forces on the test velocity, where the fluid is resisted as the sites are
  have size : √(∫ x in device.Ω, ‖blend φ w a x‖ ^ 2) ≤ B + 1 := by
    have own : ∫ x in device.Ω, ‖blend φ w a x‖ ^ 2 =
        ∫ x in device.Ω, ‖blended.toMotion.fst x‖ ^ 2 := by
      refine integral_congr_ae ?_
      filter_upwards [ae_in_fluid blended.coeFn_fst,
        ae_restrict_mem device.open_Ω.measurableSet] with x x_eq x_mem
      rw [x_eq, indicator_of_mem x_mem]
    rw [own]
    refine (sqrt_setIntegral_le_norm _).trans ?_
    have := norm_le_norm_add_norm_sub' blended.toMotion.fst (device.inFluid u)
    rw [norm_sub_rev] at this
    linarith [Device.norm_inFluid_le u]
  have balanced : √(∫ x in device.Ω, ‖s x - g.onTiles o rough x • blend φ w a x - ∇ q x‖ ^ 2) ≤
      ρ + b + most * (2 * d) + e' * (B + 1) + (most + (most + e')) * A * √δ := by
    refine (solve.sqrt_unbalanced_le measurable r_le most_nonneg (by positivity) rough_mem s_mem
      blended still stands e'_nonneg (A_le _ member)).trans (add_le_add_left (add_le_add ?_
        (mul_le_mul_of_nonneg_left size e'_nonneg)) _)
    refine (FluidGrid.sqrt_unbalanced_le measurable r_le most_nonneg left blended e_eq f₀).trans ?_
    have := mul_le_mul_of_nonneg_left close most_nonneg
    linarith
  have bound := solve.energy_le bounded none apart rough_mem (by positivity) e'_nonneg s_mem blended
    changes still stands q_le θ_le balanced C_nonneg
      (fun i i_mem E idle => reaches i i_mem fills h_pos idle) (by positivity : 0 ≤ δ + ρ)
        (fun i i_mem i_notMem => by
          rw [levels i i_notMem]
          exact (abs_sub_le _ (P i) _).trans (add_le_add (driven.holds i i_notMem)
            (P_near i i_mem).le))
          (fun i i_mem => by
            rw [φ_brings i i_mem]
            exact driven.brings i i_mem) some
  refine bound.trans ?_
  have linear := young (S := g.size (U - g.faceMean o fun a' x => blend φ w a x a'))
    (a := ρ + b + most * (2 * d) + e' * (B + 1) + (most + (most + e')) * A * √δ +
      ((most + e') * η + 3 * e') * R + F.card * ((δ + ρ) * C)) (b := e')
      (G := B + 2 + 4 * R) least_pos (Real.sqrt_nonneg _) (by
      have one := d_small d d_pos.le (min_le_left _ _)
      have two := mul_le_mul_of_nonneg_left η_le (by positivity : 0 ≤ e' * R)
      have three := mul_le_mul_of_nonneg_left fine₇ e'_nonneg
      have : c = 8 * b := by
        simp only [b]
        ring
      linarith) c_sq
  have constant : δ * (F.card * ((δ + ρ) * C + (1 + M)) + (1 + M)) ≤ ε / 2 := by
    refine le_trans (mul_le_mul_of_nonneg_left ?_ δ_pos.le) fine₂
    have : (δ + ρ) * C ≤ 2 * C := mul_le_mul_of_nonneg_right (by linarith) C_nonneg
    gcongr
  linarith

variable {X : Type*} [TopologicalSpace X] [CompactSpace X]

/-- **The shallow solver converges to the shallow flows** of a device whose flows test velocities
come near, at one rate for a family of flows over a compact set, such as the times of a run. The
flows, the pressures of the ports, and what the cells push with less what resists the fluid have to
follow the set continuously, the last in the mean square alone. The resistances have a bound and
need not be continuous.

For every `ε` there are a `δ` and test velocities `φ` of one family within `ε` of the flows. A solve
on a grid with spacings of at most `δ`, which leaks at most `δ` and is driven as the device asks up
to `δ`, is near the means of `φ` over the faces: what the resistance takes of the difference is at
most `ε`, a multiple of the square of the other errors `e`, and the work of the force that drives
the solve besides, but for a share of the size of the difference. The ports that state a speed may
bring in what a velocity `v` near the flow does. -/
theorem converges_to_shallow_flows (approached : device.IsApproached)
    (bounded : Bornology.IsBounded device.Ω)
    (few : {i | (device.port i).Nonempty}.Finite) (closed : ∀ i, IsCompact (device.port i))
    (apart : ∀ i k, i ≠ k → Disjoint (device.port i) (device.port k)) {P : X → σ → ℝ}
    {r : X → ℝ³ → ℝ} {s : X → ℝ³ → ℝ³} {u f : X → Lp ℝ³ 2 device.volume}
    (continuous_P : ∀ i, Continuous fun t => P t i) (continuous_u : Continuous u)
    (continuous_f : Continuous f) (measurable : ∀ t, Measurable (r t)) (least_pos : 0 < least)
    (most_nonneg : 0 ≤ most) (r_mem : ∀ t, ∀ x ∈ device.Ω, r t x ∈ Icc 0 most)
    (flow : ∀ t, device.IsShallowFlow T (P t) (r t) (s t) (u t))
    (left : ∀ t, ∀ᵐ x ∂volume.restrict device.Ω, f t x = s t x - r t x • u t x) :
    ∃ F ≥ 0, ∀ ε > 0, ∃ δ > 0, ∃ Φ : Set (ℝ³ → ℝ³), device.IsTestFamily Φ ∧
      ∀ t, ∀ v, device.Passes v → ‖v - u t‖ ≤ δ → ∃ φ ∈ Φ, ∃ test : device.IsTestVelocity φ,
      ‖device.inFluid (u t) - test.toMotion.fst‖ ≤ ε ∧ ∀ {g : FluidGrid ℝ} {o : ℝ³} {P' : σ → ℝ}
        {rough Q : g.shape.Sites → ℝ} {held lag U : g.shape.Face → ℝ}
        {pushes : Fin 3 → g.shape.Sites → ℝ} {e : ℝ}, 0 ≤ e → (∀ t, g.fluid t → 0 ≤ rough t) →
        g.IsDriven o device T (P t) (fun i => device.entering i v) P' δ U →
        g.IsShallowSolve o device P' (r t) (s t) rough held pushes lag δ e U Q →
          (∏ a, g.h a) * ∑ x, g.halvesBeside rough x *
            (U - g.faceMean o fun a x => φ x a) x ^ 2 ≤
              least / 2 * g.size (U - g.faceMean o fun a x => φ x a) ^ 2 + ε + F * e ^ 2 +
                (∏ a, g.h a) * ∑ x, (U - g.faceMean o fun a x => φ x a) x * lag x := by
  have none (i : σ) (i_notMem : i ∉ few.toFinset) : device.port i = ∅ :=
    not_nonempty_iff_eq_empty.mp (by simpa using i_notMem)
  obtain ⟨B₀, B₀_le⟩ := isCompact_univ.exists_bound_of_continuousOn continuous_u.continuousOn
  let B : ℝ := max B₀ 0
  have u_le (t : X) : ‖u t‖ ≤ B := (B₀_le t (mem_univ t)).trans (le_max_left _ _)
  refine ⟨(B + 2 + 4 * √(3 * volume.real device.Ω)) ^ 2 / least, by positivity,
    fun ε ε_pos => ?_⟩
  suffices all : ∃ δ > 0, ∃ Φ : Set (ℝ³ → ℝ³), device.IsTestFamily Φ ∧
      ∀ t ∈ (univ : Set X), ∀ v, device.Passes v → ‖v - u t‖ ≤ δ → ∃ φ ∈ Φ,
        ∃ test : device.IsTestVelocity φ, ‖device.inFluid (u t) - test.toMotion.fst‖ ≤ ε ∧
          IsNear device least most T ((B + 2 + 4 * √(3 * volume.real device.Ω)) ^ 2 / least) ε δ
            (P t) (u t) v (f t) φ by
    obtain ⟨δ, δ_pos, Φ, family, near⟩ := all
    refine ⟨δ, δ_pos, Φ, family, fun t v passes v_near => ?_⟩
    obtain ⟨φ, φ_mem, test, close, near⟩ := near t (mem_univ t) v passes v_near
    exact ⟨φ, φ_mem, test, close, near (measurable t) (r_mem t) (left t)⟩
  refine isCompact_univ.induction_on ⟨1, one_pos, ∅, .empty, fun t t_mem => t_mem.elim⟩
    (fun S S' subset ⟨δ, δ_pos, Φ, family, all⟩ =>
      ⟨δ, δ_pos, Φ, family, fun t t_mem => all t (subset t_mem)⟩)
    (fun S S' ⟨δ, δ_pos, Φ, family, all⟩ ⟨δ', δ'_pos, Φ', family', all'⟩ =>
      ⟨min δ δ', by positivity, Φ ∪ Φ', family.union family', fun t t_mem v passes v_near => ?_⟩)
    fun k _ => ?_
  · rcases t_mem with t_mem | t_mem
    · obtain ⟨φ, φ_mem, test, close, near⟩ := all t t_mem v passes (v_near.trans (min_le_left _ _))
      exact ⟨φ, .inl φ_mem, test, close, near.mono (min_le_left _ _)⟩
    · obtain ⟨φ, φ_mem, test, close, near⟩ :=
        all' t t_mem v passes (v_near.trans (min_le_right _ _))
      exact ⟨φ, .inr φ_mem, test, close, near.mono (min_le_right _ _)⟩
  obtain ⟨ρ, ρ_pos, δ, δ_pos, Φ, family, near⟩ := exists_isNear approached bounded none closed apart
    least_pos most_nonneg ε_pos (flow k) (left k)
  have close {v : X → Lp ℝ³ 2 device.volume} (continuous : Continuous v) :
      ∀ᶠ t in 𝓝 k, ‖v t - v k‖ < ρ := by
    have whole : Continuous fun t => ‖v t - v k‖ := (continuous.sub continuous_const).norm
    exact whole.continuousAt.eventually (gt_mem_nhds (by simpa using ρ_pos))
  have levels : ∀ᶠ t in 𝓝 k, ∀ i ∈ few.toFinset, |P t i - P k i| < ρ :=
    (Finset.eventually_all _).mpr fun i _ => by
      have whole := ((continuous_P i).sub continuous_const).abs (f := fun t => P t i - P k i)
      exact whole.continuousAt.eventually (gt_mem_nhds (by simpa using ρ_pos))
  exact ⟨_, nhdsWithin_le_nhds (((close continuous_u).and (close continuous_f)).and levels), δ,
    δ_pos, Φ, family, fun t t_near v passes v_near => near _ _ _ _ passes t_near.1.1 v_near (u_le t)
      t_near.1.2 t_near.2⟩

/-- **So its velocities approach the flows in the mean square**, extended over the sites. Every
solve on a grid with spacings of at most `δ` is within `ε` of its flow, if its sites resist the
fluid by no less than `least` and all of its errors are at most `δ`. -/
theorem converges_in_mean_square (approached : device.IsApproached)
    (bounded : Bornology.IsBounded device.Ω)
    (few : {i | (device.port i).Nonempty}.Finite) (closed : ∀ i, IsCompact (device.port i))
    (apart : ∀ i k, i ≠ k → Disjoint (device.port i) (device.port k)) {P : X → σ → ℝ}
    {r : X → ℝ³ → ℝ} {s : X → ℝ³ → ℝ³} {u f : X → Lp ℝ³ 2 device.volume}
    (continuous_P : ∀ i, Continuous fun t => P t i) (continuous_u : Continuous u)
    (continuous_f : Continuous f) (measurable : ∀ t, Measurable (r t)) (least_pos : 0 < least)
    (most_nonneg : 0 ≤ most) (r_mem : ∀ t, ∀ x ∈ device.Ω, r t x ∈ Icc 0 most)
    (flow : ∀ t, device.IsShallowFlow T (P t) (r t) (s t) (u t))
    (left : ∀ t, ∀ᵐ x ∂volume.restrict device.Ω, f t x = s t x - r t x • u t x) {ε : ℝ}
    (ε_pos : 0 < ε) :
    ∃ δ > 0, ∀ t, ∀ {g : FluidGrid ℝ} {o : ℝ³} {P' : σ → ℝ} {rough Q : g.shape.Sites → ℝ}
      {held U : g.shape.Face → ℝ} {pushes : Fin 3 → g.shape.Sites → ℝ},
      (∀ t, g.fluid t → least ≤ rough t) →
      g.IsDriven o device T (P t) (fun i => device.entering i (u t)) P' δ U →
      g.IsShallowSolve o device P' (r t) (s t) rough held pushes 0 δ δ U Q →
        ∫ x in device.Ω, ‖g.extend o U x - u t x‖ ^ 2 ≤ ε := by
  obtain ⟨F, F_nonneg, solved⟩ := converges_to_shallow_flows approached bounded few closed apart
    continuous_P continuous_u continuous_f measurable least_pos most_nonneg r_mem flow left
  let c : ℝ := √ε / 3
  have c_pos : 0 < c := by positivity
  have c_sq : 9 * c ^ 2 = ε := by
    simp only [c, div_pow, Real.sq_sqrt ε_pos.le]
    ring
  let ε' : ℝ := min c (least * c ^ 2 / 4)
  obtain ⟨δ₁, δ₁_pos, Φ, family, near⟩ := solved ε' (by positivity)
  obtain ⟨η, η_pos, change⟩ :=
    exists_small (q := 3 * √(3 * volume.real device.Ω)) (by positivity) c_pos
  obtain ⟨δ₂₀, δ₂₀_pos, steady⟩ := family.steady η η_pos
  obtain ⟨δ₂₁, δ₂₁_pos, stills⟩ := family.exists_isStillBeside
  let δ₂ : ℝ := min δ₂₀ δ₂₁
  obtain ⟨δ₃, δ₃_pos, small⟩ := exists_small F_nonneg (by positivity : 0 < least * c ^ 2 / 4)
  refine ⟨min (min δ₁ δ₂) (min δ₃ 1), by positivity,
    fun t g o P' rough Q held U pushes least_le driven solve => ?_⟩
  set δ := min (min δ₁ δ₂) (min δ₃ 1)
  have δ_pos : 0 < δ := by positivity
  have le₁ : δ ≤ δ₁ := (min_le_left _ _).trans (min_le_left _ _)
  have le₂ : δ ≤ δ₂ := (min_le_left _ _).trans (min_le_right _ _)
  have le₃ : δ ≤ δ₃ := (min_le_right _ _).trans (min_le_left _ _)
  have le₄ : δ ≤ 1 := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨φ, φ_mem, test, close, energy⟩ := near t (u t)
    (Device.Flow.passes ⟨u t, (flow t).flows⟩) (by simpa using δ₁_pos.le)
  have energy := energy δ_pos.le (fun t fluid => least_pos.le.trans (least_le t fluid))
    (driven.mono le₁) (solve.mono le₁)
  have taken := mul_size_sq_le solve.h_pos least_le (U - g.faceMean o fun a x => φ x a)
  simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero] at energy
  have square : F * δ ^ 2 ≤ least * c ^ 2 / 4 := by
    refine le_trans ?_ (small δ δ_pos.le le₃)
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (pow_le_of_le_one δ_pos.le le₄ two_ne_zero) F_nonneg
  have size_le : g.size (U - g.faceMean o fun a x => φ x a) ≤ c := by
    refine le_of_sq_le_sq ?_ c_pos.le
    refine le_of_mul_le_mul_left ?_ (half_pos least_pos)
    have : ε' ≤ least * c ^ 2 / 4 := min_le_right _ _
    linarith
  exact c_sq ▸ solve.fills.setIntegral_extend_sub_sq_le solve.h_pos bounded test
    (fun x y le => steady φ φ_mem x y (le.trans (solve.h_le.trans (le₂.trans (min_le_left _ _)))))
      (stills φ φ_mem g (solve.h_le.trans (le₂.trans (min_le_right _ _)))) size_le
      (change η η_pos.le le_rfl) (close.trans (min_le_left _ _))

end FluidGrid

end MicroSimulator
