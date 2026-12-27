module

public import MicroSimulator.Flow.Resolved.Stress /- energy_le_of_stress -/
public import MicroSimulator.Flow.Resolved.Tiles /- sum_faces_le -/
public import MicroSimulator.Flow.Stokes.Blend /- blend -/
public import MicroSimulator.Flow.Stokes.Smoothed /- Smoothed, imbalance -/

/-!
# The resolved flow in a device with corners

`Resolved.Convergence` compares a solve with a flow that is smooth up to the walls. Where a trap
opens on a channel, two walls meet at an edge that points into the fluid, and there the slopes of
the flow have no bound. This module compares a solve with smooth fields near the flow instead,
`Device.Smoothed`, and asks nothing of the flow at such an edge.

Let `φ` be the velocity of the smooth fields and `S` their stress. The means of `φ` over the faces
have no divergence on the grid, so the error of a solve against them has none. The force on that
error has two parts. At each face there is the imbalance of the smooth fields. Between each face and
the next there is a stress, which is how far the difference of the means over a spacing is from `S`,
and so nearly how far `S` is from the gradient of `φ`. By `energy_le_of_stress` neither part is
magnified by a fine grid. The sums of their squares over the faces are at most integrals over the
device, by `sum_faces_le`. So the error is bounded by

  `∫ ‖∇φ - S‖²` and `∫ ‖d φ + ∇π - div S - s‖²`,

and by what goes to zero with the spacing, `exists_energy_le`. Near the walls `φ` is zero, and `S`
is all that is left of the stress there.

A solve may be driven by a force `lag` besides, such as what the cells do by a velocity that is out
of date. It need not be small, and the bound says what its work on the error adds.
-/

@[expose] public section

open MeasureTheory Set Matrix Filter Topology
open MicroSimulator.Lattice (Direction)
open scoped ContDiff Gradient

/-- The unit interval. -/
local notation "I" => unitInterval

namespace MicroSimulator

/-- **A coordinate of the unit cube is one half in the mean.** -/
theorem Cube.integral_coordinate (b : Fin 3) : ∫ θ : Fin 3 → I, (θ b : ℝ) = 1 / 2 := by
  have half : ∫ s : I, (s : ℝ) = 1 / 2 := by
    have := Cube.integral_deriv_eq_sub (f := fun s => s ^ 2 / 2) (f' := fun s => s)
      (fun s _ => by simpa using ((hasDerivWithinAt_id s (Icc 0 1)).fun_pow 2).div_const 2)
      continuousOn_id
    rw [this]
    norm_num
  have integrable : Integrable fun θ : Fin 3 → I => (θ b : ℝ) :=
    .of_bound (continuous_subtype_val.comp (continuous_apply b)).aestronglyMeasurable 1
      (.of_forall fun θ => by
      rw [Real.norm_of_nonneg (θ b).2.1]
      exact (θ b).2.2)
  rw [← Cube.integral_integral_update b integrable]
  simp [half]

namespace FluidGrid

variable {σ : Type*} {device : Device σ} {axis : σ → Fin 3} {P : σ → ℝ} {g : FluidGrid ℝ}
  {o : ℝ³} {held drag : g.shape.Face → ℝ}

/-- **A place is near a wall**, within two spacings. -/
def IsNearWall (g : FluidGrid ℝ) (device : Device σ) (x : ℝ³) : Prop :=
  ∃ w ∈ closure device.wall, dist x w ≤ 2 * ∑ axis, g.h axis

/-- **A grid is laid over a device**: its fluid sites lie in the device and fill it, its open faces
at the edge of the grid lie in the ports, and its closed faces lie on the walls. -/
structure IsLaidOver (g : FluidGrid ℝ) (o : ℝ³) (device : Device σ) (axis : σ → Fin 3) (P : σ → ℝ)
    (held : g.shape.Face → ℝ) : Prop where
  /-- viscosity acts along every axis -/
  deep : ∀ a, 1 < g.shape.dim a
  /-- no solid stands beside a face that carries flow -/
  clear : ∀ x, g.carries x → g.isClear x
  /-- the fluid sites lie in the device -/
  inside : ∀ t, g.fluid t → g.tile o t ⊆ device.Ω
  /-- they fill it -/
  covers : ∀ x ∈ device.Ω, ∃ t, g.fluid t ∧ x ∈ closure (g.tile o t)
  /-- a closed side of a fluid site is a wall -/
  closed : ∀ t d, g.fluid t → g.carries (g.sideOf t d) = false →
    ∀ θ, g.onFace o (g.sideOf t d) θ ∈ closure device.wall
  /-- a face beside one that carries no flow is near a wall -/
  beside : ∀ x d y, g.carries x → Shape.step x d = some y → g.carries y = false →
    ∀ θ, g.IsNearWall device (g.onFace o x θ)
  /-- a face at an edge of the grid that lies along it is near a wall, or it ends at a port -/
  rim : ∀ x d, g.carries x → Shape.step x d = none → d.1 ≠ x.1 →
    (∀ θ, g.IsNearWall device (g.onFace o x θ)) ∨ ∃ i, axis i = d.1 ∧
      ∀ θ, g.onFace o x (Function.update θ d.1 (if d.2 then 1 else 0)) ∈ device.port i
  /-- an open face at the edge of the grid lies in a port, whose pressure is held there -/
  port : ∀ x up, g.carries x → Shape.step x (x.1, up) = none →
    ∃ i, axis i = x.1 ∧ held x = P i ∧ ∀ θ, g.onFace o x θ ∈ device.port i

namespace IsLaidOver

variable (laid : g.IsLaidOver o device axis P held)
include laid

/-- The places of a fluid site lie in the device or in its boundary. -/
theorem placeIn_mem (h_pos : ∀ a, 0 < g.h a) {t : g.shape.Sites} (fluid : g.fluid t)
    (θ : Fin 3 → I) : placeIn g.h o (Lattice.coordinate t) θ ∈ closure device.Ω :=
  closure_mono (laid.inside t fluid) (placeIn_mem_closure_tile h_pos t θ)

/-- So do those of a face that carries flow. -/
theorem onFace_mem (h_pos : ∀ a, 0 < g.h a) {x : g.shape.Face} (carries : g.carries x)
    (θ : Fin 3 → I) : g.onFace o x θ ∈ closure device.Ω := by
  obtain ⟨t, d, fluid, rfl⟩ := exists_side laid.deep (laid.clear x carries)
  exact closure_mono (laid.inside t fluid) (onFace_sideOf_mem h_pos t d θ)

/-- **A velocity that is nothing at the walls meets the grid**: it crosses no closed face. -/
theorem meets (h_pos : ∀ a, 0 < g.h a) {φ : ℝ³ → ℝ³}
    (still : ∀ x ∈ closure device.wall, φ x = 0) :
    g.Meets o (closure device.Ω) fun a x => φ x a :=
  {
    inside := fun _ fluid _ => .of_forall fun _ _ => laid.placeIn_mem h_pos fluid _
    below := fun t a fluid idle => .of_forall fun θ =>
      congrArg (fun v : ℝ³ => v a) (still _ (laid.closed t (a, false) fluid idle θ))
    above := fun t a fluid idle => .of_forall fun θ =>
      congrArg (fun v : ℝ³ => v a) (still _ (laid.closed t (a, true) fluid idle θ)) }

/-- **The divergence of the means over the faces** of a fluid site is the mean of the divergence
over the site, for a smooth velocity that is nothing at the walls. -/
theorem D_mulVec_faceMean_apply (h_pos : ∀ a, 0 < g.h a) {φ : ℝ³ → ℝ³} (smooth : ContDiff ℝ 1 φ)
    (compact : HasCompactSupport φ) (still : ∀ x ∈ closure device.wall, φ x = 0)
    {t : g.shape.Sites} (fluid : g.fluid t) : (g.D *ᵥ g.faceMean o fun a x => φ x a) t =
      ∫ θ, div φ (placeIn g.h o (Lattice.coordinate t) θ) := by
  have φ_continuous : Continuous φ := smooth.continuous
  have slope_continuous : Continuous (velocityGradient φ) := continuous_velocityGradient smooth
  obtain ⟨A₀, le₀⟩ := compact.exists_bound_of_continuous smooth.continuous
  obtain ⟨A₁, le₁⟩ := (hasCompactSupport_velocityGradient compact).exists_bound_of_continuous
    slope_continuous
  refine FluidGrid.D_mulVec_faceMean_apply (slope := fun a x => velocityGradient φ x a a) (A₀ := A₀)
    (A₁ := A₁) isClosed_closure.measurableSet h_pos (laid.meets h_pos still)
    (fun a x _ => ?_) (fun a => by fun_prop) (fun a => by fun_prop)
    (fun a x _ => (PiLp.norm_apply_le (φ x) a).trans (le₀ x))
    (fun a x _ => (PiLp.norm_apply_le (velocityGradient φ x a) a).trans
      ((PiLp.norm_apply_le (velocityGradient φ x) a).trans (le₁ x))) fluid
  have line : HasDerivAt (fun r : ℝ => x + r • unitAxis a) (unitAxis a) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (unitAxis a)).const_add x
  have outer : HasFDerivAt φ (fderiv ℝ φ x) (x + (0 : ℝ) • unitAxis a) := by
    simpa using (smooth.differentiable one_ne_zero x).hasFDerivAt
  have whole := outer.comp_hasDerivAt (0 : ℝ) line
  exact ((EuclideanSpace.proj a : ℝ³ →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
    whole).hasDerivWithinAt

/-- **The means of a test velocity over the faces have no divergence on the grid.** -/
theorem D_mulVec_faceMean (h_pos : ∀ a, 0 < g.h a) {φ : ℝ³ → ℝ³} (test : device.IsTestVelocity φ) :
    g.D *ᵥ g.faceMean o (fun a x => φ x a) = 0 := by
  have smooth : ContDiff ℝ 1 φ := test.smooth.of_le (by simp)
  funext t
  by_cases fluid : g.fluid t
  · rw [laid.D_mulVec_faceMean_apply h_pos smooth test.compact (fun _ => test.eq_zero) fluid]
    -- there is none in the device, and so none on its boundary
    have slope_continuous : Continuous (velocityGradient φ) := continuous_velocityGradient smooth
    have none : Continuous fun x => ∑ a, velocityGradient φ x a a := by fun_prop
    exact integral_eq_zero_of_ae (.of_forall fun θ => closure_minimal (s := device.Ω)
      (t := {x | ∑ a, velocityGradient φ x a a = 0}) (fun y y_mem => test.incompressible y y_mem)
        (isClosed_eq none continuous_const) (laid.placeIn_mem h_pos fluid θ))
  · change ∑ x, g.D t x * _ = 0
    exact Finset.sum_eq_zero fun x _ => by simp [D, fluid]

end IsLaidOver

/-! ### The stress between the faces -/

variable {φ : ℝ³ → ℝ³} {S : ℝ³ → VelocityGradient} {π : ℝ³ → ℝ}

/-- **The slope of the means** out of a face, as the momentum operator takes it. -/
noncomputable def slopeOut (g : FluidGrid ℝ) (v : g.shape.Face → ℝ) (x : g.shape.Face)
    (d : Direction) : ℝ :=
  Difference.sign d * g.h d.1 * pull g v x d

/-- **The place between a face and the next.** -/
noncomputable def betweenAt (g : FluidGrid ℝ) (o : ℝ³) (x : g.shape.Face) (d : Direction) : ℝ³ :=
  along (g.onFace o x middle) d (g.h d.1 / 2)

/-- **How far the slope of the means is from the stress** between a face and the next. -/
noncomputable def stressError (g : FluidGrid ℝ) (o : ℝ³) (φ : ℝ³ → ℝ³) (S : ℝ³ → VelocityGradient)
    (x : g.shape.Face) (d : Direction) : ℝ :=
  slopeOut g (g.faceMean o fun a x => φ x a) x d - S (g.betweenAt o x d) d.1 x.1

/-- A sign is one or minus one. -/
theorem _root_.MicroSimulator.Difference.sign_mul_self (d : Direction) :
    Difference.sign d * Difference.sign d = 1 := by
  rcases d with ⟨a, up | up⟩ <;> simp [Difference.sign]

/-- So its size is one. -/
theorem _root_.MicroSimulator.Difference.abs_sign (d : Direction) : |Difference.sign d| = 1 := by
  rcases d with ⟨a, up | up⟩ <;> simp [Difference.sign]

/-- No wall holds a face back from a face that carries flow. -/
private theorem holdToward_eq_zero {x y : g.shape.Face} {d : Direction}
    (moved : Shape.step x d = some y) (carries : g.carries y) : g.holdToward x d = 0 := by
  unfold holdToward
  simp [moved, carries]

/-- **It is a stress between the faces**, on a grid so fine that the stress of the smooth fields
vanishes within a spacing of the ports. -/
theorem isStress_stressError (laid : g.IsLaidOver o device axis P held) (h_pos : ∀ a, 0 < g.h a)
    (free : ∀ i, ∀ x ∈ device.port i, ∀ y, dist y x ≤ ∑ a, g.h a → S y (axis i) (axis i) = 0) :
    g.IsStress (g.stressError o φ S) where
  shared x d y carries carries' moved := by
    have back : Shape.step y (d.1, !d.2) = some x := Shape.step_symm.mp moved
    have sign : Difference.sign (d.1, !d.2) = -Difference.sign d := by
      rcases d with ⟨a, up | up⟩ <;> simp [Difference.sign]
    have first : pull g (g.faceMean o fun a x => φ x a) y (d.1, !d.2) =
        -pull g (g.faceMean o fun a x => φ x a) x d := by
      simp only [pull, back, moved, Option.elim_some, carries, carries', ↓reduceIte,
        holdToward_eq_zero back carries, holdToward_eq_zero moved carries']
      ring
    obtain ⟨k, rfl, next⟩ := onFace_step (o := o) moved
    have place : g.betweenAt o ⟨x.1, k⟩ (d.1, !d.2) = g.betweenAt o x d := by
      simp only [betweenAt, next, along, sign]
      module
    simp only [stressError, slopeOut, first, place, sign]
    ring
  free x d carries port none := by
    have own : d.1 = x.1 := by
      by_contra across
      unfold holdToward at none
      simp [(laid.deep d.1).ne', port, across] at none
    obtain ⟨a, up⟩ := d
    obtain rfl : a = x.1 := own
    obtain ⟨i, axis_eq, _, there⟩ := laid.port x up carries port
    have still : S (g.betweenAt o x (x.1, up)) x.1 x.1 = 0 := by
      rw [← axis_eq]
      refine free i _ (there middle) _ ?_
      rw [betweenAt, dist_along, abs_of_pos (half_pos (h_pos _))]
      exact (half_le_self (h_pos _).le).trans
        (Finset.single_le_sum (fun a _ => (h_pos a).le) (Finset.mem_univ _))
    simp only [stressError, slopeOut, pull, port, Option.elim_none, none, still]
    ring

/-- What a linear change over a step is, in one component. -/
private theorem fderiv_smul_apply (φ : ℝ³ → ℝ³) (p : ℝ³) (r : ℝ) (a b : Fin 3) :
    fderiv ℝ φ p (r • unitAxis a) b = r * velocityGradient φ p a b := by
  rw [map_smul]
  rfl

/-- **The slope of the means is near the gradient** at the middle of a face, on a grid so fine that
the velocity changes like its derivative over two spacings. -/
private theorem abs_slopeOut_sub_le (laid : g.IsLaidOver o device axis P held)
    (h_pos : ∀ a, 0 < g.h a) (test : device.IsTestVelocity φ)
    (lies : device.LiesAcross axis) {η : ℝ} (η_nonneg : 0 ≤ η)
    (linear : ∀ x y z, dist y x ≤ 2 * ∑ a, g.h a → dist z x ≤ 2 * ∑ a, g.h a →
      ‖φ z - φ y - fderiv ℝ φ x (z - y)‖ ≤ η * ‖z - y‖)
    (walled : ∀ x, g.IsNearWall device x → φ x = 0 ∧ fderiv ℝ φ x = 0)
    {x : g.shape.Face} (carries : g.carries x) (d : Direction)
    (inner : Shape.step x d = none → d.1 ≠ x.1) :
    |slopeOut g (g.faceMean o fun a x => φ x a) x d -
      velocityGradient φ (g.onFace o x middle) d.1 x.1| ≤ 2 * η := by
  have spacing := h_pos d.1
  have continuous : Continuous φ := test.smooth.continuous
  obtain ⟨A₀, le₀⟩ := test.compact.exists_bound_of_continuous continuous
  have most (a : Fin 3) : g.h a ≤ ∑ a, g.h a :=
    Finset.single_le_sum (fun a _ => (h_pos a).le) (Finset.mem_univ a)
  have integrable {Q : (Fin 3 → I) → ℝ³} (path : Continuous Q) (a : Fin 3) :
      Integrable fun θ => φ (Q θ) a :=
    .of_bound (by fun_prop) A₀ (.of_forall fun θ => (PiLp.norm_apply_le (φ (Q θ)) a).trans (le₀ _))
  have mean {y : g.shape.Face} (carries : g.carries y) :
      g.faceMean o (fun a x => φ x a) y = ∫ θ, φ (g.onFace o y θ) y.1 := by
    rw [faceMean, ite_eq_left carries]
  set p := g.onFace o x middle with p_def
  have near (θ : Fin 3 → I) : dist (g.onFace o x θ) p ≤ ∑ a, g.h a := dist_placeIn_le h_pos o _ _ _
  -- beside a wall there is nothing
  have nothing (beside : ∀ θ, g.IsNearWall device (g.onFace o x θ))
      (none : (Shape.step x d).elim 0 (fun y => if g.carries y then
        (g.faceMean o (fun a x => φ x a) y - g.faceMean o (fun a x => φ x a) x) / g.h d.1 ^ 2
          else 0) = 0) :
      |slopeOut g (g.faceMean o fun a x => φ x a) x d - velocityGradient φ p d.1 x.1| ≤ 2 * η := by
    have still : g.faceMean o (fun a x => φ x a) x = 0 := by
      rw [mean carries]
      simp [fun θ => (walled _ (beside θ)).1]
    have flat : velocityGradient φ p d.1 x.1 = 0 := by
      simp [velocityGradient, (walled _ (beside middle)).2, p_def]
    unfold slopeOut pull
    rw [none, still, flat, mul_zero, sub_self, mul_zero, sub_zero, abs_zero]
    positivity
  have sign_sq := Difference.sign_mul_self d
  have sign_abs := Difference.abs_sign d
  cases moved : Shape.step x d with
  | some y =>
    by_cases carries' : g.carries y
    swap
    · exact nothing (laid.beside x d y carries moved (by simpa using carries'))
        (by simp [moved, carries'])
    have unheld := holdToward_eq_zero moved carries'
    obtain ⟨k, rfl, next⟩ := onFace_step (o := o) moved
    have path : Continuous fun θ => along (g.onFace o x θ) d (g.h d.1) := by
      unfold along
      exact (continuous_onFace x).add continuous_const
    have there := integrable path x.1
    have here := integrable (continuous_onFace (o := o) x) x.1
    have value : slopeOut g (g.faceMean o fun a x => φ x a) x d -
        velocityGradient φ p d.1 x.1 = ∫ θ, (Difference.sign d / g.h d.1 *
          (φ (along (g.onFace o x θ) d (g.h d.1)) x.1 - φ (g.onFace o x θ) x.1) -
            velocityGradient φ p d.1 x.1) := by
      have apart : Integrable fun θ =>
          φ (along (g.onFace o x θ) d (g.h d.1)) x.1 - φ (g.onFace o x θ) x.1 := there.sub here
      rw [integral_sub (apart.const_mul _) (integrable_const _), integral_const_mul,
        integral_sub there here]
      simp only [slopeOut, pull, moved, Option.elim_some, carries', ↓reduceIte, unheld,
        mean carries, mean carries', next, integral_const, probReal_univ, one_smul]
      field_simp
      ring
    rw [value]
    refine Cube.abs_integral_le (.of_forall fun θ => ?_)
    have far : dist (along (g.onFace o x θ) d (g.h d.1)) p ≤ 2 * ∑ a, g.h a := by
      refine (dist_triangle _ (g.onFace o x θ) _).trans ?_
      rw [dist_along, abs_of_pos spacing]
      linarith [near θ, most d.1]
    have change := linear p (g.onFace o x θ) _
      ((near θ).trans (by linarith [(h_pos d.1).trans_le (most d.1)])) far
    have step : along (g.onFace o x θ) d (g.h d.1) - g.onFace o x θ =
        (Difference.sign d * g.h d.1) • unitAxis d.1 := by simp [along]
    have size : ‖(Difference.sign d * g.h d.1) • unitAxis d.1‖ = g.h d.1 := by
      rw [norm_smul, PiLp.norm_single, norm_one, mul_one, Real.norm_eq_abs, abs_mul, sign_abs,
        one_mul, abs_of_pos spacing]
    rw [step, size] at change
    have component := (PiLp.norm_apply_le _ x.1).trans change
    rw [PiLp.sub_apply, PiLp.sub_apply, fderiv_smul_apply, Real.norm_eq_abs] at component
    have same : Difference.sign d / g.h d.1 *
        (φ (along (g.onFace o x θ) d (g.h d.1)) x.1 - φ (g.onFace o x θ) x.1) -
          velocityGradient φ p d.1 x.1 = Difference.sign d / g.h d.1 *
            (φ (along (g.onFace o x θ) d (g.h d.1)) x.1 - φ (g.onFace o x θ) x.1 -
              Difference.sign d * g.h d.1 * velocityGradient φ p d.1 x.1) := by
      field_simp
      linear_combination (g.h d.1 * velocityGradient φ p d.1 x.1) * sign_sq
    rw [same, abs_mul, abs_div, sign_abs, abs_of_pos spacing, one_div_mul_eq_div,
      div_le_iff₀ spacing]
    nlinarith
  | none =>
    have across := inner moved
    rcases laid.rim x d carries moved across with beside | ⟨i, axis_eq, ends⟩
    · exact nothing beside (by simp [moved])
    -- the velocity falls to zero at the port, half a spacing from the middle of the face
    have held : g.holdToward x d = 2 := by
      unfold holdToward
      simp [(laid.deep d.1).ne', moved, across]
    let e : I := if d.2 then 1 else 0
    let τ (θ : Fin 3 → I) : ℝ := (e : ℝ) - θ d.1
    have step (θ : Fin 3 → I) : g.onFace o x θ -
        g.onFace o x (Function.update θ d.1 e) = (-(τ θ * g.h d.1)) • unitAxis d.1 := by
      ext b
      by_cases same : b = d.1
      · subst same
        simp [onFace, placeIn, τ, across]
        ring
      · by_cases same' : b = x.1
        · subst same'
          simp [onFace, placeIn, same]
        · simp [onFace, placeIn, same, same']
    have τ_le (θ : Fin 3 → I) : |τ θ| ≤ 1 := by
      simp only [τ, e]
      rw [abs_le]
      split_ifs <;> constructor <;> simp <;> linarith [(θ d.1).2.1, (θ d.1).2.2]
    have τ_mean : ∫ θ : Fin 3 → I, τ θ = Difference.sign d / 2 := by
      have integrable : Integrable fun θ : Fin 3 → I => (θ d.1 : ℝ) :=
        .of_bound (continuous_subtype_val.comp (continuous_apply d.1)).aestronglyMeasurable 1
          (.of_forall fun θ => by
          rw [Real.norm_of_nonneg (θ d.1).2.1]
          exact (θ d.1).2.2)
      simp only [τ]
      rw [integral_sub (integrable_const _) integrable, Cube.integral_coordinate]
      simp only [e, Difference.sign, integral_const, probReal_univ, one_smul]
      split_ifs <;> norm_num
    have τ_integrable : Integrable τ := .of_bound (continuous_const.sub
      (continuous_subtype_val.comp (continuous_apply d.1))).aestronglyMeasurable 1
        (.of_forall fun θ => by
      simpa using τ_le θ)
    have here := integrable (continuous_onFace (o := o) x) x.1
    have value : slopeOut g (g.faceMean o fun a x => φ x a) x d -
        velocityGradient φ p d.1 x.1 = ∫ θ, (-(2 * Difference.sign d / g.h d.1) *
          (φ (g.onFace o x θ) x.1 + τ θ * g.h d.1 * velocityGradient φ p d.1 x.1)) := by
      rw [integral_const_mul, integral_add here ((τ_integrable.mul_const _).mul_const _),
        integral_mul_const, integral_mul_const, τ_mean]
      simp only [slopeOut, pull, moved, Option.elim_none, held, mean carries]
      field_simp
      linear_combination (g.h d.1 * velocityGradient φ p d.1 x.1) * sign_sq
    rw [value]
    refine Cube.abs_integral_le (.of_forall fun θ => ?_)
    have two : ∑ a, g.h a ≤ 2 * ∑ a, g.h a := by linarith [(h_pos d.1).trans_le (most d.1)]
    have change := linear p (g.onFace o x (Function.update θ d.1 e)) (g.onFace o x θ)
      ((near _).trans two) ((near θ).trans two)
    have stop : φ (g.onFace o x (Function.update θ d.1 e)) x.1 = 0 :=
      test.apply_eq_zero lies (ends θ) (by rw [axis_eq]; exact across.symm)
    rw [step] at change
    have size : ‖(-(τ θ * g.h d.1)) • unitAxis d.1‖ ≤ g.h d.1 := by
      rw [norm_smul, PiLp.norm_single, norm_one, mul_one, Real.norm_eq_abs, abs_neg, abs_mul,
        abs_of_pos spacing]
      exact mul_le_of_le_one_left spacing.le (τ_le θ)
    have component := (PiLp.norm_apply_le _ x.1).trans
      (change.trans (mul_le_mul_of_nonneg_left size η_nonneg))
    rw [PiLp.sub_apply, PiLp.sub_apply, fderiv_smul_apply, stop, Real.norm_eq_abs, sub_zero,
      neg_mul, sub_neg_eq_add] at component
    rw [abs_mul, abs_neg, abs_div, abs_mul, sign_abs, abs_of_pos spacing, abs_two, mul_one,
      div_mul_eq_mul_div, div_le_iff₀ spacing]
    linarith

/-! ### The force at a face -/

/-- **A central difference** over a spacing is near the derivative, for a field that changes like
its derivative. -/
private theorem norm_central_sub_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ³ → F} {η δ : ℝ} (linear : ∀ x y z, dist y x ≤ δ → dist z x ≤ δ →
      ‖f z - f y - fderiv ℝ f x (z - y)‖ ≤ η * ‖z - y‖) (p : ℝ³) (b : Fin 3) {h : ℝ} (h_pos : 0 < h)
    (h_le : h ≤ δ) : ‖f (along p (b, true) (h / 2)) - f (along p (b, false) (h / 2)) -
      h • fderiv ℝ f p (unitAxis b)‖ ≤ η * h := by
  have near (up : Bool) : dist (along p (b, up) (h / 2)) p ≤ δ := by
    rw [dist_along, abs_of_pos (half_pos h_pos)]
    linarith
  have step : along p (b, true) (h / 2) - along p (b, false) (h / 2) = h • unitAxis b := by
    simp only [along, Difference.sign, ↓reduceIte, Bool.false_eq_true]
    module
  have change := linear p _ _ (near false) (near true)
  rwa [step, map_smul, norm_smul, PiLp.norm_single, norm_one, mul_one,
    Real.norm_of_nonneg h_pos.le] at change

/-- A shift moves a coordinate by one. -/
private theorem coordinate_shift {nx ny nz : ℕ} {i k : Lattice nx ny nz} {a : Fin 3} {up : Bool}
    (shifted : Lattice.shift i a up = some k) : if up then
      Lattice.coordinate k a = Lattice.coordinate i a + 1 else
        Lattice.coordinate k a + 1 = Lattice.coordinate i a := by
  obtain ⟨a₀, a₁, a₂⟩ := i
  fin_cases a <;> simp only [Lattice.shift, Option.map_eq_some_iff] at shifted <;>
    obtain ⟨m, step, rfl⟩ := shifted <;> exact finShift_eq_some.mp step

/-- A face without a site on one side has no face beyond it there. -/
theorem step_eq_none {x : g.shape.Face} (deep : ∀ a, 1 < g.shape.dim a)
    (clear : g.isClear x) (up : Bool)
    (none : (if up then g.shape.upperSite x.1 x.2 else g.shape.lowerSite x.1 x.2) = none) :
    Shape.step x (x.1, up) = Option.none := by
  obtain ⟨t, ⟨a, side⟩, _, rfl⟩ := exists_side deep clear
  cases moved : Shape.step (g.sideOf t (a, side)) (a, up) with
  | none => exact moved
  | some y =>
    exfalso
    obtain ⟨k, shifted, rfl⟩ := Option.map_eq_some_iff.mp moved
    have next := coordinate_shift shifted
    obtain ⟨⟨c, c_lt⟩, ⟨b, b_lt⟩, ⟨e, e_lt⟩⟩ := t
    obtain ⟨⟨c', c'_lt⟩, ⟨b', b'_lt⟩, ⟨e', e'_lt⟩⟩ := k
    cases up <;> cases side <;> simp only [sideOf, ↓reduceIte, Bool.false_eq_true,
      Shape.lowerSite_upperFace, Shape.upperSite_lowerFace, reduceCtorEq] at none next <;>
    fin_cases a <;> simp [Shape.lowerFace, Shape.upperFace, Shape.lowerSite, Shape.upperSite,
      Shape.siteOf, Lattice.coordinate, Shape.dim, Shape.faceDim, sideOf]
        at none next c'_lt b'_lt e'_lt <;> grind

/-- **The pressure on a side of a face**, which is that at the center of the site there or that of
the port. -/
private theorem pressure_beside (laid : g.IsLaidOver o device axis P held) (h_pos : ∀ a, 0 < g.h a)
    (at_port : ∀ i, ∀ x ∈ device.port i, ∀ y, dist y x ≤ ∑ a, g.h a → π y = P i)
    {x : g.shape.Face} (carries : g.carries x) (up : Bool) :
    (if up then g.shape.upperSite x.1 x.2 else g.shape.lowerSite x.1 x.2).elim (held x)
      (fun t => π (g.centerOf o t)) =
        π (along (g.onFace o x middle) (x.1, up) (g.h x.1 / 2)) := by
  cases beside : (if up then g.shape.upperSite x.1 x.2 else g.shape.lowerSite x.1 x.2) with
  | none =>
    obtain ⟨i, _, holds, there⟩ := laid.port x up carries
      (step_eq_none laid.deep (laid.clear x carries) up beside)
    refine holds.trans (at_port i _ (there middle) _ ?_).symm
    rw [dist_along, abs_of_pos (half_pos (h_pos x.1))]
    exact (half_le_self (h_pos _).le).trans
      (Finset.single_le_sum (fun a _ => (h_pos a).le) (Finset.mem_univ _))
  | some t =>
    obtain ⟨a, i⟩ := x
    cases up
    · have here : i = g.shape.upperFace a t := (Shape.lowerSite_eq_some g.shape).mp beside
      subst here
      exact congrArg π (centerOf_lower h_pos a t).1
    · have here : i = g.shape.lowerFace a t := (Shape.upperSite_eq_some g.shape).mp beside
      subst here
      exact congrArg π (centerOf_upper h_pos a t).1

/-- **What the stress between the faces does not account for** is the imbalance of the smooth
fields, on a grid so fine that they change like their derivatives, and what the drag and the force
are off by. -/
private theorem abs_rest_le (laid : g.IsLaidOver o device axis P held) (h_pos : ∀ a, 0 < g.h a)
    (smooth_φ : Continuous φ) {η D e : ℝ} (η_le : η ≤ 1) (e_nonneg : 0 ≤ e)
    (near : ∀ x y, dist x y ≤ ∑ a, g.h a → ‖φ x - φ y‖ ≤ η)
    (linear_S : ∀ x y z, dist y x ≤ ∑ a, g.h a → dist z x ≤ ∑ a, g.h a →
      ‖S z - S y - fderiv ℝ S x (z - y)‖ ≤ η * ‖z - y‖)
    (linear_π : ∀ x y z, dist y x ≤ ∑ a, g.h a → dist z x ≤ ∑ a, g.h a →
      ‖π z - π y - fderiv ℝ π x (z - y)‖ ≤ η * ‖z - y‖)
    (at_port : ∀ i, ∀ x ∈ device.port i, ∀ y, dist y x ≤ ∑ a, g.h a → π y = P i)
    {d : ℝ³ → ℝ} {s : ℝ³ → ℝ³} {pushes : Fin 3 → g.shape.Sites → ℝ} {x : g.shape.Face}
    (carries : g.carries x) (d_le : |d (g.onFace o x middle)| ≤ D)
    (dragged : |drag x - d (g.onFace o x middle)| ≤ e)
    (pushed : |g.meanBeside (pushes x.1) x - s (g.onFace o x middle) x.1| ≤ e) :
    |g.force (fun t => π (g.centerOf o t)) held pushes x -
      (g.A drag *ᵥ g.faceMean o fun a x => φ x a) x -
        ∑ b, Difference.sign b * g.stressError o φ S x b / g.h b.1| ≤
          ‖imbalance d s φ S π (g.onFace o x middle)‖ + (4 + D) * η +
            e * (2 + ‖φ (g.onFace o x middle)‖) := by
  set p := g.onFace o x middle with p_def
  set v := g.faceMean o (fun a x => φ x a) with v_def
  have most (a : Fin 3) : g.h a ≤ ∑ a, g.h a :=
    Finset.single_le_sum (fun a _ => (h_pos a).le) (Finset.mem_univ a)
  have spacing := h_pos x.1
  -- the pressure
  have forced : |g.force (fun t => π (g.centerOf o t)) held pushes x -
      (g.meanBeside (pushes x.1) x - ∇ π p x.1)| ≤ η := by
    have below := pressure_beside laid h_pos at_port carries false
    have above := pressure_beside laid h_pos at_port carries true
    simp only [Bool.false_eq_true, ↓reduceIte] at below above
    have central := norm_central_sub_le linear_π p x.1 spacing (most x.1)
    rw [force, ite_eq_left carries, below, above, gradient_apply]
    rw [Real.norm_eq_abs, smul_eq_mul] at central
    have same : (π (along p (x.1, false) (g.h x.1 / 2)) - π (along p (x.1, true) (g.h x.1 / 2))) /
        g.h x.1 + g.meanBeside (pushes x.1) x - (g.meanBeside (pushes x.1) x -
          fderiv ℝ π p (unitAxis x.1)) = -(π (along p (x.1, true) (g.h x.1 / 2)) -
            π (along p (x.1, false) (g.h x.1 / 2)) - g.h x.1 * fderiv ℝ π p (unitAxis x.1)) /
              g.h x.1 := by
      field_simp
      ring
    rw [same, abs_div, abs_neg, abs_of_pos spacing, div_le_iff₀ spacing]
    exact central
  -- the stress
  have pulled : |∑ b : Direction, Difference.sign b * S (g.betweenAt o x b) b.1 x.1 / g.h b.1 -
      stressDiv S p x.1| ≤ 3 * η := by
    have split : ∑ b : Direction, Difference.sign b * S (g.betweenAt o x b) b.1 x.1 / g.h b.1 -
        stressDiv S p x.1 = ∑ b, (S (along p (b, true) (g.h b / 2)) b x.1 -
          S (along p (b, false) (g.h b / 2)) b x.1 -
            g.h b * fderiv ℝ S p (unitAxis b) b x.1) / g.h b := by
      have value : stressDiv S p x.1 = ∑ b, fderiv ℝ S p (unitAxis b) b x.1 := by
        simp [stressDiv]
      rw [value, Fintype.sum_prod_type, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun b _ => ?_
      have := (h_pos b).ne'
      simp only [Fintype.sum_bool, Difference.sign, ↓reduceIte, Bool.false_eq_true, betweenAt,
        ← p_def]
      field_simp
      ring
    rw [split]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have each (b : Fin 3) : |(S (along p (b, true) (g.h b / 2)) b x.1 -
        S (along p (b, false) (g.h b / 2)) b x.1 -
          g.h b * fderiv ℝ S p (unitAxis b) b x.1) / g.h b| ≤ η := by
      rw [abs_div, abs_of_pos (h_pos b), div_le_iff₀ (h_pos b)]
      have central := norm_central_sub_le linear_S p b (h_pos b) (most b)
      exact (PiLp.norm_apply_le (_ : ℝ³) x.1).trans ((PiLp.norm_apply_le (_ : VelocityGradient)
        b).trans central)
    refine (Finset.sum_le_sum fun b _ => each b).trans (le_of_eq ?_)
    simp
  -- the drag
  have mean : |v x - φ p x.1| ≤ η := by
    obtain ⟨A₀, le₀⟩ : ∃ A₀, ∀ θ, ‖φ (g.onFace o x θ)‖ ≤ A₀ := by
      obtain ⟨A₀, le₀⟩ := (isCompact_range
        (smooth_φ.comp (continuous_onFace (o := o) x))).isBounded.exists_norm_le
      exact ⟨A₀, fun θ => le₀ _ ⟨θ, rfl⟩⟩
    have path : Continuous fun θ => φ (g.onFace o x θ) := smooth_φ.comp (continuous_onFace x)
    have integrable : Integrable fun θ => φ (g.onFace o x θ) x.1 :=
      .of_bound ((PiLp.continuous_apply 2 _ x.1).comp path).aestronglyMeasurable A₀
        (.of_forall fun θ => (PiLp.norm_apply_le (φ _) x.1).trans (le₀ θ))
    have constant : φ p x.1 = ∫ _ : Fin 3 → I, φ p x.1 := by simp
    rw [v_def, faceMean, ite_eq_left carries, constant,
      ← integral_sub integrable (integrable_const _)]
    exact Cube.abs_integral_le (.of_forall fun θ =>
      (PiLp.norm_apply_le (φ (g.onFace o x θ) - φ p) x.1).trans
        (near _ _ (dist_placeIn_le h_pos o _ _ _)))
  have value_le : |φ p x.1| ≤ ‖φ p‖ := PiLp.norm_apply_le (φ p) x.1
  have slowed : |drag x * v x - d p * φ p x.1| ≤ e * (‖φ p‖ + 1) + D * η := by
    have same : drag x * v x - d p * φ p x.1 =
        (drag x - d p) * v x + d p * (v x - φ p x.1) := by ring
    have v_le : |v x| ≤ ‖φ p‖ + 1 := by
      have := abs_sub_abs_le_abs_sub (v x) (φ p x.1)
      linarith
    rw [same]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul]
      exact mul_le_mul dragged v_le (abs_nonneg _) e_nonneg
    · rw [abs_mul]
      exact mul_le_mul d_le mean (abs_nonneg _) ((abs_nonneg _).trans d_le)
  have failed : |d p * φ p x.1 + ∇ π p x.1 - stressDiv S p x.1 - s p x.1| ≤
      ‖imbalance d s φ S π p‖ := PiLp.norm_apply_le (imbalance d s φ S π p) x.1
  have summed : ∑ b, Difference.sign b * g.stressError o φ S x b / g.h b.1 =
      ∑ b, pull g v x b - ∑ b, Difference.sign b * S (g.betweenAt o x b) b.1 x.1 / g.h b.1 := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    have := (h_pos b.1).ne'
    simp only [stressError, slopeOut, ← v_def]
    field_simp
    linear_combination (g.h b.1 * pull g v x b) * Difference.sign_mul_self b
  rw [A_mulVec_eq (fun a => (laid.deep a).ne') v carries, summed]
  simp only [abs_le] at forced pulled slowed failed pushed ⊢
  constructor <;> linarith [forced.1, forced.2, pulled.1, pulled.2, slowed.1, slowed.2, failed.1,
    failed.2, pushed.1, pushed.2]

/-! ### The error of a solve -/

/-- **What a solve leaks**: by volume, how far its velocities are from conserving volume, counted
once and once more for each unit of its pressure, since the pressure works on what is lost. -/
noncomputable def leak (g : FluidGrid ℝ) (U : g.shape.Face → ℝ) (Q : g.shape.Sites → ℝ) : ℝ :=
  (∏ a, g.h a) * ∑ t, |(g.D *ᵥ U) t| * (1 + |Q t|)

/-- **The conditions on a solve** on a grid laid over a device: `δ` bounds the spacing and what the
solve leaks, `H` the length of a sheltered axis, and `e` every error that the solve takes from
elsewhere. The drag and the force of the flow are `d` and `s`, over the viscosity as all forces are.
A force `lag` drives the solve besides, and not the flow. -/
structure IsSolveOver (g : FluidGrid ℝ) (o : ℝ³) (device : Device σ) (axis : σ → Fin 3) (P : σ → ℝ)
    (d : ℝ³ → ℝ) (s : ℝ³ → ℝ³) (drag held : g.shape.Face → ℝ) (pushes : Fin 3 → g.shape.Sites → ℝ)
    (lag : g.shape.Face → ℝ) (H δ e : ℝ) (U : g.shape.Face → ℝ) (Q : g.shape.Sites → ℝ) : Prop where
  /-- every spacing is positive -/
  h_pos : ∀ a, 0 < g.h a
  /-- the grid is fine -/
  h_le : ∑ a, g.h a ≤ δ
  /-- it is laid over the device -/
  laid : g.IsLaidOver o device axis P held
  /-- there are walls at both ends of some axis -/
  sheltered : ∃ a, g.IsSheltered a ∧ (g.shape.dim a + 1) * g.h a ≤ H
  /-- drag slows the fluid -/
  drag_nonneg : ∀ x, 0 ≤ drag x
  /-- the drag is that of the flow -/
  dragged : ∀ x, g.carries x → |drag x - d (g.onFace o x middle)| ≤ e
  /-- so is the force -/
  pushed : ∀ x, g.carries x → |g.meanBeside (pushes x.1) x - s (g.onFace o x middle) x.1| ≤ e
  /-- the solve finds no flow where the grid carries none -/
  idle : ∀ x, g.carries x = false → U x = 0
  /-- the forces balance but for a small residual -/
  balance : ∀ x, g.carries x →
    |(g.A drag *ᵥ U + g.G *ᵥ Q) x - g.force 0 held pushes x - lag x| ≤ e
  /-- the fluid is hardly compressed -/
  leaks : g.leak U Q ≤ δ

/-- A solve that meets the conditions meets looser ones. -/
theorem IsSolveOver.mono {g : FluidGrid ℝ} {o : ℝ³} {d : ℝ³ → ℝ} {s : ℝ³ → ℝ³}
    {drag held : g.shape.Face → ℝ} {pushes : Fin 3 → g.shape.Sites → ℝ} {lag : g.shape.Face → ℝ}
    {H δ δ' e : ℝ} {U : g.shape.Face → ℝ} {Q : g.shape.Sites → ℝ}
    (solve : g.IsSolveOver o device axis P d s drag held pushes lag H δ e U Q) (le : δ ≤ δ') :
    g.IsSolveOver o device axis P d s drag held pushes lag H δ' e U Q :=
  { solve with
    h_le := solve.h_le.trans le
    leaks := solve.leaks.trans le }

/-- **What viscosity and drag take of an error** in the velocities, by volume. Of what viscosity and
the walls take it counts half. -/
noncomputable def errorEnergy (g : FluidGrid ℝ) (drag e : g.shape.Face → ℝ) : ℝ :=
  (∏ a, g.h a) * (e ⬝ᵥ g.A 0 *ᵥ e / 2 + ∑ x, drag x * e x ^ 2)

/-- **The energy bounds the error in the mean square**, whatever the grid. -/
theorem IsSolveOver.sum_sq_le {g : FluidGrid ℝ} {o : ℝ³} {d : ℝ³ → ℝ} {s : ℝ³ → ℝ³}
    {drag held : g.shape.Face → ℝ} {pushes : Fin 3 → g.shape.Sites → ℝ} {lag : g.shape.Face → ℝ}
    {H δ e : ℝ} {U : g.shape.Face → ℝ} {Q : g.shape.Sites → ℝ}
    (solve : g.IsSolveOver o device axis P d s drag held pushes lag H δ e U Q)
    {v : g.shape.Face → ℝ} (idle : ∀ x, g.carries x = false → v x = 0) :
    (∏ a, g.h a) * ∑ x, v x ^ 2 ≤ 2 * H ^ 2 * g.errorEnergy drag v := by
  obtain ⟨a, sheltered, height⟩ := solve.sheltered
  have V_nonneg : 0 ≤ ∏ a, g.h a := Finset.prod_nonneg fun a _ => (solve.h_pos a).le
  have spacing := (solve.h_pos a).le
  have squares := FluidGrid.sum_sq_le (drag := 0) sheltered (solve.h_pos a) (fun _ => le_rfl) idle
  have E_nonneg : 0 ≤ v ⬝ᵥ g.A 0 *ᵥ v := by
    rw [dotProduct_A]
    refine add_nonneg (mul_nonneg (by norm_num) (Finset.sum_nonneg fun x _ =>
      Finset.sum_nonneg fun y _ => mul_nonneg (w_nonneg x y) (sq_nonneg _)))
        (Finset.sum_nonneg fun x _ => mul_nonneg (add_nonneg (hold_nonneg x) ?_) (sq_nonneg _))
    simp [dragOn]
  have K_nonneg : 0 ≤ ∑ x, drag x * v x ^ 2 :=
    Finset.sum_nonneg fun x _ => mul_nonneg (solve.drag_nonneg x) (sq_nonneg _)
  have taller := mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) height 2) E_nonneg
  have scaled := mul_le_mul_of_nonneg_left (squares.trans taller) V_nonneg
  have rest : 0 ≤ 2 * H ^ 2 * ((∏ a, g.h a) * ∑ x, drag x * v x ^ 2) := by positivity
  unfold errorEnergy
  linarith

/-- The squares of the two parts of the force at a face. -/
private theorem squares_le {H D η e i G u β : ℝ} {τ : Direction → ℝ}
    (β_le : |β| ≤ i + (4 + D) * η + e * (3 + u)) (τ_le : ∀ b, |τ b| ≤ G + 3 * η) :
    H ^ 2 * β ^ 2 + ∑ b, τ b ^ 2 ≤ 3 * H ^ 2 * i ^ 2 + 6 * H ^ 2 * e ^ 2 * u ^ 2 + 12 * G ^ 2 +
      (H ^ 2 * (3 * (4 + D) ^ 2 * η ^ 2 + 54 * e ^ 2) + 108 * η ^ 2) := by
  have first : β ^ 2 ≤ 3 * i ^ 2 + 3 * (4 + D) ^ 2 * η ^ 2 + e ^ 2 * (54 + 6 * u ^ 2) := by
    have square := pow_le_pow_left₀ (abs_nonneg β) β_le 2
    rw [sq_abs] at square
    nlinarith [sq_nonneg (i - (4 + D) * η), sq_nonneg (i - e * (3 + u)),
      sq_nonneg ((4 + D) * η - e * (3 + u)), mul_nonneg (sq_nonneg e) (sq_nonneg (3 - u))]
  have second (b : Direction) : τ b ^ 2 ≤ 2 * G ^ 2 + 18 * η ^ 2 := by
    have square := pow_le_pow_left₀ (abs_nonneg _) (τ_le b) 2
    rw [sq_abs] at square
    nlinarith [sq_nonneg (G - 3 * η)]
  have six : ((Finset.univ : Finset Direction).card : ℝ) = 6 := by
    simp [Direction, Fintype.card_prod]
  have total := Finset.sum_le_sum fun b (_ : b ∈ Finset.univ) => second b
  rw [Finset.sum_const, nsmul_eq_mul, six] at total
  have scaled := mul_le_mul_of_nonneg_left first (sq_nonneg H)
  linarith

/-- What goes to zero with the spacing, put together. -/
private theorem gather {H D η e V κ J E F B : ℝ} (V_nonneg : 0 ≤ V) (η_nonneg : 0 ≤ η)
    (η_le : η ≤ 1) (small : (V * (18 * H ^ 2 * (1 + (4 + D) ^ 2) + 720)) * η ≤ κ)
    (le : B ≤ 3 * H ^ 2 * (6 * (J + η * V)) + 6 * H ^ 2 * e ^ 2 * (6 * (F + η * V)) +
      12 * (6 * (E + η * V)) +
        (H ^ 2 * (3 * (4 + D) ^ 2 * η ^ 2 + 54 * e ^ 2) + 108 * η ^ 2) * (6 * V)) :
    B ≤ 18 * (H ^ 2 * J + 4 * E) + 36 * H ^ 2 * (F + 10 * V) * e ^ 2 + κ := by
  have square : η ^ 2 ≤ η := by nlinarith
  have one := mul_le_mul_of_nonneg_left square
    (by positivity : 0 ≤ V * (18 * H ^ 2 * (4 + D) ^ 2 + 648))
  have two := mul_le_mul_of_nonneg_left η_le (by positivity : 0 ≤ 36 * H ^ 2 * V * e ^ 2)
  refine le.trans ?_
  nlinarith

/-- **The error of a solve against smooth fields.** On a fine enough grid, what viscosity and drag
take of the error is bounded by how far the stress of the fields is from the gradient of their
velocity, and by their imbalance, both as integrals over the device, and by the work of the force
`lag`. The errors `e` of the drag, the force, and the solve add in proportion to `e²`. Whatever is
left is at most `κ`. One spacing serves for all blends of the velocity with small shares of others,
`blend`. -/
theorem exists_energy_le {ι : Type*} [Fintype ι] {w : ι → ℝ³ → ℝ³}
    (others : ∀ j, device.IsTestVelocity (w j)) (bounded : Bornology.IsBounded device.Ω)
    (few : {i | (device.port i).Nonempty}.Finite)
    (closed : ∀ i, IsCompact (device.port i))
    (lies : device.LiesAcross axis) {d : ℝ³ → ℝ} {s : ℝ³ → ℝ³}
    (continuous_d : ContinuousOn d (closure device.Ω))
    (continuous_s : ContinuousOn s (closure device.Ω)) (fields : device.Smoothed axis P φ S π)
    {H κ : ℝ} (H_pos : 0 < H) (κ_pos : 0 < κ) :
    ∃ δ > 0, ∀ b : ι → ℝ, ‖b‖ ≤ 1 → ∀ {g : FluidGrid ℝ} {o : ℝ³} {drag held : g.shape.Face → ℝ}
      {pushes : Fin 3 → g.shape.Sites → ℝ} {lag : g.shape.Face → ℝ} {e : ℝ}
      {U : g.shape.Face → ℝ} {Q : g.shape.Sites → ℝ},
      0 ≤ e → g.IsSolveOver o device axis P d s drag held pushes lag H δ e U Q →
        g.errorEnergy drag (U - g.faceMean o fun a x => blend φ w b x a) ≤
          18 * (H ^ 2 * (∫ x in device.Ω, ‖imbalance d s (blend φ w b) S π x‖ ^ 2) +
            4 * ∫ x in device.Ω, ‖velocityGradient (blend φ w b) x - S x‖ ^ 2) +
          36 * H ^ 2 * ((∫ x in device.Ω, ‖blend φ w b x‖ ^ 2) + 10 * volume.real device.Ω) *
            e ^ 2 + κ +
            (∏ a, g.h a) * ∑ x, (U - g.faceMean o fun a x => blend φ w b x a) x * lag x := by
  have compact : IsCompact (closure device.Ω) := bounded.isCompact_closure
  have smooth_φ : ContDiff ℝ 1 φ := fields.test.smooth.of_le (by simp)
  have smooth_S : ContDiff ℝ 1 S := fields.stress.smooth.of_le (by simp)
  have smooth_π : ContDiff ℝ 1 π := fields.pressure.smooth.of_le (by simp)
  have smooth_w (j : ι) : ContDiff ℝ 1 (w j) := (others j).smooth.of_le (by simp)
  have compact_w (j : ι) : HasCompactSupport (w j) := (others j).compact
  have continuous_blend : Continuous fun z : (ι → ℝ) × ℝ³ => blend φ w z.1 z.2 := by
    have (j : ι) := (smooth_w j).continuous
    have := smooth_φ.continuous
    simp only [Blend.blend_apply]
    fun_prop
  have continuous_S : Continuous S := smooth_S.continuous
  have continuous_slope :
      Continuous fun z : (ι → ℝ) × ℝ³ => velocityGradient (blend φ w z.1) z.2 := by
    have (j : ι) := continuous_velocityGradient (smooth_w j)
    have := continuous_velocityGradient smooth_φ
    simp only [Blend.velocityGradient_blend smooth_φ smooth_w]
    fun_prop
  have continuous_rise : Continuous (∇ π) :=
    (InnerProductSpace.toDual ℝ ℝ³).symm.continuous.comp (smooth_π.continuous_fderiv one_ne_zero)
  have continuous_div : Continuous (stressDiv S) := by
    unfold stressDiv
    refine continuous_finsetSum _ fun j _ => (PiLp.continuous_apply 2 _ j).comp ?_
    exact (smooth_S.continuous_fderiv one_ne_zero).clm_apply continuous_const
  obtain ⟨D, D_le⟩ := compact.exists_bound_of_continuousOn continuous_d
  -- the three squares that are summed
  let squares : Fin 3 → (ι → ℝ) × ℝ³ → ℝ :=
    ![fun z => ‖imbalance d s (blend φ w z.1) S π z.2‖ ^ 2, fun z => ‖blend φ w z.1 z.2‖ ^ 2,
      fun z => ‖velocityGradient (blend φ w z.1) z.2 - S z.2‖ ^ 2]
  let K : Set ((ι → ℝ) × ℝ³) := Metric.closedBall 0 1 ×ˢ closure device.Ω
  have K_compact : IsCompact K := (isCompact_closedBall _ _).prod compact
  have inner {F : Type} [TopologicalSpace F] {f : ℝ³ → F}
      (continuous : ContinuousOn f (closure device.Ω)) :
      ContinuousOn (fun z : (ι → ℝ) × ℝ³ => f z.2) K :=
    continuous.comp continuousOn_snd fun z z_mem => z_mem.2
  have continuous_squares (k : Fin 3) : ContinuousOn (squares k) K := by
    fin_cases k
    · exact (((((inner continuous_d).smul continuous_blend.continuousOn).add
        (inner continuous_rise.continuousOn)).sub (inner continuous_div.continuousOn)).sub
          (inner continuous_s)).norm.pow 2
    · exact (continuous_blend.norm.pow 2).continuousOn
    · exact ((continuous_slope.sub (continuous_S.comp continuous_snd)).norm.pow 2).continuousOn
  set V := volume.real device.Ω with V_def
  have V_nonneg : 0 ≤ V := measureReal_nonneg
  obtain ⟨C, C_eq⟩ : ∃ C, C = V * (18 * H ^ 2 * (1 + (4 + D) ^ 2) + 720) := ⟨_, rfl⟩
  have C_nonneg : 0 ≤ C := by
    rw [C_eq]
    positivity
  let η : ℝ := min 1 (κ / 2 / (C + 1))
  have η_pos : 0 < η := by positivity
  have η_le_one : η ≤ 1 := min_le_left _ _
  have small : C * η ≤ κ / 2 := by
    have := mul_le_mul_of_nonneg_left (min_le_right 1 (κ / 2 / (C + 1))) C_nonneg
    refine this.trans ?_
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith
  -- so fine a grid that every field changes like its derivative
  obtain ⟨δ₁, δ₁_pos, linear_φ⟩ :=
    Blend.exists_linear_near smooth_φ smooth_w fields.test.compact compact_w η_pos
  obtain ⟨δ₂, δ₂_pos, linear_S⟩ := exists_linear_near smooth_S fields.stress.compact η_pos
  obtain ⟨δ₃, δ₃_pos, linear_π⟩ := exists_linear_near smooth_π fields.pressure.compact η_pos
  obtain ⟨δ₄, δ₄_pos, near_φ⟩ :=
    Blend.exists_norm_sub_le smooth_φ smooth_w fields.test.compact compact_w η_pos
  obtain ⟨δ₅, δ₅_pos, near_S⟩ := exists_norm_sub_le smooth_S fields.stress.compact η_pos
  obtain ⟨δ₆, δ₆_pos, near_square⟩ := exists_forall_abs_sub_le K_compact continuous_squares η_pos
  obtain ⟨ρ₁, ρ₁_pos, walled⟩ := Blend.exists_near_wall fields.test others
  obtain ⟨ρ₂, ρ₂_pos, at_port⟩ := Device.exists_near_port few closed
    (Q := fun i y => S y (axis i) (axis i) = 0 ∧ π y = P i) fun i x x_mem => by
      obtain ⟨_, near⟩ := fields.pressure.at_port
      exact (fields.stress.free i x x_mem).and (eventually_nhdsSet_iff_forall.mp (near i) x x_mem)
  obtain ⟨B, π_le⟩ := fields.pressure.compact.exists_bound_of_continuous smooth_π.continuous
  have B_nonneg : 0 ≤ B := (norm_nonneg _).trans (π_le 0)
  let δ₀ : ℝ := min (min (min (δ₁ / 2) δ₂) (min δ₃ δ₄)) (min (min δ₅ δ₆) (min (ρ₁ / 3) (ρ₂ / 2)))
  let δ : ℝ := min δ₀ (κ / 2 / (1 + B))
  have δ_pos : 0 < δ := by positivity
  have le₀ : δ ≤ δ₀ := min_le_left _ _
  have le₉ : (1 + B) * δ ≤ κ / 2 := by
    refine (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)).trans_eq ?_
    field_simp
  have le₁ : 2 * δ ≤ δ₁ := by
    have : δ ≤ δ₁ / 2 :=
      le₀.trans ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
    linarith
  have le₂ : δ ≤ δ₂ :=
    le₀.trans ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
  have le₃ : δ ≤ δ₃ :=
    le₀.trans ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have le₄ : δ ≤ δ₄ :=
    le₀.trans ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have le₅ : δ ≤ δ₅ :=
    le₀.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
  have le₆ : δ ≤ δ₆ :=
    le₀.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
  have le₇ : 2 * δ < ρ₁ := by
    have : δ ≤ ρ₁ / 3 :=
      le₀.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    linarith
  have le₈ : δ < ρ₂ := by
    have : δ ≤ ρ₂ / 2 :=
      le₀.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
    linarith
  refine ⟨δ, δ_pos, fun b b_le {g o drag held pushes lag e U Q} e_nonneg solve => ?_⟩
  -- the blend is a test velocity like any other from here on
  have in_K {x : ℝ³} (x_mem : x ∈ closure device.Ω) : (b, x) ∈ K :=
    ⟨by simpa using b_le, x_mem⟩
  let square (k : Fin 3) (x : ℝ³) : ℝ := squares k (b, x)
  have continuous_square (k : Fin 3) : ContinuousOn (square k) (closure device.Ω) :=
    (continuous_squares k).comp (by fun_prop) fun x x_mem => in_K x_mem
  have square_nonneg (k : Fin 3) (x : ℝ³) : 0 ≤ square k x := by
    fin_cases k <;> exact sq_nonneg _
  replace near_square (k : Fin 3) (x : ℝ³) (x_mem : x ∈ closure device.Ω) (y : ℝ³)
      (y_mem : y ∈ closure device.Ω) (close : dist x y ≤ δ₆) : |square k x - square k y| ≤ η :=
    near_square k _ (in_K x_mem) _ (in_K y_mem) (by simpa [Prod.dist_eq, δ₆_pos.le] using close)
  replace linear_φ := linear_φ b b_le
  replace near_φ := near_φ b b_le
  replace walled := walled b
  have test : device.IsTestVelocity (blend φ w b) := Blend.isTestVelocity fields.test others b
  have continuous_φ : Continuous (blend φ w b) := test.smooth.continuous
  set φ' := blend φ w b
  clear_value δ η
  obtain ⟨a₀, sheltered, height⟩ := solve.sheltered
  have h_pos := solve.h_pos
  have h_le := solve.h_le
  have laid := solve.laid
  set v := g.faceMean o (fun a x => φ' x a) with v_def
  have v_idle (x : g.shape.Face) (idle : g.carries x = false) : v x = 0 := by
    simp [v_def, faceMean, idle]
  have port_near (i : σ) (x : ℝ³) (x_mem : x ∈ device.port i) (y : ℝ³)
      (close : dist y x ≤ ∑ a, g.h a) : S y (axis i) (axis i) = 0 ∧ π y = P i :=
    at_port i x x_mem y ((close.trans h_le).trans_lt le₈)
  have stress := isStress_stressError (φ := φ') laid h_pos
    fun i x x_mem y close => (port_near i x x_mem y close).1
  let τ : g.shape.Face → Direction → ℝ := g.stressError o φ' S
  let q : g.shape.Sites → ℝ := Q - fun t => π (g.centerOf o t)
  let β (x : g.shape.Face) : ℝ := (g.A drag *ᵥ (U - v) + g.G *ᵥ q) x -
    ∑ b, Difference.sign b * τ x b / g.h b.1 - lag x
  have bound := energy_le_of_stress (drag := drag) (e := U - v) (β := β) (lag := lag) (q := q)
    sheltered (fun a => (laid.deep a).ne') h_pos stress
    (fun x idle => by simp [solve.idle x idle, v_idle x idle])
    (fun x _ => by simp only [β, τ]; ring) H_pos height
  -- the two parts of the force at each face
  have rest (x : g.shape.Face) (carries : g.carries x) :
      |β x| ≤ ‖imbalance d s φ' S π (g.onFace o x middle)‖ + (4 + D) * η +
        e * (3 + ‖φ' (g.onFace o x middle)‖) := by
    have near := abs_rest_le (S := S) (π := π) (pushes := pushes) laid h_pos continuous_φ
      η_le_one e_nonneg
      (fun x y close => near_φ x y ((close.trans h_le).trans le₄))
      (fun x y z y_mem z_mem => linear_S x y z ((y_mem.trans h_le).trans le₂)
        ((z_mem.trans h_le).trans le₂))
      (fun x y z y_mem z_mem => linear_π x y z ((y_mem.trans h_le).trans le₃)
        ((z_mem.trans h_le).trans le₃))
      (fun i x x_mem y close => (port_near i x x_mem y close).2) carries
      (D_le _ (laid.onFace_mem h_pos carries middle)) (solve.dragged x carries)
      (solve.pushed x carries)
    have residual := solve.balance x carries
    have known := force_eq g (fun t => π (g.centerOf o t)) held pushes carries
      (laid.clear x carries)
    have split : β x = ((g.A drag *ᵥ U + g.G *ᵥ Q) x - g.force 0 held pushes x - lag x) +
        (g.force (fun t => π (g.centerOf o t)) held pushes x - (g.A drag *ᵥ v) x -
          ∑ b, Difference.sign b * τ x b / g.h b.1) := by
      rw [known]
      simp only [β, q, mulVec_sub, Pi.add_apply, Pi.sub_apply]
      ring
    rw [split]
    refine (abs_add_le _ _).trans ((add_le_add residual near).trans (le_of_eq ?_))
    ring
  have pulled (x : g.shape.Face) (carries : g.carries x) (b : Direction) : |τ x b| ≤
      ‖velocityGradient φ' (g.onFace o x middle) - S (g.onFace o x middle)‖ + 3 * η := by
    by_cases own : Shape.step x b = none ∧ b.1 = x.1
    · have unheld : g.holdToward x b = 0 := by
        unfold holdToward
        simp [own.1, own.2]
      have none : τ x b = 0 := stress.free x b carries own.1 unheld
      rw [none, abs_zero]
      positivity
    have slope := abs_slopeOut_sub_le laid h_pos test lies η_pos.le
      (fun x y z y_mem z_mem => linear_φ x y z (by linarith) (by linarith))
      (fun x ⟨w, w_mem, close⟩ => walled w w_mem x (by linarith)) carries b
      fun none same => own ⟨none, same⟩
    have moved := (near_S (g.betweenAt o x b) (g.onFace o x middle) (by
      rw [betweenAt, dist_along, abs_of_pos (half_pos (h_pos b.1))]
      have := Finset.single_le_sum (fun a _ => (h_pos a).le) (Finset.mem_univ b.1)
      linarith [h_pos b.1])).1
    have moved := (PiLp.norm_apply_le (_ : ℝ³) x.1).trans
      ((PiLp.norm_apply_le (_ : VelocityGradient) b.1).trans moved)
    have apart := (PiLp.norm_apply_le (_ : ℝ³) x.1).trans (PiLp.norm_apply_le
      (velocityGradient φ' (g.onFace o x middle) - S (g.onFace o x middle)) b.1)
    simp only [PiLp.sub_apply, Real.norm_eq_abs] at moved apart
    have split : τ x b = (slopeOut g v x b - velocityGradient φ' (g.onFace o x middle) b.1 x.1) +
        (velocityGradient φ' (g.onFace o x middle) b.1 x.1 - S (g.onFace o x middle) b.1 x.1) -
          (S (g.betweenAt o x b) b.1 x.1 - S (g.onFace o x middle) b.1 x.1) := by
      simp only [τ, stressError, ← v_def]
      ring
    rw [split]
    refine (abs_sub _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add slope apart))
      moved).trans (le_of_eq ?_))
    ring
  -- their squares, summed over the faces
  have volume_nonneg : 0 ≤ ∏ a, g.h a := Finset.prod_nonneg fun a _ => (h_pos a).le
  have summed (k : Fin 3) : (∏ a, g.h a) *
      ∑ x, (if g.carries x then square k (g.onFace o x middle) else 0) ≤
        6 * ((∫ x in device.Ω, square k x) + η * V) := by
    have integrable : IntegrableOn (square k) device.Ω :=
      ((continuous_square k).integrableOn_compact compact).mono_set subset_closure
    have total := sum_faces_le (o := o) h_pos laid.deep laid.clear laid.inside bounded
      (continuous_square k) (square_nonneg k) η_pos.le fun x x_mem y y_mem close =>
        near_square k x x_mem y y_mem ((close.trans h_le).trans le₆)
    rwa [integral_add integrable (integrableOn_const bounded.measure_lt_top.ne),
      setIntegral_const, smul_eq_mul, mul_comm (volume.real device.Ω)] at total
  have counted : (∏ a, g.h a) * ∑ x : g.shape.Face, (if g.carries x then (1 : ℝ) else 0) ≤
      6 * V := by
    have total := sum_faces_le (f := fun _ => 1) (η := 0) (o := o) h_pos laid.deep laid.clear
      laid.inside bounded continuousOn_const (fun _ => zero_le_one) le_rfl
      fun x _ y _ _ => by simp
    simpa using total
  unfold errorEnergy
  refine (mul_le_mul_of_nonneg_left bound volume_nonneg).trans ?_
  rw [mul_add, mul_add]
  have leaked : (∏ a, g.h a) * ((g.D *ᵥ (U - v)) ⬝ᵥ q) ≤ κ / 2 := by
    rw [mulVec_sub, laid.D_mulVec_faceMean h_pos test, sub_zero]
    have each (t : g.shape.Sites) :
        (g.D *ᵥ U) t * q t ≤ (1 + B) * (|(g.D *ᵥ U) t| * (1 + |Q t|)) := by
      have q_le : |q t| ≤ (1 + B) * (1 + |Q t|) := by
        refine (abs_sub _ _).trans ((add_le_add_right (π_le (g.centerOf o t)) _).trans ?_)
        have := mul_nonneg B_nonneg (abs_nonneg (Q t))
        linarith
      refine (le_abs_self _).trans ?_
      rw [abs_mul]
      refine (mul_le_mul_of_nonneg_left q_le (abs_nonneg _)).trans_eq ?_
      ring
    refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t _ => each t)
      volume_nonneg).trans ?_
    rw [← Finset.mul_sum, mul_left_comm]
    exact (mul_le_mul_of_nonneg_left solve.leaks (by positivity)).trans le₉
  have whole : (∏ a, g.h a) * (H ^ 2 * (∑ x, if g.carries x then β x ^ 2 else 0) +
      ∑ x, if g.carries x then ∑ b, τ x b ^ 2 else 0) ≤
        3 * H ^ 2 * (6 * ((∫ x in device.Ω, square 0 x) + η * V)) +
          6 * H ^ 2 * e ^ 2 * (6 * ((∫ x in device.Ω, square 1 x) + η * V)) +
            12 * (6 * ((∫ x in device.Ω, square 2 x) + η * V)) +
              (H ^ 2 * (3 * (4 + D) ^ 2 * η ^ 2 + 54 * e ^ 2) + 108 * η ^ 2) * (6 * V) := by
    have each : H ^ 2 * (∑ x, if g.carries x then β x ^ 2 else 0) +
        ∑ x, (if g.carries x then ∑ b, τ x b ^ 2 else 0) ≤
          3 * H ^ 2 * (∑ x, if g.carries x then square 0 (g.onFace o x middle) else 0) +
            6 * H ^ 2 * e ^ 2 * (∑ x, if g.carries x then square 1 (g.onFace o x middle) else 0) +
              12 * (∑ x, if g.carries x then square 2 (g.onFace o x middle) else 0) +
                (H ^ 2 * (3 * (4 + D) ^ 2 * η ^ 2 + 54 * e ^ 2) + 108 * η ^ 2) *
                  ∑ x : g.shape.Face, if g.carries x then 1 else 0 := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun x _ => ?_
      split_ifs with carries
      · rw [mul_one]
        exact squares_le (rest x carries) (pulled x carries)
      · simp
    refine (mul_le_mul_of_nonneg_left each volume_nonneg).trans ?_
    have one := mul_le_mul_of_nonneg_left (summed 0) (by positivity : 0 ≤ 3 * H ^ 2)
    have two := mul_le_mul_of_nonneg_left (summed 1) (by positivity : 0 ≤ 6 * H ^ 2 * e ^ 2)
    have three := mul_le_mul_of_nonneg_left (summed 2) (by norm_num : (0 : ℝ) ≤ 12)
    have four := mul_le_mul_of_nonneg_left counted (by positivity :
      0 ≤ H ^ 2 * (3 * (4 + D) ^ 2 * η ^ 2 + 54 * e ^ 2) + 108 * η ^ 2)
    linarith
  have total : _ ≤ 18 * (H ^ 2 * (∫ x in device.Ω, ‖imbalance d s φ' S π x‖ ^ 2) +
      4 * ∫ x in device.Ω, ‖velocityGradient φ' x - S x‖ ^ 2) +
        36 * H ^ 2 * ((∫ x in device.Ω, ‖φ' x‖ ^ 2) + 10 * V) * e ^ 2 + κ / 2 :=
    gather V_nonneg η_pos.le η_le_one (C_eq ▸ small) whole
  linarith

/-! ### Flows that are near each other -/

/-- **A solve for one flow is a solve for a flow near it**, with a larger error. The pressures at
the ports may differ by the levels `Δ` of a field `ψ` that changes slowly: what this field adds to
the pressure of the solve pushes no face by more than its slope `e'`. It is nowhere above one, so
what the solve leaks counts at most twice. -/
theorem IsSolveOver.near {g : FluidGrid ℝ} {o : ℝ³} {P' Δ : σ → ℝ} {d d' : ℝ³ → ℝ}
    {s s' : ℝ³ → ℝ³} {drag held : g.shape.Face → ℝ} {pushes : Fin 3 → g.shape.Sites → ℝ}
    {lag : g.shape.Face → ℝ} {H δ e e' : ℝ} {U : g.shape.Face → ℝ} {Q : g.shape.Sites → ℝ}
    (solve : g.IsSolveOver o device axis P d s drag held pushes lag H δ e U Q)
    (P'_eq : ∀ i, P' i = P i + Δ i)
    (d_near : ∀ x ∈ closure device.Ω, |d x - d' x| ≤ e')
    (s_near : ∀ x ∈ closure device.Ω, ‖s x - s' x‖ ≤ e') {ψ : ℝ³ → ℝ}
    (at_port : ∀ i, ∀ x ∈ device.port i, ∀ y, dist y x ≤ δ → ψ y = Δ i)
    (slow : ∀ x y, |ψ x - ψ y| ≤ e' * dist x y) (low : ∀ x, |ψ x| ≤ 1) :
    ∃ held' Q',
      g.IsSolveOver o device axis P' d' s' drag held' pushes lag H (2 * δ) (e + e') U Q' := by
  let added (x : g.shape.Face) : ℝ := ψ (g.onFace o x middle)
  let q (t : g.shape.Sites) : ℝ := ψ (g.centerOf o t)
  have δ_nonneg : 0 ≤ δ := (Finset.sum_nonneg fun a _ => (solve.h_pos a).le).trans solve.h_le
  have ported (x : g.shape.Face) (up : Bool) (carries : g.carries x)
      (edge : Shape.step x (x.1, up) = none) : ∃ i, axis i = x.1 ∧ held x = P i ∧
        added x = Δ i ∧ ∀ θ, g.onFace o x θ ∈ device.port i := by
    obtain ⟨i, along, level, on⟩ := solve.laid.port x up carries edge
    exact ⟨i, along, level, at_port i _ (on middle) _ (by simpa using δ_nonneg), on⟩
  have laid_added : g.IsLaidOver o device axis Δ added :=
    { solve.laid with
      port := fun x up carries edge => by
        obtain ⟨i, along, _, level, on⟩ := ported x up carries edge
        exact ⟨i, along, level, on⟩ }
  refine ⟨held + added, Q + q, { solve with
    laid := { solve.laid with
      port := fun x up carries edge => by
        obtain ⟨i, along, level, level', on⟩ := ported x up carries edge
        exact ⟨i, along, by rw [Pi.add_apply, level, level', P'_eq], on⟩ }
    h_le := solve.h_le.trans (by linarith)
    dragged := fun x carries => ?_
    pushed := fun x carries => ?_
    balance := fun x carries => ?_
    leaks := ?_ }⟩
  · exact (abs_sub_le _ (d (g.onFace o x middle)) _).trans (add_le_add (solve.dragged x carries)
      (d_near _ (solve.laid.onFace_mem solve.h_pos carries middle)))
  · refine (abs_sub_le _ (s (g.onFace o x middle) x.1) _).trans
      (add_le_add (solve.pushed x carries) ?_)
    exact (PiLp.norm_apply_le (s (g.onFace o x middle) - s' (g.onFace o x middle)) x.1).trans
      (s_near _ (solve.laid.onFace_mem solve.h_pos carries middle))
  · have spacing := solve.h_pos x.1
    have near : ∀ i, ∀ x ∈ device.port i, ∀ y, dist y x ≤ ∑ a, g.h a → ψ y = Δ i :=
      fun i x x_mem y close => at_port i x x_mem y (close.trans solve.h_le)
    have below := pressure_beside laid_added solve.h_pos near carries false
    have above := pressure_beside laid_added solve.h_pos near carries true
    simp only [Bool.false_eq_true, ↓reduceIte] at below above
    have pushed : |g.force q added 0 x| ≤ e' := by
      have none : g.meanBeside ((0 : Fin 3 → g.shape.Sites → ℝ) x.1) x = 0 := by
        unfold meanBeside
        split <;> simp
      rw [force, ite_eq_left carries, none, add_zero, below, above, abs_div, abs_of_pos spacing,
        div_le_iff₀ spacing]
      refine (slow _ _).trans_eq (congrArg (e' * ·) ?_)
      rw [dist_eq_norm, along, along, add_sub_add_left_eq_sub, ← sub_smul, norm_smul,
        PiLp.norm_single, norm_one, mul_one, Real.norm_eq_abs]
      simp only [Difference.sign, Bool.false_eq_true, ↓reduceIte]
      rw [abs_of_neg (by linarith)]
      ring
    have split : (g.A drag *ᵥ U + g.G *ᵥ (Q + q)) x - g.force 0 (held + added) pushes x - lag x =
        ((g.A drag *ᵥ U + g.G *ᵥ Q) x - g.force 0 held pushes x - lag x) -
          g.force q added 0 x := by
      have whole : g.force 0 (held + added) pushes x =
          g.force 0 held pushes x + g.force 0 added 0 x := by
        have none : g.meanBeside ((0 : Fin 3 → g.shape.Sites → ℝ) x.1) x = 0 := by
          unfold meanBeside
          split <;> simp
        simp only [force, ite_eq_left carries, none, Pi.add_apply]
        cases g.shape.lowerSite x.1 x.2 <;> cases g.shape.upperSite x.1 x.2 <;> simp <;> ring
      rw [force_eq g q added 0 carries (solve.laid.clear x carries), whole, mulVec_add]
      simp only [Pi.add_apply]
      ring
    rw [split]
    exact (abs_sub _ _).trans (add_le_add (solve.balance x carries) pushed)
  · have V_nonneg : 0 ≤ ∏ a, g.h a := Finset.prod_nonneg fun a _ => (solve.h_pos a).le
    refine le_trans ?_ (mul_le_mul_of_nonneg_left solve.leaks zero_le_two)
    unfold leak
    rw [mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ V_nonneg
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun t _ => ?_
    rw [mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    have := (abs_add_le (Q t) (q t)).trans (add_le_add_right (low (g.centerOf o t)) _)
    rw [Pi.add_apply]
    linarith [abs_nonneg (Q t)]

end FluidGrid

end MicroSimulator
