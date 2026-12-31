module

public import MicroSimulator.Flow.Resolved.FaceMean /- faceMean, its divergence -/
public import MicroSimulator.Flow.Resolved.Forcing /- force -/
public import MicroSimulator.Flow.Resolved.Poincare /- sum_sq_le -/
public import MicroSimulator.Flow.Resolved.StaggeredGrid /- G = -Dᵀ -/
public import MicroSimulator.Foundations.Compact /- exists_forall_abs_sub_le -/

/-!
# The resolved flow converges to a smooth flow

The velocities that the resolved solver finds approach those of the Stokes-Brinkman equations as the
grid is refined, where the flow is smooth up to the walls and the ports.

Let `v` hold the means of the exact flow over the faces, and let `e = U - v` be the error of a
solve. Neither `U` nor `v` has a divergence on the grid, so the pressure does no work on `e`, and

  `e · A e = e · τ`,

where `τ` is by how much `v` fails the balance of momentum with any pressure whatever. We put the
exact pressure at the centers of the sites. Poincaré's inequality on the grid then bounds `e` by
`τ`, with a constant that does not depend on the spacing.

At a face away from the walls `τ` is small because the flow is smooth. At a face beside a wall it is
not. The grid takes the velocity to fall to zero along a straight line, over a distance that is
right only for the middle of the face, and `τ` is as large as the stress of the wall over the
spacing. But the faces beside walls fill a thin layer, and there the wall holds the error by
`e²/h²`. Paid from that hold, what the walls add to the square of the error is no more than the
volume of the layer. So the error goes to zero, as the square root of the spacing if not faster.

The norm is the root of the mean square over the faces, by volume. The theorem says nothing of the
greatest error at one face, or of the pressure.

The flow has bounded velocities with bounded slopes. Its second derivatives need not be bounded. In
a channel of rectangular cross section they grow as a logarithm toward the edges where two walls
meet, since the fluid clings to both. The edges may therefore be left out of the region where the
flow is smooth, and what is asked of the second derivatives is that they change little over a
spacing *in the mean square over the faces*, `Mild`. `sum_sq_sub_le` bounds the error in these
terms, and `converges_of_mild` concludes that it goes to zero. Where the second derivatives are
continuous on a compact region this holds of itself, `converges`.

At an edge that points into the fluid, as where a trap opens on a channel, the slopes have no bound
either. Such a flow is compared with smooth fields near it instead, in `Resolved.Corners`.
-/

@[expose] public section

open MeasureTheory Set Matrix
open MicroSimulator.Lattice (Direction)
open scoped unitInterval

namespace MicroSimulator

/-- **A smooth flow** on a region `K`, which holds its walls but perhaps not the edges where they
meet. The pressure, the drag and the force are over the viscosity. -/
structure SmoothFlow (K : Set ℝ³) where
  /-- `u`, the component of the velocity along each axis -/
  u : Fin 3 → ℝ³ → ℝ
  /-- the slope of a component along an axis -/
  slope : Fin 3 → Fin 3 → ℝ³ → ℝ
  /-- its second derivative along that axis -/
  curve : Fin 3 → Fin 3 → ℝ³ → ℝ
  /-- `p`, the pressure -/
  p : ℝ³ → ℝ
  /-- the gradient of the pressure -/
  rise : Fin 3 → ℝ³ → ℝ
  /-- `d`, the drag density -/
  d : ℝ³ → ℝ
  /-- `s`, the force on the fluid -/
  s : Fin 3 → ℝ³ → ℝ
  /-- the region can be measured -/
  measurable : MeasurableSet K
  /-- the slope is the derivative -/
  hasSlope : ∀ a b, HasSlopeOn K b (u a) (slope a b)
  /-- and the second derivative that of the slope -/
  hasCurve : ∀ a b, HasSlopeOn K b (slope a b) (curve a b)
  /-- the gradient is the derivative of the pressure -/
  hasRise : ∀ a, HasSlopeOn K a p (rise a)
  /-- the velocity is continuous -/
  continuous_u : ∀ a, ContinuousOn (u a) K
  /-- its slopes are -/
  continuous_slope : ∀ a b, ContinuousOn (slope a b) K
  /-- its second derivatives are -/
  continuous_curve : ∀ a b, ContinuousOn (curve a b) K
  /-- the gradient of the pressure is -/
  continuous_rise : ∀ a, ContinuousOn (rise a) K
  /-- the drag is -/
  continuous_d : ContinuousOn d K
  /-- the force is -/
  continuous_s : ∀ a, ContinuousOn (s a) K
  /-- the balance of momentum -/
  momentum : ∀ x ∈ K, ∀ a, ∑ b, curve a b x - d x * u a x - rise a x + s a x = 0
  /-- the fluid is not compressed -/
  incompressible : ∀ x ∈ K, ∑ a, slope a a x = 0

namespace FluidGrid

variable {g : FluidGrid ℝ} {drag : g.shape.Face → ℝ}

/-! ### The error from the forces -/

/-- **A small force makes a small flow, whatever the grid.** Let `e` have no divergence and let the
force on it be at most `ε` at each face and, beside a wall, `C h` times the hold of the wall. Then
the sum of the squares of `e` is bounded by that of the squares of `ε`, and by how many faces stand
beside walls, with constants that do not depend on the spacing. -/
theorem sum_sq_le_of_force {axis : Fin 3} (sheltered : g.IsSheltered axis)
    (h_pos : ∀ axis, 0 < g.h axis) (drag_nonneg : ∀ x, 0 ≤ drag x) {e τ : g.shape.Face → ℝ}
    {q : g.shape.Sites → ℝ} {ε : g.shape.Face → ℝ} {C H : ℝ}
    (idle : ∀ x, g.carries x = false → e x = 0)
    (no_divergence : g.D *ᵥ e = 0) (balance : g.A drag *ᵥ e + g.G *ᵥ q = τ) (H_pos : 0 < H)
    (height : (g.shape.dim axis + 1) * g.h axis ≤ H)
    (small : ∀ x, g.carries x →
      |τ x| ≤ ε x + ∑ d, g.holdToward x d / g.h d.1 ^ 2 * (C * g.h d.1)) :
    ∑ x, e x ^ 2 ≤ 2 * H ^ 2 * (H ^ 2 * (∑ x, if g.carries x then ε x ^ 2 else 0) +
      C ^ 2 * ∑ x, if g.carries x then ∑ d, g.holdToward x d else 0) := by
  -- the pressure does no work
  have work : e ⬝ᵥ g.A drag *ᵥ e = ∑ x, e x * τ x := by
    have none : e ⬝ᵥ g.G *ᵥ q = 0 := by
      unfold G
      rw [neg_mulVec, dotProduct_neg, mulVec_transpose, dotProduct_comm, ← dotProduct_mulVec,
        no_divergence, dotProduct_zero, neg_zero]
    calc e ⬝ᵥ g.A drag *ᵥ e = e ⬝ᵥ τ := by rw [← balance, dotProduct_add, none, add_zero]
      _ = _ := rfl
  have squares := sum_sq_le sheltered (h_pos axis) drag_nonneg idle
  set E := e ⬝ᵥ g.A drag *ᵥ e with E_def
  have E_eq := dotProduct_A (drag := drag) e
  have viscous : 0 ≤ 1 / 2 * ∑ x, ∑ y, g.w x y * (e x - e y) ^ 2 :=
    mul_nonneg (by norm_num) (Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ =>
      mul_nonneg (w_nonneg x y) (sq_nonneg _))
  have E_nonneg : 0 ≤ E := by
    have total : 0 ≤ ∑ x, e x ^ 2 := Finset.sum_nonneg fun x _ => sq_nonneg _
    rw [E_def, E_eq]
    refine add_nonneg viscous (Finset.sum_nonneg fun x _ => mul_nonneg ?_ (sq_nonneg _))
    refine add_nonneg (hold_nonneg x) ?_
    unfold dragOn
    split_ifs
    exacts [drag_nonneg x, le_rfl]
  have squares' : ∑ x, e x ^ 2 ≤ H ^ 2 * E := by
    refine squares.trans (mul_le_mul_of_nonneg_right ?_ E_nonneg)
    have := (h_pos axis).le
    exact pow_le_pow_left₀ (by positivity) height 2
  have held : ∑ x, g.hold x * e x ^ 2 ≤ E := by
    rw [E_def, E_eq]
    refine le_trans (Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
      (le_add_of_nonneg_left viscous)
    unfold dragOn
    split_ifs
    exacts [le_add_of_nonneg_right (drag_nonneg x), (add_zero _).ge]
  -- at each face the work is paid from the square of the error and from the hold of the walls
  have each (x : g.shape.Face) : e x * τ x ≤
      (H ^ 2 * (if g.carries x then ε x ^ 2 else 0) + e x ^ 2 / (4 * H ^ 2)) +
        (C ^ 2 * (if g.carries x then ∑ d, g.holdToward x d else 0) + g.hold x * e x ^ 2 / 4) := by
    by_cases carries : g.carries x
    swap
    · rw [idle x (by simpa using carries)]
      simp [carries]
    simp only [carries, ↓reduceIte]
    have most : e x * τ x ≤ |e x| * ε x +
        ∑ d, |e x| * (g.holdToward x d / g.h d.1 ^ 2 * (C * g.h d.1)) := by
      rw [← Finset.mul_sum, ← mul_add]
      calc e x * τ x ≤ |e x| * |τ x| := (le_abs_self _).trans_eq (abs_mul _ _)
        _ ≤ _ := mul_le_mul_of_nonneg_left (small x carries) (abs_nonneg _)
    have even : |e x| * ε x ≤ H ^ 2 * ε x ^ 2 + e x ^ 2 / (4 * H ^ 2) := by
      have square := sq_nonneg (H * ε x - |e x| / (2 * H))
      have expanded : (H * ε x - |e x| / (2 * H)) ^ 2 =
          H ^ 2 * ε x ^ 2 - |e x| * ε x + |e x| ^ 2 / (4 * H ^ 2) := by
        field_simp
        ring
      rw [expanded, sq_abs] at square
      linarith
    have wall (d : Direction) : |e x| * (g.holdToward x d / g.h d.1 ^ 2 * (C * g.h d.1)) ≤
        C ^ 2 * g.holdToward x d + g.holdToward x d / g.h d.1 ^ 2 * e x ^ 2 / 4 := by
      have spacing := h_pos d.1
      have square := mul_nonneg (holdToward_nonneg x d) (sq_nonneg (C - |e x| / (2 * g.h d.1)))
      have expanded : g.holdToward x d * (C - |e x| / (2 * g.h d.1)) ^ 2 =
          C ^ 2 * g.holdToward x d + g.holdToward x d / g.h d.1 ^ 2 * |e x| ^ 2 / 4 -
            |e x| * (g.holdToward x d / g.h d.1 ^ 2 * (C * g.h d.1)) := by
        field_simp
        ring
      rw [expanded, sq_abs] at square
      linarith
    have walls := Finset.sum_le_sum fun d (_ : d ∈ Finset.univ) => wall d
    rw [Finset.sum_add_distrib] at walls
    have hold_eq : ∑ d, g.holdToward x d / g.h d.1 ^ 2 * e x ^ 2 / 4 = g.hold x * e x ^ 2 / 4 := by
      rw [← Finset.sum_div, ← Finset.sum_mul, hold, ite_eq_left carries]
    rw [hold_eq] at walls
    rw [Finset.mul_sum]
    linarith
  have total := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) => each x
  rw [← work] at total
  simp only [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.mul_sum] at total
  have quarter : (∑ x, e x ^ 2) / (4 * H ^ 2) ≤ E / 4 := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  have half : E ≤ 2 * (H ^ 2 * (∑ x, if g.carries x then ε x ^ 2 else 0) +
      C ^ 2 * ∑ x, if g.carries x then ∑ d, g.holdToward x d else 0) := by linarith
  calc ∑ x, e x ^ 2 ≤ H ^ 2 * E := squares'
    _ ≤ H ^ 2 * _ := mul_le_mul_of_nonneg_left half (sq_nonneg H)
    _ = _ := by ring

/-! ### The forces of a smooth flow -/

variable {K : Set ℝ³} {o : ℝ³}

/-- The middle of the coordinates. -/
noncomputable def middle : Fin 3 → I := fun _ => ⟨1 / 2, by norm_num, by norm_num⟩

/-- **The center of a site.** -/
noncomputable def centerOf (g : FluidGrid ℝ) (o : ℝ³) (t : g.shape.Sites) : ℝ³ :=
  placeIn g.h o (Lattice.coordinate t) middle

/-- **A smooth flow is one on the grid**: the walls of its region are those of the grid, and its
ports lie half a spacing beyond the edge of the grid, where they hold the pressures `held`. -/
structure Fits (g : FluidGrid ℝ) (o : ℝ³) (flow : SmoothFlow K) (held : g.shape.Face → ℝ) :
    Prop extends g.Meets o K flow.u where
  /-- viscosity acts along every axis -/
  deep : ∀ axis, g.shape.dim axis ≠ 1
  /-- no solid stands beside a face that carries flow -/
  clear : ∀ x, g.carries x → g.isClear x
  /-- the middle lines of a fluid site are in the region -/
  core : ∀ t, g.fluid t → ∀ axis s,
    placeIn g.h o (Lattice.coordinate t) (Function.update middle axis s) ∈ K
  /-- almost all of the face is -/
  face : ∀ x, g.carries x → ∀ᵐ θ, g.onFace o x θ ∈ K
  /-- so is what lies between it and the next -/
  between : ∀ x d y, g.carries x → Shape.step x d = some y → g.carries y →
    ∀ᵐ θ, ∀ s ∈ Icc 0 (g.h d.1), along (g.onFace o x θ) d s ∈ K
  /-- where the grid has a wall hold a face, the velocity is zero within two spacings -/
  wall : ∀ x d, g.carries x → g.holdToward x d ≠ 0 → ∀ᵐ θ, ∃ l ∈ Icc 0 (2 * g.h d.1),
    (∀ s ∈ Icc 0 l, along (g.onFace o x θ) d s ∈ K) ∧ flow.u x.1 (along (g.onFace o x θ) d l) = 0
  /-- the region goes on to a port -/
  port : ∀ x up, g.carries x → Shape.step x (x.1, up) = none →
    ∀ᵐ θ, ∀ s ∈ Icc 0 (g.h x.1 / 2), along (g.onFace o x θ) (x.1, up) s ∈ K
  /-- through which the fluid leaves without a change of its speed -/
  leaves : ∀ x up, g.carries x → Shape.step x (x.1, up) = none →
    ∀ᵐ θ, flow.slope x.1 x.1 (along (g.onFace o x θ) (x.1, up) (g.h x.1 / 2)) = 0
  /-- the pressure held at a port below the grid -/
  held_below : ∀ x, g.carries x → g.shape.lowerSite x.1 x.2 = none →
    flow.p (along (g.onFace o x middle) (x.1, false) (g.h x.1 / 2)) = held x ∧
      ∀ s ∈ Icc 0 (g.h x.1 / 2), along (g.onFace o x middle) (x.1, false) s ∈ K
  /-- and at one above it -/
  held_above : ∀ x, g.carries x → g.shape.upperSite x.1 x.2 = none →
    flow.p (along (g.onFace o x middle) (x.1, true) (g.h x.1 / 2)) = held x ∧
      ∀ s ∈ Icc 0 (g.h x.1 / 2), along (g.onFace o x middle) (x.1, true) s ∈ K

/-- **A flow whose second derivatives change mildly** over a spacing: by at most `ω` near each place
on a face, where `ω` may differ from place to place. The velocity and its slopes are bounded. -/
structure Mild (g : FluidGrid ℝ) (o : ℝ³) (flow : SmoothFlow K)
    (ω : g.shape.Face → (Fin 3 → I) → ℝ) (A₀ A₁ A₂ : ℝ) : Prop where
  /-- the change has a mean -/
  integrable : ∀ x, g.carries x → Integrable (ω x)
  /-- the second derivatives out of a face -/
  curve : ∀ x, g.carries x → ∀ᵐ θ, ∀ d : Direction, ∀ s ∈ Icc 0 (g.h d.1),
    along (g.onFace o x θ) d s ∈ K →
      |flow.curve x.1 d.1 (along (g.onFace o x θ) d s) -
        flow.curve x.1 d.1 (g.onFace o x θ)| ≤ ω x θ
  /-- the gradient of the pressure through the middle of the face -/
  rise : ∀ x, g.carries x → ∀ᵐ θ, ∀ up, ∀ s ∈ Icc 0 (g.h x.1 / 2),
    along (g.onFace o x middle) (x.1, up) s ∈ K →
      |flow.rise x.1 (along (g.onFace o x middle) (x.1, up) s) -
        flow.rise x.1 (g.onFace o x θ)| ≤ ω x θ
  /-- the velocity -/
  u_le : ∀ a, ∀ x ∈ K, |flow.u a x| ≤ A₀
  /-- its slopes -/
  slope_le : ∀ a b, ∀ x ∈ K, |flow.slope a b x| ≤ A₁
  /-- its second derivatives -/
  curve_le : ∀ x, g.carries x → ∀ᵐ θ, ∀ b, |flow.curve x.1 b (g.onFace o x θ)| ≤ A₂ + ω x θ

/-- Two places in one site are no farther apart than its sides together. -/
theorem dist_placeIn_le {h : Fin 3 → ℝ} (h_pos : ∀ axis, 0 < h axis) (o : ℝ³) (i : Fin 3 → ℕ)
    (θ θ' : Fin 3 → I) : dist (placeIn h o i θ) (placeIn h o i θ') ≤ ∑ axis, h axis := by
  have apart (b : Fin 3) : dist (placeIn h o i θ b) (placeIn h o i θ' b) ≤ h b := by
    have near : |(θ b : ℝ) - θ' b| ≤ 1 := by
      rw [abs_le]
      constructor <;> linarith [(θ b).2.1, (θ b).2.2, (θ' b).2.1, (θ' b).2.2]
    rw [Real.dist_eq]
    have same : placeIn h o i θ b - placeIn h o i θ' b = ((θ b : ℝ) - θ' b) * h b := by
      simp only [placeIn, PiLp.add_apply]
      ring
    rw [same, abs_mul, abs_of_pos (h_pos b)]
    exact mul_le_of_le_one_left (h_pos b).le near
  rw [EuclideanSpace.dist_eq]
  refine Real.sqrt_le_iff.mpr ⟨Finset.sum_nonneg fun b _ => (h_pos b).le, ?_⟩
  refine (Finset.sum_le_sum fun b _ => pow_le_pow_left₀ dist_nonneg (apart b) 2).trans ?_
  simp only [Fin.sum_univ_three]
  nlinarith [mul_pos (h_pos 0) (h_pos 1), mul_pos (h_pos 1) (h_pos 2), mul_pos (h_pos 0) (h_pos 2)]

variable {flow : SmoothFlow K} {held : g.shape.Face → ℝ} {η A₀ A₁ A₂ : ℝ}
  {ω : g.shape.Face → (Fin 3 → I) → ℝ}

/-- A place on a face varies continuously with its coordinates. -/
theorem continuous_onFace (x : g.shape.Face) : Continuous (g.onFace o x) :=
  (continuous_placeIn _ _ _).comp (by fun_prop)

/-- **The next face is the same one, a spacing on.** -/
theorem onFace_step {x y : g.shape.Face} {d : Direction} (moved : Shape.step x d = some y) :
    ∃ k, y = ⟨x.1, k⟩ ∧ ∀ θ, g.onFace o ⟨x.1, k⟩ θ = along (g.onFace o x θ) d (g.h d.1) := by
  obtain ⟨k, shifted, rfl⟩ := Option.map_eq_some_iff.mp moved
  refine ⟨k, rfl, fun θ => ?_⟩
  obtain ⟨c, a₀, a₁, a₂⟩ := x
  obtain ⟨axis, up⟩ := d
  ext b
  fin_cases axis <;> simp only [Lattice.shift, Option.map_eq_some_iff] at shifted <;>
    obtain ⟨m, step, rfl⟩ := shifted <;> have step := finShift_eq_some.mp step <;>
    cases up <;> simp only [Bool.false_eq_true, ↓reduceIte] at step <;>
    have step' := congrArg (Nat.cast (R := ℝ)) step <;> push_cast at step' <;>
    fin_cases b <;>
    simp [onFace, placeIn, along, Difference.sign, Lattice.coordinate] <;> grind

/-- What the viscosity and the walls do to a face from one direction, in the momentum operator. -/
noncomputable def pull (g : FluidGrid ℝ) (v : g.shape.Face → ℝ) (x : g.shape.Face)
    (d : Direction) : ℝ :=
  (Shape.step x d).elim 0 (fun y => if g.carries y then (v y - v x) / g.h d.1 ^ 2 else 0) -
    g.holdToward x d / g.h d.1 ^ 2 * v x

/-- The momentum operator at a face, by direction. -/
theorem A_mulVec_eq (deep : ∀ axis, g.shape.dim axis ≠ 1) (v : g.shape.Face → ℝ)
    {x : g.shape.Face} (carries : g.carries x) :
    (g.A drag *ᵥ v) x = drag x * v x - ∑ d, pull g v x d := by
  have viscous : ∑ y, g.w x y * (v x - v y) = -∑ d : Direction, (Shape.step x d).elim 0
      fun y => if g.carries y then (v y - v x) / g.h d.1 ^ 2 else 0 := by
    unfold w
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun d _ => ?_
    cases moved : Shape.step x d with
    | none => simp
    | some y =>
      rw [Finset.sum_eq_single y (fun z _ other => by simp [other.symm]) (by simp)]
      by_cases carries' : g.carries y
      · simp only [ne_eq, deep d.1, not_false_eq_true, carries, carries', and_self, ↓reduceIte,
          Option.elim_some]
        ring
      · simp [carries']
  rw [A, add_mulVec, add_mulVec, Pi.add_apply, Pi.add_apply, WeightedGraph.laplacian_mulVec,
    mulVec_diagonal, mulVec_diagonal, viscous, hold, dragOn, ite_eq_left carries,
    ite_eq_left carries]
  simp only [pull, Finset.sum_sub_distrib, Finset.sum_mul]
  ring

/-- A field of the region that is bounded there has a mean over a face. -/
private theorem integrable_onFace (fits : g.Fits o flow held) {x : g.shape.Face}
    (carries : g.carries x) {f : ℝ³ → ℝ} (continuous : ContinuousOn f K) {B : ℝ}
    (le : ∀ x ∈ K, |f x| ≤ B) : Integrable fun θ => f (g.onFace o x θ) :=
  Cube.integrable_of_le flow.measurable continuous (continuous_onFace x) (fits.face x carries) le

/-- So have the second derivatives. -/
private theorem integrable_curve (fits : g.Fits o flow held) (mild : g.Mild o flow ω A₀ A₁ A₂)
    {x : g.shape.Face} (carries : g.carries x) (b : Fin 3) :
    Integrable fun θ => flow.curve x.1 b (g.onFace o x θ) :=
  ((integrable_const A₂).add (mild.integrable x carries)).mono'
    (Cube.aestronglyMeasurable flow.measurable (flow.continuous_curve x.1 b) (continuous_onFace x)
      (fits.face x carries)) ((mild.curve_le x carries).mono fun _ le => le b)

/-- **The pull from one direction** on the means of a smooth flow, against its derivatives. -/
private theorem abs_pull_sub_le (fits : g.Fits o flow held) (mild : g.Mild o flow ω A₀ A₁ A₂)
    (h_pos : ∀ axis, 0 < g.h axis) (h_le : ∀ axis, g.h axis ≤ 1) (A₁_nonneg : 0 ≤ A₁)
    (A₂_nonneg : 0 ≤ A₂) {x : g.shape.Face} (carries : g.carries x) (d : Direction) :
    |pull g (g.faceMean o flow.u) x d - ∫ θ, (Difference.sign d *
        flow.slope x.1 d.1 (g.onFace o x θ) / g.h d.1 + flow.curve x.1 d.1 (g.onFace o x θ) / 2)| ≤
      (∫ θ, ω x θ) + g.holdToward x d / g.h d.1 ^ 2 * ((3 * A₁ + A₂) * g.h d.1) := by
  have spacing := h_pos d.1
  have sign_sq : Difference.sign d * Difference.sign d = 1 := by
    rcases d with ⟨axis, up | up⟩ <;> simp [Difference.sign]
  have sign_abs : |Difference.sign d| = 1 := by
    rcases d with ⟨axis, up | up⟩ <;> simp [Difference.sign]
  have mean : g.faceMean o flow.u x = ∫ θ, flow.u x.1 (g.onFace o x θ) := by
    rw [faceMean, ite_eq_left carries]
  have integrable_u := integrable_onFace fits carries (flow.continuous_u x.1) (mild.u_le x.1)
  have integrable_slope := integrable_onFace fits carries (flow.continuous_slope x.1 d.1)
    (mild.slope_le x.1 d.1)
  have integrable_target : Integrable fun θ => Difference.sign d *
      flow.slope x.1 d.1 (g.onFace o x θ) / g.h d.1 + flow.curve x.1 d.1 (g.onFace o x θ) / 2 :=
    ((integrable_slope.const_mul _).div_const _).add
      ((integrable_curve fits mild carries d.1).div_const _)
  -- the flow along the line out of each place on the face
  have first {l : ℝ} {θ : Fin 3 → I} (inside : ∀ s ∈ Icc 0 l, along (g.onFace o x θ) d s ∈ K) :=
    (flow.hasSlope x.1 d.1).hasDerivWithinAt inside
  have second {l : ℝ} {θ : Fin 3 → I} (inside : ∀ s ∈ Icc 0 l, along (g.onFace o x θ) d s ∈ K)
      (s : ℝ) (s_mem : s ∈ Icc 0 l) : HasDerivWithinAt
        (fun s => Difference.sign d * flow.slope x.1 d.1 (along (g.onFace o x θ) d s))
        (flow.curve x.1 d.1 (along (g.onFace o x θ) d s)) (Icc 0 l) s := by
    have := ((flow.hasCurve x.1 d.1).hasDerivWithinAt inside s s_mem).const_mul (Difference.sign d)
    rwa [← mul_assoc, sign_sq, one_mul] at this
  by_cases walled : g.holdToward x d = 0
  · simp only [pull, walled, zero_div, zero_mul, sub_zero, add_zero]
    cases moved : Shape.step x d with
    | some y =>
      have carries' : g.carries y := by
        by_contra idle
        have : g.holdToward x d ≠ 0 := by
          unfold holdToward
          simp only [fits.deep d.1, moved, idle, ↓reduceIte]
          split_ifs <;> norm_num
        exact this walled
      obtain ⟨k, rfl, next⟩ := onFace_step (o := o) moved
      simp only [Option.elim_some, carries', ↓reduceIte]
      have mean' : g.faceMean o flow.u ⟨x.1, k⟩ =
          ∫ θ, flow.u x.1 (along (g.onFace o x θ) d (g.h d.1)) := by
        rw [faceMean, ite_eq_left carries']
        simp only [next]
      have integrable_next : Integrable
          fun θ => flow.u x.1 (along (g.onFace o x θ) d (g.h d.1)) := by
        have := integrable_onFace fits carries' (flow.continuous_u x.1) (mild.u_le x.1)
        simpa only [next] using this
      have integrable_quotient : Integrable fun θ => (flow.u x.1 (along (g.onFace o x θ) d
          (g.h d.1)) - flow.u x.1 (g.onFace o x θ)) / g.h d.1 ^ 2 :=
        (integrable_next.sub integrable_u).div_const _
      rw [mean, mean', ← integral_sub integrable_next integrable_u, ← integral_div,
        ← integral_sub integrable_quotient integrable_target]
      refine Cube.abs_integral_le_integral (mild.integrable x carries) ?_
      filter_upwards [fits.between x d _ carries moved carries', mild.curve x carries]
        with θ inside steady
      have near := Difference.abs_diffusion_sub_le (ω := ω x θ) spacing (first inside)
        (second inside) fun s s_mem => by
          rw [along_zero]
          exact steady d s s_mem (inside s s_mem)
      simpa only [along_zero] using near
    | none =>
      have own : d.1 = x.1 := by
        by_contra across
        have : g.holdToward x d ≠ 0 := by
          unfold holdToward
          simp [fits.deep d.1, moved, across]
        exact this walled
      obtain ⟨axis, up⟩ := d
      obtain rfl : axis = x.1 := own
      simp only [Option.elim_none, zero_sub, abs_neg]
      refine Cube.abs_integral_le_integral (mild.integrable x carries) ?_
      filter_upwards [fits.port x up carries moved, fits.leaves x up carries moved,
        mild.curve x carries] with θ inside leaves steady
      have near := Difference.abs_wall_sub_le (ω := ω x θ) spacing (second inside)
        (fun s s_mem => by
          rw [along_zero]
          exact steady (x.1, up) s ⟨s_mem.1, s_mem.2.trans (half_le_self spacing.le)⟩
            (inside s s_mem)) (by rw [leaves, mul_zero])
      simpa only [along_zero, zero_sub, abs_neg] using near
  · -- beside a wall everything is small beside its hold
    have toward : 1 ≤ g.holdToward x d := by
      revert walled
      unfold holdToward
      cases Shape.step x d <;> dsimp only <;> split_ifs <;> intro walled <;>
        first | exact absurd rfl walled | norm_num
    have nothing : (Shape.step x d).elim 0
        (fun y => if g.carries y then (g.faceMean o flow.u y - g.faceMean o flow.u x) /
          g.h d.1 ^ 2 else 0) = 0 := by
      cases moved : Shape.step x d with
      | none => rfl
      | some y =>
        have idle : ¬g.carries y := fun carries' => by
          unfold holdToward at walled
          simp [moved, carries'] at walled
        simp [idle]
    have slow : |g.faceMean o flow.u x| ≤ A₁ * (2 * g.h d.1) := by
      rw [mean]
      refine Cube.abs_integral_le ?_
      filter_upwards [fits.wall x d carries walled] with θ ⟨l, l_mem, inside, still⟩
      have bound := (convex_Icc 0 l).norm_image_sub_le_of_norm_hasDerivWithin_le (first inside)
        (C := A₁) (fun s s_mem => by
          rw [Real.norm_eq_abs, abs_mul, sign_abs, one_mul]
          exact mild.slope_le _ _ _ (inside s s_mem))
        (right_mem_Icc.mpr l_mem.1) (left_mem_Icc.mpr l_mem.1)
      rw [still, along_zero, sub_zero, Real.norm_eq_abs, zero_sub, norm_neg, Real.norm_eq_abs,
        abs_of_nonneg l_mem.1] at bound
      exact bound.trans (mul_le_mul_of_nonneg_left l_mem.2 A₁_nonneg)
    have target : |∫ θ, (Difference.sign d * flow.slope x.1 d.1 (g.onFace o x θ) / g.h d.1 +
        flow.curve x.1 d.1 (g.onFace o x θ) / 2)| ≤ A₁ / g.h d.1 + A₂ + ∫ θ, ω x θ := by
      have total : ∫ θ, (A₁ / g.h d.1 + A₂ + ω x θ) = A₁ / g.h d.1 + A₂ + ∫ θ, ω x θ := by
        rw [integral_add (integrable_const _) (mild.integrable x carries)]
        simp
      rw [← total]
      refine Cube.abs_integral_le_integral
        ((integrable_const _).add (mild.integrable x carries)) ?_
      filter_upwards [fits.face x carries, mild.curve_le x carries] with θ θ_mem curve_le
      have slope := div_le_div_of_nonneg_right (mild.slope_le x.1 d.1 _ θ_mem) spacing.le
      have curve := curve_le d.1
      refine (abs_add_le _ _).trans ?_
      rw [abs_div, abs_mul, sign_abs, one_mul, abs_of_pos spacing, abs_div, abs_two]
      linarith [abs_nonneg (flow.curve x.1 d.1 (g.onFace o x θ))]
    set T := g.holdToward x d / g.h d.1 ^ 2 with T_def
    have T_ge : 1 / g.h d.1 ^ 2 ≤ T := div_le_div_of_nonneg_right toward (sq_nonneg _)
    have T_nonneg : 0 ≤ T := le_trans (by positivity) T_ge
    have held : |T * g.faceMean o flow.u x| ≤ T * (A₁ * (2 * g.h d.1)) := by
      rw [abs_mul, abs_of_nonneg T_nonneg]
      exact mul_le_mul_of_nonneg_left slow T_nonneg
    have rest : A₁ / g.h d.1 + A₂ ≤ T * ((A₁ + A₂) * g.h d.1) := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_right T_ge
        (mul_nonneg (add_nonneg A₁_nonneg A₂_nonneg) spacing.le))
      have same : 1 / g.h d.1 ^ 2 * ((A₁ + A₂) * g.h d.1) = A₁ / g.h d.1 + A₂ / g.h d.1 := by
        field_simp
      rw [same]
      exact add_le_add le_rfl (le_div_self A₂_nonneg spacing (h_le d.1))
    unfold pull
    rw [nothing, zero_sub]
    refine (abs_sub _ _).trans ?_
    rw [abs_neg]
    have split : T * ((3 * A₁ + A₂) * g.h d.1) =
        T * (A₁ * (2 * g.h d.1)) + T * ((A₁ + A₂) * g.h d.1) := by ring
    rw [split]
    linarith

/-- The center of the site below a face is half a spacing below the face. -/
theorem centerOf_lower (h_pos : ∀ axis, 0 < g.h axis) (axis : Fin 3) (t : g.shape.Sites) :
    g.centerOf o t =
      along (g.onFace o ⟨axis, g.shape.upperFace axis t⟩ middle) (axis, false) (g.h axis / 2) ∧
    ∀ s ∈ Icc 0 (g.h axis / 2), ∃ r : I,
      placeIn g.h o (Lattice.coordinate t) (Function.update middle axis r) =
      along (g.onFace o ⟨axis, g.shape.upperFace axis t⟩ middle) (axis, false) s := by
  have spacing := h_pos axis
  rw [onFace_upperFace]
  constructor
  · ext b
    by_cases same : b = axis
    · subst same
      simp [centerOf, placeIn, along, Difference.sign, middle]
      ring
    · simp [centerOf, placeIn, along, Difference.sign, same]
  · intro s s_mem
    have part : 1 - s / g.h axis ∈ I := by
      have low := div_nonneg s_mem.1 spacing.le
      have high : s / g.h axis ≤ 1 := (div_le_one spacing).mpr (by linarith [s_mem.2])
      exact ⟨by linarith, by linarith⟩
    refine ⟨⟨_, part⟩, ?_⟩
    ext b
    by_cases same : b = axis
    · subst same
      simp [placeIn, along, Difference.sign]
      field_simp
      ring
    · simp [placeIn, along, Difference.sign, same]

/-- The center of the site above a face is half a spacing above it. -/
theorem centerOf_upper (h_pos : ∀ axis, 0 < g.h axis) (axis : Fin 3) (t : g.shape.Sites) :
    g.centerOf o t =
      along (g.onFace o ⟨axis, g.shape.lowerFace axis t⟩ middle) (axis, true) (g.h axis / 2) ∧
    ∀ s ∈ Icc 0 (g.h axis / 2), ∃ r : I,
      placeIn g.h o (Lattice.coordinate t) (Function.update middle axis r) =
      along (g.onFace o ⟨axis, g.shape.lowerFace axis t⟩ middle) (axis, true) s := by
  have spacing := h_pos axis
  rw [onFace_lowerFace]
  constructor
  · ext b
    by_cases same : b = axis
    · subst same
      simp [centerOf, placeIn, along, Difference.sign, middle]
      ring
    · simp [centerOf, placeIn, along, Difference.sign, same]
  · intro s s_mem
    have part : s / g.h axis ∈ I :=
      ⟨div_nonneg s_mem.1 spacing.le, (div_le_one spacing).mpr (by linarith [s_mem.2])⟩
    refine ⟨⟨_, part⟩, ?_⟩
    ext b
    by_cases same : b = axis
    · subst same
      simp [placeIn, along, Difference.sign]
      field_simp
      ring
    · simp [placeIn, along, Difference.sign, same]

/-- The pressure below a face, at the center of a site or at a port. -/
private theorem pressure_below (fits : g.Fits o flow held) (h_pos : ∀ axis, 0 < g.h axis)
    {x : g.shape.Face} (carries : g.carries x) :
    (g.shape.lowerSite x.1 x.2).elim (held x) (fun t => flow.p (g.centerOf o t)) =
      flow.p (along (g.onFace o x middle) (x.1, false) (g.h x.1 / 2)) ∧
        ∀ s ∈ Icc 0 (g.h x.1 / 2), along (g.onFace o x middle) (x.1, false) s ∈ K := by
  have clear := fits.clear x carries
  unfold isClear at clear
  rw [Bool.and_eq_true] at clear
  cases below : g.shape.lowerSite x.1 x.2 with
  | none => exact ⟨(fits.held_below x carries below).1.symm, (fits.held_below x carries below).2⟩
  | some t =>
    have fluid : g.fluid t := by simpa [below] using clear.1
    obtain ⟨axis, i⟩ := x
    have here : i = g.shape.upperFace axis t := (Shape.lowerSite_eq_some g.shape).mp below
    subst here
    obtain ⟨center, on_line⟩ := centerOf_lower (o := o) h_pos axis t
    refine ⟨congrArg flow.p center, fun s s_mem => ?_⟩
    obtain ⟨r, place⟩ := on_line s s_mem
    exact place ▸ fits.core t fluid axis r

/-- The pressure above a face. -/
private theorem pressure_above (fits : g.Fits o flow held) (h_pos : ∀ axis, 0 < g.h axis)
    {x : g.shape.Face} (carries : g.carries x) :
    (g.shape.upperSite x.1 x.2).elim (held x) (fun t => flow.p (g.centerOf o t)) =
      flow.p (along (g.onFace o x middle) (x.1, true) (g.h x.1 / 2)) ∧
        ∀ s ∈ Icc 0 (g.h x.1 / 2), along (g.onFace o x middle) (x.1, true) s ∈ K := by
  have clear := fits.clear x carries
  unfold isClear at clear
  rw [Bool.and_eq_true] at clear
  cases above : g.shape.upperSite x.1 x.2 with
  | none => exact ⟨(fits.held_above x carries above).1.symm, (fits.held_above x carries above).2⟩
  | some t =>
    have fluid : g.fluid t := by simpa [above] using clear.2
    obtain ⟨axis, i⟩ := x
    have here : i = g.shape.lowerFace axis t := (Shape.upperSite_eq_some g.shape).mp above
    subst here
    obtain ⟨center, on_line⟩ := centerOf_upper (o := o) h_pos axis t
    refine ⟨congrArg flow.p center, fun s s_mem => ?_⟩
    obtain ⟨r, place⟩ := on_line s s_mem
    exact place ▸ fits.core t fluid axis r

/-- The gradient of the pressure has a mean over a face. -/
private theorem integrable_rise (fits : g.Fits o flow held) (mild : g.Mild o flow ω A₀ A₁ A₂)
    (h_pos : ∀ axis, 0 < g.h axis) {x : g.shape.Face} (carries : g.carries x) :
    Integrable fun θ => flow.rise x.1 (g.onFace o x θ) := by
  have half : 0 ≤ g.h x.1 / 2 := by linarith [h_pos x.1]
  refine ((integrable_const |flow.rise x.1 (g.onFace o x middle)|).add
    (mild.integrable x carries)).mono' (Cube.aestronglyMeasurable flow.measurable
      (flow.continuous_rise x.1) (continuous_onFace x) (fits.face x carries)) ?_
  filter_upwards [mild.rise x carries] with θ steady
  have near := steady true 0 (left_mem_Icc.mpr half)
    ((pressure_above fits h_pos carries).2 0 (left_mem_Icc.mpr half))
  rw [along_zero, abs_sub_comm] at near
  have := abs_sub_abs_le_abs_sub (flow.rise x.1 (g.onFace o x θ))
    (flow.rise x.1 (g.onFace o x middle))
  simp only [Real.norm_eq_abs, Pi.add_apply]
  linarith

/-- **The force on a face** from the exact pressures at the centers of the sites. -/
private theorem abs_force_sub_le (fits : g.Fits o flow held) (mild : g.Mild o flow ω A₀ A₁ A₂)
    (h_pos : ∀ axis, 0 < g.h axis) {pushes : Fin 3 → g.shape.Sites → ℝ} {x : g.shape.Face}
    (carries : g.carries x) (integrable_s : Integrable fun θ => flow.s x.1 (g.onFace o x θ))
    (pushed : ∀ᵐ θ, |g.meanBeside (pushes x.1) x - flow.s x.1 (g.onFace o x θ)| ≤ η) :
    |g.force (fun t => flow.p (g.centerOf o t)) held pushes x -
      ((∫ θ, flow.s x.1 (g.onFace o x θ)) - ∫ θ, flow.rise x.1 (g.onFace o x θ))| ≤
        (∫ θ, ω x θ) + η := by
  have spacing := h_pos x.1
  have half : 0 ≤ g.h x.1 / 2 := by positivity
  set X := g.onFace o x middle with X_def
  have lower := pressure_below fits h_pos carries
  have upper := pressure_above fits h_pos carries
  -- the pressure half a spacing to either side of the face
  have side (up : Bool) (inside : ∀ s ∈ Icc 0 (g.h x.1 / 2), along X (x.1, up) s ∈ K) {a W : ℝ}
      (steady : ∀ s ∈ Icc 0 (g.h x.1 / 2), |flow.rise x.1 (along X (x.1, up) s) - a| ≤ W) :
      |flow.p (along X (x.1, up) (g.h x.1 / 2)) - flow.p X -
        Difference.sign (x.1, up) * a * (g.h x.1 / 2)| ≤ W * (g.h x.1 / 2) := by
    have bound := (convex_Icc 0 (g.h x.1 / 2)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (C := W) (fun s s_mem => Difference.hasDerivWithinAt_sub_line
        (Difference.sign (x.1, up) * a)
        ((flow.hasRise x.1).hasDerivWithinAt (d := (x.1, up)) inside s s_mem)) (fun s s_mem => by
          rw [Real.norm_eq_abs, ← mul_sub, abs_mul]
          have one : |Difference.sign (x.1, up)| = 1 := by cases up <;> simp [Difference.sign]
          rw [one, one_mul]
          exact steady s s_mem) (left_mem_Icc.mpr half) (right_mem_Icc.mpr half)
    simp only [Real.norm_eq_abs, mul_zero, sub_zero, along_zero, abs_of_nonneg half] at bound
    refine le_trans (le_of_eq (congrArg _ ?_)) bound
    ring
  rw [force, ite_eq_left carries, lower.1, upper.1]
  set F := (flow.p (along X (x.1, false) (g.h x.1 / 2)) -
    flow.p (along X (x.1, true) (g.h x.1 / 2))) / g.h x.1 + g.meanBeside (pushes x.1) x with F_def
  have constant : F = ∫ _ : Fin 3 → I, F := by simp
  have integrable_p := integrable_rise fits mild h_pos carries
  have both : Integrable
      fun θ => flow.s x.1 (g.onFace o x θ) - flow.rise x.1 (g.onFace o x θ) :=
    integrable_s.sub integrable_p
  have total : ∫ θ, (ω x θ + η) = (∫ θ, ω x θ) + η := by
    rw [integral_add (mild.integrable x carries) (integrable_const _)]
    simp
  rw [constant, ← integral_sub integrable_s integrable_p,
    ← integral_sub (integrable_const _) both, ← total]
  refine Cube.abs_integral_le_integral ((mild.integrable x carries).add (integrable_const _)) ?_
  filter_upwards [mild.rise x carries, pushed] with θ steady push
  have down := side false lower.2 fun s s_mem => steady false s s_mem (lower.2 s s_mem)
  have up := side true upper.2 fun s s_mem => steady true s s_mem (upper.2 s s_mem)
  have fall : |(flow.p (along X (x.1, false) (g.h x.1 / 2)) -
      flow.p (along X (x.1, true) (g.h x.1 / 2))) / g.h x.1 -
        -flow.rise x.1 (g.onFace o x θ)| ≤ ω x θ := by
    have same : (flow.p (along X (x.1, false) (g.h x.1 / 2)) -
        flow.p (along X (x.1, true) (g.h x.1 / 2))) / g.h x.1 - -flow.rise x.1 (g.onFace o x θ) =
          (flow.p (along X (x.1, false) (g.h x.1 / 2)) - flow.p (along X (x.1, true)
            (g.h x.1 / 2)) + flow.rise x.1 (g.onFace o x θ) * g.h x.1) / g.h x.1 := by
      field_simp
      ring
    rw [same, abs_div, abs_of_pos spacing, div_le_iff₀ spacing]
    simp only [Difference.sign, Bool.false_eq_true, ↓reduceIte, abs_le] at down up ⊢
    constructor <;> linarith [down.1, down.2, up.1, up.2]
  simp only [F_def, abs_le] at fall push ⊢
  constructor <;> linarith [fall.1, fall.2, push.1, push.2]

/-- **The means of a smooth flow almost balance** at every face, but beside the walls. -/
theorem abs_balance_le (fits : g.Fits o flow held) (mild : g.Mild o flow ω A₀ A₁ A₂)
    (h_pos : ∀ axis, 0 < g.h axis) (h_le : ∀ axis, g.h axis ≤ 1) (A₁_nonneg : 0 ≤ A₁)
    (A₂_nonneg : 0 ≤ A₂) (η_nonneg : 0 ≤ η) {pushes : Fin 3 → g.shape.Sites → ℝ}
    {x : g.shape.Face} (carries : g.carries x)
    (dragged : ∀ᵐ θ, |drag x - flow.d (g.onFace o x θ)| ≤ η)
    (pushed : ∀ᵐ θ, |g.meanBeside (pushes x.1) x - flow.s x.1 (g.onFace o x θ)| ≤ η) :
    |g.force (fun t => flow.p (g.centerOf o t)) held pushes x -
      (g.A drag *ᵥ g.faceMean o flow.u) x| ≤ 7 * (∫ θ, ω x θ) + η * (1 + A₀) +
        ∑ d, g.holdToward x d / g.h d.1 ^ 2 * ((3 * A₁ + A₂) * g.h d.1) := by
  have near_integrable {f : ℝ³ → ℝ} (continuous : ContinuousOn f K) {a : ℝ}
      (near : ∀ᵐ θ, |a - f (g.onFace o x θ)| ≤ η) : Integrable fun θ => f (g.onFace o x θ) := by
    refine .of_bound (Cube.aestronglyMeasurable flow.measurable continuous (continuous_onFace x)
      (fits.face x carries)) (|a| + η) (near.mono fun θ close => ?_)
    rw [abs_sub_comm] at close
    have := abs_sub_abs_le_abs_sub (f (g.onFace o x θ)) a
    rw [Real.norm_eq_abs]
    linarith
  have integrable_s := near_integrable (flow.continuous_s x.1) pushed
  have integrable_u := integrable_onFace fits carries (flow.continuous_u x.1) (mild.u_le x.1)
  have integrable_curves : Integrable fun θ => ∑ b, flow.curve x.1 b (g.onFace o x θ) :=
    integrable_finsetSum _ fun b _ => integrable_curve fits mild carries b
  have integrable_p := integrable_rise fits mild h_pos carries
  have integrable_drag : Integrable
      fun θ => flow.d (g.onFace o x θ) * flow.u x.1 (g.onFace o x θ) :=
    integrable_u.bdd_mul (c := |drag x| + η) (near_integrable flow.continuous_d
      dragged).aestronglyMeasurable (dragged.mono fun θ close => by
        rw [abs_sub_comm] at close
        have := abs_sub_abs_le_abs_sub (flow.d (g.onFace o x θ)) (drag x)
        rw [Real.norm_eq_abs]
        linarith)
  have forced := abs_force_sub_le fits mild h_pos carries integrable_s pushed
  have pulls := (Finset.abs_sum_le_sum_abs _ Finset.univ).trans (Finset.sum_le_sum
    fun d (_ : d ∈ (Finset.univ : Finset Direction)) =>
      abs_pull_sub_le fits mild h_pos h_le A₁_nonneg A₂_nonneg carries d)
  have six : ((Fintype.card Direction : ℕ) : ℝ) = 6 := by
    simp [Direction, Fintype.card_prod]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, six] at pulls
  -- the slopes cancel, and the second derivatives add up
  have added : ∑ d : Direction, ∫ θ, (Difference.sign d *
      flow.slope x.1 d.1 (g.onFace o x θ) / g.h d.1 + flow.curve x.1 d.1 (g.onFace o x θ) / 2) =
        ∫ θ, ∑ b, flow.curve x.1 b (g.onFace o x θ) := by
    rw [← integral_finsetSum _ fun d _ => (((integrable_onFace fits carries
      (flow.continuous_slope x.1 d.1) (mild.slope_le x.1 d.1)).const_mul _).div_const _).add
        ((integrable_curve fits mild carries d.1).div_const _)]
    refine integral_congr_ae (.of_forall fun θ => ?_)
    simp only
    rw [Finset.sum_add_distrib, Finset.sum_congr rfl fun d _ => mul_div_assoc
      (Difference.sign d) _ _, Difference.sum_sign_mul fun b =>
        flow.slope x.1 b (g.onFace o x θ) / g.h b, zero_add, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [Fintype.sum_bool]
    ring
  rw [added] at pulls
  have slowed : |drag x * g.faceMean o flow.u x -
      ∫ θ, flow.d (g.onFace o x θ) * flow.u x.1 (g.onFace o x θ)| ≤ η * A₀ := by
    rw [faceMean, ite_eq_left carries, ← integral_const_mul,
      ← integral_sub (integrable_u.const_mul _) integrable_drag]
    refine Cube.abs_integral_le ?_
    filter_upwards [fits.face x carries, dragged] with θ θ_mem close
    rw [← sub_mul, abs_mul]
    exact mul_le_mul close (mild.u_le _ _ θ_mem) (abs_nonneg _) η_nonneg
  have law : (∫ θ, ∑ b, flow.curve x.1 b (g.onFace o x θ)) -
      (∫ θ, flow.d (g.onFace o x θ) * flow.u x.1 (g.onFace o x θ)) -
        (∫ θ, flow.rise x.1 (g.onFace o x θ)) + ∫ θ, flow.s x.1 (g.onFace o x θ) = 0 := by
    have one : Integrable fun θ => ∑ b, flow.curve x.1 b (g.onFace o x θ) -
        flow.d (g.onFace o x θ) * flow.u x.1 (g.onFace o x θ) :=
      integrable_curves.sub integrable_drag
    have two : Integrable fun θ => ∑ b, flow.curve x.1 b (g.onFace o x θ) -
        flow.d (g.onFace o x θ) * flow.u x.1 (g.onFace o x θ) - flow.rise x.1 (g.onFace o x θ) :=
      one.sub integrable_p
    rw [← integral_sub integrable_curves integrable_drag, ← integral_sub one integrable_p,
      ← integral_add two integrable_s]
    exact integral_eq_zero_of_ae ((fits.face x carries).mono fun _ θ_mem =>
      flow.momentum _ θ_mem x.1)
  rw [A_mulVec_eq fits.deep _ carries]
  simp only [abs_le] at forced pulls slowed ⊢
  constructor <;> linarith [forced.1, forced.2, pulls.1, pulls.2, slowed.1, slowed.2]

/-! ### The error of a solve -/

/-- **The conditions on a solve** on a grid: `d` bounds the spacing, `e` every error that the solve
takes from elsewhere, `H` the length of a sheltered axis, and `V` the volume of the faces. -/
structure IsSolve (g : FluidGrid ℝ) (o : ℝ³) (flow : SmoothFlow K) (drag held : g.shape.Face → ℝ)
    (pushes : Fin 3 → g.shape.Sites → ℝ) (H V d e : ℝ) (U : g.shape.Face → ℝ)
    (P : g.shape.Sites → ℝ) : Prop where
  /-- every spacing is positive -/
  h_pos : ∀ axis, 0 < g.h axis
  /-- the grid is fine -/
  h_le : ∑ axis, g.h axis ≤ d
  /-- the flow is one on the grid -/
  fits : g.Fits o flow held
  /-- there are walls at both ends of some axis -/
  sheltered : ∃ axis, g.IsSheltered axis ∧ (g.shape.dim axis + 1) * g.h axis ≤ H
  /-- the faces that carry flow fill a bounded volume -/
  volume_le : (∏ axis, g.h axis) * (∑ x, if g.carries x then 1 else 0) ≤ V
  /-- those beside walls fill a thin layer -/
  layer_le : (∏ axis, g.h axis) *
    ∑ x, (if g.carries x then ∑ e, g.holdToward x e else 0) ≤ d
  /-- drag slows the fluid -/
  drag_nonneg : ∀ x, 0 ≤ drag x
  /-- the drag is that of the flow -/
  dragged : ∀ x, g.carries x → ∀ᵐ θ, |drag x - flow.d (g.onFace o x θ)| ≤ e
  /-- so is the force -/
  pushed : ∀ x, g.carries x → ∀ᵐ θ,
    |g.meanBeside (pushes x.1) x - flow.s x.1 (g.onFace o x θ)| ≤ e
  /-- the solve finds no flow where the grid carries none -/
  idle : ∀ x, g.carries x = false → U x = 0
  /-- the forces balance but for a small residual -/
  balance : ∀ x, g.carries x →
    |(g.A drag *ᵥ U + g.G *ᵥ P) x - g.force 0 held pushes x| ≤ e
  /-- the fluid is not compressed -/
  no_divergence : g.D *ᵥ U = 0

/-- **How much the second derivatives change over a spacing**, in the mean square over the faces. -/
noncomputable def roughness (g : FluidGrid ℝ) (ω : g.shape.Face → (Fin 3 → I) → ℝ) : ℝ :=
  (∏ axis, g.h axis) * ∑ x, if g.carries x then (∫ θ, ω x θ) ^ 2 else 0

/-- **The error of a solve**, in the integral of its square. -/
theorem sum_sq_sub_le {pushes : Fin 3 → g.shape.Sites → ℝ} {H V d e : ℝ} {U : g.shape.Face → ℝ}
    {P : g.shape.Sites → ℝ} (H_pos : 0 < H) (d_le : d ≤ 1) (e_nonneg : 0 ≤ e)
    (solve : g.IsSolve o flow drag held pushes H V d e U P)
    (mild : g.Mild o flow ω A₀ A₁ A₂) (A₁_nonneg : 0 ≤ A₁) (A₂_nonneg : 0 ≤ A₂) :
    (∏ axis, g.h axis) * ∑ x, (U x - g.faceMean o flow.u x) ^ 2 ≤
      2 * H ^ 2 * (H ^ 2 * (98 * g.roughness ω + 2 * (e * (2 + A₀)) ^ 2 * V) +
        (3 * A₁ + A₂) ^ 2 * d) := by
  obtain ⟨axis, sheltered, height⟩ := solve.sheltered
  have h_le (a : Fin 3) : g.h a ≤ 1 := (Finset.single_le_sum (fun a _ => (solve.h_pos a).le)
    (Finset.mem_univ a)).trans (solve.h_le.trans d_le)
  set v := g.faceMean o flow.u with v_def
  let p (t : g.shape.Sites) : ℝ := flow.p (g.centerOf o t)
  let W (x : g.shape.Face) : ℝ := ∫ θ, ω x θ
  have v_idle (x : g.shape.Face) (idle : g.carries x = false) : v x = 0 := by
    simp [v_def, faceMean, idle]
  have still : g.D *ᵥ v = 0 := D_mulVec_faceMean flow.measurable solve.h_pos solve.fits.toMeets
    (fun a => flow.hasSlope a a) flow.continuous_u (fun a => flow.continuous_slope a a)
    mild.u_le (fun a => mild.slope_le a a) flow.incompressible
  have bound := sum_sq_le_of_force (e := U - v) (q := P - p)
    (τ := g.A drag *ᵥ (U - v) + g.G *ᵥ (P - p)) (ε := fun x => 7 * W x + e * (2 + A₀))
    (C := 3 * A₁ + A₂) sheltered solve.h_pos solve.drag_nonneg
    (fun x idle => by simp [solve.idle x idle, v_idle x idle])
    (by rw [mulVec_sub, solve.no_divergence, still, sub_zero]) rfl H_pos height fun x carries => by
      have near := abs_balance_le solve.fits mild solve.h_pos h_le A₁_nonneg A₂_nonneg e_nonneg
        carries (solve.dragged x carries) (solve.pushed x carries)
      have residual := solve.balance x carries
      have known := force_eq g p held pushes carries (solve.fits.clear x carries)
      have split : (g.A drag *ᵥ (U - v) + g.G *ᵥ (P - p)) x =
          ((g.A drag *ᵥ U + g.G *ᵥ P) x - g.force 0 held pushes x) +
            (g.force p held pushes x - (g.A drag *ᵥ v) x) := by
        rw [known, mulVec_sub, mulVec_sub]
        simp only [Pi.add_apply, Pi.sub_apply]
        ring
      rw [split]
      refine (abs_add_le _ _).trans ((add_le_add residual near).trans (le_of_eq ?_))
      ring
  have volume_nonneg : 0 ≤ ∏ axis, g.h axis :=
    Finset.prod_nonneg fun a _ => (solve.h_pos a).le
  have squares : ∑ x, (if g.carries x then (7 * W x + e * (2 + A₀)) ^ 2 else 0) ≤
      98 * (∑ x, if g.carries x then W x ^ 2 else 0) +
        2 * (e * (2 + A₀)) ^ 2 * ∑ x : g.shape.Face, if g.carries x then 1 else 0 := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun x _ => ?_
    split_ifs
    · nlinarith [sq_nonneg (7 * W x - e * (2 + A₀))]
    · simp
  have inner : (∏ axis, g.h axis) *
      ∑ x, (if g.carries x then (7 * W x + e * (2 + A₀)) ^ 2 else 0) ≤
        98 * g.roughness ω + 2 * (e * (2 + A₀)) ^ 2 * V := by
    refine (mul_le_mul_of_nonneg_left squares volume_nonneg).trans ?_
    have volume := mul_le_mul_of_nonneg_left solve.volume_le
      (by positivity : 0 ≤ 2 * (e * (2 + A₀)) ^ 2)
    unfold roughness
    linarith
  have layer := mul_le_mul_of_nonneg_left solve.layer_le (sq_nonneg (3 * A₁ + A₂))
  have outer := mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left inner
    (sq_nonneg H)) layer) (by positivity : 0 ≤ 2 * H ^ 2)
  refine (mul_le_mul_of_nonneg_left bound volume_nonneg).trans (le_trans (le_of_eq ?_) outer)
  ring

/-- **The solver converges to a smooth flow** whose second derivatives change mildly. For every `ε`
there is a `d` such that the velocities of any solve on any grid, with a spacing and a roughness of
at most `d`, are near the means of the flow over the faces. The integral of the square of the error
is at most `ε`, and what the errors `e` of the drag, the force, and the solve add, in proportion to
`e²`. -/
theorem converges_of_mild {H V ε A₀ A₁ A₂ : ℝ} (H_pos : 0 < H) (ε_pos : 0 < ε) (A₁_nonneg : 0 ≤ A₁)
    (A₂_nonneg : 0 ≤ A₂) :
    ∃ d > 0, ∀ {K : Set ℝ³} {flow : SmoothFlow K} {g : FluidGrid ℝ} {o : ℝ³} {e : ℝ}
      {drag held : g.shape.Face → ℝ} {pushes : Fin 3 → g.shape.Sites → ℝ} {U : g.shape.Face → ℝ}
      {P : g.shape.Sites → ℝ} {ω : g.shape.Face → (Fin 3 → I) → ℝ}, 0 ≤ e →
        g.IsSolve o flow drag held pushes H V d e U P → g.Mild o flow ω A₀ A₁ A₂ →
          g.roughness ω ≤ d → (∏ axis, g.h axis) * ∑ x, (U x - g.faceMean o flow.u x) ^ 2 ≤
            ε + 4 * H ^ 4 * (2 + A₀) ^ 2 * V * e ^ 2 := by
  let M : ℝ := 2 * H ^ 2 * (H ^ 2 * 98 + (3 * A₁ + A₂) ^ 2) + 1
  have M_pos : 0 < M := by positivity
  let d : ℝ := min 1 (ε / M)
  have d_pos : 0 < d := by positivity
  refine ⟨d, d_pos, fun {K flow g o e drag held pushes U P ω} e_nonneg solve mild rough => ?_⟩
  refine (sum_sq_sub_le H_pos (min_le_left _ _) e_nonneg solve mild A₁_nonneg A₂_nonneg).trans ?_
  have small : M * d ≤ ε := (mul_le_mul_of_nonneg_left (min_le_right _ _) M_pos.le).trans_eq
    (mul_div_cancel₀ _ M_pos.ne')
  calc _ ≤ 2 * H ^ 2 * (H ^ 2 * (98 * d + 2 * (e * (2 + A₀)) ^ 2 * V) +
        (3 * A₁ + A₂) ^ 2 * d) := by gcongr
    _ = M * d - d + 4 * H ^ 4 * (2 + A₀) ^ 2 * V * e ^ 2 := by
      simp only [M]
      ring
    _ ≤ _ := by linarith

end FluidGrid

/-- **A smooth flow that changes without jumps** from the time zero to `T`, as it does while the
cells that hold it back move. -/
structure SmoothFlow.IsContinuous {K : Set ℝ³} (flow : ℝ → SmoothFlow K) (T : ℝ) : Prop where
  /-- the velocity -/
  u : ∀ a, ContinuousOn (fun p : ℝ × ℝ³ => (flow p.1).u a p.2) (Icc 0 T ×ˢ K)
  /-- its slopes -/
  slope : ∀ a b, ContinuousOn (fun p : ℝ × ℝ³ => (flow p.1).slope a b p.2) (Icc 0 T ×ˢ K)
  /-- its second derivatives -/
  curve : ∀ a b, ContinuousOn (fun p : ℝ × ℝ³ => (flow p.1).curve a b p.2) (Icc 0 T ×ˢ K)
  /-- the gradient of the pressure -/
  rise : ∀ a, ContinuousOn (fun p : ℝ × ℝ³ => (flow p.1).rise a p.2) (Icc 0 T ×ˢ K)

namespace FluidGrid

/-- **The solver converges to a flow that is smooth on a compact region**, at all times alike: one
`d` serves for the flow at any time from zero to `T`. The errors `e` of the drag, the force, and the
solve add to the integral of the square of the error by at most `F e²`. -/
theorem converges {K : Set ℝ³} {flow : ℝ → SmoothFlow K} {T : ℝ}
    (continuous : SmoothFlow.IsContinuous flow T) (compact : IsCompact K) {H V : ℝ}
    (H_pos : 0 < H) (V_nonneg : 0 ≤ V) :
    ∃ F ≥ 0, ∀ ε > 0, ∃ d > 0, ∀ t ∈ Icc 0 T, ∀ {g : FluidGrid ℝ} {o : ℝ³} {e : ℝ}
      {drag held : g.shape.Face → ℝ} {pushes : Fin 3 → g.shape.Sites → ℝ}
      {U : g.shape.Face → ℝ} {P : g.shape.Sites → ℝ}, 0 ≤ e →
        g.IsSolve o (flow t) drag held pushes H V d e U P →
          (∏ axis, g.h axis) * ∑ x, (U x - g.faceMean o (flow t).u x) ^ 2 ≤ ε + F * e ^ 2 := by
  have whole : IsCompact (Icc 0 T ×ˢ K) := isCompact_Icc.prod compact
  obtain ⟨B₀, B₀_nonneg, u_le⟩ := exists_forall_abs_le whole continuous.u
  obtain ⟨B₁, B₁_nonneg, slope_le⟩ := exists_forall_abs_le whole
    (f := fun (k : Fin 3 × Fin 3) p => (flow p.1).slope k.1 k.2 p.2)
    fun k => continuous.slope k.1 k.2
  obtain ⟨B₂, B₂_nonneg, curve_le⟩ := exists_forall_abs_le whole
    (f := fun (k : Fin 3 × Fin 3) p => (flow p.1).curve k.1 k.2 p.2)
    fun k => continuous.curve k.1 k.2
  refine ⟨4 * H ^ 4 * (2 + B₀) ^ 2 * V, by positivity, fun ε ε_pos => ?_⟩
  obtain ⟨d₀, d₀_pos, close⟩ :=
    converges_of_mild (A₀ := B₀) H_pos ε_pos B₁_nonneg B₂_nonneg
  -- over a short enough distance everything changes by at most `ρ`
  let ρ : ℝ := min 1 (d₀ / (V + 1))
  have ρ_pos : 0 < ρ := by positivity
  have ρ_small : ρ ^ 2 * V ≤ d₀ := by
    have most : (V + 1) * ρ ≤ (V + 1) * (d₀ / (V + 1)) :=
      mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
    rw [mul_div_cancel₀ _ (by positivity : V + 1 ≠ 0)] at most
    have square : ρ ^ 2 ≤ ρ := by nlinarith [min_le_left 1 (d₀ / (V + 1))]
    nlinarith
  obtain ⟨d₁, d₁_pos, curve_near⟩ := exists_forall_abs_sub_le whole
    (f := fun (k : Fin 3 × Fin 3) p => (flow p.1).curve k.1 k.2 p.2)
    (fun k => continuous.curve k.1 k.2) ρ_pos
  obtain ⟨d₂, d₂_pos, rise_near⟩ := exists_forall_abs_sub_le whole continuous.rise ρ_pos
  let d : ℝ := min d₀ (min d₁ (d₂ / 2))
  have d_le₀ : d ≤ d₀ := min_le_left _ _
  have d_le₁ : d ≤ d₁ := (min_le_right _ _).trans (min_le_left _ _)
  have d_le₂ : d ≤ d₂ / 2 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨d, by positivity, fun t t_mem {g o e drag held pushes U P} e_nonneg solve => ?_⟩
  have h_le (a : Fin 3) : g.h a ≤ d := (Finset.single_le_sum (fun a _ => (solve.h_pos a).le)
    (Finset.mem_univ a)).trans solve.h_le
  have volume_nonneg : 0 ≤ ∏ axis, g.h axis :=
    Finset.prod_nonneg fun a _ => (solve.h_pos a).le
  refine close (ω := fun _ _ => ρ) e_nonneg { solve with
      h_le := solve.h_le.trans d_le₀
      layer_le := solve.layer_le.trans d_le₀ }
    { integrable := fun _ _ => integrable_const _
      curve := fun x carries => (solve.fits.face x carries).mono fun θ θ_mem e s s_mem inside =>
        curve_near (x.1, e.1) (t, along (g.onFace o x θ) e s) ⟨t_mem, inside⟩ (t, g.onFace o x θ)
          ⟨t_mem, θ_mem⟩ (by
          refine dist_prod_same_left.trans_le ?_
          rw [dist_along, abs_of_nonneg s_mem.1]
          exact s_mem.2.trans ((h_le e.1).trans d_le₁))
      rise := fun x carries => (solve.fits.face x carries).mono fun θ θ_mem up s s_mem inside =>
        rise_near x.1 (t, along (g.onFace o x middle) (x.1, up) s) ⟨t_mem, inside⟩
          (t, g.onFace o x θ) ⟨t_mem, θ_mem⟩ (by
          refine dist_prod_same_left.trans_le ?_
          refine (dist_triangle _ (g.onFace o x middle) _).trans ?_
          rw [dist_along, abs_of_nonneg s_mem.1]
          have apart : dist (g.onFace o x middle) (g.onFace o x θ) ≤ ∑ axis, g.h axis :=
            dist_placeIn_le solve.h_pos o _ _ _
          linarith [s_mem.2, h_le x.1, solve.h_pos x.1, solve.h_le])
      u_le := fun a y y_mem => u_le a (t, y) ⟨t_mem, y_mem⟩
      slope_le := fun a b y y_mem => slope_le (a, b) (t, y) ⟨t_mem, y_mem⟩
      curve_le := fun x carries => (solve.fits.face x carries).mono fun _ θ_mem b =>
        (curve_le (x.1, b) (t, _) ⟨t_mem, θ_mem⟩).trans (le_add_of_nonneg_right ρ_pos.le) } ?_
  -- a change of `ρ` everywhere is small in the mean square
  unfold roughness
  have constant (x : g.shape.Face) : (if g.carries x then (∫ _ : Fin 3 → I, ρ) ^ 2 else 0) =
      ρ ^ 2 * if g.carries x then 1 else 0 := by
    split_ifs <;> simp
  simp only [constant, ← Finset.mul_sum]
  have scaled := mul_le_mul_of_nonneg_left solve.volume_le (sq_nonneg ρ)
  linarith

end FluidGrid

end MicroSimulator
