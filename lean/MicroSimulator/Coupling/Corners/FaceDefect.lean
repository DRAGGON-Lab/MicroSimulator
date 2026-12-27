module

public import MicroSimulator.Coupling.Exchange.SideVelocity /- sideVelocity -/
public import MicroSimulator.Flow.Resolved.Corners /- IsLaidOver -/
public import MicroSimulator.Flow.Resolved.SiteMean /- siteMean -/
public import MicroSimulator.Transport.Scheme.Laid /- sideRate -/

/-!
# What the scheme makes of smooth fields at a side

Let `φ` be a smooth field, `ψ` a smooth velocity, and `Q` a smooth flux that vanishes near the
walls. The scheme takes the means of `φ` over the sites and the velocities `U` of a solve, and lets
an amount pass through each side. The flux `Q` brings another amount through it. The two differ by
little if `Q` is what `φ` carries and spreads, `φ ψ - D ∇φ`, and `U` is near the means of `ψ` over
the faces. How little is a sum over the faces, `sum_sideDefect_sq_le`, by the integral of
`‖D ∇φ - φ ψ + Q‖²` over the device, the squares of the errors of `U`, and what the fields change
over a site.

Near a port `φ` stands at the level of the port, so that nothing diffuses there. It does no harm
that the scheme takes the port to be a whole spacing away from the site.
-/

@[expose] public section

open MeasureTheory Set
open MicroSimulator.Lattice (Direction)
open scoped Gradient RealInnerProductSpace

namespace MicroSimulator.FluidGrid

variable {σ : Type*} {device : Device σ} {axis : σ → Fin 3} {g : FluidGrid ℝ} {o : ℝ³}

/-- **What lies behind the sides of the fluid sites** is what the device has there. -/
structure Backs (g : FluidGrid ℝ) (o : ℝ³) (device : Device σ)
    (behind : g.FluidSite → Direction → Behind g.FluidSite σ) : Prop where
  /-- a site behind a side is one spacing away -/
  step : ∀ i j d, behind i d = .site j → ∀ θ, placeIn g.h o (Lattice.coordinate j.1) θ =
    along (placeIn g.h o (Lattice.coordinate i.1) θ) d (g.h d.1)
  /-- the two sites meet at one face -/
  meet : ∀ i j d, behind i d = .site j → g.sideFace j (d.1, !d.2) = g.sideFace i d
  /-- a side at a port lies in it -/
  port : ∀ i d p, behind i d = .port p → ∀ θ, g.onFace o (g.sideFace i d) θ ∈ device.port p
  /-- a side carries flow but at a wall -/
  carries : ∀ i d, g.carries (g.sideFace i d) = false ↔ behind i d = .wall

/-- **What smooth fields leave of a balance**: `D ∇φ - φ ψ + Q`. -/
noncomputable def mismatch (𝒟 φ : ℝ³ → ℝ) (ψ Q : ℝ³ → ℝ³) (x : ℝ³) : ℝ³ :=
  𝒟 x • ∇ φ x - φ x • ψ x + Q x

/-- **A grid is fine for smooth fields**: over one spacing they change by at most `ω`, and the
squares of their slope and of their mismatch by at most `η`. The bounds of the field, the velocity,
and the diffusivity are `B`, `A`, and `D₀`. -/
structure IsFineFor (g : FluidGrid ℝ) (device : Device σ) (level : σ → ℝ) (𝒟 φ : ℝ³ → ℝ)
    (ψ Q : ℝ³ → ℝ³) (B A ω η : ℝ) : Prop where
  /-- squares change by no less than nothing -/
  nonneg : 0 ≤ η
  /-- the field has a bound -/
  value_le : ∀ x, |φ x| ≤ B
  /-- so has the velocity -/
  pace_le : ∀ x, ‖ψ x‖ ≤ A
  /-- the field changes little -/
  value : ∀ x y, dist x y ≤ ∑ a, g.h a → |φ x - φ y| ≤ ω
  /-- it changes like its slope -/
  slope : ∀ x y z, dist y x ≤ ∑ a, g.h a → dist z x ≤ ∑ a, g.h a →
    |φ z - φ y - ⟪∇ φ x, z - y⟫| ≤ ω * ‖z - y‖
  /-- the velocity changes little -/
  pace : ∀ x y, dist x y ≤ ∑ a, g.h a → ‖ψ x - ψ y‖ ≤ ω
  /-- and the flux -/
  flux : ∀ x y, dist x y ≤ ∑ a, g.h a → ‖Q x - Q y‖ ≤ ω
  /-- near a port the field stands at its level -/
  at_port : ∀ p, ∀ x ∈ device.port p, ∀ y, dist y x ≤ ∑ a, g.h a → φ y = level p
  /-- and has no slope -/
  flat : ∀ p, ∀ x ∈ device.port p, ∇ φ x = 0
  /-- the square of the slope changes little -/
  steep : ∀ x ∈ closure device.Ω, ∀ y ∈ closure device.Ω, dist x y ≤ ∑ a, g.h a →
    |‖∇ φ x‖ ^ 2 - ‖∇ φ y‖ ^ 2| ≤ η
  /-- and that of the mismatch -/
  rest : ∀ x ∈ closure device.Ω, ∀ y ∈ closure device.Ω, dist x y ≤ ∑ a, g.h a →
    |‖mismatch 𝒟 φ ψ Q x‖ ^ 2 - ‖mismatch 𝒟 φ ψ Q y‖ ^ 2| ≤ η

/-- A mean over a face is near the value in its middle. -/
private theorem abs_faceMean_sub_middle_le (h_pos : ∀ a, 0 < g.h a) {v : ℝ³ → ℝ³}
    (continuous : Continuous v) {ω : ℝ}
    (near : ∀ x y, dist x y ≤ ∑ a, g.h a → ‖v x - v y‖ ≤ ω) {x : g.shape.Face}
    (carries : g.carries x) :
    |g.faceMean o (fun a y => v y a) x - v (g.onFace o x middle) x.1| ≤ ω := by
  have path : Continuous fun θ => v (g.onFace o x θ) x.1 :=
    (PiLp.continuous_apply 2 _ x.1).comp (continuous.comp ((continuous_placeIn _ _ _).comp
      (by fun_prop)))
  have same : g.faceMean o (fun a y => v y a) x - v (g.onFace o x middle) x.1 =
      ∫ θ, v (g.onFace o x θ) x.1 - v (g.onFace o x middle) x.1 := by
    rw [faceMean, ite_eq_left carries, integral_sub (path.integrable_of_hasCompactSupport
      (.of_compactSpace _)) (integrable_const _)]
    simp
  rw [same]
  exact Cube.abs_integral_le (.of_forall fun θ => (PiLp.norm_apply_le (v _ - v _) x.1).trans
    (near _ _ (dist_placeIn_le h_pos o _ _ _)))

/-- The sign of a side has size one. -/
private theorem abs_sign (d : Direction) : |Difference.sign d| = 1 := by
  rcases d with ⟨a, _ | _⟩ <;> simp [Difference.sign]

/-- What the upwind flux makes of two values near `c`. -/
private theorem abs_upwind_sub_le {w a b c ω : ℝ} (a_near : |a - c| ≤ ω) (b_near : |b - c| ≤ ω) :
    |max w 0 * a - max (-w) 0 * b - w * c| ≤ |w| * ω := by
  rcases le_total w 0 with negative | positive
  · rw [max_eq_right negative, max_eq_left (neg_nonneg.mpr negative),
      show 0 * a - -w * b - w * c = w * (b - c) by ring, abs_mul]
    exact mul_le_mul_of_nonneg_left b_near (abs_nonneg w)
  · rw [max_eq_left positive, max_eq_right (neg_nonpos.mpr positive),
      show w * a - 0 * b - w * c = w * (a - c) by ring, abs_mul]
    exact mul_le_mul_of_nonneg_left a_near (abs_nonneg w)

variable {behind : g.FluidSite → Direction → Behind g.FluidSite σ} {level : σ → ℝ}
  {𝒟 φ : ℝ³ → ℝ} {ψ Q : ℝ³ → ℝ³} {B A D₀ ω η : ℝ}

/-- **What the scheme and a flux differ by** at a side: what the scheme lets in, for the means of
`φ` over the sites and the velocities `U`, and what `Q` carries out. -/
noncomputable def sideDefect (g : FluidGrid ℝ) (o : ℝ³)
    (behind : g.FluidSite → Direction → Behind g.FluidSite σ) (level : σ → ℝ)
    (D : g.FluidSite → Direction → ℝ) (φ : ℝ³ → ℝ) (Q : ℝ³ → ℝ³) (U : g.shape.Face → ℝ)
    (i : g.FluidSite) (d : Direction) : ℝ :=
  g.h d.1 * sideRate (D i d) (g.h d.1) (g.sideVelocity U i d) (g.siteMean o φ i)
    ((behind i d).value (fun j : g.FluidSite => g.siteMean o φ j) level (g.siteMean o φ i)) +
      g.sideVelocity (g.faceMean o fun a x => Q x a) i d

/-- **The difference of two sites is that of the slope** between them. -/
private theorem abs_siteMean_sub_sub_le (h_pos : ∀ a, 0 < g.h a) (backs : g.Backs o device behind)
    (fine : g.IsFineFor device level 𝒟 φ ψ Q B A ω η) (continuous : Continuous φ)
    {i j : g.FluidSite} {d : Direction} (there : behind i d = .site j) :
    |g.siteMean o φ j - g.siteMean o φ i -
      g.h d.1 * (Difference.sign d * ∇ φ (g.onFace o (g.sideFace i d) middle) d.1)| ≤
        ω * g.h d.1 := by
  set z := g.onFace o (g.sideFace i d) middle with z_eq
  have path (t : g.FluidSite) : Integrable fun θ => φ (placeIn g.h o (Lattice.coordinate t.1) θ) :=
    (continuous.comp (continuous_placeIn _ _ _)).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  have one (θ : Fin 3 → unitInterval) : dist (placeIn g.h o (Lattice.coordinate i.1) θ) z ≤
      ∑ a, g.h a := dist_le_of_mem_closure_tile h_pos (placeIn_mem_closure_tile h_pos i.1 θ)
    (onFace_sideOf_mem h_pos i.1 d middle)
  have two (θ : Fin 3 → unitInterval) : dist (placeIn g.h o (Lattice.coordinate j.1) θ) z ≤
      ∑ a, g.h a := by
    rw [z_eq, ← backs.meet i j d there]
    exact dist_le_of_mem_closure_tile h_pos (placeIn_mem_closure_tile h_pos j.1 θ)
      (onFace_sideOf_mem h_pos j.1 (d.1, !d.2) middle)
  have whole : g.siteMean o φ j - g.siteMean o φ i -
      g.h d.1 * (Difference.sign d * ∇ φ z d.1) =
        ∫ θ, φ (placeIn g.h o (Lattice.coordinate j.1) θ) -
          φ (placeIn g.h o (Lattice.coordinate i.1) θ) -
            g.h d.1 * (Difference.sign d * ∇ φ z d.1) := by
    have parts := integral_sub ((path j).sub (path i))
      (integrable_const (g.h d.1 * (Difference.sign d * ∇ φ z d.1)))
    simp only [Pi.sub_apply] at parts
    rw [parts, integral_sub (path j) (path i), siteMean_eq h_pos _ continuous,
      siteMean_eq h_pos _ continuous]
    simp
  rw [whole]
  refine Cube.abs_integral_le (.of_forall fun θ => ?_)
  have step := backs.step i j d there θ
  have moved : placeIn g.h o (Lattice.coordinate j.1) θ - placeIn g.h o (Lattice.coordinate i.1) θ =
      (Difference.sign d * g.h d.1) • unitAxis d.1 := by
    rw [step, along, add_sub_cancel_left]
  have near := fine.slope z _ _ (one θ) (two θ)
  have far : ‖placeIn g.h o (Lattice.coordinate j.1) θ -
      placeIn g.h o (Lattice.coordinate i.1) θ‖ = g.h d.1 := by
    rw [← dist_eq_norm, step, dist_along, abs_of_pos (h_pos d.1)]
  rw [far, moved, real_inner_smul_right, EuclideanSpace.inner_single_right] at near
  refine le_of_eq_of_le (congrArg abs ?_) near
  simp
  ring

/-- **What is amiss at one side** that is not a wall. -/
theorem abs_sideDefect_le (h_pos : ∀ a, 0 < g.h a) (backs : g.Backs o device behind)
    (fine : g.IsFineFor device level 𝒟 φ ψ Q B A ω η) (continuous_φ : Continuous φ)
    (continuous_ψ : Continuous ψ) (continuous_Q : Continuous Q)
    {D : g.FluidSite → Direction → ℝ} {i : g.FluidSite} {d : Direction} (D_nonneg : 0 ≤ D i d)
    (D_le : D i d ≤ D₀) {U : g.shape.Face → ℝ} (opens : behind i d ≠ .wall) :
    |g.sideDefect o behind level D φ Q U i d| ≤
      ‖mismatch 𝒟 φ ψ Q (g.onFace o (g.sideFace i d) middle)‖ +
        |D i d - 𝒟 (g.onFace o (g.sideFace i d) middle)| *
          ‖∇ φ (g.onFace o (g.sideFace i d) middle)‖ +
        (B + ω) * |U (g.sideFace i d) - g.faceMean o (fun a x => ψ x a) (g.sideFace i d)| +
          (D₀ + A + B + 1) * ω := by
  have carries : g.carries (g.sideFace i d) := by
    by_contra none
    exact opens ((backs.carries i d).mp (by simpa using none))
  set x := g.sideFace i d with x_eq
  set z := g.onFace o x middle
  set v := g.faceMean o (fun a x => ψ x a) x
  set s := Difference.sign d
  have x_axis : x.1 = d.1 := rfl
  have spacing := h_pos d.1
  have ω_nonneg : 0 ≤ ω := (abs_nonneg _).trans (fine.value z z (by
    rw [dist_self]
    exact Finset.sum_nonneg fun a _ => (h_pos a).le))
  have B_nonneg : 0 ≤ B := (abs_nonneg _).trans (fine.value_le z)
  have s_abs : |s| = 1 := abs_sign d
  have z_mem : z ∈ closure (g.tile o i.1) := onFace_sideOf_mem h_pos i.1 d middle
  have own : |g.siteMean o φ i - φ z| ≤ ω := abs_siteMean_sub_le h_pos continuous_φ fun y y_mem =>
    fine.value y z (dist_le_of_mem_closure_tile h_pos y_mem z_mem)
  -- what is behind the side, and what diffuses
  have beyond : |(behind i d).value (fun j : g.FluidSite => g.siteMean o φ j) level
      (g.siteMean o φ i) - φ z| ≤ ω ∧
        |(behind i d).value (fun j : g.FluidSite => g.siteMean o φ j) level (g.siteMean o φ i) -
          g.siteMean o φ i - g.h d.1 * (s * ∇ φ z d.1)| ≤ ω * g.h d.1 := by
    rcases there : behind i d with j | p | _
    · refine ⟨abs_siteMean_sub_le h_pos continuous_φ fun y y_mem => fine.value y z
        (dist_le_of_mem_closure_tile h_pos y_mem ?_),
          abs_siteMean_sub_sub_le h_pos backs fine continuous_φ there⟩
      change g.onFace o (g.sideFace i d) middle ∈ _
      rw [← backs.meet i j d there]
      exact onFace_sideOf_mem h_pos j.1 (d.1, !d.2) middle
    · have z_port : z ∈ device.port p := backs.port i d p there middle
      have level_eq : φ z = level p := fine.at_port p z z_port z (by
        rw [dist_self]
        exact Finset.sum_nonneg fun a _ => (h_pos a).le)
      have site_eq : g.siteMean o φ i = level p := sub_eq_zero.mp (abs_nonpos_iff.mp
        (abs_siteMean_sub_le h_pos continuous_φ fun y y_mem => by
          rw [fine.at_port p z z_port y (dist_le_of_mem_closure_tile h_pos y_mem z_mem), sub_self,
            abs_zero]))
      have flat := fine.flat p z z_port
      simp only [Behind.value, level_eq, site_eq, flat, sub_self, abs_zero, PiLp.zero_apply,
        mul_zero]
      exact ⟨ω_nonneg, by positivity⟩
    · exact absurd there opens
  set b := (behind i d).value (fun j : g.FluidSite => g.siteMean o φ j) level (g.siteMean o φ i)
  set a := g.siteMean o φ i
  have w_eq : g.sideVelocity U i d = s * U x := rfl
  have y_eq : g.sideVelocity (g.faceMean o fun a x => Q x a) i d =
      s * g.faceMean o (fun a x => Q x a) x := rfl
  have pace := abs_faceMean_sub_middle_le (o := o) h_pos continuous_ψ fine.pace carries
  have flux := abs_faceMean_sub_middle_le (o := o) h_pos continuous_Q fine.flux carries
  rw [x_axis] at pace flux
  have upwind := abs_upwind_sub_le (w := s * U x) own beyond.1
  have v_le : |v| ≤ A := by
    simp only [v, faceMean, carries, ↓reduceIte]
    exact Cube.abs_integral_le (.of_forall fun θ =>
      (PiLp.norm_apply_le (ψ _) x.1).trans (fine.pace_le _))
  set p := ∇ φ z d.1
  set y := g.faceMean o (fun a x => Q x a) x
  have spread : |(b - a) / g.h d.1 - s * p| ≤ ω := by
    have same : (b - a) / g.h d.1 - s * p = (b - a - g.h d.1 * (s * p)) / g.h d.1 := by
      field_simp
    rw [same, abs_div, abs_of_pos spacing, div_le_iff₀ spacing]
    exact beyond.2
  have component : |mismatch 𝒟 φ ψ Q z d.1| ≤ ‖mismatch 𝒟 φ ψ Q z‖ :=
    PiLp.norm_apply_le (mismatch 𝒟 φ ψ Q z) d.1
  have slope_le : |p| ≤ ‖∇ φ z‖ := PiLp.norm_apply_le (∇ φ z) d.1
  have whole : g.sideDefect o behind level D φ Q U i d =
      s * mismatch 𝒟 φ ψ Q z d.1 + (D i d - 𝒟 z) * (s * p) + D i d * ((b - a) / g.h d.1 - s * p) -
        (max (s * U x) 0 * a - max (-(s * U x)) 0 * b - s * U x * φ z) -
          s * (φ z * (U x - v)) - s * (φ z * (v - ψ z d.1)) + s * (y - Q z d.1) := by
    simp only [sideDefect, sideRate, w_eq, y_eq, mismatch, PiLp.add_apply, PiLp.sub_apply,
      PiLp.smul_apply, smul_eq_mul]
    field_simp
    ring
  have signed (r : ℝ) : |s * r| = |r| := by rw [abs_mul, s_abs, one_mul]
  have first : |(D i d - 𝒟 z) * (s * p)| ≤ |D i d - 𝒟 z| * ‖∇ φ z‖ := by
    rw [abs_mul, signed]
    exact mul_le_mul_of_nonneg_left slope_le (abs_nonneg _)
  have second : |D i d * ((b - a) / g.h d.1 - s * p)| ≤ D₀ * ω := by
    rw [abs_mul, abs_of_nonneg D_nonneg]
    exact mul_le_mul D_le spread (abs_nonneg _) (D_nonneg.trans D_le)
  have third : |s * (φ z * (U x - v))| ≤ B * |U x - v| := by
    rw [signed, abs_mul]
    exact mul_le_mul_of_nonneg_right (fine.value_le z) (abs_nonneg _)
  have fourth : |s * (φ z * (v - ψ z d.1))| ≤ B * ω := by
    rw [signed, abs_mul]
    exact mul_le_mul (fine.value_le z) pace (abs_nonneg _) B_nonneg
  have fifth : |s * U x| * ω ≤ (|U x - v| + A) * ω := by
    rw [signed]
    refine mul_le_mul_of_nonneg_right ?_ ω_nonneg
    linarith [abs_sub_abs_le_abs_sub (U x) v]
  have zeroth := (signed (mismatch 𝒟 φ ψ Q z d.1)).trans_le component
  have sixth := (signed (y - Q z d.1)).trans_le flux
  rw [whole]
  rw [abs_le] at zeroth first second third fourth sixth upwind ⊢
  constructor <;> linarith [zeroth.1, zeroth.2, first.1, first.2, second.1, second.2, third.1,
    third.2, fourth.1, fourth.2, sixth.1, sixth.2, upwind.1, upwind.2]

/-- The square of four numbers together. -/
private theorem sq_le_four {y p q r t : ℝ} (le : |y| ≤ p + q + r + t) :
    y ^ 2 ≤ 4 * (p ^ 2 + q ^ 2 + r ^ 2 + t ^ 2) := by
  have squared := pow_le_pow_left₀ (abs_nonneg _) le 2
  rw [sq_abs] at squared
  linarith [sq_nonneg (p - q), sq_nonneg (p - r), sq_nonneg (p - t), sq_nonneg (q - r),
    sq_nonneg (q - t), sq_nonneg (r - t)]

/-- By volume there are no more sites than the device holds. -/
private theorem prod_mul_card_le {P : σ → ℝ} {held : g.shape.Face → ℝ}
    (laid : g.IsLaidOver o device axis P held) (bounded : Bornology.IsBounded device.Ω)
    (h_pos : ∀ a, 0 < g.h a) :
    (∏ a, g.h a) * Fintype.card g.FluidSite ≤ volume.real device.Ω := by
  have finite : IsFiniteMeasure (volume.restrict device.Ω) :=
    ⟨by simpa using bounded.measure_lt_top⟩
  have ones := sum_siteMean_sq_le (f := fun _ => 1) h_pos laid.inside (memLp_const (1 : ℝ))
  simpa [siteMean_eq h_pos _ continuous_const] using ones

/-- **What is amiss at all sides together**, by volume. The diffusivity of a side may be off by `γ`,
and the velocities by what the last sum says. -/
theorem sum_sideDefect_sq_le {P : σ → ℝ} {held : g.shape.Face → ℝ}
    (laid : g.IsLaidOver o device axis P held) (bounded : Bornology.IsBounded device.Ω)
    (h_pos : ∀ a, 0 < g.h a) (backs : g.Backs o device behind)
    (fine : g.IsFineFor device level 𝒟 φ ψ Q B A ω η) (ω_le : ω ≤ 1)
    (continuous_𝒟 : ContinuousOn 𝒟 (closure device.Ω)) (smooth : ContDiff ℝ 1 φ)
    (continuous_ψ : Continuous ψ) (continuous_Q : Continuous Q)
    {D : g.FluidSite → Direction → ℝ} (D_nonneg : ∀ i d, 0 ≤ D i d) (D_le : ∀ i d, D i d ≤ D₀)
    {γ : ℝ} (D_near : ∀ i d, behind i d ≠ .wall →
      |D i d - 𝒟 (g.onFace o (g.sideFace i d) middle)| ≤ γ) (U : g.shape.Face → ℝ)
    (still : ∀ i d, behind i d = .wall → g.sideVelocity U i d = 0) :
    (∏ a, g.h a) * ∑ i, ∑ d, g.sideDefect o behind level D φ Q U i d ^ 2 ≤
      48 * (∫ x in device.Ω, (‖mismatch 𝒟 φ ψ Q x‖ ^ 2 + η)) +
        48 * γ ^ 2 * (∫ x in device.Ω, ‖∇ φ x‖ ^ 2 + η) +
          8 * (B + 1) ^ 2 * ((∏ a, g.h a) * ∑ x, (U x - g.faceMean o (fun a x => ψ x a) x) ^ 2) +
            24 * ((D₀ + A + B + 1) * ω) ^ 2 * volume.real device.Ω := by
  set V := ∏ a, g.h a
  have V_pos : 0 < V := Finset.prod_pos fun a _ => h_pos a
  set e : g.shape.Face → ℝ := fun x => U x - g.faceMean o (fun a x => ψ x a) x
  set C := D₀ + A + B + 1
  let R (x : g.shape.Face) : ℝ :=
    if g.carries x then ‖mismatch 𝒟 φ ψ Q (g.onFace o x middle)‖ ^ 2 else 0
  let S (x : g.shape.Face) : ℝ := if g.carries x then ‖∇ φ (g.onFace o x middle)‖ ^ 2 else 0
  have R_nonneg (x : g.shape.Face) : 0 ≤ R x := by simp only [R]; split_ifs <;> positivity
  have S_nonneg (x : g.shape.Face) : 0 ≤ S x := by simp only [S]; split_ifs <;> positivity
  have continuous_slope : Continuous (∇ φ) :=
    (InnerProductSpace.toDual ℝ ℝ³).symm.continuous.comp (smooth.continuous_fderiv one_ne_zero)
  have continuous_rest : ContinuousOn (mismatch 𝒟 φ ψ Q) (closure device.Ω) :=
    ((continuous_𝒟.smul continuous_slope.continuousOn).sub
      (smooth.continuous.smul continuous_ψ).continuousOn).add continuous_Q.continuousOn
  have each (i : g.FluidSite) (d : Direction) : g.sideDefect o behind level D φ Q U i d ^ 2 ≤
      4 * (R (g.sideFace i d) + γ ^ 2 * S (g.sideFace i d) + (B + 1) ^ 2 * e (g.sideFace i d) ^ 2 +
        (C * ω) ^ 2) := by
    by_cases walled : behind i d = .wall
    · have idle := (backs.carries i d).mpr walled
      have none : g.sideDefect o behind level D φ Q U i d = 0 := by
        rw [sideDefect, walled, still i d walled]
        simp [sideRate, sideVelocity, faceMean, idle, Behind.value]
      have := R_nonneg (g.sideFace i d)
      have := S_nonneg (g.sideFace i d)
      rw [none, zero_pow two_ne_zero]
      positivity
    · have carries : g.carries (g.sideFace i d) := by
        by_contra none
        exact walled ((backs.carries i d).mp (by simpa using none))
      have side := abs_sideDefect_le h_pos backs fine smooth.continuous continuous_ψ continuous_Q
        (D_nonneg i d) (D_le i d) (U := U) walled
      simp only [R, S, carries, ↓reduceIte]
      set r := ‖mismatch 𝒟 φ ψ Q (g.onFace o (g.sideFace i d) middle)‖
      set q := ‖∇ φ (g.onFace o (g.sideFace i d) middle)‖
      have B_nonneg : 0 ≤ B := (abs_nonneg _).trans (fine.value_le 0)
      have one : |D i d - 𝒟 (g.onFace o (g.sideFace i d) middle)| * q ≤ γ * q :=
        mul_le_mul_of_nonneg_right (D_near i d walled) (norm_nonneg _)
      have two : (B + ω) * |e (g.sideFace i d)| ≤ (B + 1) * |e (g.sideFace i d)| :=
        mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
      have total : |g.sideDefect o behind level D φ Q U i d| ≤
          r + γ * q + (B + 1) * |e (g.sideFace i d)| + C * ω := by
        refine side.trans ?_
        gcongr
      refine (sq_le_four total).trans_eq ?_
      rw [mul_pow, mul_pow, sq_abs]
  have six : ((Fintype.card Direction : ℕ) : ℝ) = 6 := by
    simp [Direction, Fintype.card_prod]
  have count := prod_mul_card_le laid bounded h_pos
  have sides {F : g.shape.Face → ℝ} (nonneg : ∀ x, 0 ≤ F x) :
      V * ∑ i : g.FluidSite, ∑ d, F (g.sideFace i d) ≤ 2 * (V * ∑ x, F x) := by
    have := mul_le_mul_of_nonneg_left (sum_sideFace_le nonneg) V_pos.le
    linarith
  have over_R : V * ∑ x, R x ≤ 6 * ∫ x in device.Ω, ‖mismatch 𝒟 φ ψ Q x‖ ^ 2 + η :=
    sum_faces_le h_pos laid.deep laid.clear laid.inside bounded (continuous_rest.norm.pow 2)
      (fun _ => sq_nonneg _) fine.nonneg fine.rest
  have over_S : V * ∑ x, S x ≤ 6 * ∫ x in device.Ω, ‖∇ φ x‖ ^ 2 + η :=
    sum_faces_le h_pos laid.deep laid.clear laid.inside bounded
      (continuous_slope.norm.pow 2).continuousOn
        (fun _ => sq_nonneg _) fine.nonneg fine.steep
  have R_sides := (sides R_nonneg).trans (mul_le_mul_of_nonneg_left over_R zero_le_two)
  have S_sides := (sides S_nonneg).trans (mul_le_mul_of_nonneg_left over_S zero_le_two)
  have e_sides := sides (F := fun x => e x ^ 2) fun x => sq_nonneg _
  have summed := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) =>
    Finset.sum_le_sum fun d (_ : d ∈ Finset.univ) => each i d) V_pos.le
  refine summed.trans ?_
  clear summed each
  simp only [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, six,
    Finset.card_univ]
  have scaled_S := mul_le_mul_of_nonneg_left S_sides (sq_nonneg γ)
  have scaled_e := mul_le_mul_of_nonneg_left e_sides (sq_nonneg (B + 1))
  have scaled := mul_le_mul_of_nonneg_left count (sq_nonneg (C * ω))
  linarith

end MicroSimulator.FluidGrid
