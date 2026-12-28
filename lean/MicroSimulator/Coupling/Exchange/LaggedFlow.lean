module

public import MicroSimulator.Coupling.Exchange.Lag /- sidesDrag, sidesPush, sum_mul_sidesPush_le -/

/-!
# A flow solved with what the cells did before

A run gives each solve the drag of its cells on the new velocity, and the push they made of what
they read of the last one. This module says how such a solve is off from the weak flow of the model,
in a device that may have corners.

The error is that against a test velocity near the weak flow, by what the drag takes of it. In
`exists_lagged_error_le` it is at most a share `q² < 1` of the squares of what the cells did amiss
before, and what the other errors add. The share does not depend on the grid. It is less than one
because viscosity takes its part of every error: between walls that are `H` apart it takes at least
`1 / (D H²)` times what a drag of at most `D` does. So the errors that the solves pass on to each
other die out.

The other errors are those of the drag and the push that the solve is given. `abs_spread_sub_le`
bounds them by how near the weights, the drags, and the velocities of the cells are to those of the
model.
-/

@[expose] public section

open MeasureTheory Set Matrix
open MicroSimulator.Lattice (Direction)

namespace MicroSimulator.FluidGrid

variable {κ X σ : Type*} [Fintype κ] {device : Device σ} {axis : σ → Fin 3} {g : FluidGrid ℝ}
  {o : ℝ³}

/-! ### The drag and the push on the faces -/

/-- **The mean of a cell's weights beside a face** is near its weight at the middle of the face. -/
theorem abs_meanBeside_sub_le {P : σ → ℝ} {held : g.shape.Face → ℝ} (h_pos : ∀ a, 0 < g.h a)
    (laid : g.IsLaidOver o device axis P held) {w w' : ℝ³ → ℝ} {δ L : ℝ} (L_nonneg : 0 ≤ L)
    {p : g.FluidSite → ℝ} (weighs : g.Weighs o device w δ p) (same : ∀ x ∈ device.Ω, w x = w' x)
    (steady : ∀ x ∈ closure device.Ω, ∀ y ∈ closure device.Ω, |w' x - w' y| ≤ L * dist x y)
    {x : g.shape.Face} (carries : g.carries x) :
    |g.meanBeside (g.onSites p) x - (∏ a, g.h a) * w' (g.onFace o x middle)| ≤
      (∏ a, g.h a) * (δ + L * ∑ a, g.h a) := by
  set V := ∏ a, g.h a
  have V_pos : 0 < V := Finset.prod_pos fun a _ => h_pos a
  set y := g.onFace o x middle with y_eq
  have each (t : g.shape.Sites) (fluid : g.fluid t) (up : Bool) (x_eq : x = g.sideOf t (x.1, up)) :
      |g.onSites p t - V * w' y| ≤ V * (δ + L * ∑ a, g.h a) := by
    obtain ⟨z, z_mem⟩ : (g.tile o t).Nonempty := nonempty_of_measureReal_ne_zero (μ := volume)
      (by rw [volume_tile h_pos]; exact V_pos.ne')
    have y_mem : y ∈ closure (g.tile o t) := by
      rw [y_eq, x_eq]
      exact onFace_sideOf_mem h_pos t _ _
    have inside := laid.inside t fluid
    have one := weighs.near ⟨t, fluid⟩ z z_mem
    have two := (steady z (subset_closure (inside z_mem)) y (closure_mono inside y_mem)).trans
      (mul_le_mul_of_nonneg_left
        (dist_le_of_mem_closure_tile h_pos (subset_closure z_mem) y_mem) L_nonneg)
    have value : g.onSites p t = p ⟨t, fluid⟩ := dite_eq_left fluid
    rw [same z (inside z_mem)] at one
    have split : g.onSites p t - V * w' y = (p ⟨t, fluid⟩ - V * w' z) + V * (w' z - w' y) := by
      rw [value]
      ring
    rw [split]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_pos V_pos, mul_add]
    exact add_le_add one (mul_le_mul_of_nonneg_left two V_pos.le)
  have clear := laid.clear x carries
  obtain ⟨t₀, d₀, fluid₀, x_eq₀⟩ := exists_side (fun a => one_pos.trans (laid.deep a)) clear
  unfold isClear at clear
  rw [Bool.and_eq_true] at clear
  obtain ⟨a, i⟩ := x
  have low {t : g.shape.Sites} (at_t : g.shape.lowerSite a i = some t) :=
    each t (by simpa [at_t] using clear.1) true (by
      simp [sideOf, (Shape.lowerSite_eq_some g.shape).mp at_t])
  have high {t : g.shape.Sites} (at_t : g.shape.upperSite a i = some t) :=
    each t (by simpa [at_t] using clear.2) false (by
      simp [sideOf, (Shape.upperSite_eq_some g.shape).mp at_t])
  unfold meanBeside
  cases below : g.shape.lowerSite a i with
  | none =>
    cases above : g.shape.upperSite a i with
    | none =>
      exfalso
      obtain ⟨b, up⟩ := d₀
      obtain ⟨rfl, i_eq⟩ := Sigma.mk.inj x_eq₀
      cases up
      · have := (Shape.upperSite_eq_some g.shape).mpr (eq_of_heq i_eq).symm
        simp [above] at this
      · have := (Shape.lowerSite_eq_some g.shape).mpr (eq_of_heq i_eq).symm
        simp [below] at this
    | some t =>
      have fluid : g.fluid t := by simpa [above] using clear.2
      simpa only [fluid, Option.filter_some, Option.filter_none, ↓reduceIte] using high above
  | some t =>
    have fluid : g.fluid t := by simpa [below] using clear.1
    cases above : g.shape.upperSite a i with
    | none => simpa only [fluid, Option.filter_some, Option.filter_none, ↓reduceIte] using low below
    | some t' =>
      have fluid' : g.fluid t' := by simpa [above] using clear.2
      simp only [fluid, fluid', Option.filter_some, ↓reduceIte]
      have one := abs_le.mp (low below)
      have two := abs_le.mp (high above)
      exact abs_le.mpr ⟨by linarith [one.1, two.1], by linarith [one.2, two.2]⟩

/-- A product of three numbers follows them. -/
private theorem abs_mul_sub_le {D b z z' v v' q q' : ℝ} (b_nonneg : 0 ≤ b) (b_le : b ≤ 1)
    (D_ge : 1 ≤ D) (z'_le : |z'| ≤ D) (v'_le : |v'| ≤ D) (q'_le : |q'| ≤ D) (z_near : |z - z'| ≤ b)
    (v_near : |v - v'| ≤ b) (q_near : |q - q'| ≤ b) :
    |z * v * q - z' * v' * q'| ≤ 7 * D ^ 2 * b := by
  have D_nonneg : 0 ≤ D := zero_le_one.trans D_ge
  have z_le : |z| ≤ 2 * D := by
    have := abs_sub_abs_le_abs_sub z z'
    linarith
  have v_le : |v| ≤ 2 * D := by
    have := abs_sub_abs_le_abs_sub v v'
    linarith
  have split : z * v * q - z' * v' * q' =
      z * v * (q - q') + z * (v - v') * q' + (z - z') * v' * q' := by ring
  rw [split]
  refine (abs_add_three _ _ _).trans ?_
  simp only [abs_mul]
  have one : |z| * |v| * |q - q'| ≤ 2 * D * (2 * D) * b := by gcongr
  have two : |z| * |v - v'| * |q'| ≤ 2 * D * b * D := by gcongr
  have three : |z - z'| * |v'| * |q'| ≤ b * D * D := by gcongr
  linarith

/-- **The spread of the cells is near that of the model.** Let the drags, the velocities, and the
mean weights of the cells be within `b` of those of the model. Then what they add up on a face is
within a multiple of `b`. -/
theorem abs_spread_sub_le {V μ D b : ℝ} (V_pos : 0 < V) (μ_pos : 0 < μ) (b_nonneg : 0 ≤ b)
    (b_le : b ≤ 1) (D_ge : 1 ≤ D) {ζ ζ' v v' q w : κ → ℝ} (ζ'_le : ∀ c, |ζ' c| ≤ D)
    (v'_le : ∀ c, |v' c| ≤ D) (w_le : ∀ c, |w c| ≤ D) (ζ_near : ∀ c, |ζ c - ζ' c| ≤ b)
    (v_near : ∀ c, |v c - v' c| ≤ b) (q_near : ∀ c, |q c - V * w c| ≤ V * b) :
    |∑ c, ζ c * v c * q c / (V * μ) - ∑ c, ζ' c * v' c * w c / μ| ≤
      Fintype.card κ * (7 * D ^ 2 / μ) * b := by
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _
    (7 * D ^ 2 / μ * b) fun c _ => ?_).trans_eq ?_)
  · have near : |q c / V - w c| ≤ b := by
      have same : q c / V - w c = (q c - V * w c) / V := by field_simp
      rw [same, abs_div, abs_of_pos V_pos, div_le_iff₀ V_pos, mul_comm b]
      exact q_near c
    have same : ζ c * v c * q c / (V * μ) - ζ' c * v' c * w c / μ =
        (ζ c * v c * (q c / V) - ζ' c * v' c * w c) / μ := by field_simp
    rw [same, abs_div, abs_of_pos μ_pos, div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (abs_mul_sub_le b_nonneg b_le D_ge (ζ'_le c) (v'_le c)
      (w_le c) (ζ_near c) (v_near c) near) μ_pos.le
  · rw [Finset.card_univ, nsmul_eq_mul]
    ring

/-! ### The error of a solve -/

/-- **What the drag takes of an error** in the velocities, by volume. -/
noncomputable def dragEnergy (g : FluidGrid ℝ) (drag e : g.shape.Face → ℝ) : ℝ :=
  (∏ a, g.h a) * ∑ x, drag x * e x ^ 2

/-- **What lasts of an error** in the velocities: by volume, the greater of what the drag takes of
it and of its square over `M`. The first is what the cells pass on to the next solve, and the second
bounds what is read of the error, by a cell or by what has no drag. -/
noncomputable def lasting (g : FluidGrid ℝ) (M : ℝ) (drag e : g.shape.Face → ℝ) : ℝ :=
  max (g.dragEnergy drag e) ((∏ a, g.h a) * (∑ x, e x ^ 2) / M)

/-- A square that is at most a number and a multiple of its root is at most a number. -/
theorem sq_le_of_le_add_mul {x X Y : ℝ} (le : x ^ 2 ≤ X + Y * x) : x ^ 2 ≤ 2 * X + Y ^ 2 := by
  linarith [sq_nonneg (x - Y)]

/-- **A solve forgets a share of the error before it.** For the weak flows of a compact family, such
as those of a run at all of its times, there is one share `q² < 1`, and for every `ε` there are a
`δ` and test velocities `φ` of one family within `ε` of the flows, such that two things hold on
every grid with a spacing of at most `δ`. A cell reads of the means of `φ` over the faces what it
reads of the flow, up to `ε`. And let a solve be driven by the pushes `r` of its cells besides those
of the flow. Of its error against these means there lasts at most `q²` times the squares of `r`, by
the drags of the cells, and what the other errors `e` of the solve add.

A third thing holds of a solve that any force `lag` drives besides. If the work of this force on the
error is at most what the drag takes and `b` times the size of the error, then the error has a bound
by `b`. -/
theorem exists_lagged_error_le [TopologicalSpace X] [CompactSpace X] [DecidableEq σ]
    {T : Finset σ} (snug : device.IsSnug axis)
    (bounded : Bornology.IsBounded device.Ω) (few : {i | (device.port i).Nonempty}.Finite)
    (closed : ∀ i, IsCompact (device.port i))
    (apart : ∀ i k, i ≠ k → Disjoint (device.port i) (device.port k))
    (lies : device.LiesAcross axis) {P : X → σ → ℝ} {d : X → ℝ³ → ℝ} {s : X → ℝ³ → ℝ³}
    {u : X → device.VelocityField} (continuous_P : ∀ i, Continuous fun t => P t i)
    (continuous_d : ContinuousOn (fun z : X × ℝ³ => d z.1 z.2) (univ ×ˢ closure device.Ω))
    (continuous_s : ContinuousOn (fun z : X × ℝ³ => s z.1 z.2) (univ ×ˢ closure device.Ω))
    (continuous_u : Continuous u) (flow : ∀ t, device.IsWeakFlow T (P t) (d t) (s t) (u t))
    {H W D μ : ℝ} (H_pos : 0 < H) (W_nonneg : 0 ≤ W) (D_pos : 0 < D)
    (μ_pos : 0 < μ) :
    ∃ q ≥ 0, q < 1 ∧ ∃ F ≥ 0, ∃ M > 0, ∃ S ≥ 0, ∀ ε > 0, ∃ δ > 0,
      ∃ Φ : Set (ℝ³ → ℝ³), device.IsTestFamily Φ ∧
      ∀ t, ∀ v ∈ device.clinging, ‖v - u t‖ ≤ δ → ∃ φ ∈ Φ,
        (∃ test : device.IsTestVelocity φ, ‖test.toMotion - u t‖ ≤ ε) ∧
        ∀ {g : FluidGrid ℝ} {o : ℝ³} {held : g.shape.Face → ℝ} {P' : σ → ℝ},
        (∀ a, 0 < g.h a) → ∑ a, g.h a ≤ δ → g.IsLaidOver o device axis P' held →
          (∀ (kernel : Kernel device) (rod : Rod) (p : g.FluidSite → ℝ),
            (∀ x, kernel.w rod x ≤ W) → g.Weighs o device (kernel.w rod) δ p →
              ‖g.siteRead p (g.faceMean o fun a x => φ x a) - kernel.read rod (u t).fst‖ ≤ ε) ∧
          (∀ {drag lag : g.shape.Face → ℝ} {pushes : Fin 3 → g.shape.Sites → ℝ} {e b : ℝ}
            {U : g.shape.Face → ℝ} {Q : g.shape.Sites → ℝ}, 0 ≤ e →
              g.IsDriven o device T (P t) (fun i => device.entering i v.fst) P' δ U →
              g.IsSolveOver o device axis P' (d t) (s t) drag held pushes lag H δ e U Q →
              (∏ a, g.h a) * ∑ x, (U - g.faceMean o fun a x => φ x a) x * lag x ≤
                g.dragEnergy drag (U - g.faceMean o fun a x => φ x a) + b *
                  √((∏ a, g.h a) * ∑ x, (U - g.faceMean o fun a x => φ x a) x ^ 2) →
              (∏ a, g.h a) * ∑ x, (U - g.faceMean o fun a x => φ x a) x ^ 2 ≤
                S * (ε + e ^ 2 + b ^ 2)) ∧
          ∀ {p : κ → g.FluidSite → ℝ} {ζ : κ → ℝ} {pushes : Fin 3 → g.shape.Sites → ℝ}
            {r : κ → ℝ³} {e : ℝ} {U : g.shape.Face → ℝ} {Q : g.shape.Sites → ℝ}, 0 ≤ e →
              (∀ c t, 0 ≤ p c t) → (∀ c, ∑ t, p c t ≤ 1) →
                (∀ c t, p c t ≤ (∏ a, g.h a) * (W + 1)) → (∀ c, 0 ≤ ζ c) →
                  (∀ x, g.sidesDrag p ζ ((∏ a, g.h a) * μ) x ≤ D) →
                    g.IsDriven o device T (P t) (fun i => device.entering i v.fst) P' δ U →
                    g.IsSolveOver o device axis P' (d t) (s t)
                      (g.sidesDrag p ζ ((∏ a, g.h a) * μ)) held pushes
                        (g.sidesPush p ζ ((∏ a, g.h a) * μ) r) H δ e U Q →
                          g.lasting M (g.sidesDrag p ζ ((∏ a, g.h a) * μ))
                            (U - g.faceMean o fun a x => φ x a) ≤
                              q ^ 2 * (∑ c, ζ c * ‖r c‖ ^ 2 / μ) + ε + F * e ^ 2 := by
  obtain ⟨F, F_nonneg, solved⟩ := converges_to_weak_flows snug bounded few closed apart lies
    continuous_P continuous_d continuous_s continuous_u flow H_pos
  obtain ⟨K, K_nonneg, reads⟩ := exists_norm_siteRead_sub_le (axis := axis) bounded W_nonneg
  -- viscosity takes at least this times what the drag takes
  let θ : ℝ := 1 / (D * H ^ 2)
  have θ_pos : 0 < θ := by positivity
  let q : ℝ := √((1 + θ / 2) / (1 + θ))
  have q_sq : q ^ 2 = (1 + θ / 2) / (1 + θ) := Real.sq_sqrt (by positivity)
  have q_lt : q < 1 := by
    rw [Real.sqrt_lt' one_pos, one_pow, div_lt_one (by positivity)]
    linarith
  refine ⟨q, Real.sqrt_nonneg _, q_lt, 2 * F, by positivity, H ^ 2 * (1 + θ), by positivity,
    4 * H ^ 2 * (1 + F) + 4 * H ^ 4, by positivity, fun ε ε_pos => ?_⟩
  let ε₁ : ℝ := min (ε / 2) (ε / (2 * (K + 1)))
  have ε₁_pos : 0 < ε₁ := by positivity
  have ε₁_small : K * ε₁ ≤ ε / 2 := by
    refine (mul_le_mul (by linarith : K ≤ K + 1) (min_le_right _ _) ε₁_pos.le
      (by positivity)).trans_eq ?_
    field_simp
  obtain ⟨δ₁, δ₁_pos, Φ, family, near⟩ := solved ε₁ ε₁_pos
  obtain ⟨δ₂, δ₂_pos, read⟩ := reads family (ε / 2) (half_pos ε_pos)
  obtain ⟨δ₃, δ₃_pos, few_beside⟩ := exists_sum_meanBeside_le (axis := axis) bounded few closed
    (by positivity : 0 ≤ W + 1) (half_pos θ_pos)
  refine ⟨min δ₁ (min δ₂ δ₃), by positivity, Φ, family, fun t v v_mem v_near => ?_⟩
  obtain ⟨φ, φ_mem, test, φ_near, error⟩ := near t v v_mem (v_near.trans (min_le_left _ _))
  refine ⟨φ, φ_mem, ⟨test, by
    rw [norm_sub_rev]
    exact φ_near.trans ((min_le_left _ _).trans (half_le_self ε_pos.le))⟩, fun {g o held P'}
    h_pos h_le laid => ⟨fun kernel
    rod p w_le weighs => ?_, fun {drag lag pushes e b U Q} e_nonneg driven solve work => ?_,
      fun {p ζ pushes r e U Q} e_nonneg nonneg sum_le p_le ζ_nonneg drag_le
      driven solve => ?_⟩⟩
  · have le₂ : min δ₁ (min δ₂ δ₃) ≤ δ₂ := (min_le_right _ _).trans (min_le_left _ _)
    refine (read φ φ_mem test h_pos (h_le.trans le₂) laid kernel rod p w_le
      (weighs.mono h_pos le₂) _ (u t).fst).trans ?_
    simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      Finset.sum_const_zero, mul_zero, Real.sqrt_zero, zero_add]
    have := mul_le_mul_of_nonneg_left ((Device.norm_pace_le (u t - test.toMotion)).trans φ_near)
      K_nonneg
    change K * ‖(u t).fst - test.toMotion.fst‖ ≤ _ at this
    linarith
  · have V_nonneg : 0 ≤ ∏ a, g.h a := Finset.prod_nonneg fun a _ => (h_pos a).le
    have energy := error e_nonneg (driven.mono (min_le_left _ _)) (solve.mono (min_le_left _ _))
    have squares := mul_le_mul_of_nonneg_left (sum_sq_le_of_sheltered solve.sheltered h_pos
      (v := U - g.faceMean o fun a x => φ x a) fun x none => by
        simp [faceMean, none, solve.idle x none]) V_nonneg
    unfold errorEnergy at energy
    rw [mul_add] at energy
    change _ ≤ (∏ a, g.h a) * _ + _ at work
    set Y := (∏ a, g.h a) * ∑ x, (U - g.faceMean o fun a x => φ x a) x ^ 2
    have Y_nonneg : 0 ≤ Y := mul_nonneg V_nonneg (Finset.sum_nonneg fun x _ => sq_nonneg _)
    have ε₁_le : ε₁ ≤ ε := (min_le_left _ _).trans (half_le_self ε_pos.le)
    have whole : √Y ^ 2 ≤ 2 * H ^ 2 * (ε + F * e ^ 2) + 2 * H ^ 2 * b * √Y := by
      rw [Real.sq_sqrt Y_nonneg]
      have := mul_le_mul_of_nonneg_left (energy.trans (add_le_add_right work _))
        (by positivity : 0 ≤ 2 * H ^ 2)
      have := mul_le_mul_of_nonneg_left ε₁_le (by positivity : 0 ≤ 2 * H ^ 2)
      linarith
    have total := sq_le_of_le_add_mul whole
    rw [Real.sq_sqrt Y_nonneg] at total
    have one : 0 ≤ 4 * H ^ 2 * F * (ε + b ^ 2) := by positivity
    have two : 0 ≤ 4 * H ^ 4 * (ε + e ^ 2) := by positivity
    have three : 0 ≤ 4 * H ^ 2 * (e ^ 2 + b ^ 2) := by positivity
    linarith
  set V := ∏ a, g.h a
  have V_pos : 0 < V := Finset.prod_pos fun a _ => h_pos a
  set drag := g.sidesDrag p ζ (V * μ)
  set v : g.shape.Face → ℝ := U - g.faceMean o fun a x => φ x a with v_eq
  have idle (x : g.shape.Face) (none : g.carries x = false) : v x = 0 := by
    simp [v_eq, faceMean, none, solve.idle x none]
  have energy := error e_nonneg (driven.mono (min_le_left _ _)) (solve.mono (min_le_left _ _))
  have work := sum_mul_sidesPush_le nonneg ζ_nonneg (mul_pos V_pos μ_pos) (S := 1 + θ / 2)
    (fun c a => few_beside h_pos (h_le.trans ((min_le_right _ _).trans (min_le_right _ _))) laid
      (nonneg c) (sum_le c) (p_le c) a) idle r
  -- what viscosity takes
  set E := v ⬝ᵥ g.A 0 *ᵥ v
  have squares : ∑ x, v x ^ 2 ≤ H ^ 2 * E := sum_sq_le_of_sheltered solve.sheltered h_pos idle
  have taken : θ * ∑ x, drag x * v x ^ 2 ≤ E := by
    have one : ∑ x, drag x * v x ^ 2 ≤ D * ∑ x, v x ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_right (drag_le x) (sq_nonneg _)
    have two := one.trans (mul_le_mul_of_nonneg_left squares D_pos.le)
    have three := mul_le_mul_of_nonneg_left two θ_pos.le
    refine three.trans_eq ?_
    simp only [θ]
    field_simp
  set Y := ∑ x, drag x * v x ^ 2 with Y_eq
  set R := ∑ c, ζ c * ‖r c‖ ^ 2 / μ with R_eq
  have R_same : V * ∑ c, ζ c * ‖r c‖ ^ 2 / (V * μ) = R := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun c _ => by field_simp
  have energy_eq : g.errorEnergy drag v = V * (E / 2 + Y) := rfl
  have whole : V * (E / 2 + Y) ≤ ε₁ + F * e ^ 2 + V * (Y / 2) + (1 + θ / 2) / 2 * R := by
    rw [← energy_eq]
    refine energy.trans ?_
    have := mul_le_mul_of_nonneg_left work V_pos.le
    rw [mul_add, mul_left_comm V ((1 + θ / 2) / 2), R_same] at this
    linarith
  have least := mul_le_mul_of_nonneg_left taken V_pos.le
  have total : V * E + V * Y ≤ (1 + θ) * (q ^ 2 * R + ε + 2 * F * e ^ 2) := by
    have same : (1 + θ) * q ^ 2 = 1 + θ / 2 := by
      rw [q_sq]
      field_simp
    have := min_le_left (ε / 2) (ε / (2 * (K + 1)))
    have rest : 0 ≤ θ * (ε + 2 * F * e ^ 2) := by positivity
    calc _ ≤ (1 + θ / 2) * R + (ε + 2 * F * e ^ 2) := by linarith
      _ ≤ (1 + θ) * q ^ 2 * R + (ε + 2 * F * e ^ 2) + θ * (ε + 2 * F * e ^ 2) := by
        rw [same]
        linarith
      _ = _ := by ring
  have Y_nonneg : 0 ≤ Y := Finset.sum_nonneg fun x _ => mul_nonneg
    (sidesDrag_nonneg nonneg ζ_nonneg (mul_pos V_pos μ_pos) x) (sq_nonneg _)
  have VY_nonneg : 0 ≤ V * Y := mul_nonneg V_pos.le Y_nonneg
  refine max_le ?_ ?_
  · change V * Y ≤ _
    refine le_of_mul_le_mul_left (total.trans' ?_) (by positivity : 0 < 1 + θ)
    linarith
  · rw [div_le_iff₀ (by positivity)]
    have one := mul_le_mul_of_nonneg_left squares V_pos.le
    have two := mul_le_mul_of_nonneg_left total (sq_nonneg H)
    have three : 0 ≤ H ^ 2 * (V * Y) := by positivity
    linarith

end MicroSimulator.FluidGrid
