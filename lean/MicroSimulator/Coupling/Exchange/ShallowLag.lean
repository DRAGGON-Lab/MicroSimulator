module

public import MicroSimulator.Coupling.Exchange.LaggedFlow /- lasting -/
public import MicroSimulator.Flow.Shallow.Convergence /- converges_to_shallow_flows -/
public import MicroSimulator.Flow.Shallow.Forces /- exists_continuous_left -/

/-!
# A shallow flow solved with what the cells did before

The shallow solver gives each site a resistance: that of the gap, and that of the drag of the cells
there, `FluidGrid.siteDrag`. The push of the cells acts at the sites as well, `FluidGrid.sitePush`,
and a face stands for the half site on each side of it. A run pushes with what the cells read of the
last solve, so an error of that solve drives the next one.

Counted by half sites, what the cells return of an error is exactly the work of what they read of
it, `sum_halvesBeside_sitePush_mul`, at the ports as well. So half of what the drag takes of the new
error pays for it, and half is owed to the old one. The gap resists besides, at least by some number
at every site, and the drag has a greatest value. The solve therefore keeps only a share `q² < 1` of
the error before it, whatever the grid, `exists_shallow_lagged_error_le`.
-/

@[expose] public section

open MeasureTheory Set Matrix
open scoped RealInnerProductSpace

namespace MicroSimulator.FluidGrid

variable {κ X σ : Type*} [Fintype κ] {device : Device σ} {g : FluidGrid ℝ} {o : ℝ³}
  {p : κ → g.FluidSite → ℝ} {ζ : κ → ℝ} {m : ℝ}

/-! ### The drag and the push at the sites -/

/-- **The drag at the sites** of cells with the drags `ζ` and the weights `p`, over the volume of a
site and the viscosity, `m = V μ`. -/
noncomputable def siteDrag (g : FluidGrid ℝ) (p : κ → g.FluidSite → ℝ) (ζ : κ → ℝ) (m : ℝ)
    (t : g.shape.Sites) : ℝ :=
  ∑ c, ζ c * g.onSites (p c) t / m

/-- **The push at the sites** of cells that each push by its drag times `r c`. -/
noncomputable def sitePush (g : FluidGrid ℝ) (p : κ → g.FluidSite → ℝ) (ζ : κ → ℝ) (m : ℝ)
    (r : κ → ℝ³) (a : Fin 3) (t : g.shape.Sites) : ℝ :=
  ∑ c, ζ c * r c a * g.onSites (p c) t / m

/-- The drag slows the fluid. -/
theorem siteDrag_nonneg (nonneg : ∀ c t, 0 ≤ p c t) (ζ_nonneg : ∀ c, 0 ≤ ζ c) (m_pos : 0 < m)
    (t : g.shape.Sites) : 0 ≤ g.siteDrag p ζ m t :=
  Finset.sum_nonneg fun c _ => div_nonneg (mul_nonneg (ζ_nonneg c)
    (onSites_nonneg (nonneg c) t)) m_pos.le

/-- The pushes of two velocities add up. -/
theorem sitePush_add (r r' : κ → ℝ³) (a : Fin 3) (t : g.shape.Sites) :
    g.sitePush p ζ m (r + r') a t = g.sitePush p ζ m r a t + g.sitePush p ζ m r' a t := by
  unfold sitePush
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Pi.add_apply, PiLp.add_apply]
  ring

/-- What the half sites beside a face hold adds up. -/
theorem halvesBeside_add (f f' : g.shape.Sites → ℝ) (x : g.shape.Face) :
    g.halvesBeside (f + f') x = g.halvesBeside f x + g.halvesBeside f' x := by
  have each (side : Option g.shape.Sites) :
      side.elim 0 (f + f') = side.elim 0 f + side.elim 0 f' := by cases side <;> simp
  unfold halvesBeside
  rw [each, each]
  ring

/-- A sum over the sites with fluid of what cells do there is one over their weights. -/
private theorem sum_fluid_onSites (p : g.FluidSite → ℝ) (F : g.shape.Sites → ℝ) :
    ∑ t with g.fluid t, g.onSites p t * F t = ∑ t : g.FluidSite, p t * F t := by
  rw [Finset.sum_subtype (p := fun t => g.fluid t = true) _ fun t => by simp]
  exact Finset.sum_congr rfl fun t _ => by simp [onSites, t.2]

/-- **The work of the pushes on velocities** is that on what the cells read of them. -/
theorem sum_halvesBeside_sitePush_mul (r : κ → ℝ³) (e : g.shape.Face → ℝ) :
    ∑ x, e x * g.halvesBeside (g.sitePush p ζ m r x.1) x =
      ∑ c, ζ c * ⟪r c, g.siteRead (p c) e⟫ / m := by
  have work := sum_halvesBeside_mul (g := g) (g.sitePush p ζ m r) e
  simp only [mul_comm (e _)]
  rw [work, Finset.sum_comm]
  have each (a : Fin 3) : ∑ t with g.fluid t, g.sitePush p ζ m r a t *
      ((e ⟨a, g.shape.lowerFace a t⟩ + e ⟨a, g.shape.upperFace a t⟩) / 2) =
        ∑ c, ζ c * r c a / m * g.siteRead (p c) e a := by
    simp only [sitePush, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    have own := sum_fluid_onSites (p c)
      fun t => (e ⟨a, g.shape.lowerFace a t⟩ + e ⟨a, g.shape.upperFace a t⟩) / 2
    change _ = ζ c * r c a / m * ∑ t : g.FluidSite, p c t *
      ((e ⟨a, g.shape.lowerFace a t⟩ + e ⟨a, g.shape.upperFace a t⟩) / 2)
    rw [← own, Finset.mul_sum]
    exact Finset.sum_congr rfl fun t _ => by ring
  rw [Finset.sum_congr rfl fun a _ => each a, Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [PiLp.inner_apply, Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [RCLike.inner_apply, conj_trivial]
  ring

/-- **What the cells read of an error weighs no more than what their drag takes of it.** -/
theorem sum_siteRead_sq_le_halves (nonneg : ∀ c t, 0 ≤ p c t) (sum_le : ∀ c, ∑ t, p c t ≤ 1)
    (ζ_nonneg : ∀ c, 0 ≤ ζ c) (m_pos : 0 < m) (e : g.shape.Face → ℝ) :
    ∑ c, ζ c * ‖g.siteRead (p c) e‖ ^ 2 / m ≤
      ∑ x, g.halvesBeside (g.siteDrag p ζ m) x * e x ^ 2 := by
  let low (a : Fin 3) (t : g.shape.Sites) : ℝ := e ⟨a, g.shape.lowerFace a t⟩
  let high (a : Fin 3) (t : g.shape.Sites) : ℝ := e ⟨a, g.shape.upperFace a t⟩
  have whole : ∑ x, g.halvesBeside (g.siteDrag p ζ m) x * e x ^ 2 =
      ∑ c, ζ c * (∑ a, ∑ t : g.FluidSite, p c t * ((low a t ^ 2 + high a t ^ 2) / 2)) / m := by
    have taken := sum_halvesBeside_mul (g := g) (fun _ => g.siteDrag p ζ m) fun x => e x ^ 2
    rw [taken, Finset.sum_comm]
    have each (a : Fin 3) : ∑ t with g.fluid t, g.siteDrag p ζ m t *
        ((low a t ^ 2 + high a t ^ 2) / 2) = ∑ c, ζ c *
          (∑ t : g.FluidSite, p c t * ((low a t ^ 2 + high a t ^ 2) / 2)) / m := by
      simp only [siteDrag, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c _ => ?_
      have own := sum_fluid_onSites (p c) fun t => (low a t ^ 2 + high a t ^ 2) / 2
      rw [← own, Finset.mul_sum, Finset.sum_div]
      exact Finset.sum_congr rfl fun t _ => by ring
    refine (Finset.sum_congr rfl fun a _ => each a).trans ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun c _ => by rw [Finset.mul_sum, Finset.sum_div]
  rw [whole]
  refine Finset.sum_le_sum fun c _ => div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left ?_ (ζ_nonneg c)) m_pos.le
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_le_sum fun a _ => ?_
  let M (t : g.FluidSite) : ℝ := (low a t + high a t) / 2
  have cauchy : (∑ t, p c t * M t) ^ 2 ≤ (∑ t, p c t) * ∑ t, p c t * M t ^ 2 :=
    Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ (fun t _ => nonneg c t)
      (fun t _ => mul_nonneg (nonneg c t) (sq_nonneg _)) fun t _ => le_of_eq (by ring)
  have squares : 0 ≤ ∑ t, p c t * M t ^ 2 :=
    Finset.sum_nonneg fun t _ => mul_nonneg (nonneg c t) (sq_nonneg _)
  rw [Real.norm_eq_abs, sq_abs]
  refine (cauchy.trans (mul_le_of_le_one_left squares (sum_le c))).trans
    (Finset.sum_le_sum fun t _ => mul_le_mul_of_nonneg_left ?_ (nonneg c t))
  simp only [M]
  linarith [sq_nonneg (low a t - high a t)]

/-- **The work of the cells' pushes on an error** is at most half of what their drag takes of it,
and half of the squares of what they push by. -/
theorem sum_mul_halves_sitePush_le (nonneg : ∀ c t, 0 ≤ p c t) (sum_le : ∀ c, ∑ t, p c t ≤ 1)
    (ζ_nonneg : ∀ c, 0 ≤ ζ c) (m_pos : 0 < m) (e : g.shape.Face → ℝ) (r : κ → ℝ³) :
    ∑ x, e x * g.halvesBeside (g.sitePush p ζ m r x.1) x ≤
      (∑ x, g.halvesBeside (g.siteDrag p ζ m) x * e x ^ 2) / 2 +
        (∑ c, ζ c * ‖r c‖ ^ 2 / m) / 2 := by
  rw [sum_halvesBeside_sitePush_mul]
  have reads := sum_siteRead_sq_le_halves nonneg sum_le ζ_nonneg m_pos e
  have each : ∑ c, ζ c * ⟪r c, g.siteRead (p c) e⟫ / m ≤
      (∑ c, ζ c * ‖g.siteRead (p c) e‖ ^ 2 / m) / 2 + (∑ c, ζ c * ‖r c‖ ^ 2 / m) / 2 := by
    rw [Finset.sum_div, Finset.sum_div, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun c _ => ?_
    have cauchy := real_inner_le_norm (r c) (g.siteRead (p c) e)
    have square := sq_nonneg (‖r c‖ - ‖g.siteRead (p c) e‖)
    have := mul_le_mul_of_nonneg_left (by linarith : ⟪r c, g.siteRead (p c) e⟫ ≤
      (‖g.siteRead (p c) e‖ ^ 2 + ‖r c‖ ^ 2) / 2) (div_nonneg (ζ_nonneg c) m_pos.le)
    calc _ = ζ c / m * ⟪r c, g.siteRead (p c) e⟫ := by ring
      _ ≤ _ := this
      _ = _ := by ring
  linarith

/-! ### The error of a solve -/

/-- **A solve forgets a share of the error before it.** For the shallow flows of a compact family,
such as those of a run at all of its times, there is one share `q² < 1`, and for every `ε` there are
a `δ` and test velocities `φ` of one family within `ε` of the flows. Let a solve on a grid with a
spacing of at most `δ` be driven by the pushes `r` of its cells besides those of the flow. Of its
error against the means of `φ` over the faces there lasts at most `q²` times the squares of `r`, by
the drags of the cells, and what the other errors `e` of the solve add. The cells drag on the fluid
by at most `D`. A solve that any force `lag` drives besides has an error with a bound by `b`, if the
work of this force on the error is at most what the drag takes and `b` times the size of the
error. -/
theorem exists_shallow_lagged_error_le [TopologicalSpace X] [CompactSpace X] [DecidableEq σ]
    {T : Finset σ} (approached : device.IsApproached)
    (bounded : Bornology.IsBounded device.Ω) (few : {i | (device.port i).Nonempty}.Finite)
    (closed : ∀ i, IsCompact (device.port i))
    (apart : ∀ i k, i ≠ k → Disjoint (device.port i) (device.port k)) {gap : ℝ³ → ℝ}
    (measurable : Measurable gap) {least most : ℝ} (least_pos : 0 < least)
    (gap_mem : ∀ x ∈ device.Ω, gap x ∈ Icc least most) {P : X → σ → ℝ} {d : X → ℝ³ → ℝ}
    {s : X → ℝ³ → ℝ³} {u : X → Lp ℝ³ 2 device.volume}
    (continuous_P : ∀ i, Continuous fun t => P t i)
    (continuous_d : ContinuousOn (fun z : X × ℝ³ => d z.1 z.2) (univ ×ˢ closure device.Ω))
    (continuous_s : ContinuousOn (fun z : X × ℝ³ => s z.1 z.2) (univ ×ˢ closure device.Ω))
    (d_nonneg : ∀ t, ∀ x ∈ device.Ω, 0 ≤ d t x) (continuous_u : Continuous u)
    (flow : ∀ t, device.IsShallowFlow T (P t) (fun x => gap x + d t x) (s t) (u t))
    {D μ : ℝ} (D_pos : 0 < D) (μ_pos : 0 < μ) :
    ∃ q ≥ 0, q < 1 ∧ ∃ F ≥ 0, ∃ M > 0, ∃ S ≥ 0, ∀ ε > 0, ∃ δ > 0,
      ∃ Φ : Set (ℝ³ → ℝ³), device.IsTestFamily Φ ∧
      ∀ t, ∀ v, device.Passes v → ‖v - u t‖ ≤ δ → ∃ φ ∈ Φ, ∃ test : device.IsTestVelocity φ,
        ‖device.inFluid (u t) - test.toMotion.fst‖ ≤ ε ∧
        (∀ {g : FluidGrid ℝ} {o : ℝ³} {held lag : g.shape.Face → ℝ} {P' : σ → ℝ}
          {drag γ : g.shape.Sites → ℝ} {pushes : Fin 3 → g.shape.Sites → ℝ} {e b : ℝ}
          {U : g.shape.Face → ℝ} {Q : g.shape.Sites → ℝ}, 0 ≤ e → (∀ t, 0 ≤ drag t) →
            (∀ t, g.fluid t → ∀ x ∈ g.tile o t, |γ t - gap x| ≤ δ) →
              g.IsDriven o device T (P t) (fun i => device.entering i v) P' δ U →
              g.IsShallowSolve o device P' (fun x => gap x + d t x) (s t) (γ + drag) held pushes lag
                δ e U Q →
              (∏ a, g.h a) * ∑ x, (U - g.faceMean o fun a x => φ x a) x * lag x ≤
                g.dragEnergy (g.halvesBeside drag) (U - g.faceMean o fun a x => φ x a) + b *
                  √((∏ a, g.h a) * ∑ x, (U - g.faceMean o fun a x => φ x a) x ^ 2) →
              (∏ a, g.h a) * ∑ x, (U - g.faceMean o fun a x => φ x a) x ^ 2 ≤
                S * (ε + e ^ 2 + b ^ 2)) ∧
        ∀ {g : FluidGrid ℝ} {o : ℝ³} {held : g.shape.Face → ℝ} {P' : σ → ℝ}
          {p : κ → g.FluidSite → ℝ} {ζ : κ → ℝ} {pushes : Fin 3 → g.shape.Sites → ℝ}
          {γ : g.shape.Sites → ℝ} {r : κ → ℝ³} {e : ℝ} {U : g.shape.Face → ℝ}
          {Q : g.shape.Sites → ℝ}, 0 ≤ e → (∀ c t, 0 ≤ p c t) → (∀ c, ∑ t, p c t ≤ 1) →
            (∀ c, 0 ≤ ζ c) → (∀ t, g.siteDrag p ζ ((∏ a, g.h a) * μ) t ≤ D) →
              (∀ t, g.fluid t → ∀ x ∈ g.tile o t, |γ t - gap x| ≤ δ) →
                g.IsDriven o device T (P t) (fun i => device.entering i v) P' δ U →
                g.IsShallowSolve o device P' (fun x => gap x + d t x) (s t)
                  (γ + g.siteDrag p ζ ((∏ a, g.h a) * μ)) held pushes
                    (fun x => g.halvesBeside (g.sitePush p ζ ((∏ a, g.h a) * μ) r x.1) x)
                      δ e U Q →
                  g.lasting M (g.halvesBeside (g.siteDrag p ζ ((∏ a, g.h a) * μ)))
                    (U - g.faceMean o fun a x => φ x a) ≤
                      q ^ 2 * (∑ c, ζ c * ‖r c‖ ^ 2 / μ) + ε + F * e ^ 2 := by
  -- what resists the fluid has a bound, and can be measured where there is fluid
  obtain ⟨B, d_le⟩ := (isCompact_univ.prod bounded.isCompact_closure).exists_bound_of_continuousOn
    continuous_d
  let r₀ (t : X) : ℝ³ → ℝ := device.Ω.indicator fun x => gap x + d t x
  have r₀_eq (t : X) {x : ℝ³} (x_mem : x ∈ device.Ω) : r₀ t x = gap x + d t x :=
    indicator_of_mem x_mem _
  have r₀_measurable (t : X) : Measurable (r₀ t) := by
    have here : ContinuousOn (d t) device.Ω :=
      continuous_d.comp (f := fun x : ℝ³ => (t, x)) (by fun_prop)
        fun x x_mem => ⟨mem_univ t, subset_closure x_mem⟩
    have split : r₀ t = device.Ω.indicator gap + device.Ω.indicator (d t) :=
      indicator_add _ _ _
    rw [split]
    refine (measurable.indicator device.open_Ω.measurableSet).add ?_
    classical
    rw [← piecewise_eq_indicator]
    exact here.measurable_piecewise continuousOn_const device.open_Ω.measurableSet
  have most_nonneg : 0 ≤ |most| + |B| := by positivity
  have r₀_mem (t : X) (x : ℝ³) (x_mem : x ∈ device.Ω) : r₀ t x ∈ Icc 0 (|most| + |B|) := by
    have own := gap_mem x x_mem
    have other := d_nonneg t x x_mem
    have le := (le_abs_self _).trans (d_le (t, x) ⟨mem_univ t, subset_closure x_mem⟩)
    rw [r₀_eq t x_mem]
    exact ⟨by linarith [own.1], add_le_add (own.2.trans (le_abs_self _)) (le.trans (le_abs_self _))⟩
  obtain ⟨f, continuous_f, left⟩ := Device.exists_continuous_left bounded measurable
    (fun x x_mem => abs_le.mpr ⟨by linarith [(gap_mem x x_mem).1, (gap_mem x x_mem).2],
      (gap_mem x x_mem).2⟩) continuous_d continuous_s continuous_u
  obtain ⟨F, F_nonneg, solved⟩ := converges_to_shallow_flows (T := T) (P := P) (r := r₀) (s := s)
    (u := u) (f := f) approached bounded few closed apart continuous_P continuous_u continuous_f
      r₀_measurable least_pos most_nonneg r₀_mem (fun t => by
        obtain ⟨flows, ψ, stands, law⟩ := flow t
        refine ⟨flows, ψ, stands, fun w w_mem leaves still => ?_⟩
        refine (setIntegral_congr_fun device.open_Ω.measurableSet fun x x_mem => ?_).trans
          (law w w_mem leaves still)
        simp only [r₀_eq t x_mem]) fun t => by
          filter_upwards [left t, ae_restrict_mem device.open_Ω.measurableSet] with x x_eq x_mem
          rw [x_eq, r₀_eq t x_mem]
  -- the gap takes at least this times what the drag takes
  let θ : ℝ := least / (2 * D)
  have θ_pos : 0 < θ := by positivity
  let q : ℝ := √(1 / (1 + θ))
  have q_sq : q ^ 2 = 1 / (1 + θ) := Real.sq_sqrt (by positivity)
  have q_lt : q < 1 := by
    rw [Real.sqrt_lt' one_pos, one_pow, div_lt_one (by positivity)]
    linarith
  refine ⟨q, Real.sqrt_nonneg _, q_lt, 2 * F, by positivity, 4 * (1 + θ) / least, by positivity,
    16 * (1 + F) / least + 64 / least ^ 2, by positivity, fun ε ε_pos => ?_⟩
  obtain ⟨δ, δ_pos, Φ, family, near⟩ := solved (ε / 2) (half_pos ε_pos)
  refine ⟨min δ (least / 4), by positivity, Φ, family, fun t v passes v_near => ?_⟩
  obtain ⟨φ, φ_mem, test, close, energy⟩ := near t v passes (v_near.trans (min_le_left _ _))
  -- the energy of an error, whatever drives the solve
  have shared {g : FluidGrid ℝ} {o : ℝ³} {held lag : g.shape.Face → ℝ} {P' : σ → ℝ}
      {S γ : g.shape.Sites → ℝ} {pushes : Fin 3 → g.shape.Sites → ℝ} {e : ℝ}
      {U : g.shape.Face → ℝ} {Q : g.shape.Sites → ℝ} (e_nonneg : 0 ≤ e) (S_nonneg : ∀ t, 0 ≤ S t)
      (γ_near : ∀ t, g.fluid t → ∀ x ∈ g.tile o t, |γ t - gap x| ≤ min δ (least / 4))
      (driven : g.IsDriven o device T (P t) (fun i => device.entering i v) P' (min δ (least / 4)) U)
      (solve : g.IsShallowSolve o device P' (fun x => gap x + d t x) (s t) (γ + S) held pushes lag
        (min δ (least / 4)) e U Q) :
      least / 4 * g.size (U - g.faceMean o fun a x => φ x a) ^ 2 +
        g.dragEnergy (g.halvesBeside S) (U - g.faceMean o fun a x => φ x a) ≤ ε / 2 + F * e ^ 2 +
          (∏ a, g.h a) * ∑ x, (U - g.faceMean o fun a x => φ x a) x * lag x ∧
      (∏ a, g.h a) * ∑ x, (U - g.faceMean o fun a x => φ x a) x ^ 2 ≤
        2 * g.size (U - g.faceMean o fun a x => φ x a) ^ 2 := by
    have h_pos := solve.h_pos
    have V_pos : 0 < ∏ a, g.h a := Finset.prod_pos fun a _ => h_pos a
    have γ_ge (t : g.shape.Sites) (fluid : g.fluid t) : 3 / 4 * least ≤ γ t := by
      obtain ⟨x, x_mem⟩ : (g.tile o t).Nonempty := nonempty_of_measureReal_ne_zero (μ := volume)
        (by rw [volume_tile h_pos]; exact V_pos.ne')
      have one := (abs_le.mp ((γ_near t fluid x x_mem).trans (min_le_right _ _))).1
      have two := (gap_mem x (solve.fills.inside t fluid x_mem)).1
      linarith
    have energy := energy e_nonneg (fun t fluid => add_nonneg (by linarith [γ_ge t fluid])
      (S_nonneg t)) (driven.mono (min_le_left _ _)) ({ solve with
        resists := fun t fluid x x_mem => by
          rw [r₀_eq _ (solve.fills.inside t fluid x_mem)]
          exact solve.resists t fluid x x_mem }.mono (min_le_left _ _))
    set E := U - g.faceMean o fun a x => φ x a with E_def
    have taken : 3 / 4 * least * g.size E ^ 2 + g.dragEnergy (g.halvesBeside S) E ≤
        (∏ a, g.h a) * ∑ x, g.halvesBeside (γ + S) x * E x ^ 2 := by
      have own := mul_size_sq_le h_pos γ_ge E
      simp only [halvesBeside_add, add_mul, Finset.sum_add_distrib, mul_add]
      exact add_le_add own le_rfl
    change (∏ a, g.h a) * ∑ x, g.halvesBeside (γ + S) x * E x ^ 2 ≤ least / 2 * g.size E ^ 2 +
      ε / 2 + F * e ^ 2 + (∏ a, g.h a) * ∑ x, E x * lag x at energy
    refine ⟨by linarith, ?_⟩
    exact solve.fills.sum_sq_le_size h_pos solve.wide fun x still => by
      simp [E_def, faceMean, still, solve.idle x still]
  refine ⟨φ, φ_mem, test, close.trans (half_le_self ε_pos.le), fun {g o held lag P' drag γ pushes e
    b U Q} e_nonneg drag_nonneg γ_near driven solve work => ?_, fun {g o held P' p ζ pushes γ r e U
      Q} e_nonneg nonneg sum_le ζ_nonneg drag_le γ_near driven solve => ?_⟩
  · obtain ⟨energy, squares⟩ := shared e_nonneg drag_nonneg γ_near driven solve
    have V_nonneg : 0 ≤ ∏ a, g.h a := Finset.prod_nonneg fun a _ => (solve.h_pos a).le
    set Y := (∏ a, g.h a) * ∑ x, (U - g.faceMean o fun a x => φ x a) x ^ 2
    have Y_nonneg : 0 ≤ Y := mul_nonneg V_nonneg (Finset.sum_nonneg fun x _ => sq_nonneg _)
    have whole : √Y ^ 2 ≤ 8 / least * (ε + F * e ^ 2) + 8 / least * b * √Y := by
      rw [Real.sq_sqrt Y_nonneg]
      have := mul_le_mul_of_nonneg_left (energy.trans (add_le_add_right work _))
        (by positivity : 0 ≤ 8 / least)
      have same : 8 / least * (least / 4 * g.size (U - g.faceMean o fun a x => φ x a) ^ 2) =
          2 * g.size (U - g.faceMean o fun a x => φ x a) ^ 2 := by
        field_simp
        ring
      have rest : 0 ≤ 8 / least * (ε / 2) := by positivity
      rw [mul_add, same] at this
      linarith
    have total := sq_le_of_le_add_mul whole
    rw [Real.sq_sqrt Y_nonneg] at total
    refine total.trans ?_
    have one : 0 ≤ 16 / least * (F * (ε + b ^ 2) + e ^ 2 + b ^ 2) := by positivity
    have two : 0 ≤ 64 / least ^ 2 * (ε + e ^ 2) := by positivity
    have parts : (16 * (1 + F) / least + 64 / least ^ 2) * (ε + e ^ 2 + b ^ 2) =
        2 * (8 / least * (ε + F * e ^ 2)) + (8 / least * b) ^ 2 +
          16 / least * (F * (ε + b ^ 2) + e ^ 2 + b ^ 2) + 64 / least ^ 2 * (ε + e ^ 2) := by
      field_simp
      ring
    linarith
  set V := ∏ a, g.h a
  have h_pos := solve.h_pos
  have V_pos : 0 < V := Finset.prod_pos fun a _ => h_pos a
  have m_pos : 0 < V * μ := mul_pos V_pos μ_pos
  set S := g.siteDrag p ζ (V * μ) with S_eq
  have S_nonneg := siteDrag_nonneg (g := g) nonneg ζ_nonneg m_pos
  obtain ⟨energy, squares⟩ := shared e_nonneg S_nonneg γ_near driven solve
  set E := U - g.faceMean o fun a x => φ x a with E_def
  set Y := V * ∑ x, g.halvesBeside S x * E x ^ 2 with Y_eq
  set Z := g.size E ^ 2
  set R := ∑ c, ζ c * ‖r c‖ ^ 2 / μ
  change least / 4 * Z + Y ≤ ε / 2 + F * e ^ 2 +
    V * ∑ x, E x * g.halvesBeside (g.sitePush p ζ (V * μ) r x.1) x at energy
  have Y_le : Y ≤ D * Z := by
    have most := mul_size_sq_le h_pos (rough := fun t => D - S t) (least := 0)
      (fun t _ => sub_nonneg.mpr (drag_le t)) E
    have split : (fun _ => D : g.shape.Sites → ℝ) = (fun t => D - S t) + S := by
      funext t
      simp
    have whole := sum_halvesBeside_mul (g := g) (fun _ _ => D) fun x => E x ^ 2
    have ones := sum_halvesBeside_mul (g := g) (fun _ => 1) fun x => E x ^ 2
    have scaled : V * ∑ x, g.halvesBeside (fun _ => D) x * E x ^ 2 = D * Z := by
      have energy : 0 ≤ V * ∑ x, g.halvesBeside 1 x * E x ^ 2 :=
        mul_nonneg V_pos.le (Finset.sum_nonneg fun x _ => mul_nonneg
          (halvesBeside_nonneg (fun _ _ => zero_le_one) x) (sq_nonneg _))
      simp only [Z, size]
      rw [Real.sq_sqrt energy, whole, ones, mul_left_comm D]
      simp only [Pi.one_apply, one_mul, Finset.mul_sum]
    rw [split] at scaled
    simp only [halvesBeside_add, add_mul, Finset.sum_add_distrib, mul_add] at scaled
    linarith
  have work : V * ∑ x, E x * g.halvesBeside (g.sitePush p ζ (V * μ) r x.1) x ≤
      Y / 2 + R / 2 := by
    have own := mul_le_mul_of_nonneg_left
      (sum_mul_halves_sitePush_le nonneg sum_le ζ_nonneg m_pos E r) V_pos.le
    have R_same : V * ∑ c, ζ c * ‖r c‖ ^ 2 / (V * μ) = R := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun c _ => by field_simp
    refine own.trans_eq ?_
    rw [mul_add, ← mul_div_assoc, ← mul_div_assoc, R_same]
  have total : least / 2 * Z + Y ≤ R + ε + 2 * F * e ^ 2 := by linarith
  have R_nonneg : 0 ≤ R :=
    Finset.sum_nonneg fun c _ => div_nonneg (mul_nonneg (ζ_nonneg c) (sq_nonneg _)) μ_pos.le
  have Y_nonneg : 0 ≤ Y := mul_nonneg V_pos.le (Finset.sum_nonneg fun x _ =>
    mul_nonneg (halvesBeside_nonneg (fun t _ => S_nonneg t) x) (sq_nonneg _))
  have shared : (R + ε + 2 * F * e ^ 2) / (1 + θ) ≤ q ^ 2 * R + ε + 2 * F * e ^ 2 := by
    have rest : (ε + 2 * F * e ^ 2) / (1 + θ) ≤ ε + 2 * F * e ^ 2 :=
      div_le_self (by positivity) (by linarith)
    rw [q_sq, add_assoc, add_div, div_mul_eq_mul_div, one_mul, add_assoc]
    exact add_le_add le_rfl rest
  refine le_trans (max_le ?_ ?_) shared
  · change Y ≤ _
    rw [le_div_iff₀ (by positivity)]
    have : θ * Y ≤ least / 2 * Z := by
      refine (mul_le_mul_of_nonneg_left Y_le θ_pos.le).trans_eq ?_
      simp only [θ]
      field_simp
    linarith
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : V * (∑ x, E x ^ 2) * (1 + θ) ≤ 2 * Z * (1 + θ) :=
      mul_le_mul_of_nonneg_right squares (by positivity)
    refine this.trans ?_
    have scaled : (R + ε + 2 * F * e ^ 2) * (4 * (1 + θ) / least) =
        (4 * (1 + θ) / least) * (R + ε + 2 * F * e ^ 2) := mul_comm _ _
    rw [scaled]
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (total.trans' (le_add_of_nonneg_right
      Y_nonneg)) (by positivity))
    field_simp
    ring

end MicroSimulator.FluidGrid
