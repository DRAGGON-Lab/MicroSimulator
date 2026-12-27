module

public import MicroSimulator.Coupling.Exchange.ShallowLag /- exists_shallow_lagged_error_le -/

/-!
# Flows of either kind among cells

A document says in one of two ways how the walls of a device hold the fluid. In a flow that is
resolved over the depth the fluid clings to every wall, and viscosity resists its shear. In a
shallow flow it slips along the side walls, and the floor and the ceiling resist it at each place. A
`Grip` is one of these. It decides what a flow of the model is, `Grip.IsFlow`, and what forces a
solve of it on a grid balances, `FluidGrid.Balances`.

A run treats the two alike. It gives the solve the drag of its cells on the new velocity, and the
push that they made of what they read of the last one. Whichever solver it uses, the solve is near
the flow of the model but for a share of the error before it, `Grip.exists_lagged_error_le`. So a
colony and its flow can be followed without asking which kind of flow it is.
-/

@[expose] public section

open MeasureTheory Set Matrix

namespace MicroSimulator

/-- **How the walls of a device hold the fluid.** -/
inductive Grip where
  /-- it clings to every wall, and viscosity resists its shear -/
  | clings
  /-- it slips along the side walls, and the floor and the ceiling resist it by the `gap` at each
  place, over the viscosity -/
  | slips (gap : ℝ³ → ℝ)

namespace Grip

variable {σ : Type*} (grip : Grip) (device : Device σ)

/-- **A device suits a grip** if smooth velocities that vanish near its walls come near all motions
that the walls admit. What a gap resists has two positive bounds. -/
def Suits (axis : σ → Fin 3) : Prop :=
  match grip with
  | clings => device.IsSnug axis
  | slips gap => device.IsApproached ∧ Measurable gap ∧
      ∃ least most, 0 < least ∧ ∀ x ∈ device.Ω, gap x ∈ Icc least most

/-- **The motions that the walls admit.** -/
def motions : Set device.VelocityField :=
  match grip with
  | clings => device.clinging
  | slips _ => {w | device.Passes w.fst}

/-- **A flow among cells** that drag on it by `d` and push it by `s`. -/
def IsFlow [DecidableEq σ] (T : Finset σ) (P : σ → ℝ) (d : ℝ³ → ℝ) (s : ℝ³ → ℝ³)
    (u : device.VelocityField) : Prop :=
  match grip with
  | clings => device.IsWeakFlow T P d s u
  | slips gap => device.IsShallowFlow T P (fun x => gap x + d x) s u.fst

end Grip

namespace FluidGrid

variable {κ X σ : Type*} [Fintype κ] {device : Device σ} {axis : σ → Fin 3} {g : FluidGrid ℝ}
  {o : ℝ³} {p : κ → g.FluidSite → ℝ} {ζ : κ → ℝ} {m : ℝ}

/-- **The drag of the cells on the faces**: the mean of what is beside a face where the fluid clings
to the walls, and what the half sites there hold where it slips. -/
noncomputable def dragBy (g : FluidGrid ℝ) (grip : Grip) (p : κ → g.FluidSite → ℝ) (ζ : κ → ℝ)
    (m : ℝ) : g.shape.Face → ℝ :=
  match grip with
  | .clings => g.sidesDrag p ζ m
  | .slips _ => g.halvesBeside (g.siteDrag p ζ m)

/-- **The forces of a solve balance** up to `d` on every face that carries flow, for cells that are
fed the velocities `fed`. In a shallow flow each site resists by a number near what the gap does
there. -/
def Balances (g : FluidGrid ℝ) (grip : Grip) (o : ℝ³) (p : κ → g.FluidSite → ℝ) (ζ : κ → ℝ) (m : ℝ)
    (held : g.shape.Face → ℝ) (fed : κ → ℝ³) (d : ℝ) (U : g.shape.Face → ℝ)
    (Q : g.shape.Sites → ℝ) : Prop :=
  match grip with
  | .clings => ∀ x, g.carries x → |(g.A (g.sidesDrag p ζ m) *ᵥ U + g.G *ᵥ Q) x -
      (g.force 0 held 0 x + g.sidesPush p ζ m fed x)| ≤ d
  | .slips gap => ∃ γ : g.shape.Sites → ℝ,
      (∀ t, g.fluid t → ∀ x ∈ g.tile o t, |γ t - gap x| ≤ d) ∧
        ∀ x, g.carries x → |g.halvesBeside (γ + g.siteDrag p ζ m) x * U x + (g.G *ᵥ Q) x -
          (g.force 0 held 0 x + g.halvesBeside (g.sitePush p ζ m fed x.1) x)| ≤ d

/-- Forces that balance up to little balance up to more. -/
theorem Balances.mono {grip : Grip} {held : g.shape.Face → ℝ} {fed : κ → ℝ³} {d d' : ℝ}
    {U : g.shape.Face → ℝ} {Q : g.shape.Sites → ℝ}
    (balances : g.Balances grip o p ζ m held fed d U Q) (le : d ≤ d') :
    g.Balances grip o p ζ m held fed d' U Q := by
  cases grip with
  | clings => exact fun x carries => (balances x carries).trans le
  | slips gap =>
    obtain ⟨γ, near, law⟩ := balances
    exact ⟨γ, fun t fluid x x_mem => (near t fluid x x_mem).trans le,
      fun x carries => (law x carries).trans le⟩

/-- **A solve for a flow of the model** whose cells drag on it by `d` and push it by `s`. The cells
of the solve have the drags `ζ` and the weights `p`. They are fed the velocities `v`, and `r`
besides, which drive the solve and not the flow. -/
def IsSolveBy (g : FluidGrid ℝ) (grip : Grip) (o : ℝ³) (device : Device σ) (axis : σ → Fin 3)
    (P : σ → ℝ) (d : ℝ³ → ℝ) (s : ℝ³ → ℝ³) (p : κ → g.FluidSite → ℝ) (ζ : κ → ℝ) (m : ℝ)
    (held : g.shape.Face → ℝ) (v r : κ → ℝ³) (H δ e : ℝ) (U : g.shape.Face → ℝ)
    (Q : g.shape.Sites → ℝ) : Prop :=
  match grip with
  | .clings => g.IsSolveOver o device axis P d s (g.sidesDrag p ζ m) held (g.sitePush p ζ m v)
      (g.sidesPush p ζ m r) H δ e U Q
  | .slips gap => ∃ γ : g.shape.Sites → ℝ,
      (∀ t, g.fluid t → ∀ x ∈ g.tile o t, |γ t - gap x| ≤ δ) ∧
        g.IsShallowSolve o device P (fun x => gap x + d x) s (γ + g.siteDrag p ζ m) held
          (g.sitePush p ζ m v) (fun x => g.halvesBeside (g.sitePush p ζ m r x.1) x) δ e U Q

/-- The drag slows the fluid. -/
theorem dragBy_nonneg (grip : Grip) (nonneg : ∀ c t, 0 ≤ p c t) (ζ_nonneg : ∀ c, 0 ≤ ζ c)
    (m_pos : 0 < m) (x : g.shape.Face) : 0 ≤ g.dragBy grip p ζ m x := by
  cases grip with
  | clings => exact sidesDrag_nonneg nonneg ζ_nonneg m_pos x
  | slips gap => exact halvesBeside_nonneg (fun t _ => siteDrag_nonneg nonneg ζ_nonneg m_pos t) x

/-- **What the cells read of an error weighs no more than what their drag takes of it.** -/
theorem sum_siteRead_sq_le_dragBy (grip : Grip) (nonneg : ∀ c t, 0 ≤ p c t)
    (sum_le : ∀ c, ∑ t, p c t ≤ 1) (ζ_nonneg : ∀ c, 0 ≤ ζ c) (m_pos : 0 < m)
    (e : g.shape.Face → ℝ) :
    ∑ c, ζ c * ‖g.siteRead (p c) e‖ ^ 2 / m ≤ ∑ x, g.dragBy grip p ζ m x * e x ^ 2 := by
  cases grip with
  | clings => exact sum_siteRead_sq_le nonneg sum_le ζ_nonneg m_pos e
  | slips gap => exact sum_siteRead_sq_le_halves nonneg sum_le ζ_nonneg m_pos e

/-- The drag on a face is at most the greatest at a site. -/
private theorem sidesDrag_le_of_site {D : ℝ} (D_nonneg : 0 ≤ D)
    (le : ∀ t, g.siteDrag p ζ m t ≤ D) (x : g.shape.Face) : g.sidesDrag p ζ m x ≤ D := by
  have same : g.sidesDrag p ζ m x = g.meanBeside (g.siteDrag p ζ m) x := by
    have sums := meanBeside_sum (fun c => ζ c / m) (fun c => g.onSites (p c)) x
    have own : g.siteDrag p ζ m = fun t => ∑ c, ζ c / m * g.onSites (p c) t :=
      funext fun t => Finset.sum_congr rfl fun c _ => by ring
    rw [own, sums]
    exact Finset.sum_congr rfl fun c _ => by ring
  rw [same]
  unfold meanBeside
  split
  · rename_i below above _ _
    linarith [le below, le above]
  · exact le _
  · exact le _
  · exact D_nonneg

/-- **A solve forgets a share of the error before it**, whichever way the walls hold the fluid. For
the flows of a compact family, such as those of a run at all of its times, there is one share
`q² < 1`, and for every `ε` there are a `δ` and test velocities `φ` of one family within `ε` of the
flows, such that two things hold on every grid with a spacing of at most `δ`. A cell reads of the
means of `φ` over the faces what it reads of the flow, up to `ε`. And let a solve be driven by the
pushes `r` of its cells besides those of the flow. Of its error against these means there lasts at
most `q²` times the squares of `r`, by the drags of the cells, and what the other errors `e` of the
solve add. -/
theorem _root_.MicroSimulator.Grip.exists_lagged_error_le [TopologicalSpace X] [CompactSpace X]
    [DecidableEq σ] {T : Finset σ} (grip : Grip) (suits : grip.Suits device axis)
    (bounded : Bornology.IsBounded device.Ω) (few : {i | (device.port i).Nonempty}.Finite)
    (closed : ∀ i, IsCompact (device.port i))
    (apart : ∀ i k, i ≠ k → Disjoint (device.port i) (device.port k))
    (lies : device.LiesAcross axis) {P : X → σ → ℝ} {d : X → ℝ³ → ℝ} {s : X → ℝ³ → ℝ³}
    {u : X → device.VelocityField} (continuous_P : ∀ i, Continuous fun t => P t i)
    (continuous_d : ContinuousOn (fun z : X × ℝ³ => d z.1 z.2) (univ ×ˢ closure device.Ω))
    (continuous_s : ContinuousOn (fun z : X × ℝ³ => s z.1 z.2) (univ ×ˢ closure device.Ω))
    (d_nonneg : ∀ t, ∀ x ∈ device.Ω, 0 ≤ d t x)
    (continuous_u : Continuous u) (flow : ∀ t, grip.IsFlow device T (P t) (d t) (s t) (u t))
    {H W D μ : ℝ} (H_pos : 0 < H) (W_nonneg : 0 ≤ W) (D_pos : 0 < D) (μ_pos : 0 < μ) :
    ∃ q ≥ 0, q < 1 ∧ ∃ F ≥ 0, ∃ M > 0, ∀ ε > 0, ∃ δ > 0,
      ∃ Φ : Set (ℝ³ → ℝ³), device.IsTestFamily Φ ∧
      ∀ t, ∀ v ∈ grip.motions device, ‖v - u t‖ ≤ δ → ∃ φ ∈ Φ,
        (∃ test : device.IsTestVelocity φ,
          ‖test.toMotion.fst - device.inFluid (u t).fst‖ ≤ ε) ∧
        ∀ {g : FluidGrid ℝ} {o : ℝ³} {held : g.shape.Face → ℝ} {P' : σ → ℝ},
        (∀ a, 0 < g.h a) → ∑ a, g.h a ≤ δ → g.IsLaidOver o device axis P' held →
          (∀ (kernel : Kernel device) (rod : Rod) (p : g.FluidSite → ℝ),
            (∀ x, kernel.w rod x ≤ W) → g.Weighs o device (kernel.w rod) δ p →
              ‖g.siteRead p (g.faceMean o fun a x => φ x a) - kernel.read rod (u t).fst‖ ≤ ε) ∧
          ∀ {p : κ → g.FluidSite → ℝ} {ζ : κ → ℝ} {v' r : κ → ℝ³} {e : ℝ} {U : g.shape.Face → ℝ}
            {Q : g.shape.Sites → ℝ}, 0 ≤ e → (∀ c t, 0 ≤ p c t) → (∀ c, ∑ t, p c t ≤ 1) →
              (∀ c t, p c t ≤ (∏ a, g.h a) * (W + 1)) → (∀ c, 0 ≤ ζ c) →
                (∀ t, g.siteDrag p ζ ((∏ a, g.h a) * μ) t ≤ D) →
                  g.IsDriven o device T (P t) (fun i => device.entering i v.fst) P' δ U →
                  g.IsSolveBy grip o device axis P' (d t) (s t) p ζ ((∏ a, g.h a) * μ) held v' r H
                    δ e U Q →
                      g.lasting M (g.dragBy grip p ζ ((∏ a, g.h a) * μ))
                        (U - g.faceMean o fun a x => φ x a) ≤
                          q ^ 2 * (∑ c, ζ c * ‖r c‖ ^ 2 / μ) + ε + F * e ^ 2 := by
  cases grip with
  | clings =>
    obtain ⟨q, q_nonneg, q_lt, F, F_nonneg, M, M_pos, solved⟩ :=
      FluidGrid.exists_lagged_error_le (κ := κ) suits bounded few closed apart lies continuous_P
        continuous_d continuous_s continuous_u flow H_pos W_nonneg D_pos μ_pos
    refine ⟨q, q_nonneg, q_lt, F, F_nonneg, M, M_pos, fun ε ε_pos => ?_⟩
    obtain ⟨δ, δ_pos, Φ, family, near⟩ := solved ε ε_pos
    refine ⟨δ, δ_pos, Φ, family, fun t v v_mem v_near => ?_⟩
    obtain ⟨φ, φ_mem, ⟨test, close⟩, all⟩ := near t v v_mem v_near
    refine ⟨φ, φ_mem, ⟨test, ?_⟩, fun {g o held P'} h_pos h_le laid =>
      ⟨(all h_pos h_le laid).1, fun {p ζ v' r e U Q} e_nonneg nonneg sum_le p_le ζ_nonneg drag_le
        driven solve => (all h_pos h_le laid).2 e_nonneg nonneg sum_le p_le ζ_nonneg
          (sidesDrag_le_of_site D_pos.le drag_le) driven solve⟩⟩
    have own : device.inFluid test.toMotion.fst = test.toMotion.fst :=
      Device.inFluid_eq_self (test.coeFn_fst.mono fun x x_eq outside => by
        rw [x_eq, indicator_of_notMem outside])
    rw [← own, ← map_sub]
    exact (Device.norm_inFluid_le _).trans ((Device.norm_pace_le (test.toMotion - u t)).trans close)
  | slips gap =>
    obtain ⟨approached, measurable, least, most, least_pos, gap_mem⟩ := suits
    obtain ⟨q, q_nonneg, q_lt, F, F_nonneg, M, M_pos, solved⟩ :=
      exists_shallow_lagged_error_le (κ := κ) (T := T) approached bounded few closed apart
        measurable least_pos gap_mem continuous_P continuous_d continuous_s d_nonneg
          (Device.pace.continuous.comp continuous_u) flow D_pos μ_pos
    obtain ⟨K, K_nonneg, reads⟩ := exists_norm_siteRead_sub_le (axis := axis) bounded W_nonneg
    refine ⟨q, q_nonneg, q_lt, F, F_nonneg, M, M_pos, fun ε ε_pos => ?_⟩
    let ε₁ : ℝ := min ε (ε / (2 * (K + 1)))
    have ε₁_pos : 0 < ε₁ := by positivity
    have ε₁_le : ε₁ ≤ ε := min_le_left _ _
    have ε₁_small : K * ε₁ ≤ ε / 2 := by
      refine (mul_le_mul (by linarith : K ≤ K + 1) (min_le_right _ _) ε₁_pos.le
        (by positivity)).trans_eq ?_
      field_simp
    obtain ⟨δ₁, δ₁_pos, Φ, family, near⟩ := solved ε₁ ε₁_pos
    obtain ⟨δ₂, δ₂_pos, read⟩ := reads family (ε / 2) (half_pos ε_pos)
    refine ⟨min δ₁ δ₂, by positivity, Φ, family, fun t v v_mem v_near => ?_⟩
    obtain ⟨φ, φ_mem, test, close, error⟩ := near t v.fst v_mem
      ((Device.norm_pace_le (v - u t)).trans (v_near.trans (min_le_left _ _)))
    refine ⟨φ, φ_mem, ⟨test, by
      rw [norm_sub_rev]
      exact close.trans ε₁_le⟩, fun {g o held P'} h_pos h_le laid => ⟨fun kernel rod p w_le
        weighs => ?_, fun {p ζ v' r e U Q} e_nonneg nonneg sum_le _ ζ_nonneg drag_le driven
          solve => ?_⟩⟩
    · have off := read φ φ_mem test h_pos (h_le.trans (min_le_right _ _)) laid kernel rod p w_le
        (weighs.mono h_pos (min_le_right _ _)) (g.faceMean o fun a x => φ x a)
          (device.inFluid (u t).fst)
      rw [kernel.read_inFluid] at off
      refine off.trans ?_
      simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        Finset.sum_const_zero, mul_zero, Real.sqrt_zero, zero_add]
      have := mul_le_mul_of_nonneg_left close K_nonneg
      change K * ‖device.inFluid (u t).fst - test.toMotion.fst‖ ≤ _ at this
      linarith
    · obtain ⟨γ, γ_near, solve⟩ := solve
      refine (error e_nonneg nonneg sum_le ζ_nonneg drag_le
        (fun t fluid x x_mem => (γ_near t fluid x x_mem).trans (min_le_left _ _))
          (driven.mono (min_le_left _ _)) (solve.mono (min_le_left _ _))).trans ?_
      linarith

end FluidGrid

end MicroSimulator
