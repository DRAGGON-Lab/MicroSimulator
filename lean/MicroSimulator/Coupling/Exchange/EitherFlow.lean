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
push that they made of what they read of the last one. It may also keep these for a few steps, and
so they are given as fields on the sites. Whichever solver it uses, the solve is near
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

/-- **What a field of the sites is on the faces**: the mean of what is beside a face where the fluid
clings to the walls, and what the half sites there hold where it slips. -/
noncomputable def onFaces (g : FluidGrid ℝ) (grip : Grip) (f : g.shape.Sites → ℝ) :
    g.shape.Face → ℝ :=
  match grip with
  | .clings => g.meanBeside f
  | .slips _ => g.halvesBeside f

/-- On the faces a field is between two numbers that it is between on the sites, if one of them is
not positive and the other not negative. -/
theorem onFaces_mem {f : g.shape.Sites → ℝ} {a b : ℝ} (a_le : a ≤ 0) (b_ge : 0 ≤ b)
    (mem : ∀ t, g.fluid t → f t ∈ Icc a b) (grip : Grip) (x : g.shape.Face) :
    g.onFaces grip f x ∈ Icc a b := by
  have each (side : Option g.shape.Sites) : (side.filter g.fluid).elim 0 f ∈ Icc a b := by
    cases side with
    | none => exact ⟨a_le, b_ge⟩
    | some t =>
      by_cases fluid : g.fluid t
      · simpa [Option.filter, fluid] using mem t fluid
      · simpa [Option.filter, fluid] using ⟨a_le, b_ge⟩
  have low := each (g.shape.lowerSite x.1 x.2)
  have high := each (g.shape.upperSite x.1 x.2)
  cases grip with
  | slips gap =>
    unfold onFaces halvesBeside
    exact ⟨by linarith [low.1, high.1], by linarith [low.2, high.2]⟩
  | clings =>
    change g.meanBeside f x ∈ Icc a b
    unfold meanBeside
    split
    · rename_i below above
      rw [below] at low
      rw [above] at high
      simp only [Option.elim_some] at low high
      exact ⟨by linarith [low.1, high.1], by linarith [low.2, high.2]⟩
    · rename_i below above
      simpa [below] using low
    · rename_i below above
      simpa [above] using high
    · exact ⟨a_le, b_ge⟩

/-- The difference of two fields goes to the faces as they do. -/
theorem onFaces_sub (grip : Grip) (f f' : g.shape.Sites → ℝ) (x : g.shape.Face) :
    g.onFaces grip (f - f') x = g.onFaces grip f x - g.onFaces grip f' x := by
  cases grip with
  | slips gap =>
    have each (side : Option g.shape.Sites) :
        side.elim 0 (f - f') = side.elim 0 f - side.elim 0 f' := by cases side <;> simp
    simp only [onFaces, halvesBeside, each]
    ring
  | clings =>
    change g.meanBeside (f - f') x = g.meanBeside f x - g.meanBeside f' x
    unfold meanBeside
    split <;> first | (simp only [Pi.sub_apply]; ring) | simp

/-- **The drag of the cells on the faces.** -/
noncomputable def dragBy (g : FluidGrid ℝ) (grip : Grip) (p : κ → g.FluidSite → ℝ) (ζ : κ → ℝ)
    (m : ℝ) : g.shape.Face → ℝ :=
  g.onFaces grip (g.siteDrag p ζ m)

/-- **The push of the cells on the faces**, of which each pushes by its drag times `r c`. -/
noncomputable def pushBy (g : FluidGrid ℝ) (grip : Grip) (p : κ → g.FluidSite → ℝ) (ζ : κ → ℝ)
    (m : ℝ) (r : κ → ℝ³) (x : g.shape.Face) : ℝ :=
  g.onFaces grip (g.sitePush p ζ m r x.1) x

/-- Where the fluid clings to the walls, the drag on a face is the mean of the cells' beside it. -/
theorem dragBy_clings : g.dragBy .clings p ζ m = g.sidesDrag p ζ m := by
  funext x
  have own : g.siteDrag p ζ m = fun t => ∑ c, ζ c / m * g.onSites (p c) t :=
    funext fun t => Finset.sum_congr rfl fun c _ => by ring
  change g.meanBeside (g.siteDrag p ζ m) x = _
  rw [own, meanBeside_sum (fun c => ζ c / m) (fun c => g.onSites (p c)) x]
  exact Finset.sum_congr rfl fun c _ => by ring

/-- So is the push. -/
theorem pushBy_clings (r : κ → ℝ³) : g.pushBy .clings p ζ m r = g.sidesPush p ζ m r := by
  funext x
  have own : g.sitePush p ζ m r x.1 = fun t => ∑ c, ζ c * r c x.1 / m * g.onSites (p c) t :=
    funext fun t => Finset.sum_congr rfl fun c _ => by ring
  change g.meanBeside (g.sitePush p ζ m r x.1) x = _
  rw [own, meanBeside_sum (fun c => ζ c * r c x.1 / m) (fun c => g.onSites (p c)) x]
  exact Finset.sum_congr rfl fun c _ => by ring

/-- **The forces of a solve balance** up to `d` on every face that carries flow, for a `drag` on the
new velocity and a `push` that are given at the sites. In a shallow flow each site resists besides
by a number near what the gap does there. -/
def Balances (g : FluidGrid ℝ) (grip : Grip) (o : ℝ³) (drag : g.shape.Sites → ℝ)
    (push : Fin 3 → g.shape.Sites → ℝ) (held : g.shape.Face → ℝ) (d : ℝ) (U : g.shape.Face → ℝ)
    (Q : g.shape.Sites → ℝ) : Prop :=
  match grip with
  | .clings => ∀ x, g.carries x → |(g.A (g.meanBeside drag) *ᵥ U + g.G *ᵥ Q) x -
      (g.force 0 held 0 x + g.meanBeside (push x.1) x)| ≤ d
  | .slips gap => ∃ γ : g.shape.Sites → ℝ,
      (∀ t, g.fluid t → ∀ x ∈ g.tile o t, |γ t - gap x| ≤ d) ∧
        ∀ x, g.carries x → |g.halvesBeside (γ + drag) x * U x + (g.G *ᵥ Q) x -
          (g.force 0 held 0 x + g.halvesBeside (push x.1) x)| ≤ d

/-- What balances up to a residual does so up to every greater one. -/
theorem Balances.mono {g : FluidGrid ℝ} {grip : Grip} {o : ℝ³} {drag : g.shape.Sites → ℝ}
    {push : Fin 3 → g.shape.Sites → ℝ} {held : g.shape.Face → ℝ} {d d' : ℝ}
    {U : g.shape.Face → ℝ} {Q : g.shape.Sites → ℝ}
    (balance : g.Balances grip o drag push held d U Q) (le : d ≤ d') :
    g.Balances grip o drag push held d' U Q :=
  match grip with
  | .clings => fun x carries => (balance x carries).trans le
  | .slips _ =>
    let ⟨γ, near, law⟩ := balance
    ⟨γ, fun t fluid x x_mem => (near t fluid x x_mem).trans le,
      fun x carries => (law x carries).trans le⟩

/-- **A solve for a flow of the model** whose cells drag on it by `d` and push it by `s`. The cells
of the solve have the drags `ζ` and the weights `p`, and are fed the velocities `v`. A force `lag`
drives the solve besides, and not the flow. -/
def IsSolveBy (g : FluidGrid ℝ) (grip : Grip) (o : ℝ³) (device : Device σ) (axis : σ → Fin 3)
    (P : σ → ℝ) (d : ℝ³ → ℝ) (s : ℝ³ → ℝ³) (p : κ → g.FluidSite → ℝ) (ζ : κ → ℝ) (m : ℝ)
    (held : g.shape.Face → ℝ) (v : κ → ℝ³) (lag : g.shape.Face → ℝ) (H δ e : ℝ)
    (U : g.shape.Face → ℝ) (Q : g.shape.Sites → ℝ) : Prop :=
  match grip with
  | .clings => g.IsSolveOver o device axis P d s (g.dragBy .clings p ζ m) held (g.sitePush p ζ m v)
      lag H δ e U Q
  | .slips gap => ∃ γ : g.shape.Sites → ℝ,
      (∀ t, g.fluid t → ∀ x ∈ g.tile o t, |γ t - gap x| ≤ δ) ∧
        g.IsShallowSolve o device P (fun x => gap x + d x) s (γ + g.siteDrag p ζ m) held
          (g.sitePush p ζ m v) lag δ e U Q

/-- The drag slows the fluid. -/
theorem dragBy_nonneg (grip : Grip) (nonneg : ∀ c t, 0 ≤ p c t) (ζ_nonneg : ∀ c, 0 ≤ ζ c)
    (m_pos : 0 < m) (x : g.shape.Face) : 0 ≤ g.dragBy grip p ζ m x := by
  cases grip with
  | clings =>
    rw [dragBy_clings]
    exact sidesDrag_nonneg nonneg ζ_nonneg m_pos x
  | slips gap => exact halvesBeside_nonneg (fun t _ => siteDrag_nonneg nonneg ζ_nonneg m_pos t) x

/-- **What the cells read of an error weighs no more than what their drag takes of it.** -/
theorem sum_siteRead_sq_le_dragBy (grip : Grip) (nonneg : ∀ c t, 0 ≤ p c t)
    (sum_le : ∀ c, ∑ t, p c t ≤ 1) (ζ_nonneg : ∀ c, 0 ≤ ζ c) (m_pos : 0 < m)
    (e : g.shape.Face → ℝ) :
    ∑ c, ζ c * ‖g.siteRead (p c) e‖ ^ 2 / m ≤ ∑ x, g.dragBy grip p ζ m x * e x ^ 2 := by
  cases grip with
  | clings =>
    rw [dragBy_clings]
    exact sum_siteRead_sq_le nonneg sum_le ζ_nonneg m_pos e
  | slips gap => exact sum_siteRead_sq_le_halves nonneg sum_le ζ_nonneg m_pos e

/-- **A solve forgets a share of the error before it**, whichever way the walls hold the fluid. For
the flows of a compact family, such as those of a run at all of its times, there is one share
`q² < 1`, and for every `ε` there are a `δ` and test velocities `φ` of one family within `ε` of the
flows, such that two things hold on every grid with a spacing of at most `δ`. A cell reads of the
means of `φ` over the faces what it reads of the flow, up to `ε`. And let a solve be driven by the
pushes `r` of its cells besides those of the flow. Of its error against these means there lasts at
most `q²` times the squares of `r`, by the drags of the cells, and what the other errors `e` of the
solve add.

A third thing holds of a solve that any force `lag` drives besides. If the work of this force on the
error is at most what the drag takes and `b` times the size of the error, then the error has a bound
by `b`. -/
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
    ∃ q ≥ 0, q < 1 ∧ ∃ F ≥ 0, ∃ M > 0, ∃ S ≥ 0, ∀ ε > 0, ∃ δ > 0,
      ∃ Φ : Set (ℝ³ → ℝ³), device.IsTestFamily Φ ∧
      ∀ t, ∀ v ∈ grip.motions device, ‖v - u t‖ ≤ δ → ∃ φ ∈ Φ,
        (∃ test : device.IsTestVelocity φ,
          ‖test.toMotion.fst - device.inFluid (u t).fst‖ ≤ ε) ∧
        ∀ {g : FluidGrid ℝ} {o : ℝ³} {held : g.shape.Face → ℝ} {P' : σ → ℝ},
        (∀ a, 0 < g.h a) → ∑ a, g.h a ≤ δ → g.IsLaidOver o device axis P' held →
          (∀ (kernel : Kernel device) (rod : Rod) (p : g.FluidSite → ℝ),
            (∀ x, kernel.w rod x ≤ W) → g.Weighs o device (kernel.w rod) δ p →
              ‖g.siteRead p (g.faceMean o fun a x => φ x a) - kernel.read rod (u t).fst‖ ≤ ε) ∧
          (∀ {p : κ → g.FluidSite → ℝ} {ζ : κ → ℝ} {v' : κ → ℝ³} {lag : g.shape.Face → ℝ}
            {e b : ℝ} {U : g.shape.Face → ℝ} {Q : g.shape.Sites → ℝ}, 0 ≤ e → (∀ c t, 0 ≤ p c t) →
              (∀ c, 0 ≤ ζ c) →
              g.IsDriven o device T (P t) (fun i => device.entering i v.fst) P' δ U →
              g.IsSolveBy grip o device axis P' (d t) (s t) p ζ ((∏ a, g.h a) * μ) held v' lag H δ e
                U Q →
              (∏ a, g.h a) * ∑ x, (U - g.faceMean o fun a x => φ x a) x * lag x ≤
                g.dragEnergy (g.dragBy grip p ζ ((∏ a, g.h a) * μ))
                  (U - g.faceMean o fun a x => φ x a) + b *
                    √((∏ a, g.h a) * ∑ x, (U - g.faceMean o fun a x => φ x a) x ^ 2) →
              (∏ a, g.h a) * ∑ x, (U - g.faceMean o fun a x => φ x a) x ^ 2 ≤
                S * (ε + e ^ 2 + b ^ 2)) ∧
          ∀ {p : κ → g.FluidSite → ℝ} {ζ : κ → ℝ} {v' r : κ → ℝ³} {e : ℝ} {U : g.shape.Face → ℝ}
            {Q : g.shape.Sites → ℝ}, 0 ≤ e → (∀ c t, 0 ≤ p c t) → (∀ c, ∑ t, p c t ≤ 1) →
              (∀ c t, p c t ≤ (∏ a, g.h a) * (W + 1)) → (∀ c, 0 ≤ ζ c) →
                (∀ t, g.siteDrag p ζ ((∏ a, g.h a) * μ) t ≤ D) →
                  g.IsDriven o device T (P t) (fun i => device.entering i v.fst) P' δ U →
                  g.IsSolveBy grip o device axis P' (d t) (s t) p ζ ((∏ a, g.h a) * μ) held v'
                    (g.pushBy grip p ζ ((∏ a, g.h a) * μ) r) H δ e U Q →
                      g.lasting M (g.dragBy grip p ζ ((∏ a, g.h a) * μ))
                        (U - g.faceMean o fun a x => φ x a) ≤
                          q ^ 2 * (∑ c, ζ c * ‖r c‖ ^ 2 / μ) + ε + F * e ^ 2 := by
  cases grip with
  | clings =>
    obtain ⟨q, q_nonneg, q_lt, F, F_nonneg, M, M_pos, S, S_nonneg, solved⟩ :=
      FluidGrid.exists_lagged_error_le (κ := κ) suits bounded few closed apart lies continuous_P
        continuous_d continuous_s continuous_u flow H_pos W_nonneg D_pos μ_pos
    refine ⟨q, q_nonneg, q_lt, F, F_nonneg, M, M_pos, S, S_nonneg, fun ε ε_pos => ?_⟩
    obtain ⟨δ, δ_pos, Φ, family, near⟩ := solved ε ε_pos
    refine ⟨δ, δ_pos, Φ, family, fun t v v_mem v_near => ?_⟩
    obtain ⟨φ, φ_mem, ⟨test, close⟩, all⟩ := near t v v_mem v_near
    refine ⟨φ, φ_mem, ⟨test, ?_⟩, fun {g o held P'} h_pos h_le laid =>
      ⟨(all h_pos h_le laid).1, fun {p ζ v' lag e b U Q} e_nonneg _ _ driven solve work =>
        (all h_pos h_le laid).2.1 e_nonneg driven solve work,
      fun {p ζ v' r e U Q} e_nonneg nonneg sum_le p_le ζ_nonneg drag_le driven solve => ?_⟩⟩
    swap
    · have drags (x : g.shape.Face) : g.sidesDrag p ζ ((∏ a, g.h a) * μ) x ≤ D := by
        rw [← dragBy_clings]
        exact (onFaces_mem le_rfl D_pos.le (fun t _ => ⟨siteDrag_nonneg nonneg ζ_nonneg
          (mul_pos (Finset.prod_pos fun a _ => h_pos a) μ_pos) t, drag_le t⟩) .clings x).2
      unfold IsSolveBy at solve
      simp only [dragBy_clings, pushBy_clings] at solve ⊢
      exact (all h_pos h_le laid).2.2 e_nonneg nonneg sum_le p_le ζ_nonneg drags driven solve
    have own : device.inFluid test.toMotion.fst = test.toMotion.fst :=
      Device.inFluid_eq_self (test.coeFn_fst.mono fun x x_eq outside => by
        rw [x_eq, indicator_of_notMem outside])
    rw [← own, ← map_sub]
    exact (Device.norm_inFluid_le _).trans ((Device.norm_pace_le (test.toMotion - u t)).trans close)
  | slips gap =>
    obtain ⟨approached, measurable, least, most, least_pos, gap_mem⟩ := suits
    obtain ⟨q, q_nonneg, q_lt, F, F_nonneg, M, M_pos, S, S_nonneg, solved⟩ :=
      exists_shallow_lagged_error_le (κ := κ) (T := T) approached bounded few closed apart
        measurable least_pos gap_mem continuous_P continuous_d continuous_s d_nonneg
          (Device.pace.continuous.comp continuous_u) flow D_pos μ_pos
    obtain ⟨K, K_nonneg, reads⟩ := exists_norm_siteRead_sub_le (axis := axis) bounded W_nonneg
    refine ⟨q, q_nonneg, q_lt, F, F_nonneg, M, M_pos, S, S_nonneg, fun ε ε_pos => ?_⟩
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
    obtain ⟨φ, φ_mem, test, close, steered, error⟩ := near t v.fst v_mem
      ((Device.norm_pace_le (v - u t)).trans (v_near.trans (min_le_left _ _)))
    refine ⟨φ, φ_mem, ⟨test, by
      rw [norm_sub_rev]
      exact close.trans ε₁_le⟩, fun {g o held P'} h_pos h_le laid => ⟨fun kernel rod p w_le
        weighs => ?_, fun {p ζ v' lag e b U Q} e_nonneg nonneg ζ_nonneg driven solve work => ?_,
          fun {p ζ v' r e U Q} e_nonneg nonneg sum_le _ ζ_nonneg drag_le driven solve => ?_⟩⟩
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
      refine (steered e_nonneg (siteDrag_nonneg nonneg ζ_nonneg
        (mul_pos (Finset.prod_pos fun a _ => h_pos a) μ_pos))
          (fun t fluid x x_mem => (γ_near t fluid x x_mem).trans (min_le_left _ _))
            (driven.mono (min_le_left _ _)) (solve.mono (min_le_left _ _)) work).trans ?_
      gcongr
    · obtain ⟨γ, γ_near, solve⟩ := solve
      refine (error e_nonneg nonneg sum_le ζ_nonneg drag_le
        (fun t fluid x x_mem => (γ_near t fluid x x_mem).trans (min_le_left _ _))
          (driven.mono (min_le_left _ _)) (solve.mono (min_le_left _ _))).trans ?_
      linarith

end FluidGrid

end MicroSimulator
