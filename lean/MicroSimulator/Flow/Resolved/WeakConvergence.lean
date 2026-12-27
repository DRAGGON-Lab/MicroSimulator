module

public import MicroSimulator.Flow.Resolved.Corners /- exists_energy_le, IsSolveOver.near -/
public import MicroSimulator.Flow.Stokes.Snug /- exists_smoothed -/
public import MicroSimulator.Transport.Signals.Apart /- exists_isTestSolute -/

/-!
# The resolved flow converges to the weak flow

A device with corners has one weak flow, whose slopes may have no bound near an edge where two walls
meet. The velocities that the resolved solver finds approach it as the grid is refined, and nothing
is asked of its smoothness.

A weak flow has no value at a point, and so none on a face. The theorem therefore names a test
velocity as near to the flow as one likes, in the energy of the difference and of its gradient, and
says that every solve on a fine enough grid is that near to the means of the test velocity over the
faces, `converges_to_weak_flows`. The test velocity is found first and the grid after it.

In a run the flow changes as the cells move and as the ports are driven. One spacing serves for all
of its times, since the times make up a compact set along which the flow changes continuously. A
solve at one time is also a solve for the flow at a time close by, with an error that is a little
larger, `IsSolveOver.near`. So finitely many times stand for all, with their grids and their test
velocities, and what is fine enough for each of finitely many smooth fields is so for all times.

The weak flow is that of the model among its cells, `Device.IsWeakFlow.of_balance`. The device must
be snug, `Device.IsSnug`: then smooth fields come near the flow,
`Device.IsWeakFlow.exists_smoothed`, and a solve is near them by `exists_energy_le`.

The error is measured by what viscosity and drag take of it, `errorEnergy`, which bounds its mean
square, `IsSolveOver.sum_sq_le`. A force `lag` that drives the solve and not the flow adds its work
on the error.
-/

@[expose] public section

open Filter MeasureTheory Set Topology

namespace MicroSimulator.FluidGrid

variable {σ X : Type*} {device : Device σ} {axis : σ → Fin 3}

/-- **A test velocity near one flow**, and how near the solves for this flow come to it. -/
private theorem exists_near_weak_flow (snug : device.IsSnug axis)
    (bounded : Bornology.IsBounded device.Ω) (few : {i | (device.port i).Nonempty}.Finite)
    (closed : ∀ i, IsCompact (device.port i))
    (lies : device.LiesAcross axis) {P : σ → ℝ} {d : ℝ³ → ℝ} {s : ℝ³ → ℝ³}
    (continuous_d : ContinuousOn d (closure device.Ω))
    (continuous_s : ContinuousOn s (closure device.Ω)) {u : device.VelocityField}
    (flow : device.IsWeakFlow P d s u) {B : ℝ} (u_le : ‖u‖ ≤ B) {H : ℝ} (H_pos : 0 < H) {ε : ℝ}
    (ε_pos : 0 < ε) :
    ∃ (φ : ℝ³ → ℝ³) (test : device.IsTestVelocity φ),
      ‖u - test.toMotion‖ ≤ ε ∧ ∃ δ > 0, ∀ {g : FluidGrid ℝ} {o : ℝ³}
        {drag held lag : g.shape.Face → ℝ} {pushes : Fin 3 → g.shape.Sites → ℝ} {e : ℝ}
        {U : g.shape.Face → ℝ} {Q : g.shape.Sites → ℝ}, 0 ≤ e →
          g.IsSolveOver o device axis P d s drag held pushes lag H δ e U Q →
            g.errorEnergy drag (U - g.faceMean o fun a x => φ x a) ≤
              ε + 36 * H ^ 2 * ((B + 1) ^ 2 + 10 * volume.real device.Ω) * e ^ 2 +
                (∏ a, g.h a) * ∑ x, (U - g.faceMean o fun a x => φ x a) x * lag x := by
  -- fields so near that what they add is half of `ε`
  let C : ℝ := 18 * (H ^ 2 + 4)
  have C_pos : 0 < C := by positivity
  let r : ℝ := min ε (min 1 (ε / (2 * C)))
  have r_pos : 0 < r := by positivity
  have r_small : C * r ≤ ε / 2 := by
    refine (mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (min_le_right _ _))
      C_pos.le).trans_eq ?_
    field_simp
  obtain ⟨φ, S, π, fields, near, failed, apart⟩ :=
    flow.exists_smoothed snug bounded continuous_d continuous_s r_pos
  obtain ⟨δ, δ_pos, solved⟩ := exists_energy_le bounded few closed lies continuous_d continuous_s
    fields H_pos (half_pos ε_pos)
  refine ⟨φ, fields.test, near.trans (min_le_left _ _), δ, δ_pos,
    fun {_ _ _ _ _ _ e _ _} e_nonneg solve => (solved e_nonneg solve).trans ?_⟩
  have energy : ∫ x in device.Ω, ‖φ x‖ ^ 2 ≤ (B + 1) ^ 2 := by
    rw [← Device.norm_sq_eq_setIntegral fields.test.coeFn_fst]
    refine pow_le_pow_left₀ (norm_nonneg _) ((Device.norm_pace_le _).trans ?_) 2
    have := norm_sub_norm_le fields.test.toMotion u
    rw [norm_sub_rev] at this
    linarith [near.trans ((min_le_right _ _).trans (min_le_left _ _))]
  have first := mul_le_mul_of_nonneg_left failed (sq_nonneg H)
  have second := mul_le_mul_of_nonneg_left (add_le_add first (mul_le_mul_of_nonneg_left apart
    (by norm_num : (0 : ℝ) ≤ 4))) (by norm_num : (0 : ℝ) ≤ 18)
  have third := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (add_le_add_left energy
    (10 * volume.real device.Ω)) (by positivity : 0 ≤ 36 * H ^ 2)) (sq_nonneg e)
  have same : 18 * (H ^ 2 * r + 4 * r) = C * r := by ring
  rw [same] at second
  linarith [second.trans r_small]

/-- **Levels at the ports that are near each other** belong to a pressure that changes slowly. For
one compact family of levels there is one distance from the ports within which it stands at
them. -/
private theorem exists_slow [TopologicalSpace X] (few : {i | (device.port i).Nonempty}.Finite)
    (closed : ∀ i, IsCompact (device.port i))
    (apart : ∀ i k, i ≠ k → Disjoint (device.port i) (device.port k)) {P : X → σ → ℝ}
    (continuous_P : ∀ i, Continuous fun t => P t i) :
    ∃ ρ > 0, ∀ k, ∀ η > 0, ∀ᶠ t in 𝓝 k, ∃ ψ : ℝ³ → ℝ,
      (∀ i, ∀ x ∈ device.port i, ∀ y, dist y x < ρ → ψ y = P k i - P t i) ∧
        ∀ x y, |ψ x - ψ y| ≤ η * dist x y := by
  classical
  have one (i : σ) := device.untied.exists_isTestSolute few.toFinset
    (fun i i_notMem => not_nonempty_iff_eq_empty.mp (by simpa using i_notMem))
    (fun i => subset_rfl) closed (fun i _ k _ ne => apart i k ne) (Pi.single i 1)
  choose χ test near using one
  obtain ⟨ρ, ρ_pos, at_port⟩ := Device.exists_near_port few closed
    (Q := fun j y => ∀ i ∈ few.toFinset, χ i y = Pi.single (M := fun _ => ℝ) i 1 j)
      fun j x x_mem => (Finset.eventually_all _).mpr fun i _ =>
        eventually_nhdsSet_iff_forall.mp (near i j (by simpa using ⟨x, x_mem⟩)) x x_mem
  choose C lipschitz using fun i =>
    (test i).smooth.lipschitzWith_of_hasCompactSupport (test i).compact (by simp)
  refine ⟨ρ, ρ_pos, fun k η η_pos => ?_⟩
  have small : ∀ᶠ t in 𝓝 k, ∑ i ∈ few.toFinset, |P k i - P t i| * C i < η := by
    have continuous : Continuous fun t => ∑ i ∈ few.toFinset, |P k i - P t i| * C i :=
      continuous_finsetSum _ fun i _ => ((continuous_const.sub (continuous_P i)).abs).mul_const _
    exact continuous.continuousAt.eventually (gt_mem_nhds (by simpa using η_pos))
  filter_upwards [small] with t t_small
  refine ⟨fun y => ∑ i ∈ few.toFinset, (P k i - P t i) * χ i y, fun j x x_mem y close => ?_,
    fun x y => ?_⟩
  · have j_mem : j ∈ few.toFinset := by simpa using ⟨x, x_mem⟩
    refine (Finset.sum_congr rfl fun i i_mem => by rw [at_port j x x_mem y close i i_mem]).trans ?_
    simp [Pi.single_apply, j_mem]
  · rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (le_trans (Finset.sum_le_sum fun i _ => ?_)
      ((Finset.sum_mul _ _ _).symm.trans_le (mul_le_mul_of_nonneg_right t_small.le dist_nonneg)))
    rw [← mul_sub, abs_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left ((lipschitz i).dist_le_mul x y) (abs_nonneg _)

/-- **The solver converges to the weak flows** of a snug device, at one rate for a compact family of
them, such as those of a run at all of its times. For every `ε` there are a `δ` and finitely many
test velocities `Φ`, one within `ε` of each flow, such that every solve for that flow on a grid with
a spacing of at most `δ` is near the means of the test velocity over the faces. The energy of the
error is at most `ε`, and what the errors `e` of the drag, the force, and the solve add, in
proportion to `e²`, and the work of the force `lag`. -/
theorem converges_to_weak_flows [TopologicalSpace X] [CompactSpace X] (snug : device.IsSnug axis)
    (bounded : Bornology.IsBounded device.Ω) (few : {i | (device.port i).Nonempty}.Finite)
    (closed : ∀ i, IsCompact (device.port i))
    (apart : ∀ i k, i ≠ k → Disjoint (device.port i) (device.port k))
    (lies : device.LiesAcross axis) {P : X → σ → ℝ} {d : X → ℝ³ → ℝ} {s : X → ℝ³ → ℝ³}
    {u : X → device.VelocityField} (continuous_P : ∀ i, Continuous fun t => P t i)
    (continuous_d : ContinuousOn (fun z : X × ℝ³ => d z.1 z.2) (univ ×ˢ closure device.Ω))
    (continuous_s : ContinuousOn (fun z : X × ℝ³ => s z.1 z.2) (univ ×ˢ closure device.Ω))
    (continuous_u : Continuous u) (flow : ∀ t, device.IsWeakFlow (P t) (d t) (s t) (u t)) {H : ℝ}
    (H_pos : 0 < H) :
    ∃ F ≥ 0, ∀ ε > 0, ∃ δ > 0, ∃ Φ : Set (ℝ³ → ℝ³), Φ.Finite ∧ (∀ φ ∈ Φ, device.IsTestVelocity φ) ∧
      ∀ t, ∃ φ ∈ Φ, ∃ test : device.IsTestVelocity φ,
      ‖u t - test.toMotion‖ ≤ ε ∧ ∀ {g : FluidGrid ℝ} {o : ℝ³}
        {drag held lag : g.shape.Face → ℝ} {pushes : Fin 3 → g.shape.Sites → ℝ} {e : ℝ}
        {U : g.shape.Face → ℝ} {Q : g.shape.Sites → ℝ}, 0 ≤ e →
          g.IsSolveOver o device axis (P t) (d t) (s t) drag held pushes lag H δ e U Q →
            g.errorEnergy drag (U - g.faceMean o fun a x => φ x a) ≤ ε + F * e ^ 2 +
              (∏ a, g.h a) * ∑ x, (U - g.faceMean o fun a x => φ x a) x * lag x := by
  obtain ⟨B, B_le⟩ := (isCompact_range continuous_u).isBounded.exists_norm_le
  have u_le (t : X) : ‖u t‖ ≤ B := B_le _ (mem_range_self t)
  obtain ⟨ρ, ρ_pos, slow⟩ := exists_slow few closed apart continuous_P
  let F : ℝ := 36 * H ^ 2 * ((B + 1) ^ 2 + 10 * volume.real device.Ω)
  have F_nonneg : 0 ≤ F := by positivity
  refine ⟨2 * F, by positivity, fun ε ε_pos => ?_⟩
  -- what holds for the times of two sets holds for those of both
  suffices all : ∃ δ > 0, ∃ Φ : Set (ℝ³ → ℝ³), Φ.Finite ∧ (∀ φ ∈ Φ, device.IsTestVelocity φ) ∧
      ∀ t ∈ (univ : Set X), ∃ φ ∈ Φ, ∃ test : device.IsTestVelocity φ,
      ‖u t - test.toMotion‖ ≤ ε ∧ ∀ {g : FluidGrid ℝ} {o : ℝ³}
        {drag held lag : g.shape.Face → ℝ} {pushes : Fin 3 → g.shape.Sites → ℝ} {e : ℝ}
        {U : g.shape.Face → ℝ} {Q : g.shape.Sites → ℝ}, 0 ≤ e →
          g.IsSolveOver o device axis (P t) (d t) (s t) drag held pushes lag H δ e U Q →
            g.errorEnergy drag (U - g.faceMean o fun a x => φ x a) ≤ ε + 2 * F * e ^ 2 +
              (∏ a, g.h a) * ∑ x, (U - g.faceMean o fun a x => φ x a) x * lag x by
    obtain ⟨δ, δ_pos, Φ, finite, tests, all⟩ := all
    exact ⟨δ, δ_pos, Φ, finite, tests, fun t => all t (mem_univ t)⟩
  refine isCompact_univ.induction_on
    ⟨1, one_pos, ∅, finite_empty, fun φ φ_mem => φ_mem.elim, fun t t_mem => t_mem.elim⟩
    (fun S S' subset ⟨δ, δ_pos, Φ, finite, tests, all⟩ =>
      ⟨δ, δ_pos, Φ, finite, tests, fun t t_mem => all t (subset t_mem)⟩)
    (fun S S' ⟨δ, δ_pos, Φ, finite, tests, all⟩ ⟨δ', δ'_pos, Φ', finite', tests', all'⟩ =>
      ⟨min δ δ', by positivity, Φ ∪ Φ', finite.union finite',
        fun φ φ_mem => φ_mem.elim (tests φ) (tests' φ), fun t t_mem => ?_⟩) fun k _ => ?_
  · rcases t_mem with t_mem | t_mem
    · obtain ⟨φ, φ_mem, test, near, solved⟩ := all t t_mem
      exact ⟨φ, .inl φ_mem, test, near, fun e_nonneg solve =>
        solved e_nonneg { solve with h_le := solve.h_le.trans (min_le_left _ _) }⟩
    · obtain ⟨φ, φ_mem, test, near, solved⟩ := all' t t_mem
      exact ⟨φ, .inr φ_mem, test, near, fun e_nonneg solve =>
        solved e_nonneg { solve with h_le := solve.h_le.trans (min_le_right _ _) }⟩
  have fixed : Continuous fun x : ℝ³ => (k, x) := by fun_prop
  obtain ⟨φ, test, near, δ, δ_pos, solved⟩ := exists_near_weak_flow snug bounded few closed lies
    (continuous_d.comp fixed.continuousOn fun x x_mem => ⟨mem_univ _, x_mem⟩)
    (continuous_s.comp fixed.continuousOn fun x x_mem => ⟨mem_univ _, x_mem⟩)
    (flow k) (u_le k) H_pos (half_pos ε_pos)
  -- a change so small that a solve for a flow near this one is a solve for this one
  let η : ℝ := min 1 (ε / (4 * (F + 1)))
  have η_pos : 0 < η := by positivity
  have η_small : 2 * F * η ^ 2 ≤ ε / 2 := by
    have square : η ^ 2 ≤ ε / (4 * (F + 1)) := by
      have one : η ≤ 1 := min_le_left _ _
      have two : η ≤ ε / (4 * (F + 1)) := min_le_right _ _
      nlinarith
    calc 2 * F * η ^ 2 ≤ 2 * (F + 1) * (ε / (4 * (F + 1))) := by gcongr; linarith
      _ = ε / 2 := by field_simp; norm_num
  have uniform {E : Type} [NormedAddCommGroup E] {f : X → ℝ³ → E}
      (continuous : ContinuousOn (fun z : X × ℝ³ => f z.1 z.2) (univ ×ˢ closure device.Ω)) :
      ∀ᶠ t in 𝓝 k, ∀ x ∈ closure device.Ω, ‖f t x - f k x‖ < η := by
    have each : ∀ᶠ t in 𝓝 k, ∀ x ∈ closure device.Ω, x ∈ closure device.Ω →
        ‖f t x - f k x‖ < η := by
      refine bounded.isCompact_closure.eventually_forall_of_forall_eventually fun x x_mem => ?_
      have here := continuous (k, x) ⟨mem_univ _, x_mem⟩
      have there : ContinuousWithinAt (fun z : X × ℝ³ => f k z.2) (univ ×ˢ closure device.Ω)
          (k, x) := ContinuousWithinAt.comp (t := univ ×ˢ closure device.Ω)
        (f := fun z : X × ℝ³ => (k, z.2)) (x := (k, x)) here (by fun_prop)
          fun z z_mem => ⟨mem_univ _, z_mem.2⟩
      have small := (here.sub there).norm.eventually (gt_mem_nhds (by simpa using η_pos))
      exact (eventually_nhdsWithin_iff.mp small).mono fun z holds z_mem =>
        holds ⟨mem_univ _, z_mem⟩
    exact each.mono fun t all x x_mem => all x x_mem x_mem
  have moved : ∀ᶠ t in 𝓝 k, ‖u t - u k‖ < ε / 2 := by
    have continuous : Continuous fun t => ‖u t - u k‖ := (continuous_u.sub continuous_const).norm
    exact continuous.continuousAt.eventually (gt_mem_nhds (by simpa using half_pos ε_pos))
  refine ⟨_, nhdsWithin_le_nhds (((slow k η η_pos).and moved).and
    ((uniform continuous_d).and (uniform continuous_s))), min δ (ρ / 2), by positivity,
      {φ}, finite_singleton φ, fun _ same => same ▸ test,
      fun t ⟨⟨⟨ψ, at_port, slow⟩, u_near⟩, d_near, s_near⟩ => ⟨φ, rfl, test, ?_, ?_⟩⟩
  · refine (norm_sub_le_norm_sub_add_norm_sub _ (u k) _).trans ?_
    linarith
  · intro g o drag held lag pushes e U Q e_nonneg solve
    obtain ⟨held', Q', solve'⟩ := solve.near (P' := P k) (Δ := P k - P t)
      (fun i => by simp) (fun x x_mem => (d_near x x_mem).le) (fun x x_mem => (s_near x x_mem).le)
      (fun i x x_mem y close => at_port i x x_mem y
        ((close.trans (min_le_right _ _)).trans_lt (half_lt_self ρ_pos))) slow
    refine (solved (by positivity)
      { solve' with h_le := solve'.h_le.trans (min_le_left _ _) }).trans ?_
    have square : (e + η) ^ 2 ≤ 2 * e ^ 2 + 2 * η ^ 2 := by nlinarith [sq_nonneg (e - η)]
    have scaled := mul_le_mul_of_nonneg_left square F_nonneg
    simp only [F] at scaled η_small ⊢
    linarith

end MicroSimulator.FluidGrid
