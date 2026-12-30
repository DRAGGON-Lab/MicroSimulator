module

public import MicroSimulator.Flow.Resolved.Corners /- exists_energy_le, IsSolveOver.near -/
public import MicroSimulator.Flow.Resolved.Inflow /- inflow_faceMean, relevel -/
public import MicroSimulator.Flow.Stokes.Carriers /- exists_carriers -/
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

A port may state a speed in place of a pressure. A solve then holds whatever pressure there brings
in what is stated, and nothing is known of this pressure. The test velocity is made to bring in the
same, with small shares of a few others, `Device.exists_carriers`. The means over the faces bring in
exactly what it does, `Fills.inflow_faceMean`, so the unknown pressure works on no more than
what the solve brings in amiss.

A solve conserves volume and brings in what is stated only up to a tolerance. Its pressure works on
what is lost, and a bound on this pressure would have to be proved for every grid. The conditions
count what is lost by the pressure that the solve itself has found, `leak`, which can be read off
the solve.

In a run the flow changes as the cells move and as the ports are driven. One spacing serves for all
of its times, since the times make up a compact set along which the flow changes continuously. A
solve at one time is also a solve for the flow at a time close by, with an error that is a little
larger, `IsSolveOver.near`. So finitely many times stand for all, with their grids and their test
velocities, and what is fine enough for each of these is so for all times.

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

/-- **Test velocities near one flow** and those close by it, each of which brings in what the flow
does where `T` states a speed, and how near the solves for these flows come to them. -/
private theorem exists_near_weak_flow [DecidableEq σ] {T : Finset σ} (snug : device.IsSnug axis)
    (bounded : Bornology.IsBounded device.Ω) (few : {i | (device.port i).Nonempty}.Finite)
    (closed : ∀ i, IsCompact (device.port i))
    (apart : ∀ i k, i ≠ k → Disjoint (device.port i) (device.port k))
    (lies : device.LiesAcross axis) {P : σ → ℝ} {d : ℝ³ → ℝ} {s : ℝ³ → ℝ³}
    (continuous_d : ContinuousOn d (closure device.Ω))
    (continuous_s : ContinuousOn s (closure device.Ω)) {u : device.VelocityField}
    (flow : device.IsWeakFlow T P d s u) {B : ℝ} (u_le : ‖u‖ ≤ B) {H : ℝ} (H_pos : 0 < H) {ε : ℝ}
    (ε_pos : 0 < ε) :
    ∃ Φ, device.IsTestFamily Φ ∧ ∃ r > 0, ∃ δ > 0, ∀ v ∈ device.clinging, ‖v - u‖ < r →
      ∃ φ ∈ Φ, ∃ test : device.IsTestVelocity φ,
        ‖v - test.toMotion‖ ≤ ε ∧ ∀ {g : FluidGrid ℝ} {o : ℝ³}
          {drag held lag : g.shape.Face → ℝ} {pushes : Fin 3 → g.shape.Sites → ℝ} {e : ℝ}
          {U : g.shape.Face → ℝ} {Q : g.shape.Sites → ℝ} {P' : σ → ℝ}, 0 ≤ e →
            (∀ i ∉ T, P' i = P i) →
            g.IsDriven o device T P (fun i => device.entering i v.fst) P' δ U →
              g.IsSolveOver o device axis P' d s drag held pushes lag H δ e U Q →
                g.errorEnergy drag (U - g.faceMean o fun a x => φ x a) ≤
                  ε + 36 * H ^ 2 * ((B + 1) ^ 2 + 10 * volume.real device.Ω) * e ^ 2 +
                    (∏ a, g.h a) * ∑ x, (U - g.faceMean o fun a x => φ x a) x * lag x := by
  -- fields so near that what they add is half of `ε`
  let C : ℝ := 18 * (H ^ 2 + 4)
  have C_pos : 0 < C := by positivity
  let r : ℝ := ε / (2 * C)
  have r_pos : 0 < r := by positivity
  have r_small : C * r ≤ ε / 2 := le_of_eq (by simp only [r]; field_simp)
  obtain ⟨S, π, P₁, stress, stands, P₁_eq, r₁, r₁_pos, close⟩ :=
    flow.exists_smoothed snug bounded continuous_d continuous_s r_pos
  obtain ⟨n, w, tests, A, A_nonneg, carried⟩ := device.exists_carriers T
  -- shares so small that a blend is as near as this
  let m : ℝ := min r₁ (min ε 1)
  have m_pos : 0 < m := by positivity
  let N : ℝ := 1 + A * ∑ j, ‖(tests j).toMotion‖
  have N_pos : 0 < N := by positivity
  let ρ : ℝ := min (1 / (2 * (A + 1))) (m / (4 * N))
  have ρ_pos : 0 < ρ := by positivity
  have ρ_small : 2 * ρ * N ≤ m / 2 := by
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (min_le_right _ _)
      zero_le_two) N_pos.le).trans_eq ?_
    field_simp
    norm_num
  have ρ_le : 2 * ρ * A ≤ 1 := by
    refine (mul_le_mul (mul_le_mul_of_nonneg_left (min_le_left _ _) zero_le_two)
      (by linarith : A ≤ A + 1) A_nonneg (by positivity)).trans_eq ?_
    field_simp
  obtain ⟨_, ⟨φ, test, rfl⟩, φ_near⟩ := Metric.mem_closure_iff.mp flow.clings ρ ρ_pos
  rw [dist_eq_norm] at φ_near
  obtain ⟨δ₁, δ₁_pos, solved⟩ := exists_energy_le tests bounded few closed lies continuous_d
    continuous_s ⟨test, stress, stands⟩ H_pos (by positivity : 0 < ε / 4)
  -- what may be amiss at the ports, by the pressures of the smooth field
  let R : ℝ := 1 + ∑ i ∈ few.toFinset, |P₁ i|
  have R_pos : 0 < R := by positivity
  let δ : ℝ := min δ₁ (ε / 4 / ((few.toFinset.card + 1) * R))
  have δ_pos : 0 < δ := by positivity
  have δ_small : few.toFinset.card * (R * δ) ≤ ε / 4 := by
    have le : R * δ * (few.toFinset.card + 1) ≤ ε / 4 := by
      refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (min_le_right _ _)
        R_pos.le) (by positivity)).trans_eq ?_
      field_simp
    have : 0 ≤ R * δ := by positivity
    linarith
  have family := Device.IsTestFamily.blends test tests
  obtain ⟨δ₂, δ₂_pos, stills⟩ := family.exists_isStillBeside
  refine ⟨_, family, ρ, ρ_pos, min δ δ₂, by positivity, fun v v_mem v_near => ?_⟩
  have V_near : ‖v - test.toMotion‖ ≤ 2 * ρ := by
    refine (norm_sub_le_norm_sub_add_norm_sub _ u _).trans ?_
    linarith
  obtain ⟨b, b_le, same⟩ := carried (v - test.toMotion)
    (Submodule.sub_mem _ v_mem test.toMotion_mem)
  have b_le' : ‖b‖ ≤ 2 * ρ * A := b_le.trans (by
    have := mul_le_mul_of_nonneg_left V_near A_nonneg
    linarith)
  have b_le_one : ‖b‖ ≤ 1 := b_le'.trans ρ_le
  have blended : device.IsTestVelocity (blend φ w b) := Blend.isTestVelocity test tests b
  have motion : blended.toMotion = test.toMotion + ∑ j, b j • (tests j).toMotion :=
    Blend.toMotion_blend test tests b
  have near : ‖v - blended.toMotion‖ ≤ m / 2 := by
    rw [motion, ← sub_sub]
    have shared : ‖∑ j, b j • (tests j).toMotion‖ ≤ ∑ j, 2 * ρ * A * ‖(tests j).toMotion‖ := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_right ((norm_le_pi_norm b j).trans b_le') (norm_nonneg _)
    refine (norm_sub_le _ _).trans ((add_le_add V_near shared).trans (le_of_eq_of_le ?_ ρ_small))
    simp only [N, ← Finset.mul_sum]
    ring
  have near' : ‖u - blended.toMotion‖ < m := by
    have small : ρ ≤ m / 4 := by
      have one : 1 ≤ N := by
        have : 0 ≤ A * ∑ j, ‖(tests j).toMotion‖ := by positivity
        simp only [N]
        linarith
      nlinarith
    refine (norm_sub_le_norm_sub_add_norm_sub _ v _).trans_lt ?_
    rw [norm_sub_rev] at v_near
    linarith
  obtain ⟨failed, sloped⟩ := close blended (near'.trans_le (min_le_left _ _))
  have m_le : m ≤ ε := (min_le_right _ _).trans (min_le_left _ _)
  refine ⟨_, ⟨b, b_le_one, rfl⟩, blended, by linarith,
    fun {g o drag held lag pushes e U Q P'} e_nonneg holds driven solve => ?_⟩
  have beside : g.IsStillBeside device (blend φ w b) :=
    stills _ ⟨b, b_le_one, rfl⟩ g (solve.h_le.trans (min_le_right _ _))
  replace solve := solve.mono (min_le_left _ _)
  replace driven := driven.mono (min_le_left _ _)
  -- the solve at the pressures of the smooth field
  have none (i) (i_notMem : i ∉ few.toFinset) : device.port i = ∅ :=
    not_nonempty_iff_eq_empty.mp (by simpa using i_notMem)
  obtain ⟨held', laid', work⟩ := solve.laid.relevel apart none P₁
  let lag' (x : g.shape.Face) : ℝ := lag x + (g.force 0 held 0 x - g.force 0 held' 0 x)
  have solve' : g.IsSolveOver o device axis P₁ d s drag held' pushes lag' H δ e U Q :=
    { solve with
      laid := { solve.laid with toFills := laid' }
      balance := fun x carries => by
        refine le_of_eq_of_le (congrArg abs ?_) (solve.balance x carries)
        rw [force_split held held' pushes x]
        simp only [lag']
        ring }
  have still : ∑ i ∈ few.toFinset, (P' i - P₁ i) *
      g.inflow o device i (U - g.faceMean o fun a x => blend φ w b x a) ≤ ε / 4 := by
    refine ((Finset.sum_le_card_nsmul _ _ (R * δ) fun i i_mem => ?_).trans_eq
      (nsmul_eq_mul _ _)).trans δ_small
    by_cases i_mem' : i ∈ T
    swap
    · rw [holds i i_mem', P₁_eq i i_mem', sub_self, zero_mul]
      positivity
    obtain ⟨χ, one, -⟩ := device.untied.exists_isTestSolute few.toFinset none
      (fun i => subset_rfl) closed (fun i _ k _ ne => apart i k ne) (Pi.single i 1)
    have brought : device.entering i v.fst = device.entering i blended.toMotion.fst := by
      let brings : device.VelocityField →L[ℝ] ℝ := (device.entering i).comp Device.pace
      have rest : brings (v - test.toMotion) = ∑ j, b j * brings (tests j).toMotion := same i i_mem'
      change brings v = brings blended.toMotion
      rw [map_sub] at rest
      rw [motion, map_add, map_sum]
      simp only [map_smul, smul_eq_mul]
      linarith
    have split : U - g.faceMean o (fun a x => blend φ w b x a) =
        U + (-1 : ℝ) • g.faceMean o (fun a x => blend φ w b x a) := by
      rw [neg_one_smul, sub_eq_add_neg]
    have amiss : g.inflow o device i (U - g.faceMean o fun a x => blend φ w b x a) =
        g.inflow o device i U - device.entering i v.fst := by
      rw [split, inflow_add, inflow_smul, solve.laid.inflow_faceMean solve.h_pos one blended beside,
        brought, blended.entering_toMotion one]
      ring
    rw [amiss]
    have level : |P' i - P₁ i| ≤ R * (1 + |P' i|) := by
      have one := Finset.single_le_sum (f := fun i => |P₁ i|) (fun i _ => abs_nonneg _) i_mem
      have two : 0 ≤ (∑ i ∈ few.toFinset, |P₁ i|) * |P' i| := by positivity
      refine (abs_sub _ _).trans ?_
      simp only [R]
      linarith
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    refine (mul_le_mul_of_nonneg_right level (abs_nonneg _)).trans ?_
    rw [mul_assoc, mul_comm (1 + |P' i|)]
    exact mul_le_mul_of_nonneg_left (driven.brings i i_mem') R_pos.le
  have whole := solved b b_le_one e_nonneg (solve'.mono (min_le_left _ _))
  have lagged : (∏ a, g.h a) * ∑ x, (U - g.faceMean o fun a x => blend φ w b x a) x * lag' x ≤
      (∏ a, g.h a) * ∑ x, (U - g.faceMean o fun a x => blend φ w b x a) x * lag x + ε / 4 := by
    simp only [lag', mul_add, Finset.sum_add_distrib]
    rw [work]
    exact add_le_add_right still _
  refine whole.trans ?_
  have energy : ∫ x in device.Ω, ‖blend φ w b x‖ ^ 2 ≤ (B + 1) ^ 2 := by
    rw [← Device.norm_sq_eq_setIntegral blended.coeFn_fst]
    refine pow_le_pow_left₀ (norm_nonneg _) ((Device.norm_pace_le _).trans ?_) 2
    have := norm_sub_norm_le blended.toMotion u
    rw [norm_sub_rev] at this
    linarith [near'.trans_le ((min_le_right _ _).trans (min_le_right _ _))]
  have first := mul_le_mul_of_nonneg_left failed (sq_nonneg H)
  have second := mul_le_mul_of_nonneg_left (add_le_add first (mul_le_mul_of_nonneg_left sloped
    (by norm_num : (0 : ℝ) ≤ 4))) (by norm_num : (0 : ℝ) ≤ 18)
  have third := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (add_le_add_left energy
    (10 * volume.real device.Ω)) (by positivity : 0 ≤ 36 * H ^ 2)) (sq_nonneg e)
  have total : 18 * (H ^ 2 * r + 4 * r) = C * r := by ring
  rw [total] at second
  linarith [second.trans r_small]

/-- **Small levels at the ports** belong to a low pressure that changes slowly. There is one
distance from the ports within which it stands at them, whatever the levels. -/
private theorem exists_slow (few : {i | (device.port i).Nonempty}.Finite)
    (closed : ∀ i, IsCompact (device.port i))
    (apart : ∀ i k, i ≠ k → Disjoint (device.port i) (device.port k)) :
    ∃ ρ > 0, ∀ η > 0, ∃ κ > 0, ∀ Δ : σ → ℝ, (∀ i ∈ few.toFinset, |Δ i| ≤ κ) → ∃ ψ : ℝ³ → ℝ,
      (∀ i, ∀ x ∈ device.port i, ∀ y, dist y x < ρ → ψ y = Δ i) ∧
        (∀ x y, |ψ x - ψ y| ≤ η * dist x y) ∧ ∀ y, |ψ y| ≤ 1 := by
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
  choose A χ_le using fun i =>
    (test i).compact.exists_bound_of_continuous (test i).smooth.continuous
  have A_nonneg (i : σ) : 0 ≤ A i := (norm_nonneg _).trans (χ_le i 0)
  let S : ℝ := ∑ i ∈ few.toFinset, ((C i : ℝ) + A i)
  have S_nonneg : 0 ≤ S := Finset.sum_nonneg fun i _ => add_nonneg (C i).2 (A_nonneg i)
  refine ⟨ρ, ρ_pos, fun η η_pos => ⟨min η 1 / (S + 1), by positivity, fun Δ Δ_le => ?_⟩⟩
  have small {B : σ → ℝ} (B_nonneg : ∀ i, 0 ≤ B i) (B_le : ∀ i, B i ≤ C i + A i) :
      ∑ i ∈ few.toFinset, |Δ i| * B i ≤ min η 1 := by
    have least : 0 ≤ min η 1 / (S + 1) := by positivity
    refine (Finset.sum_le_sum fun i i_mem => mul_le_mul (Δ_le i i_mem) (B_le i) (B_nonneg i)
      least).trans ?_
    rw [← Finset.mul_sum, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    exact mul_le_mul_of_nonneg_left (by linarith : S ≤ S + 1) (by positivity)
  have slopes := (small (B := fun i => C i) (fun i => (C i).2) fun i => by
    linarith [A_nonneg i]).trans (min_le_left _ _)
  have sizes := (small A_nonneg fun i => le_add_of_nonneg_left (C i).2).trans (min_le_right _ _)
  refine ⟨fun y => ∑ i ∈ few.toFinset, Δ i * χ i y, fun j x x_mem y close => ?_,
    fun x y => ?_, fun y => ?_⟩
  · have j_mem : j ∈ few.toFinset := by simpa using ⟨x, x_mem⟩
    refine (Finset.sum_congr rfl fun i i_mem => by rw [at_port j x x_mem y close i i_mem]).trans ?_
    simp [Pi.single_apply, j_mem]
  · rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (le_trans (Finset.sum_le_sum fun i _ => ?_)
      ((Finset.sum_mul _ _ _).symm.trans_le (mul_le_mul_of_nonneg_right slopes dist_nonneg)))
    rw [← mul_sub, abs_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left ((lipschitz i).dist_le_mul x y) (abs_nonneg _)
  · refine ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)).trans sizes
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (χ_le i y) (abs_nonneg _)

/-- **The solver converges to the weak flows** of a snug device, at one rate for a compact family of
them, such as those of a run at all of its times. For every `ε` there are a `δ` and a family of
test velocities `Φ`, one within `ε` of each flow, such that every solve for that flow on a grid with
a spacing of at most `δ` is near the means of the test velocity over the faces. Where the ports of
`T` state a speed, the solve may hold any pressure that brings in, up to `δ`, what some flow within
`δ` of this one does. The other pressures may be off by `δ`, and as much volume may be lost. The
energy of the error is at most `ε`, and what the errors `e` of the drag, the force, and the solve
add, in proportion to `e²`, and the work of the force `lag`. -/
theorem converges_to_weak_flows [TopologicalSpace X] [CompactSpace X] [DecidableEq σ]
    {T : Finset σ} (snug : device.IsSnug axis)
    (bounded : Bornology.IsBounded device.Ω) (few : {i | (device.port i).Nonempty}.Finite)
    (closed : ∀ i, IsCompact (device.port i))
    (apart : ∀ i k, i ≠ k → Disjoint (device.port i) (device.port k))
    (lies : device.LiesAcross axis) {P : X → σ → ℝ} {d : X → ℝ³ → ℝ} {s : X → ℝ³ → ℝ³}
    {u : X → device.VelocityField} (continuous_P : ∀ i, Continuous fun t => P t i)
    (continuous_d : ContinuousOn (fun z : X × ℝ³ => d z.1 z.2) (univ ×ˢ closure device.Ω))
    (continuous_s : ContinuousOn (fun z : X × ℝ³ => s z.1 z.2) (univ ×ˢ closure device.Ω))
    (continuous_u : Continuous u) (flow : ∀ t, device.IsWeakFlow T (P t) (d t) (s t) (u t))
    {H : ℝ} (H_pos : 0 < H) :
    ∃ F ≥ 0, ∀ ε > 0, ∃ δ > 0, ∃ Φ : Set (ℝ³ → ℝ³), device.IsTestFamily Φ ∧
      ∀ t, ∀ v ∈ device.clinging, ‖v - u t‖ ≤ δ → ∃ φ ∈ Φ, ∃ test : device.IsTestVelocity φ,
      ‖u t - test.toMotion‖ ≤ ε ∧ ∀ {g : FluidGrid ℝ} {o : ℝ³}
        {drag held lag : g.shape.Face → ℝ} {pushes : Fin 3 → g.shape.Sites → ℝ} {e : ℝ}
        {U : g.shape.Face → ℝ} {Q : g.shape.Sites → ℝ} {P' : σ → ℝ}, 0 ≤ e →
          g.IsDriven o device T (P t) (fun i => device.entering i v.fst) P' δ U →
          g.IsSolveOver o device axis P' (d t) (s t) drag held pushes lag H δ e U Q →
            g.errorEnergy drag (U - g.faceMean o fun a x => φ x a) ≤ ε + F * e ^ 2 +
              (∏ a, g.h a) * ∑ x, (U - g.faceMean o fun a x => φ x a) x * lag x := by
  obtain ⟨B, B_le⟩ := (isCompact_range continuous_u).isBounded.exists_norm_le
  have u_le (t : X) : ‖u t‖ ≤ B := B_le _ (mem_range_self t)
  obtain ⟨ρ, ρ_pos, slow⟩ := exists_slow few closed apart
  let F : ℝ := 36 * H ^ 2 * ((B + 1) ^ 2 + 10 * volume.real device.Ω)
  have F_nonneg : 0 ≤ F := by positivity
  refine ⟨2 * F, by positivity, fun ε ε_pos => ?_⟩
  -- what holds for the times of two sets holds for those of both
  suffices all : ∃ δ > 0, ∃ Φ : Set (ℝ³ → ℝ³), device.IsTestFamily Φ ∧
      ∀ t ∈ (univ : Set X), ∀ v ∈ device.clinging, ‖v - u t‖ ≤ δ →
      ∃ φ ∈ Φ, ∃ test : device.IsTestVelocity φ,
      ‖u t - test.toMotion‖ ≤ ε ∧ ∀ {g : FluidGrid ℝ} {o : ℝ³}
        {drag held lag : g.shape.Face → ℝ} {pushes : Fin 3 → g.shape.Sites → ℝ} {e : ℝ}
        {U : g.shape.Face → ℝ} {Q : g.shape.Sites → ℝ} {P' : σ → ℝ}, 0 ≤ e →
          g.IsDriven o device T (P t) (fun i => device.entering i v.fst) P' δ U →
          g.IsSolveOver o device axis P' (d t) (s t) drag held pushes lag H δ e U Q →
            g.errorEnergy drag (U - g.faceMean o fun a x => φ x a) ≤ ε + 2 * F * e ^ 2 +
              (∏ a, g.h a) * ∑ x, (U - g.faceMean o fun a x => φ x a) x * lag x by
    obtain ⟨δ, δ_pos, Φ, family, all⟩ := all
    exact ⟨δ, δ_pos, Φ, family, fun t => all t (mem_univ t)⟩
  refine isCompact_univ.induction_on
    ⟨1, one_pos, ∅, .empty, fun t t_mem => t_mem.elim⟩
    (fun S S' subset ⟨δ, δ_pos, Φ, family, all⟩ =>
      ⟨δ, δ_pos, Φ, family, fun t t_mem => all t (subset t_mem)⟩)
    (fun S S' ⟨δ, δ_pos, Φ, family, all⟩ ⟨δ', δ'_pos, Φ', family', all'⟩ =>
      ⟨min δ δ', by positivity, Φ ∪ Φ', family.union family',
        fun t t_mem v v_mem v_near => ?_⟩) fun k _ => ?_
  · rcases t_mem with t_mem | t_mem
    · obtain ⟨φ, φ_mem, test, near, solved⟩ :=
        all t t_mem v v_mem (v_near.trans (min_le_left _ _))
      exact ⟨φ, .inl φ_mem, test, near, fun e_nonneg driven solve =>
        solved e_nonneg (driven.mono (min_le_left _ _)) (solve.mono (min_le_left _ _))⟩
    · obtain ⟨φ, φ_mem, test, near, solved⟩ :=
        all' t t_mem v v_mem (v_near.trans (min_le_right _ _))
      exact ⟨φ, .inr φ_mem, test, near, fun e_nonneg driven solve =>
        solved e_nonneg (driven.mono (min_le_right _ _)) (solve.mono (min_le_right _ _))⟩
  have fixed : Continuous fun x : ℝ³ => (k, x) := by fun_prop
  obtain ⟨Φ, family, r, r_pos, δ, δ_pos, near⟩ := exists_near_weak_flow snug bounded few closed
    apart lies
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
  obtain ⟨κ, κ_pos, slow⟩ := slow η η_pos
  let m : ℝ := min κ 1
  have m_pos : 0 < m := by positivity
  have moved : ∀ᶠ t in 𝓝 k, ‖u t - u k‖ < r / 2 := by
    have continuous : Continuous fun t => ‖u t - u k‖ := (continuous_u.sub continuous_const).norm
    exact continuous.continuousAt.eventually (gt_mem_nhds (by simpa using r_pos))
  have levels : ∀ᶠ t in 𝓝 k, ∀ i ∈ few.toFinset ∪ T, |P k i - P t i| < m / 2 :=
    (Finset.eventually_all _).mpr fun i _ => by
      have continuous := (continuous_const (y := P k i)).sub (continuous_P i) |>.abs
      exact continuous.continuousAt.eventually (gt_mem_nhds (by simpa using m_pos))
  refine ⟨_, nhdsWithin_le_nhds ((moved.and levels).and
    ((uniform continuous_d).and (uniform continuous_s))),
      min (min (min (δ / 2) (ρ / 2)) (min (r / 2) (m / 2))) (ε / 2), by positivity,
      Φ, family, fun t ⟨⟨u_near, level⟩, d_near, s_near⟩ v v_mem v_near => ?_⟩
  set δ' := min (min (min (δ / 2) (ρ / 2)) (min (r / 2) (m / 2))) (ε / 2)
  have δ'_le : δ' ≤ δ / 2 ∧ δ' ≤ ρ / 2 ∧ δ' ≤ r / 2 ∧ δ' ≤ m / 2 :=
    ⟨(min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _)),
      (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _)),
      (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _)),
      (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))⟩
  have δ'_ε : δ' ≤ ε / 2 := min_le_right _ _
  obtain ⟨φ, φ_mem, test, φ_near, solved⟩ := near v v_mem (by
    refine (norm_sub_le_norm_sub_add_norm_sub _ (u t) _).trans_lt ?_
    linarith)
  refine ⟨φ, φ_mem, test, ?_, ?_⟩
  · refine (norm_sub_le_norm_sub_add_norm_sub _ v _).trans ?_
    rw [norm_sub_rev] at v_near
    linarith [δ'_ε]
  · intro g o drag held lag pushes e U Q P' e_nonneg driven solve
    -- the pressures that the solve holds give way to those of the flow
    let Δ (i : σ) : ℝ := if i ∈ T then P k i - P t i else P k i - P' i
    have Δ_le {i : σ} (i_mem : i ∈ few.toFinset ∪ T) : |Δ i| ≤ m := by
      have := level i i_mem
      by_cases stated : i ∈ T
      · simp only [Δ, ite_eq_left stated]
        linarith
      · simp only [Δ, ite_eq_right stated]
        refine (abs_sub_le _ (P t i) _).trans ?_
        have off := driven.holds i stated
        rw [abs_sub_comm] at off
        linarith
    obtain ⟨ψ, at_port, slow, low⟩ := slow Δ fun i i_mem =>
      (Δ_le (Finset.mem_union_left _ i_mem)).trans (min_le_left _ _)
    obtain ⟨held', Q', solve'⟩ := solve.near (P' := P' + Δ) (Δ := Δ)
      (fun i => rfl) (fun x x_mem => (d_near x x_mem).le) (fun x x_mem => (s_near x x_mem).le)
      (fun i x x_mem y close => at_port i x x_mem y
        ((close.trans δ'_le.2.1).trans_lt (half_lt_self ρ_pos))) slow low
    have twice : 2 * δ' ≤ δ := by linarith [δ'_le.1]
    have holds (i : σ) (i_notMem : i ∉ T) : (P' + Δ) i = P k i := by
      simp [Δ, i_notMem]
    have driven' : g.IsDriven o device T (P k) (fun i => device.entering i v.fst) (P' + Δ) δ U := by
      refine ⟨fun i i_notMem => by simpa [holds i i_notMem] using δ_pos.le, fun i i_mem => ?_⟩
      refine le_trans ?_ ((mul_le_mul_of_nonneg_left (driven.brings i i_mem) zero_le_two).trans
        twice)
      rw [mul_left_comm]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      have := (abs_add_le (P' i) (Δ i)).trans (add_le_add_right
        ((Δ_le (Finset.mem_union_right _ i_mem)).trans (min_le_right _ _)) _)
      rw [Pi.add_apply]
      linarith [abs_nonneg (P' i)]
    refine (solved (by positivity) holds driven' (solve'.mono twice)).trans ?_
    have square : (e + η) ^ 2 ≤ 2 * e ^ 2 + 2 * η ^ 2 := by nlinarith [sq_nonneg (e - η)]
    have scaled := mul_le_mul_of_nonneg_left square F_nonneg
    simp only [F] at scaled η_small ⊢
    linarith

end MicroSimulator.FluidGrid
