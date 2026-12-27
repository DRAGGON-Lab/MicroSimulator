module

public import MicroSimulator.Convergence.Lone /- isLone -/
public import MicroSimulator.Convergence.NearColony /- stirs, sounds -/

/-!
# Runs approach the solution of their document

Between two events the cells of a document, the flow that they stir, and the signals that they make
and hear are a `Stirring` and its `Hearing`. The runs of these converge, `Hearing.converges`, so the
runs of the document do, `Model.exists_run_near_signals`. A run is held against the laws of the
document at its own numbers and by its own clock, `Model.IsRun`, and it may begin from cells, from
concentrations, and at a time that are a little off. This is how a run stands after an event, so the
theorem holds from each event to the next, as `Leg` and `Events` show.

The conditions are those of the engine's plain case. The flow may be resolved over the depth of the
device or a shallow one, `Model.grip`. It may answer the cells or be what the ports drive, whatever
the cells do. If it answers them, their speed of swimming follows no signal, so that it changes with
their numbers alone. No port opens onto a reservoir. What the ports state does not jump, and nor do
the levels of the media in them.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open MicroSimulator.Lattice (Direction)

namespace MicroSimulator.Model

open Document MovingColony

variable {model : Model} {start : model.State} {limits : model.Limits} {reach T : ℝ}

/-! ### The clock of a run -/

/-- **What does not jump is steady**, over a stretch of the clock and one of the motion at once. -/
private theorem exists_steady {F : Type*} [PseudoMetricSpace F] {f : ℝ × ℝ → F} {a b : ℝ}
    (continuous : ContinuousOn f (Icc a b ×ˢ Icc 0 T)) {δ : ℝ} (δ_pos : 0 < δ) :
    ∃ ρ > 0, ∀ t ∈ Icc a b, ∀ t' ∈ Icc a b, ∀ s ∈ Icc 0 T, ∀ s' ∈ Icc 0 T,
      |t - t'| ≤ ρ → |s - s'| ≤ ρ → dist (f (t, s)) (f (t', s')) ≤ δ := by
  obtain ⟨ρ, ρ_pos, near⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous continuous) δ δ_pos
  refine ⟨ρ / 2, half_pos ρ_pos, fun t t_mem t' t'_mem s s_mem s' s'_mem t_near s_near =>
    (near _ ⟨t_mem, s_mem⟩ _ ⟨t'_mem, s'_mem⟩ ?_).le⟩
  rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
  exact (max_le t_near s_near).trans_lt (half_lt_self ρ_pos)

/-- **A run whose clock is nearly right drives the flow nearly as the model does**, and its ports
stand at nearly the same levels. -/
private theorem exists_clock_steady (sound : model.isSound)
    (inRange : InRange limits reach start) {a b : ℝ}
    (steady : ∀ n, ContinuousOn (model.stated n) (Icc a b))
    (settled : ∀ k u n, ContinuousOn (fun t => model.level k t u n) (Icc a b))
    {z : ℝ → Number start → ℝ} (continuous : ContinuousOn z (Icc 0 T)) {δ : ℝ} (δ_pos : 0 < δ) :
    ∃ ρ > 0, ∀ t ∈ Icc a b, ∀ t' ∈ Icc a b, |t - t'| ≤ ρ → ∀ s ∈ Icc 0 T,
      ‖(fluidMotionOf ((0, z s) : Sensed start) (model.settings t)).1 -
        (fluidMotionOf ((0, z s) : Sensed start) (model.settings t')).1‖ ≤ δ ∧
      (∀ n, |model.heldAt t n - model.heldAt t' n| ≤ δ) ∧
      ∀ s' ∈ Icc 0 T, |s - s'| ≤ ρ → ∀ k n,
        |portsOf start k t (z s) n - portsOf start k t' (z s') n| ≤ δ := by
  have pushes : ContinuousOn (fun p : ℝ × ℝ => model.settings p.1) (Icc a b ×ˢ Icc 0 T) :=
    continuousOn_pi.mpr fun n =>
      (steady n).comp continuousOn_fst fun p (p_mem : p ∈ Icc a b ×ˢ Icc 0 T) => p_mem.1
  have numbers : ContinuousOn (fun p : ℝ × ℝ => z p.2) (Icc a b ×ˢ Icc 0 T) :=
    continuous.comp continuousOn_snd fun p (p_mem : p ∈ Icc a b ×ˢ Icc 0 T) => p_mem.2
  have states : ContinuousOn (fun p : ℝ × ℝ => (model.settings p.1, ((0, z p.2) : Sensed start)))
      (Icc a b ×ˢ Icc 0 T) := pushes.prodMk (continuousOn_const.prodMk numbers)
  have motions : Continuous fun p : model.Settings × Sensed start => (fluidMotionOf p.2 p.1).1 :=
    (LocallyLipschitz.at_self (limits := limits) (reach := reach)
      (locallyLipschitz_fluidMotionOf sound) inRange).continuous
  have flows : Continuous fun p : model.Settings × Sensed start => (flowOf p.2 p.1).1 :=
    continuous_subtype_val.comp (LocallyLipschitz.at_self (limits := limits) (reach := reach)
      (locallyLipschitz_flowOf sound) inRange).continuous
  have levels (k : Fin model.names.signals) (n : ℕ) : ContinuousOn
      (fun p : ℝ × ℝ => portsOf start k p.1 (z p.2) n) (Icc a b ×ˢ Icc 0 T) := by
    obtain ⟨N, N_nonneg, near⟩ := exists_level_sub_le k
    intro p p_mem
    have flow := (flows.comp_continuousOn states) p p_mem
    set u := (flowOf ((0, z p.2) : Sensed start) (model.settings p.1)).1
    have still : ContinuousWithinAt (fun q : ℝ × ℝ => model.level k q.1 u n)
        (Icc a b ×ˢ Icc 0 T) p :=
      ((settled k u n).comp continuousOn_fst fun _ q_mem => q_mem.1) p p_mem
    have gap : Tendsto (fun q : ℝ × ℝ => portsOf start k q.1 (z q.2) n - model.level k q.1 u n)
        (𝓝[Icc a b ×ˢ Icc 0 T] p) (𝓝 0) := by
      refine squeeze_zero_norm (fun q => near q.1 _ u n) ?_
      have := ((tendsto_iff_norm_sub_tendsto_zero.mp flow).const_mul N)
      simpa using this
    have sum := gap.add still
    simp only [sub_add_cancel, zero_add] at sum
    exact sum
  obtain ⟨ρ, ρ_pos, near⟩ := exists_steady (f := fun p : ℝ × ℝ =>
    ((fluidMotionOf ((0, z p.2) : Sensed start) (model.settings p.1)).1, model.settings p.1,
      fun (k : Fin model.names.signals) (n : model.numbers) => portsOf start k p.1 (z p.2) n))
    ((motions.comp_continuousOn states).prodMk (pushes.prodMk
      (continuousOn_pi.mpr fun k => continuousOn_pi.mpr fun n => levels k n))) δ_pos
  refine ⟨ρ, ρ_pos, fun t t_mem t' t'_mem t_near s s_mem => ⟨?_, fun n => ?_,
    fun s' s'_mem s_near k n => ?_⟩⟩
  · have := near t t_mem t' t'_mem s s_mem s s_mem t_near (by simpa using ρ_pos.le)
    exact (dist_eq_norm _ _).symm.trans_le ((le_max_left _ _).trans this)
  · by_cases here : n ∈ model.numbers ∧ n ∉ model.stating
    · have := near t t_mem t' t'_mem s s_mem s s_mem t_near (by simpa using ρ_pos.le)
      have := ((le_max_left _ _).trans (le_max_right _ _)).trans this
      simp only [heldAt, here.2, ite_false]
      exact (dist_le_pi_dist (model.settings t) (model.settings t') ⟨n, here.1⟩).trans this
    · have zero (t : ℝ) : model.heldAt t n = 0 := by
        unfold heldAt
        split_ifs with stating
        · rfl
        · have out : n ∉ model.numbers := fun inside => here ⟨inside, stating⟩
          rw [Model.stated, portAt_eq_none out]
          rfl
      simpa [zero] using δ_pos.le
  · by_cases here : n ∈ model.numbers
    · have := near t t_mem t' t'_mem s s_mem s' s'_mem t_near s_near
      have := ((le_max_right _ _).trans (le_max_right _ _)).trans this
      let L (t : ℝ) (y : Number start → ℝ) (k : Fin model.names.signals) (n : model.numbers) : ℝ :=
        portsOf start k t y n
      exact ((dist_le_pi_dist (L t (z s) k) (L t' (z s') k) ⟨n, here⟩).trans
        (dist_le_pi_dist (L t (z s)) (L t' (z s')) k)).trans this
    · have zero (t : ℝ) (y : Number start → ℝ) : portsOf start k t y n = 0 :=
        level_eq_zero k here _ _
      simpa [zero] using δ_pos.le

/-! ### Runs from near starts -/

/-- **What the theorem asks of a flow and of signals**, in a device that faces the axis `axis i`
with its port `i`, and while the clock is between `a` and `b`. -/
structure HasPlainFluid (model : Model) (axis : ℕ → Fin 3) (a b : ℝ) : Prop where
  /-- no signal changes how fast a cell swims, if the flow answers the cells -/
  swims : model.answers → model.swimsAlike
  /-- each port faces one way -/
  faces : model.environment.device.facesOneWay
  /-- no port opens onto a reservoir -/
  alone : model.device.reservoirs = .none model.device.port
  /-- a motion that the walls admit is a limit of test velocities -/
  suits : model.grip.Suits model.device axis
  /-- the ports lie across their axes -/
  lies : model.device.LiesAcross axis
  /-- what the ports state does not jump -/
  steady : ∀ n, ContinuousOn (model.stated n) (Icc a b)
  /-- nor do the levels of the media in them -/
  settled : ∀ k u n, ContinuousOn (fun t => model.level k t u n) (Icc a b)

/-- **The plain case of the engine.** Of a document that states no signals and no ports nothing is
asked but that it is sound and covered, as the well-posedness of the model does. -/
structure IsPlain (model : Model) (axis : ℕ → Fin 3) (a b : ℝ) : Prop where
  /-- the document is sound -/
  sound : model.isSound
  /-- every feature of the model has a meaning in the library -/
  covered : model.isCovered
  /-- its cells are alone, or their flow and their signals are of the plain kind -/
  fluid : ¬ model.isLone → model.HasPlainFluid axis a b

/-- **The runs of a document approach its solution**, up to the corners of its device and between
two events. A run has a start and a clock of its own. It may begin from cells that are a little off,
in their numbers and in what stays the same until the next event, as long as their radii are right,
and its concentrations and its clock may be a little off as well. If its grid is fine, its steps are
short, and its solves are exact enough, the numbers of its cells are within `ε` of those of the
solution at every step, and so are what they hear and each signal by amount. What the cells read of
the flow is as near, but for an error that each solve shrinks by the factor `q`. What they make of a
reading greater than `R` does not matter, since none is. -/
theorem exists_run_near_signals {axis : ℕ → Fin 3} {a b : ℝ} (sound : model.isSound)
    (covered : model.isCovered) (fluid : model.HasPlainFluid axis a b)
    (inRange : InRange limits reach start) (T_pos : 0 < T)
    (starts : a ≤ start.t) (ends : start.t + T ≤ b) {motion : MotionFrom start}
    (solves : model.coupled.IsSolution T start motion)
    {H G α D₁ : ℝ} (H_pos : 0 < H) (α_pos : 0 < α) :
    ∃ q ≥ 0, q < 1 ∧ ∃ B ≥ 0, ∃ R, ∀ ε > 0, ∃ d₀ > 0, ∀ᶠ alike in 𝓝 (Alike.self inRange),
      alike.HasRadii → |alike.t - start.t| ≤ d₀ →
        ‖(numbersOf alike.cell : Number start → ℝ) - numbersOf start.cell‖ ≤ d₀ →
        ∀ {g : FluidGrid ℝ} {o : ℝ³} {behind : g.FluidSite → Direction → Behind g.FluidSite ℕ}
          {d Δt : ℝ} {record : Record alike.state g}, d ≤ d₀ →
          IsRun record axis o behind H G R α D₁ d Δt → record.N * Δt ≤ T →
          a ≤ alike.t → alike.t + record.N * Δt ≤ b →
          (∀ k, (∏ a, g.h a) * ∑ i, |record.c 0 k i - g.siteMean o (start.c k) i| ≤ d₀) →
          ∀ n ≤ record.N, ‖record.Z n - numbersOf (motion.cell (n * Δt))‖ ≤ ε ∧
            (n < record.N → ‖record.reads n - seenAt (start.t + n * Δt)
              (numbersOf (motion.cell (n * Δt)))‖ ≤ ε + B * q ^ n) ∧
            (∀ k, (∏ a, g.h a) * ∑ i,
              |record.c n k i - g.siteMean o (motion.c (n * Δt) k).fst i| ≤ ε) ∧
            ‖record.hear n - heardOf motion (n * Δt)‖ ≤ ε := by
  obtain ⟨swims, faces, alone, suits, lies, steady, settled⟩ := fluid
  have T_nonneg := T_pos.le
  have gives := givesWay_device (opensApart_of_isSound sound) faces
  have bounded := gives.isBounded
  have finite := model.device.isFiniteMeasure_volume bounded
  have own {t : ℝ} (t_mem : t ∈ Icc 0 T) : start.t + t ∈ Icc a b :=
    ⟨by linarith [t_mem.1], by linarith [t_mem.2]⟩
  have law : Integrates T (fun t => (numbersOf (motion.cell t) : Number start → ℝ)) fun t =>
      changeAt (start.t + t) ((heardOf motion t, numbersOf (motion.cell t)) : Sensed start) :=
    integrates_pi.mpr fun j => numbers_isSolution solves inRange.unpressed T_nonneg
      (ρ := heardOf motion) (fun _ _ _ _ => rfl)
        (fun t t_mem _ k => read_nonneg (solves.c_nonneg k t t_mem) _) j
  have z_continuous := law.continuousOn T_nonneg
  have hears := continuousOn_heardOf sound covered inRange T_nonneg solves
  obtain ⟨cells, z_eq, grip_eq, u_eq, stating_eq, P_eq, seen_eq, rod_eq, -, ζ_eq, give_eq,
    heard_eq, f_eq, μ_eq⟩ := exists_stirring (isDeaf swims) sound bounded
      inRange T_nonneg (fun n => (steady n).comp (by fun_prop) fun _ t_mem => own t_mem) hears law
  have clock {δ : ℝ} (δ_pos : 0 < δ) :=
    exists_clock_steady sound inRange steady settled z_continuous δ_pos
  have steady_levels (k) (n) : ContinuousOn
      (fun t => portsOf start k (start.t + t) (numbersOf (motion.cell t)) n) (Icc 0 T) := by
    refine Metric.continuousOn_iff.mpr fun t t_mem δ δ_pos => ?_
    obtain ⟨ρ, ρ_pos, near⟩ := clock (half_pos δ_pos)
    refine ⟨ρ, ρ_pos, fun t' t'_mem close => (((near _ (own t'_mem) _ (own t_mem) ?_ _
      t'_mem).2.2 _ t_mem close.le k n).trans_lt (half_lt_self δ_pos))⟩
    rw [add_sub_add_left_eq_sub]
    exact close.le
  obtain ⟨hearing, p_eq, level_eq, spreads_eq, near_eq, releases_eq, takes_eq, loses_eq, follow⟩ :=
    exists_hearing sound bounded covered (isDeaf swims) alone inRange T_nonneg solves
      steady_levels cells z_eq u_eq heard_eq
  obtain ⟨q, q_nonneg, q_lt, B, B_nonneg, R, near⟩ := hearing.converges (grip_eq ▸ suits)
    gives.isTight alone
      (fun _ => nonempty_solutes (opensApart_of_isSound sound) _) bounded finite_ports
        model.isCompact_port (fun _ _ => disjoint_ports sound) lies T_pos (G := G) (D₁ := D₁)
          H_pos (half_pos α_pos)
  refine ⟨q, q_nonneg, q_lt, B, B_nonneg, R, fun ε ε_pos => ?_⟩
  obtain ⟨_, _, d', d'_pos, near⟩ := near ε ε_pos
  -- the numbers and what is heard have a bound
  obtain ⟨A, z_le⟩ := isCompact_Icc.exists_bound_of_continuousOn z_continuous
  obtain ⟨C, h_le⟩ := isCompact_Icc.exists_bound_of_continuousOn hears
  let M : ℝ := max A C + cells.r
  have within (t) (t_mem : t ∈ Icc 0 T) (y : Number start → ℝ) (close : ‖y - cells.z t‖ ≤ cells.r) :
      ‖y‖ ≤ M := by
    have := norm_le_norm_add_norm_sub' y (cells.z t)
    have size : ‖cells.z t‖ ≤ A := z_eq ▸ z_le t t_mem
    linarith [le_max_left A C]
  have within' (t) (t_mem : t ∈ Icc 0 T) (h : start.alive → Fin model.names.signals → ℝ)
      (close : ‖h - cells.heard t‖ ≤ cells.r) : ‖h‖ ≤ M := by
    have := norm_le_norm_add_norm_sub' h (cells.heard t)
    have size : ‖cells.heard t‖ ≤ C := heard_eq ▸ h_le t t_mem
    linarith [le_max_right A C]
  let n₀ : ℝ := Fintype.card start.alive
  have n₀_nonneg : 0 ≤ n₀ := Nat.cast_nonneg _
  let δ : ℝ := d' / (2 * (n₀ + 1))
  have δ_pos : 0 < δ := by positivity
  have δ_eq : (n₀ + 1) * δ = d' / 2 := by
    simp only [δ]
    field_simp
  have μ_pos : 0 < ((model.environment.viscosity : ℚ) : ℝ) := viscosity_pos model
  set μ : ℝ := ((model.environment.viscosity : ℚ) : ℝ) with μ_def
  let ω : ℝ := min (δ / 2) (μ * δ)
  have ω_pos : 0 < ω := by positivity
  obtain ⟨ρ, ρ_pos, clock⟩ := clock ω_pos
  refine ⟨min (min (d' / 2) (α / 2)) (min δ ρ), by positivity, ?_⟩
  filter_upwards [Alike.eventually_answersNear sound inRange M R δ_pos,
    Alike.eventually_soundsNear sound bounded inRange M δ_pos,
    Alike.eventually_portsOf_near inRange sound M (half_pos δ_pos)]
    with alike answersNear soundsNear portsNear
  intro same late numbers g o behind d Δt record d_le run lasts early over signals
  have d_half : d ≤ d' / 2 := d_le.trans ((min_le_left _ _).trans (min_le_left _ _))
  have small : δ ≤ d' / 2 := by
    have := mul_nonneg n₀_nonneg δ_pos.le
    linarith
  have to_δ : min (min (d' / 2) (α / 2)) (min δ ρ) ≤ δ := (min_le_right _ _).trans (min_le_left _ _)
  have to_ρ : min (min (d' / 2) (α / 2)) (min δ ρ) ≤ ρ :=
    (min_le_right _ _).trans (min_le_right _ _)
  have Δt_pos := run.Δt_pos
  have time {n : ℕ} (n_le : n ≤ record.N) : (n : ℝ) * Δt ∈ Icc 0 T :=
    ⟨by positivity, (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr n_le) Δt_pos.le).trans lasts⟩
  have shown {n : ℕ} (n_le : n ≤ record.N) : alike.t + n * Δt ∈ Icc a b := by
    have := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ).mpr n_le) Δt_pos.le
    exact ⟨by linarith [(time n_le).1], by linarith⟩
  have off (t : ℝ) : |alike.t + t - (start.t + t)| ≤ ρ := by
    rw [add_sub_add_right_eq_sub]
    exact late.trans to_ρ
  have z_zero : cells.z 0 = numbersOf start.cell := by
    rw [z_eq]
    exact congrArg numbersOf solves.cell_start
  have stirs := run.stirs same bounded grip_eq stating_eq rod_eq ζ_eq give_eq f_eq μ_eq z_zero
    δ_pos.le (d' := d') (by linarith) lasts (numbers.trans to_δ) answersNear within within'
    fun n n_le => by
      obtain ⟨motions, holds, -⟩ := clock _ (shown n_le) _ (own (time n_le)) (off _) _ (time n_le)
      refine ⟨_, grip_eq ▸ free_subset_motions (fluidMotionOf
        ((0, numbersOf (motion.cell (n * Δt))) : Sensed start)
          (model.settings (alike.t + n * Δt))).2, ?_, fun i i_mem =>
          intake_flowOf_of_statesSpeed (opensApart_of_isSound sound) (hasWays_of_isCovered covered)
            _ i_mem _, fun i => ?_⟩
      · rw [u_eq]
        exact motions.trans ((min_le_left _ _).trans (by linarith))
      · rw [P_eq]
        have := (holds i).trans (min_le_right _ _)
        simp only [Pi.smul_apply, smul_eq_mul]
        rw [← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr μ_pos), inv_mul_le_iff₀ μ_pos]
        exact this
  obtain ⟨grid, D, sounds⟩ := run.sounds (d' := d') (Λ := 0) same spreads_eq near_eq releases_eq
    takes_eq loses_eq δ_pos.le (by linarith) (by linarith)
    (d_le.trans ((min_le_left _ _).trans (min_le_right _ _))) lasts (soundsNear same) within within'
    (fun k => by
      rw [p_eq]
      have same : (motion.c 0 k).fst = start.c k := solves.c_start k
      rw [same]
      exact (signals k).trans (((min_le_left _ _).trans (min_le_left _ _)).trans (by linarith)))
    fun n n_lt close k i => by
      have t'_mem := time (n := n + 1) n_lt
      have one := portsNear (alike.t + (n + 1 : ℕ) * Δt) (record.Z n)
        (within _ (time n_lt.le) _ close) k i
      have two := follow k (alike.t + (n + 1 : ℕ) * Δt) _ (time n_lt.le) _ close i
      have three := ((clock _ (shown (n := n + 1) n_lt) _ (own t'_mem) (off _) _
        (time n_lt.le)).2.2 _ t'_mem (by
          rw [abs_sub_comm, ← sub_mul]
          push_cast
          rw [add_sub_cancel_left, one_mul, abs_of_pos Δt_pos]
          exact run.Δt_le.trans (d_le.trans to_ρ)) k i).trans (min_le_left _ _)
      rw [level_eq]
      simp only [levelsAlong, projIcc_of_mem T_nonneg t'_mem]
      have z_n : cells.z (n * Δt) = numbersOf (motion.cell (n * Δt)) := congrFun z_eq _
      rw [z_n] at two ⊢
      have := abs_sub_le (portsOf alike.state k (alike.t + (n + 1 : ℕ) * Δt) (record.Z n) i)
        (portsOf start k (alike.t + (n + 1 : ℕ) * Δt) (record.Z n) i)
        (portsOf start k (start.t + (n + 1 : ℕ) * Δt)
          (numbersOf (motion.cell ((n + 1 : ℕ) * Δt))) i)
      have := abs_sub_le (portsOf start k (alike.t + (n + 1 : ℕ) * Δt) (record.Z n) i)
        (portsOf start k (alike.t + (n + 1 : ℕ) * Δt) (numbersOf (motion.cell (n * Δt))) i)
        (portsOf start k (start.t + (n + 1 : ℕ) * Δt)
          (numbersOf (motion.cell ((n + 1 : ℕ) * Δt))) i)
      rw [ite_self]
      linarith
  intro n n_le
  have all := near le_rfl stirs sounds n n_le
  rw [z_eq, seen_eq, p_eq, heard_eq] at all
  exact ⟨all.1, all.2.1, all.2.2.1, all.2.2.2.1⟩

end MicroSimulator.Model
