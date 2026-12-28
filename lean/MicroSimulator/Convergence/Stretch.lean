module

public import MicroSimulator.Convergence.NearColony /- stirs, sounds -/
public import MicroSimulator.Coupling.Colony.LastStep /- converges_to_jump -/

/-!
# A stretch of a run without a jump

Between two events the cells of a document, the flow that they stir, and the signals that they make
and hear are a `Stirring` and its `Hearing`, as long as nothing jumps that the ports and the media
state. The runs of these converge, `Hearing.converges_to_jump`, so the runs by the laws of the
document do, `Model.exists_stretch_near`. Such a run may begin from any numbers and concentrations
that are near those of the course which it is held against. At each step its ports state nearly what
they do along the course. In the last step their levels may be those after a jump, since a step
takes the levels that hold when it ends.

Of the device it is asked that its walls face one way and that its ports be straight or have frames,
`Shape.facesOneWay`. The flow may be resolved over the depth of the device or a shallow one,
`Model.grip`. It may answer the cells or be what the ports drive, whatever the cells do.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open MicroSimulator.Lattice (Direction)

namespace MicroSimulator.Model

open Document MovingColony

variable {model : Model} {start : model.State} {limits : model.Limits} {reach T : ℝ}

/-- What the ports hold follows what they state. -/
private theorem abs_heldAt_sub_le (P P' : model.Settings) (n : ℕ) :
    |heldAt P n - heldAt P' n| ≤ ‖P - P'‖ := by
  unfold heldAt forPort
  split_ifs with stating here
  · simp
  · exact norm_le_pi_norm (P - P') ⟨n, here⟩
  · simp

/-- **Ports that state nearly the same drive the flow nearly alike**, among cells whose numbers and
signals have a size of at most `M`. -/
private theorem exists_fluidMotionOf_sub_le (sound : model.isSound)
    (inRange : InRange limits reach start) (M : ℝ) :
    ∃ K, 0 ≤ K ∧ ∀ P P' : model.Settings, ∀ s : Sensed start, ‖P‖ ≤ M → ‖P'‖ ≤ M → ‖s‖ ≤ M →
      ‖(fluidMotionOf s P).1 - (fluidMotionOf s P').1‖ ≤ K * ‖P - P'‖ := by
  have follows : LocallyLipschitz fun p : model.Settings × Sensed start =>
      (fluidMotionOf p.2 p.1).1 := LocallyLipschitz.at_self (limits := limits) (reach := reach)
    (locallyLipschitz_fluidMotionOf sound) inRange
  obtain ⟨K, K_nonneg, near⟩ := IsLipschitzWithin.of_locallyLipschitz (R := M) follows
  refine ⟨K, K_nonneg, fun P P' s P_le P'_le s_le => ?_⟩
  have moved := near (P, s) (P', s) (max_le P_le s_le) (max_le P'_le s_le)
  rw [Prod.mk_sub_mk, sub_self, Prod.norm_mk, norm_zero, max_eq_left (norm_nonneg _)] at moved
  exact moved

/-- **Runs approach the course that they are held against**, up to the corners of the device and
until something jumps that is stated. The course is one of the cells of the state `start` under a
program that does not jump. A run has cells that are nearly these, with the same radii, and at its
step `n` the ports and the media state `here n`. If it begins near the course, if what is stated is
near what the program says, but for the levels in its last step, and if its grid is fine, its steps
are short, and its solves are exact enough, the numbers of its cells are within `ε` of those of the
course at every step, and so are what they hear and each signal by amount. What a solve is given for
the cells has a bound. -/
theorem exists_stretch_near (sound : model.isSound) (covered : model.isCovered)
    (faces : model.environment.device.facesOneWay) (inRange : InRange limits reach start)
    (T_pos : 0 < T)
    [IsFiniteMeasure model.device.volume] {weights : Weights start model.device.volume}
    (tents : weights.AreTents) {now : ℝ → model.Statement} (program : IsProgram now)
    (steady : Continuous now) {a : ℝ}
    {c₀ : Fin model.names.signals → Lp ℝ 2 model.device.volume} {z₀ : Number start → ℝ}
    {c : ℝ → Fin model.names.signals → model.device.SoluteField} {z : ℝ → Number start → ℝ}
    (course : IsCourseBy sound inRange program weights a T c₀ z₀ c z)
    {H G α D₁ : ℝ} (H_pos : 0 < H) (α_pos : 0 < α) :
    ∃ R G', ∀ ε > 0, ∃ d₀ > 0, ∀ᶠ alike in 𝓝 (Alike.self inRange), alike.HasRadii →
      ∀ {g : FluidGrid ℝ} {o : ℝ³} {behind : g.FluidSite → Direction → Behind g.FluidSite ℕ}
        {d Δt : ℝ} {record : Record alike.state g} {here : ℕ → model.Statement}, d ≤ d₀ →
        IsRunBy record here o behind H G R α D₁ d Δt → record.N * Δt ≤ T →
        ‖record.Z 0 - z₀‖ ≤ d₀ →
        (∀ k, g.off model.device o (record.c 0 k) (record.b 0 k) (c₀ k) ≤ d₀) →
        (∀ n, IsStated (here n)) →
        (∀ n < record.N, ‖(here n).1 - (now (a + n * Δt)).1‖ ≤ d₀) →
        (∀ n, n + 1 < record.N → ‖here (n + 1) - now (a + (n + 1 : ℕ) * Δt)‖ ≤ d₀) →
        ∀ n ≤ record.N, ‖record.Z n - z (n * Δt)‖ ≤ ε ∧
          (∀ k, g.off model.device o (record.c n k) (record.b n k) (c (n * Δt) k).fst ≤ ε) ∧
          ‖record.hear n - (sensedOf c z (n * Δt)).1‖ ≤ ε ∧
          (n < record.N → ∀ j, ‖record.fed (n + 1) j‖ ≤ G') := by
  have T_nonneg := T_pos.le
  have fit := isFit_device (opensApart_of_isSound sound) faces
  have bounded := fit.isBounded
  have suits := suits_device (opensApart_of_isSound sound) faces
  have senses := continuousOn_sensedOf sound inRange tents program course T_nonneg
  have hears : ContinuousOn (fun t => (sensedOf c z t).1) (Icc 0 T) := senses.fst
  have z_continuous : ContinuousOn z (Icc 0 T) := senses.snd
  have along : Continuous fun t => now (a + t) := by fun_prop
  have law := integrates_numbers sound inRange tents program course T_nonneg
  obtain ⟨cells, z_eq, grip_eq, u_eq, stating_eq, P_eq, seen_eq, rod_eq, -, ζ_eq, give_eq,
    heard_eq, f_eq, μ_eq⟩ := exists_stirring sound bounded inRange T_nonneg
      (P := fun t => (now (a + t)).1) along.fst.continuousOn hears law
  obtain ⟨hearing, p_eq, level_eq, spreads_eq, near_eq, releases_eq, takes_eq, loses_eq, feed_eq,
    follow⟩ :=
    exists_hearing sound covered bounded inRange T_nonneg tents program
      along.continuousOn course cells z_eq u_eq heard_eq
  -- the levels lie between zero and the highest
  let Λ : ℝ := ∑ k, |model.highest k|
  have Λ_nonneg : 0 ≤ Λ := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have level_le {state : model.State} (k) {here : model.Statement} (stated : IsStated here)
      (y : Number state → ℝ) (n) : portsOf state k here y n ∈ Icc 0 Λ :=
    ⟨level_nonneg k _ _ _, (level_le_highest k stated _ _).trans ((le_abs_self _).trans
      (Finset.single_le_sum (f := fun k => |model.highest k|) (fun _ _ => abs_nonneg _)
        (Finset.mem_univ k)))⟩
  obtain ⟨q, q_nonneg, q_lt, B, B_nonneg, R₁, near⟩ := hearing.converges_to_jump (grip_eq ▸ suits)
    fit.isTight (areApart (opensApart_of_isSound sound))
      (fun _ => nonempty_solutes (opensApart_of_isSound sound) _) bounded finite_ports
        model.isCompact_port (fun _ _ => disjoint_ports sound) fit.liesAcross T_pos (G := G)
          (D₁ := D₁) H_pos (half_pos α_pos) Λ_nonneg
  -- the numbers and what is heard have a bound
  obtain ⟨A, s_le⟩ := isCompact_Icc.exists_bound_of_continuousOn senses
  let M : ℝ := A + cells.r
  have within (t) (t_mem : t ∈ Icc 0 T) (y : Number start → ℝ) (close : ‖y - cells.z t‖ ≤ cells.r) :
      ‖y‖ ≤ M := by
    have := norm_le_norm_add_norm_sub' y (cells.z t)
    have size : ‖cells.z t‖ ≤ A := z_eq ▸ (norm_snd_le _).trans (s_le t t_mem)
    linarith
  have within' (t) (t_mem : t ∈ Icc 0 T) (h : start.alive → Fin model.names.signals → ℝ)
      (close : ‖h - cells.heard t‖ ≤ cells.r) : ‖h‖ ≤ M := by
    have := norm_le_norm_add_norm_sub' h (cells.heard t)
    have size : ‖cells.heard t‖ ≤ A := heard_eq ▸ (norm_fst_le _).trans (s_le t t_mem)
    linarith
  -- so do the readings, and what the cells make of them
  obtain ⟨V, seen_le⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (Stirring.continuousOn_seen (cells := cells) bounded T_nonneg)
  let R : ℝ := max (max R₁ M) (V + 1 + B)
  obtain ⟨B₁, B₁_nonneg, sized⟩ := Alike.exists_isSized sound inRange M
  obtain ⟨F, given_le⟩ : ∃ F, ∀ j, ∀ s : Sensed start, ∀ φ, ‖s‖ ≤ M → ‖φ‖ ≤ R →
      ‖giveAt (start := start) j s.2 φ s.1‖ ≤ F := by
    have each (j : Spot start) := (isCompact_closedBall
      ((0, 0) : Sensed start × (Spot start → ℝ³)) (max M R)).exists_bound_of_continuousOn
        ((locallyLipschitz_giveAt_alike sound j).at_self inRange).continuous.continuousOn
    choose F le using each
    refine ⟨∑ j, |F j|, fun j s φ s_le φ_le => ((le j (s, φ) ?_).trans (le_abs_self _)).trans
      (Finset.single_le_sum (f := fun j => |F j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j))⟩
    exact mem_closedBall_zero_iff.mpr (max_le_max s_le φ_le)
  refine ⟨R, F + 2, fun ε ε_pos => ?_⟩
  obtain ⟨d', d'_pos, near⟩ := near (min ε (min 1 cells.r))
    (lt_min ε_pos (lt_min one_pos cells.r_pos))
  -- how what is stated enters
  obtain ⟨S, -, stated_le⟩ := model.exists_norm_statement_le
  obtain ⟨K₁, K₁_nonneg, motions⟩ := exists_fluidMotionOf_sub_le sound inRange (max S A)
  obtain ⟨K₂, K₂_nonneg, levels⟩ :=
    exists_portsOf_sub_le (start := start) sound inRange (max S A)
  let n₀ : ℝ := Fintype.card start.alive
  have n₀_nonneg : 0 ≤ n₀ := Nat.cast_nonneg _
  let δ : ℝ := min 1 (d' / (2 * (n₀ + 1)))
  have δ_pos : 0 < δ := by positivity
  have δ_le : (n₀ + 1) * δ ≤ d' / 2 := by
    refine (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)).trans_eq ?_
    field_simp
  have μ_pos : 0 < ((model.environment.viscosity : ℚ) : ℝ) := viscosity_pos model
  set μ : ℝ := ((model.environment.viscosity : ℚ) : ℝ) with μ_def
  let ω : ℝ := min (min (δ / (K₁ + 1)) (μ * δ)) (δ / (4 * (K₂ + 1)))
  have ω_pos : 0 < ω := by positivity
  have ω_le₁ : K₁ * ω ≤ δ := by
    have := mul_le_mul_of_nonneg_left
      (((min_le_left _ _).trans (min_le_left _ _) : ω ≤ δ / (K₁ + 1))) (by positivity : 0 ≤ K₁ + 1)
    rw [mul_div_cancel₀ _ (by positivity : K₁ + 1 ≠ 0)] at this
    linarith
  have ω_le₂ : K₂ * ω ≤ δ / 4 := by
    have := mul_le_mul_of_nonneg_left (min_le_right _ _ : ω ≤ δ / (4 * (K₂ + 1)))
      (by positivity : 0 ≤ 4 * (K₂ + 1))
    rw [mul_div_cancel₀ _ (by positivity : 4 * (K₂ + 1) ≠ 0)] at this
    linarith
  obtain ⟨ρ, ρ_pos, moves⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous z_continuous) ω ω_pos
  refine ⟨min (min (d' / (2 * (2 + B₁))) (α / 2)) (min (min 1 ω) (ρ / 2)), by positivity, ?_⟩
  filter_upwards [sized, Alike.eventually_answersNear sound inRange M R δ_pos,
    Alike.eventually_soundsNear sound bounded inRange M δ_pos,
    Alike.eventually_portsOf_near inRange sound M (half_pos δ_pos)]
    with alike sized answersNear soundsNear portsNear
  intro same g o behind d Δt record here d_le run lasts numbers signals stated drives stands
  have ⟨le₁, le₂⟩ := le_min_iff.mp (le_refl (min (min (d' / (2 * (2 + B₁))) (α / 2))
    (min (min 1 ω) (ρ / 2))))
  have ⟨to_part, to_α⟩ := le_min_iff.mp le₁
  have to_d'_all : (2 + B₁) * d ≤ d' / 2 := by
    have := mul_le_mul_of_nonneg_left (d_le.trans to_part) (by positivity : 0 ≤ 2 + B₁)
    refine this.trans_eq ?_
    field_simp
  have to_d' : min (min (d' / (2 * (2 + B₁))) (α / 2)) (min (min 1 ω) (ρ / 2)) ≤ d' / 2 := by
    refine to_part.trans (div_le_div_of_nonneg_left d'_pos.le two_pos ?_)
    linarith
  have ⟨le₃, to_ρ⟩ := le_min_iff.mp le₂
  have ⟨to_one, to_ω⟩ := le_min_iff.mp le₃
  have small : n₀ * δ + δ ≤ d' / 2 := by linarith
  have small' : 0 ≤ n₀ * δ := by positivity
  have Δt_pos := run.Δt_pos
  have time {n : ℕ} (n_le : n ≤ record.N) : (n : ℝ) * Δt ∈ Icc 0 T :=
    ⟨by positivity, (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr n_le) Δt_pos.le).trans lasts⟩
  have z_size {t : ℝ} (t_mem : t ∈ Icc 0 T) : ‖z t‖ ≤ max S A :=
    ((norm_snd_le _).trans (s_le t t_mem)).trans (le_max_right _ _)
  have size {now : model.Statement} (stated : IsStated now) : ‖now‖ ≤ max S A :=
    (stated_le now stated).trans (le_max_left _ _)
  have z_zero : cells.z 0 = z₀ := by
    rw [z_eq]
    exact (isCourse_later_iff.mp course).2.1
  have M_le : M ≤ R := (le_max_right R₁ M).trans (le_max_left _ _)
  have R₁_le : R₁ ≤ R := (le_max_left R₁ M).trans (le_max_left _ _)
  have stirs := run.stirs (R₀ := R₁) same bounded grip_eq stating_eq rod_eq
    ζ_eq give_eq f_eq μ_eq δ_pos.le (d' := d') (by linarith) lasts
      (by rw [z_zero]; linarith) ⟨fun c h z φ h_le z_le φ_le => answersNear.gives c h z φ h_le z_le
        (φ_le.trans R₁_le), fun h z φ h_le z_le φ_le => answersNear.changes h z φ h_le
          z_le (φ_le.trans R₁_le)⟩ within within' M_le R₁_le fun n n_le => by
      rcases n_le.eq_or_lt with rfl | n_lt
      · refine ⟨cells.u (record.N * Δt), ?_, by simpa using d'_pos.le,
          fun n_lt => absurd n_lt (lt_irrefl _)⟩
        rw [grip_eq, u_eq]
        exact free_subset_motions (fluidMotionOf _ _).2
      have t_mem := time n_le
      have close := (drives n n_lt).trans to_ω
      refine ⟨_, grip_eq ▸ free_subset_motions (fluidMotionOf
        (sensedOf c z (n * Δt)) (here n).1).2, ?_, fun _ => ⟨fun i i_mem =>
          intake_flowOf_of_statesSpeed (opensApart_of_isSound sound) (hasWays_of_isCovered covered)
            _ i_mem _, fun i => ?_⟩⟩
      · rw [u_eq]
        refine (motions _ _ _ ((norm_fst_le _).trans (size (stated n)))
          ((norm_fst_le _).trans (size (program.stated _)))
            ((s_le _ t_mem).trans (le_max_right _ _))).trans ?_
        have := mul_le_mul_of_nonneg_left close K₁_nonneg
        linarith
      · rw [P_eq]
        simp only [Pi.smul_apply, smul_eq_mul]
        rw [← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr μ_pos), inv_mul_le_iff₀ μ_pos]
        exact ((abs_heldAt_sub_le _ _ i).trans close).trans
          ((min_le_left _ _).trans (min_le_right _ _))
  obtain ⟨grid, D, sounds⟩ := run.sounds (d' := d') (Λ := Λ) same spreads_eq near_eq releases_eq
    takes_eq loses_eq feed_eq δ_pos.le B₁_nonneg (by linarith) (d_le.trans to_α) lasts
    (soundsNear same) (sized same) within within' M_le
    (fun k => by
      rw [p_eq]
      have first : (c 0 k).fst = c₀ k := (isCourse_later_iff.mp course).1 k
      rw [first]
      exact (signals k).trans (by linarith))
    fun n n_lt close k i => by
      have t_mem := time n_lt.le
      have t'_mem := time (n := n + 1) n_lt
      have rate := mul_nonneg hearing.rate_nonneg (norm_nonneg (record.Z n - cells.z (n * Δt)))
      rw [level_eq]
      simp only [levelsAlong, projIcc_of_mem T_nonneg t'_mem]
      split_ifs with last
      · obtain ⟨low, high⟩ := level_le k (stated (n + 1)) (record.Z n) i
        obtain ⟨low', high'⟩ := level_le (state := start) k
          (program.stated (a + (n + 1 : ℕ) * Δt)) (z ((n + 1 : ℕ) * Δt)) i
        rw [abs_le]
        constructor <;> linarith
      have one := portsNear (here (n + 1)) (stated _) (record.Z n) (within _ t_mem _ close) k i
      have two := follow (here (n + 1)) (stated _) _ t_mem _ close k i
      have three := levels (here (n + 1)) (now (a + (n + 1 : ℕ) * Δt)) (z (n * Δt))
        (z ((n + 1 : ℕ) * Δt)) (size (stated _)) (size (program.stated _)) (z_size t_mem)
          (z_size t'_mem) k i
      have still : ‖z (n * Δt) - z ((n + 1 : ℕ) * Δt)‖ ≤ ω := by
        rw [← dist_eq_norm]
        refine (moves _ t_mem _ t'_mem ?_).le
        rw [Real.dist_eq, abs_sub_comm, ← sub_mul]
        push_cast
        rw [add_sub_cancel_left, one_mul, abs_of_pos Δt_pos]
        linarith [run.Δt_le]
      have states := (stands n (by omega)).trans to_ω
      have four := mul_le_mul_of_nonneg_left (add_le_add states still) K₂_nonneg
      have z_n : cells.z (n * Δt) = z (n * Δt) := congrFun z_eq _
      rw [z_n] at two ⊢
      have := abs_sub_le (portsOf alike.state k (here (n + 1)) (record.Z n) i)
        (portsOf start k (here (n + 1)) (record.Z n) i)
        (portsOf start k (now (a + (n + 1 : ℕ) * Δt)) (z ((n + 1 : ℕ) * Δt)) i)
      have := abs_sub_le (portsOf start k (here (n + 1)) (record.Z n) i)
        (portsOf start k (here (n + 1)) (z (n * Δt)) i)
        (portsOf start k (now (a + (n + 1 : ℕ) * Δt)) (z ((n + 1 : ℕ) * Δt)) i)
      linarith
  intro n n_le
  obtain ⟨numbers, reads, amounts, heard⟩ := near le_rfl stirs sounds n n_le
  have to_ε : min ε (min 1 cells.r) ≤ ε := min_le_left _ _
  have to_r : min ε (min 1 cells.r) ≤ cells.r := (min_le_right _ _).trans (min_le_right _ _)
  have to_one' : min ε (min 1 cells.r) ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have size := within _ (time n_le) _ (numbers.trans to_r)
  have size' := within' _ (time n_le) _ (heard.trans to_r)
  have own_reads (n_lt : n < record.N) : ‖record.reads n - cells.seen (n * Δt)‖ ≤ 1 + B :=
    (reads n_lt).trans (add_le_add to_one'
      (mul_le_of_le_one_right B_nonneg (pow_le_one₀ q_nonneg q_lt.le)))
  rw [z_eq] at numbers
  rw [p_eq] at amounts
  rw [heard_eq] at heard
  refine ⟨numbers.trans to_ε, fun k => (amounts k).trans to_ε, heard.trans to_ε, fun n_lt j => ?_⟩
  have reads_le : ‖record.reads n‖ ≤ R := by
    have := norm_le_norm_add_norm_sub' (record.reads n) (cells.seen (n * Δt))
    have := seen_le _ (time n_le)
    refine le_trans ?_ (le_max_right (max R₁ M) _)
    linarith [own_reads n_lt]
  have own := run.gives n n_lt ⟨size.trans M_le, size'.trans M_le⟩ reads_le j
  have other := answersNear.gives j (record.hear n) (record.Z n) (record.reads n) size' size
    reads_le
  have made := given_le j (record.hear n, record.Z n) (record.reads n)
    (max_le size' size) reads_le
  have δ_le_one : δ ≤ 1 := min_le_left _ _
  have one := norm_le_norm_add_norm_sub' (record.fed (n + 1) j)
    (giveAt (start := alike.state) j (record.Z n) (record.reads n) (record.hear n))
  have two := norm_le_norm_add_norm_sub' (giveAt (start := alike.state) j (record.Z n)
    (record.reads n) (record.hear n)) (giveAt (start := start) j (record.Z n) (record.reads n)
      (record.hear n))
  linarith

end MicroSimulator.Model
