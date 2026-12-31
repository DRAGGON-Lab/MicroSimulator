module

public import MicroSimulator.Convergence.NearColony /- stirs, sounds -/
public import MicroSimulator.Convergence.PortLevels /- exists_levelBy_near -/

/-!
# A stretch of a run without a jump

Between two events the cells of a document, the flow that they stir, and the signals that they make
and hear are a `Stirring` and its `Hearing`, as long as nothing jumps that the ports and the media
state. The runs of these converge, `Hearing.converges`, so the runs by the laws of the document do,
`Model.exists_stretch_near`. Such a run may begin from any numbers and concentrations that are near
those of the course which it is held against. At each step its ports state nearly what they do along
the course. In the first few steps their levels may be off, since the solves find the flow only in
time, `Model.exists_levelBy_near`. In the last step they may be those after a jump, since a step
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

/-- All numbers that are small enough stay small when they are multiplied by `K`. -/
private theorem exists_mul_le {K a : ℝ} (K_nonneg : 0 ≤ K) (a_pos : 0 < a) :
    ∃ ω > 0, ∀ ω' ≤ ω, K * ω' ≤ a := by
  refine ⟨a / (K + 1), by positivity, fun ω' le => ?_⟩
  refine (mul_le_mul_of_nonneg_left le K_nonneg).trans ?_
  rw [mul_div_assoc', div_le_iff₀ (by positivity)]
  linarith

/-- **What a solve is given for the cells** has a bound where what they make of all readings and
numbers of these sizes has one. -/
private theorem fed_le {alike : Alike limits reach start} {g : FluidGrid ℝ} {o : ℝ³}
    {behind : g.FluidSite → Direction → Behind g.FluidSite ℕ} {lag : ℕ}
    {H G R α D₁ d Δt M F δ e : ℝ} {record : Record alike.state g} {here : ℕ → model.Statement}
    (run : IsRunBy record here o behind lag H G R α D₁ d Δt) (near : alike.AnswersNear M R δ e)
    (le : ∀ j, ∀ s : Sensed start, ∀ φ, ‖s‖ ≤ M → ‖φ‖ ≤ R →
      ‖giveAt (start := start) j s.2 φ s.1‖ ≤ F) (δ_le : δ ≤ 1) (d_le : d ≤ 1) (M_le : M ≤ R)
    {n : ℕ} (n_lt : n < record.N) (Z_le : ‖record.Z n‖ ≤ M) (hear_le : ‖record.hear n‖ ≤ M)
    (reads_le : ‖record.reads n‖ ≤ R) (j : Spot start) : ‖record.fed (n + 1) j‖ ≤ F + 2 := by
  have own := run.gives n n_lt ⟨Z_le.trans M_le, hear_le.trans M_le⟩ reads_le j
  have other := near.gives j (record.hear n) (record.Z n) (record.reads n) hear_le Z_le reads_le
  have made := le j (record.hear n, record.Z n) (record.reads n) (max_le hear_le Z_le) reads_le
  have one := norm_le_norm_add_norm_sub' (record.fed (n + 1) j)
    (giveAt (start := alike.state) j (record.Z n) (record.reads n) (record.hear n))
  have two := norm_le_norm_add_norm_sub' (giveAt (start := alike.state) j (record.Z n)
    (record.reads n) (record.hear n)) (giveAt (start := start) j (record.Z n) (record.reads n)
      (record.hear n))
  linarith

/-- **Runs approach the course that they are held against**, up to the corners of the device and
until something jumps that is stated. The course is one of the cells of the state `start` under a
program that does not jump. A run has cells that are nearly these, with the same radii, and at its
step `n` the ports and the media state `here n`. If it begins near the course, if what is stated is
near what the program says, but for the levels in its last step, and if its grid is fine, its steps
are short, and its solves are exact enough, the numbers of its cells are within `ε` of those of the
course at every step, and so are what they hear and each signal by amount. No concentration of the
run is negative, and all have a bound that is the same for every grid. What the cells read and what
a solve is given for them has a bound as well. -/
theorem exists_stretch_near (sound : model.isSound) (covered : model.isCovered)
    (faces : model.environment.device.facesOneWay) (inRange : InRange limits reach start)
    (T_pos : 0 < T)
    [IsFiniteMeasure model.device.volume] {weights : Weights start model.device.volume}
    (tents : weights.AreTents) {now : ℝ → model.Statement} (program : IsProgram now)
    (steady : Continuous now) {a : ℝ}
    {c₀ : Fin model.names.signals → Lp ℝ 2 model.device.volume} {z₀ : Number start → ℝ}
    {c : ℝ → Fin model.names.signals → model.device.SoluteField} {z : ℝ → Number start → ℝ}
    (course : IsCourseBy sound inRange program weights a T c₀ z₀ c z)
    {lag : ℕ} {H G α D₁ : ℝ} (H_pos : 0 < H) (α_pos : 0 < α) :
    ∃ R G', ∀ ε > 0, ∃ d₀ > 0, ∀ᶠ alike in 𝓝 (Alike.self inRange), alike.HasRadii →
      ∀ {g : FluidGrid ℝ} {o : ℝ³} {behind : g.FluidSite → Direction → Behind g.FluidSite ℕ}
        {d Δt : ℝ} {record : Record alike.state g} {here : ℕ → model.Statement}, d ≤ d₀ →
        IsRunBy record here o behind lag H G R α D₁ d Δt → record.N * Δt ≤ T →
        ‖record.Z 0 - z₀‖ ≤ d₀ →
        (∀ k, g.off model.device o (record.c 0 k) (record.b 0 k) (c₀ k) ≤ d₀) →
        (∀ n, IsStated (here n)) →
        (∀ n < record.N, ‖(here n).1 - (now (a + n * Δt)).1‖ ≤ d₀) →
        (∀ n, n + 1 < record.N → ‖here (n + 1) - now (a + (n + 1 : ℕ) * Δt)‖ ≤ d₀) →
        ∀ n ≤ record.N, ‖record.Z n - z (n * Δt)‖ ≤ ε ∧
          (∀ k, g.off model.device o (record.c n k) (record.b n k) (c (n * Δt) k).fst ≤ ε) ∧
          ‖record.hear n - (sensedOf c z (n * Δt)).1‖ ≤ ε ∧
          (n < record.N → ‖record.reads n‖ ≤ G' ∧ ∀ j, ‖record.fed (n + 1) j‖ ≤ G') ∧
          (∀ k i, 0 ≤ record.c n k i) ∧
          ∀ k, (∀ i, record.c n k i ≤ G') ∧
            ∀ j ∈ model.device.reservoirs.held, record.b n k j ≤ G' := by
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
  obtain ⟨hearing, p_eq, level_eq, spreads_eq, near_eq, releases_eq, takes_eq, loses_eq,
    feed_eq⟩ :=
    exists_hearing sound covered bounded inRange T_nonneg tents program
      along.continuousOn course cells z_eq u_eq heard_eq
  -- the levels lie between zero and the highest, and those of a run are near the ones of the flow
  obtain ⟨θ₀, θ₀_nonneg, θ₀_lt, K₃, K₃_nonneg, R₂, near_level⟩ := exists_levelBy_near sound covered
    faces cells grip_eq stating_eq give_eq T_nonneg lag (G := G) H_pos
  let Λ₀ : ℝ := ∑ k, |model.highest k|
  have Λ₀_nonneg : 0 ≤ Λ₀ := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have highest_le (k) : model.highest k ≤ Λ₀ := (le_abs_self _).trans
    (Finset.single_le_sum (f := fun k => |model.highest k|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ k))
  -- in the first steps the medium may be older than the run
  let θ : ℝ := max θ₀ (1 / 2)
  have θ_pos : 0 < θ := lt_max_of_lt_right (by norm_num)
  have θ_nonneg := θ_pos.le
  have θ_lt : θ < 1 := max_lt θ₀_lt (by norm_num)
  have R_nonneg := hearing.rate_nonneg
  have D_sum : 0 ≤ ∑ k, model.coupled.D k :=
    Finset.sum_nonneg fun k _ => (model.coupled.D_pos k).le
  let Λ₁ : ℝ := (|G| + hearing.rate + |D₁| + ∑ k, model.coupled.D k) / θ ^ lag
  have Λ₁_nonneg : 0 ≤ Λ₁ := by positivity
  let Λ : ℝ := Λ₀ + K₃ + (2 * hearing.rate + Λ₁)
  have Λ_nonneg : 0 ≤ Λ := by positivity
  have older (n : ℕ) (n_lt : n < lag) :
      |G| + hearing.rate + |D₁| + ∑ k, model.coupled.D k ≤ Λ * θ ^ n := by
    have whole : Λ₁ * θ ^ lag = |G| + hearing.rate + |D₁| + ∑ k, model.coupled.D k :=
      div_mul_cancel₀ _ (by positivity)
    rw [← whole]
    exact mul_le_mul (by simp only [Λ]; linarith) (pow_le_pow_of_le_one θ_nonneg θ_lt.le n_lt.le)
      (by positivity) Λ_nonneg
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
  obtain ⟨B₁, B₁_nonneg, sized⟩ := Alike.exists_isSized sound bounded inRange M
  -- so do the concentrations, for the time that the course lasts
  let X : ℝ := max G (Λ₀ + 1)
  let top : ℝ := Real.exp (3 * T) * (X + T * model.risesBy B₁)
  obtain ⟨q, q_nonneg, q_lt, B, B_nonneg, R₁, near⟩ := hearing.converges (grip_eq ▸ suits)
    fit.isTight (areApart (opensApart_of_isSound sound))
      (fun _ => nonempty_solutes (opensApart_of_isSound sound) _) bounded finite_ports
        model.isCompact_port (fun _ _ => disjoint_ports sound) fit.liesAcross T_pos lag
        (G := G) (D₁ := D₁) (top := top) H_pos (half_pos α_pos) Λ_nonneg θ_nonneg θ_lt
  -- so do the readings, and what the cells make of them
  obtain ⟨V, seen_le⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (Stirring.continuousOn_seen (cells := cells) bounded T_nonneg)
  let R : ℝ := max (max (max R₁ R₂) M) (V + 1 + B)
  obtain ⟨F, given_le⟩ : ∃ F, ∀ j, ∀ s : Sensed start, ∀ φ, ‖s‖ ≤ M → ‖φ‖ ≤ R →
      ‖giveAt (start := start) j s.2 φ s.1‖ ≤ F := by
    have each (j : Spot start) := (isCompact_closedBall
      ((0, 0) : Sensed start × (Spot start → ℝ³)) (max M R)).exists_bound_of_continuousOn
        ((locallyLipschitz_giveAt_alike sound j).at_self inRange).continuous.continuousOn
    choose F le using each
    refine ⟨∑ j, |F j|, fun j s φ s_le φ_le => ((le j (s, φ) ?_).trans (le_abs_self _)).trans
      (Finset.single_le_sum (f := fun j => |F j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j))⟩
    exact mem_closedBall_zero_iff.mpr (max_le_max s_le φ_le)
  refine ⟨R, max (max R (F + 2)) top, fun ε ε_pos => ?_⟩
  obtain ⟨d₁, d₁_pos, near⟩ := near (min ε (min 1 cells.r))
    (lt_min ε_pos (lt_min one_pos cells.r_pos))
  obtain ⟨d₂, d₂_pos, near_level⟩ := near_level (d₁ / 4) (by positivity)
  obtain ⟨d', d'_pos, d'_le_half, d'_le₂⟩ : ∃ d' > 0, d' ≤ d₁ / 2 ∧ d' ≤ d₂ :=
    ⟨min (d₁ / 2) d₂, lt_min (half_pos d₁_pos) d₂_pos, min_le_left _ _, min_le_right _ _⟩
  have d'_le₁ : d' ≤ d₁ := by linarith
  -- how little the course changes while the medium stays as it is
  obtain ⟨δ₁, δ₁_pos, δ₁_le, δ₁_small⟩ :
      ∃ δ₁ > 0, δ₁ ≤ cells.r ∧ hearing.rate * δ₁ ≤ d₁ / 4 := by
    obtain ⟨δ₁, δ₁_pos, le⟩ := exists_mul_le R_nonneg (by positivity : 0 < d₁ / 4)
    exact ⟨min cells.r δ₁, lt_min cells.r_pos δ₁_pos, min_le_left _ _, le _ (min_le_right _ _)⟩
  obtain ⟨ρ₁, ρ₁_pos, changes⟩ := Metric.uniformContinuousOn_iff_le.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous senses) (δ₁ / 2) (half_pos δ₁_pos)
  have steady₁ {d : ℝ} (d_le : d ≤ ρ₁ / (lag + 1)) (d_nonneg : 0 ≤ d) (t) (t_mem : t ∈ Icc 0 T) (t')
      (t'_mem : t' ∈ Icc 0 T) (close : |t - t'| ≤ lag * d) :
      ‖cells.z t - cells.z t'‖ + ‖cells.heard t - cells.heard t'‖ ≤ δ₁ := by
    have whole := mul_le_mul_of_nonneg_left d_le (by positivity : (0 : ℝ) ≤ lag + 1)
    rw [mul_div_cancel₀ _ (by positivity)] at whole
    have apart := changes t t_mem t' t'_mem (by rw [Real.dist_eq]; linarith)
    rw [dist_eq_norm] at apart
    rw [z_eq, heard_eq]
    have one := (norm_snd_le (sensedOf c z t - sensedOf c z t')).trans apart
    have two := (norm_fst_le (sensedOf c z t - sensedOf c z t')).trans apart
    exact (add_le_add one two).trans (add_halves δ₁).le
  -- how what is stated enters
  obtain ⟨S, -, stated_le⟩ := model.exists_norm_statement_le
  obtain ⟨K₁, K₁_nonneg, motions⟩ := exists_fluidMotionOf_sub_le sound inRange (max S A)
  obtain ⟨K₂, K₂_nonneg, levels⟩ :=
    exists_portsOf_sub_le (start := start) sound inRange (max S A)
  obtain ⟨L, L_nonneg, follows⟩ := model.exists_levelBy_sub_le
  let W : ℝ := ∑ i ∈ model.numbers, ‖model.device.entering i‖
  have W_nonneg : 0 ≤ W := Finset.sum_nonneg fun _ _ => norm_nonneg _
  let n₀ : ℝ := Fintype.card start.alive
  have n₀_nonneg : 0 ≤ n₀ := Nat.cast_nonneg _
  let δ : ℝ := min 1 (d' / (2 * (n₀ + 1)))
  have δ_pos : 0 < δ := by positivity
  have δ_le : (n₀ + 1) * δ ≤ d' / 2 := by
    refine (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)).trans_eq ?_
    field_simp
  have μ_pos : 0 < ((model.environment.viscosity : ℚ) : ℝ) := viscosity_pos model
  set μ : ℝ := ((model.environment.viscosity : ℚ) : ℝ) with μ_def
  obtain ⟨ω₁, ω₁_pos, to_ω₁⟩ := exists_mul_le K₁_nonneg δ_pos
  obtain ⟨ω₂, ω₂_pos, to_ω₂⟩ := exists_mul_le K₂_nonneg (by positivity : 0 < δ / 4)
  obtain ⟨ω₃, ω₃_pos, to_ω₃⟩ := exists_mul_le (by positivity : 0 ≤ L * W * K₁)
    (by positivity : 0 < d₁ / 16)
  let ω : ℝ := min (min (min ω₁ (μ * δ)) ω₂) ω₃
  have ω_pos : 0 < ω := by positivity
  have ω_le₁ : K₁ * ω ≤ δ :=
    to_ω₁ _ (((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_left _ _))
  have ω_le₂ : K₂ * ω ≤ δ / 4 := to_ω₂ _ ((min_le_left _ _).trans (min_le_right _ _))
  obtain ⟨ρ, ρ_pos, moves⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous (z_continuous.prodMk along.continuousOn)) ω
      ω_pos
  obtain ⟨e₀, e₀_pos, answersNear⟩ := Alike.exists_answersNear sound inRange M R δ_pos
  let B₂ : ℝ := n₀ * B₁ * (B₁ + 1)
  have B₂_nonneg : 0 ≤ B₂ := by positivity
  refine ⟨min (min (min (d' / (2 * (2 + B₁))) (min (min (α / 2) (d₁ / 4) ^ 2) e₀))
    (min (min (1 / 2) ω) (ρ / 2)))
    (min (1 / (B₂ + 1)) (ρ₁ / (lag + 1))), by positivity, ?_⟩
  filter_upwards [sized, answersNear,
    Alike.eventually_soundsNear sound bounded inRange M δ_pos]
    with alike sized answersNear soundsNear
  intro same g o behind d Δt record here d_le run lasts numbers signals stated drives stands
  have short : d * B₂ ≤ 1 := by
    have := mul_le_mul_of_nonneg_right
      (d_le.trans ((min_le_right _ _).trans (min_le_left _ _))) B₂_nonneg
    refine this.trans ?_
    rw [div_mul_eq_mul_div, one_mul, div_le_one (by positivity)]
    linarith
  have steady₁ := steady₁ (d_le.trans ((min_le_right _ _).trans (min_le_right _ _)))
    (run.Δt_pos.le.trans run.Δt_le)
  replace d_le := d_le.trans (min_le_left _ _)
  replace numbers := numbers.trans (min_le_left _ _)
  replace signals := fun k => (signals k).trans (min_le_left _ _)
  replace drives := fun n n_lt => (drives n n_lt).trans (min_le_left _ _)
  replace stands := fun n n_lt => (stands n n_lt).trans (min_le_left _ _)
  have ⟨le₁, le₂⟩ := le_min_iff.mp (le_refl (min (min (d' / (2 * (2 + B₁)))
    (min (min (α / 2) (d₁ / 4) ^ 2) e₀)) (min (min (1 / 2) ω) (ρ / 2))))
  have ⟨to_part, le₄⟩ := le_min_iff.mp le₁
  have ⟨to_α, to_e₀⟩ := le_min_iff.mp le₄
  have to_d'_all : (2 + B₁) * d ≤ d' / 2 := by
    have := mul_le_mul_of_nonneg_left (d_le.trans to_part) (by positivity : 0 ≤ 2 + B₁)
    refine this.trans_eq ?_
    field_simp
  have to_d' : min (min (d' / (2 * (2 + B₁))) (min (min (α / 2) (d₁ / 4) ^ 2) e₀))
      (min (min (1 / 2) ω) (ρ / 2)) ≤ d' / 2 := by
    refine to_part.trans (div_le_div_of_nonneg_left d'_pos.le two_pos ?_)
    linarith
  have ⟨le₃, to_ρ⟩ := le_min_iff.mp le₂
  have ⟨to_half, to_ω⟩ := le_min_iff.mp le₃
  have to_one := to_half.trans (by norm_num : (1 / 2 : ℝ) ≤ 1)
  have ⟨root_α, root_d⟩ := le_min_iff.mp
    (Real.sqrt_le_iff.mpr ⟨by positivity, d_le.trans to_α⟩ : √d ≤ min (α / 2) (d₁ / 4))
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
  have M_le : M ≤ R := (le_max_right _ M).trans (le_max_left _ _)
  have R₁₂_le : max R₁ R₂ ≤ R := (le_max_left _ M).trans (le_max_left _ _)
  have stirs {R₀ e : ℝ} (R₀_le : R₀ ≤ R) (e_ge : d' ≤ e) := run.stirs (R₀ := R₀)
    same bounded grip_eq stating_eq rod_eq
    ζ_eq give_eq f_eq μ_eq δ_pos.le (d' := e) (by linarith) (d_le.trans to_e₀) lasts
      (by rw [z_zero]; linarith) ⟨fun c h z φ h_le z_le φ_le => answersNear.gives c h z φ h_le z_le
        (φ_le.trans R₀_le), fun h z z' φ d Δt h_le z_le φ_le =>
          answersNear.moves h z z' φ d Δt h_le z_le (φ_le.trans R₀_le)⟩
            within within' M_le R₀_le fun n n_le => by
      rcases n_le.eq_or_lt with rfl | n_lt
      · refine ⟨cells.u (record.N * Δt), ?_, by simpa using d'_pos.le.trans e_ge,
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
          (((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_right _ _))
  -- the levels are those of the flow, but in the first steps and in the last
  have levels_near (run' : cells.IsRun model.environment.device.portAxes g o record.held
      record.p lag H G R₂ d₂ Δt record.N record.fed record.U record.Q record.Z record.hear) (n : ℕ)
      (n_lt : n < record.N) (close : ∀ i ≤ n, ‖record.Z i - cells.z (i * Δt)‖ ≤ cells.r ∧
        ‖record.hear i - cells.heard (i * Δt)‖ ≤ cells.r) (k : Fin model.names.signals) (i : ℕ)
      (none : model.device.reservoirs.behind i = none) :
      |record.ℓ n k i - hearing.level k ((n + 1 : ℕ) * Δt) i| ≤
        d₁ + Λ * partialSups (fun i : ℕ => ‖record.Z i - cells.z (i * Δt)‖) n +
          Λ * (θ ^ n + if n + 1 = record.N then 1 else 0) := by
    have t_mem := time n_lt.le
    have t'_mem := time (n := n + 1) n_lt
    have S_nonneg : 0 ≤ partialSups (fun i : ℕ => ‖record.Z i - cells.z (i * Δt)‖) n :=
      (norm_nonneg _).trans (le_partialSups (fun i : ℕ => ‖record.Z i - cells.z (i * Δt)‖) n)
    set S' := partialSups (fun i : ℕ => ‖record.Z i - cells.z (i * Δt)‖) n
    have θ_n : 0 ≤ θ ^ n := pow_nonneg θ_nonneg n
    have formula := run.levels n n_lt k i none
    have d_small : 2 * d ≤ d₁ / 2 := by
      have := mul_nonneg B₁_nonneg (Δt_pos.le.trans run.Δt_le)
      linarith
    rw [level_eq]
    simp only [levelsAlong, projIcc_of_mem T_nonneg t'_mem]
    set e := g.inflow o model.device i (record.U n)
    set target := portsOf start k (now (a + (n + 1 : ℕ) * Δt)) (z ((n + 1 : ℕ) * Δt)) i
      with target_eq
    have first := abs_sub_le (record.ℓ n k i) (model.levelBy k (here (n + 1)) i e) target
    split_ifs with last
    · have low := levelBy_nonneg k (here (n + 1)) i e
      have high := (levelBy_le_highest k (stated (n + 1)) i e).trans (highest_le k)
      have low' : 0 ≤ target := level_nonneg k _ _ _
      have high' : target ≤ Λ₀ :=
        (level_le_highest k (program.stated _) _ _).trans (highest_le k)
      have jump : |model.levelBy k (here (n + 1)) i e - target| ≤ Λ₀ := by
        rw [abs_le]
        constructor <;> linarith
      have one := mul_nonneg Λ_nonneg S_nonneg
      have two := mul_nonneg Λ_nonneg θ_n
      have three : Λ₀ ≤ Λ := by simp only [Λ]; linarith
      linarith
    let s := sensedOf c z (n * Δt)
    have one := near_level le_rfl run'.toIsSolvedFor n n_lt close (here (n + 1)) (stated _) k i
    have falls := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ θ₀_nonneg (le_max_left θ₀ (1 / 2)) n)
      K₃_nonneg
    change K₃ * θ₀ ^ n ≤ K₃ * θ ^ n at falls
    have apart := moves _ t_mem _ t'_mem (by
      rw [Real.dist_eq, abs_sub_comm, ← sub_mul]
      push_cast
      rw [add_sub_cancel_left, one_mul, abs_of_pos Δt_pos]
      linarith [run.Δt_le])
    rw [Prod.dist_eq, max_lt_iff, dist_eq_norm, dist_eq_norm] at apart
    have states := (stands n (by omega)).trans to_ω
    -- what is stated changes little in a step
    have two : |model.level k (here (n + 1)) (cells.u (n * Δt)).fst i -
        portsOf start k (here (n + 1)) (z (n * Δt)) i| ≤ d₁ / 8 := by
      have same : portsOf start k (here (n + 1)) (z (n * Δt)) =
          model.level k (here (n + 1)) (flowOf s (here (n + 1)).1).1 :=
        (level_flowOf sound covered bounded k (stated (n + 1)) s).symm
      rw [same]
      by_cases i_mem : i ∈ model.numbers
      swap
      · rw [level_eq_zero k i_mem, level_eq_zero k i_mem, sub_zero, abs_zero]
        positivity
      refine (follows _ (stated _) k i _ _).trans ?_
      have near_now : ‖(now (a + n * Δt)).1 - (here (n + 1)).1‖ ≤ 2 * ω := by
        have := norm_sub_le_norm_sub_add_norm_sub (now (a + n * Δt))
          (now (a + (n + 1 : ℕ) * Δt)) (here (n + 1))
        rw [norm_sub_rev (now (a + (n + 1 : ℕ) * Δt))] at this
        refine (norm_fst_le (now (a + n * Δt) - here (n + 1))).trans ?_
        linarith [apart.2]
      have motion := (motions (now (a + n * Δt)).1 (here (n + 1)).1 s
        ((norm_fst_le _).trans (size (program.stated _))) ((norm_fst_le _).trans (size (stated _)))
          ((s_le _ t_mem).trans (le_max_right _ _))).trans
            (mul_le_mul_of_nonneg_left near_now K₁_nonneg)
      have flux : |model.device.entering i (cells.u (n * Δt)).fst -
          model.device.entering i (flowOf s (here (n + 1)).1).1| ≤ W * (K₁ * (2 * ω)) := by
        rw [← map_sub, ← Real.norm_eq_abs, u_eq]
        refine (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul (Finset.single_le_sum
          (f := fun i => ‖model.device.entering i‖) (fun _ _ => norm_nonneg _) i_mem) ?_
            (norm_nonneg _) W_nonneg)
        exact (WithLp.norm_fst_le _ ((fluidMotionOf s (now (a + n * Δt)).1).1 -
          (fluidMotionOf s (here (n + 1)).1).1)).trans motion
      have ω_le₃ : L * W * K₁ * ω ≤ d₁ / 16 := to_ω₃ _ (min_le_right _ _)
      have := mul_le_mul_of_nonneg_left flux L_nonneg
      linarith
    have three := levels (here (n + 1)) (now (a + (n + 1 : ℕ) * Δt)) (z (n * Δt))
      (z ((n + 1 : ℕ) * Δt)) (size (stated _)) (size (program.stated _)) (z_size t_mem)
        (z_size t'_mem) k i
    have four := mul_le_mul_of_nonneg_left (add_le_add states apart.1.le) K₂_nonneg
    have second := abs_sub_le (model.levelBy k (here (n + 1)) i e)
      (model.level k (here (n + 1)) (cells.u (n * Δt)).fst i) target
    have third := abs_sub_le (model.level k (here (n + 1)) (cells.u (n * Δt)).fst i)
      (portsOf start k (here (n + 1)) (z (n * Δt)) i) target
    have δ_small : δ ≤ d₁ / 2 := by linarith
    have rate := mul_nonneg Λ₀_nonneg (add_nonneg θ_n S_nonneg)
    have rest : 0 ≤ (2 * hearing.rate + Λ₁) * (θ ^ n + S') := by positivity
    have parts : Λ * S' + Λ * (θ ^ n + 0) = Λ₀ * (θ ^ n + S') + K₃ * (θ ^ n + S') +
        (2 * hearing.rate + Λ₁) * (θ ^ n + S') := by
      simp only [Λ]
      ring
    linarith
  -- the greatest concentration depends on neither the grid nor the step
  have most {n : ℕ} (n_le : n ≤ record.N)
      (sofar : ∀ i < n, ‖record.Z i‖ ≤ M ∧ ‖record.hear i‖ ≤ M) (k : Fin model.names.signals) :
      (∀ i, record.c n k i ≤ top) ∧
        ∀ j ∈ model.device.reservoirs.held, record.b n k j ≤ top :=
    run.c_le (sized same) B₁_nonneg (d_le.trans to_half) short
      (areApart (opensApart_of_isSound sound)) stated (le_max_left _ _)
        (fun k => (add_le_add_left (highest_le k) 1).trans (le_max_right _ _)) lasts n_le sofar k
  obtain ⟨grid, D, extra, sounds⟩ := run.sounds (d' := d₁) (Λ := Λ) (θ := θ) same spreads_eq near_eq
    releases_eq takes_eq loses_eq feed_eq δ_pos.le B₁_nonneg (by linarith)
    δ₁_pos.le δ₁_le steady₁ (by simp only [Λ]; linarith) θ_nonneg older root_α
    (d_le.trans to_one) short lasts (soundsNear same) (sized same) within within'
    (fun k => by
      rw [p_eq]
      have first : (c 0 k).fst = c₀ k := (isCourse_later_iff.mp course).1 k
      rw [first]
      exact (signals k).trans (by linarith))
    (levels_near (stirs ((le_max_right _ _).trans R₁₂_le) d'_le₂))
    (top := top) (fun n n_lt sofar k => (most (Nat.succ_le_of_lt n_lt) (fun i i_lt => by
      have i_le := Nat.lt_succ_iff.mp i_lt
      have t_mem := time (i_le.trans n_lt.le)
      exact ⟨within _ t_mem _ (sofar i i_le).1, within' _ t_mem _ (sofar i i_le).2⟩) k).1)
  intro n n_le
  have all := near le_rfl (stirs ((le_max_left _ _).trans R₁₂_le) d'_le₁) sounds
  obtain ⟨numbers, reads, amounts, heard⟩ := all n n_le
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
  have sofar (i : ℕ) (i_lt : i < n) : ‖record.Z i‖ ≤ M ∧ ‖record.hear i‖ ≤ M := by
    have i_le := i_lt.le.trans n_le
    obtain ⟨numbers, -, -, heard⟩ := all i i_le
    exact ⟨within _ (time i_le) _ (numbers.trans to_r),
      within' _ (time i_le) _ (heard.trans to_r)⟩
  refine ⟨numbers.trans to_ε, fun k => (amounts k).trans to_ε, heard.trans to_ε,
    fun n_lt => ?_,
    run.c_nonneg (sized same) B₁_nonneg (d_le.trans to_one) short n_le sofar, fun k =>
      ⟨fun i => ((most n_le sofar k).1 i).trans (le_max_right _ _), fun j j_mem =>
        ((most n_le sofar k).2 j j_mem).trans (le_max_right _ _)⟩⟩
  have reads_le : ‖record.reads n‖ ≤ R := by
    have := norm_le_norm_add_norm_sub' (record.reads n) (cells.seen (n * Δt))
    have := seen_le _ (time n_le)
    refine le_trans ?_ (le_max_right (max (max R₁ R₂) M) _)
    linarith [own_reads n_lt]
  exact ⟨reads_le.trans ((le_max_left _ _).trans (le_max_left _ _)), fun j =>
    (fed_le run answersNear given_le (min_le_left _ _) (d_le.trans to_one) M_le n_lt size size'
      reads_le j).trans ((le_max_right _ _).trans (le_max_left _ _))⟩

end MicroSimulator.Model
