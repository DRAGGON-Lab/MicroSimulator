module

public import MicroSimulator.Cells.TentToWalls /- tentUpTo -/
public import MicroSimulator.Convergence.Spots /- dist_centerOf_le -/
public import MicroSimulator.WellPosedness.Equations.Signals /- Weights.none -/
public import MicroSimulator.WellPosedness.Equations.Slowing /- shareAmong -/

/-!
# What the cells of a document make of signals

The cells of a document release, take up, and break down signals, and they slow what diffuses among
them. A run does so on a grid by its own numbers, so its error depends on how fast each of these
follows the numbers of the cells and what they hear. A field that depends on the cells `FollowsOn`
them if one constant bounds it, and how fast it changes with them, at all places. This is so of what
the cells release, `Model.releasesAt`, of how fast they break a signal down, `Model.losesAt`, and
of the diffusivity among them, `Model.spreadsAt`. What a cell takes up is one number,
`Model.takesAt`, and at most a multiple of what the cell hears.

The weights of the cells are zero outside the fluid, so they jump at the walls. A grid has sides
that lie in ports, where the diffusivity is asked for. All fields here are therefore stated up to
the walls, by weights that have no jump, and in the fluid they are those of the document.
-/

@[expose] public section

open MeasureTheory Set

namespace MicroSimulator

/-- **A field follows** what it depends on, in the ball of radius `R`: it is bounded there, and it
changes no faster than by some constant, at all places of `S` alike. -/
def FollowsOn {E : Type*} [NormedAddCommGroup E] (R : ℝ) (S : Set ℝ³) (f : E → ℝ³ → ℝ) : Prop :=
  ∃ K ≥ 0, ∀ x ∈ S, ∀ p q, ‖p‖ ≤ R → ‖q‖ ≤ R → |f p x| ≤ K ∧ |f p x - f q x| ≤ K * ‖p - q‖

namespace FollowsOn

variable {E : Type*} [NormedAddCommGroup E] {R : ℝ} {S : Set ℝ³} {f g : E → ℝ³ → ℝ}

/-- One constant is as good as a greater one. -/
theorem of_le {A B : ℝ} (A_nonneg : 0 ≤ A) (B_nonneg : 0 ≤ B)
    (le : ∀ x ∈ S, ∀ p, ‖p‖ ≤ R → |f p x| ≤ A)
    (near : ∀ x ∈ S, ∀ p q, ‖p‖ ≤ R → ‖q‖ ≤ R → |f p x - f q x| ≤ B * ‖p - q‖) :
    FollowsOn R S f :=
  ⟨A + B, by positivity, fun x x_mem p q p_le q_le =>
    ⟨(le x x_mem p p_le).trans (by linarith), (near x x_mem p q p_le q_le).trans
      (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))⟩⟩

/-- A number, at every place the same. -/
theorem number {a : E → ℝ} (follows : IsLipschitzWithin R a) : FollowsOn R S fun p _ => a p := by
  obtain ⟨A, A_nonneg, le⟩ := follows.exists_le
  obtain ⟨B, B_nonneg, near⟩ := follows
  exact .of_le A_nonneg B_nonneg (fun _ _ => le) fun _ _ => near

/-- A product of two. -/
theorem mul (hf : FollowsOn R S f) (hg : FollowsOn R S g) :
    FollowsOn R S fun p x => f p x * g p x := by
  obtain ⟨K, K_nonneg, f_le⟩ := hf
  obtain ⟨L, L_nonneg, g_le⟩ := hg
  refine .of_le (A := K * L) (B := 2 * (K * L)) (by positivity) (by positivity)
    (fun x x_mem p p_le => ?_) fun x x_mem p q p_le q_le => ?_
  · rw [abs_mul]
    exact mul_le_mul (f_le x x_mem p p p_le p_le).1 (g_le x x_mem p p p_le p_le).1 (abs_nonneg _)
      K_nonneg
  · have split : f p x * g p x - f q x * g q x =
        (f p x - f q x) * g p x + f q x * (g p x - g q x) := by ring
    rw [split]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    have one := mul_le_mul (f_le x x_mem p q p_le q_le).2 (g_le x x_mem p p p_le p_le).1
      (abs_nonneg _) (by positivity)
    have two := mul_le_mul (f_le x x_mem q q q_le q_le).1 (g_le x x_mem p q p_le q_le).2
      (abs_nonneg _) K_nonneg
    linarith

/-- A sum of finitely many. -/
theorem sum {ι : Type*} [Fintype ι] {f : ι → E → ℝ³ → ℝ} (each : ∀ i, FollowsOn R S (f i)) :
    FollowsOn R S fun p x => ∑ i, f i p x := by
  choose K K_nonneg le using each
  refine ⟨∑ i, K i, Finset.sum_nonneg fun i _ => K_nonneg i, fun x x_mem p q p_le q_le =>
    ⟨(Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ =>
      (le i x x_mem p q p_le q_le).1), ?_⟩⟩
  rw [← Finset.sum_sub_distrib, Finset.sum_mul]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ =>
    (le i x x_mem p q p_le q_le).2)

/-- One constant for finitely many. -/
theorem exists_forall {ι : Type*} [Finite ι] {f : ι → E → ℝ³ → ℝ}
    (each : ∀ i, FollowsOn R S (f i)) : ∃ K ≥ 0, ∀ i, ∀ x ∈ S, ∀ p q, ‖p‖ ≤ R → ‖q‖ ≤ R →
      |f i p x| ≤ K ∧ |f i p x - f i q x| ≤ K * ‖p - q‖ := by
  cases nonempty_fintype ι
  choose K K_nonneg le using each
  have K_le (i) : K i ≤ ∑ i, K i :=
    Finset.single_le_sum (fun i _ => K_nonneg i) (Finset.mem_univ i)
  exact ⟨∑ i, K i, Finset.sum_nonneg fun i _ => K_nonneg i, fun i x x_mem p q p_le q_le =>
    ⟨(le i x x_mem p q p_le q_le).1.trans (K_le i), (le i x x_mem p q p_le q_le).2.trans
      (mul_le_mul_of_nonneg_right (K_le i) (norm_nonneg _))⟩⟩

/-- What follows a part of what is given. -/
theorem comp_snd {E' : Type*} [NormedAddCommGroup E'] (hf : FollowsOn R S f) :
    FollowsOn R S fun (p : E' × E) x => f p.2 x := by
  obtain ⟨K, K_nonneg, le⟩ := hf
  exact ⟨K, K_nonneg, fun x x_mem p q p_le q_le =>
    have both := le x x_mem p.2 q.2 ((norm_snd_le p).trans p_le) ((norm_snd_le q).trans q_le)
    ⟨both.1, both.2.trans (mul_le_mul_of_nonneg_left (norm_snd_le (p - q)) K_nonneg)⟩⟩

end FollowsOn

namespace Model

open Document

variable {model : Model} {start : model.State}

/-! ### The laws of the signals -/

/-- **The weight by which a cell reads and exchanges signals** at a place, up to the walls. -/
noncomputable def nearAt (i : start.alive) (z : Number start → ℝ) (x : ℝ³) : ℝ :=
  tentUpTo model.device (5 / 2 * (start.cell i).rest.r)
    (model.environment.device.region.seat (centerOf z i)) 0 x

/-- **The weight by which it covers the space around it**, up to the walls. -/
noncomputable def aroundAt (i : start.alive) (z : Number start → ℝ) (x : ℝ³) : ℝ :=
  tentUpTo model.device (model.degradationRadius : ℚ)
    (model.environment.device.region.seat (centerOf z i)) 0 x

/-- **What the cells release** of a signal at a place. -/
noncomputable def releasesAt (k : Fin model.names.signals) (z : Number start → ℝ)
    (h : start.alive → Fin model.names.signals → ℝ) (x : ℝ³) : ℝ :=
  ∑ i, max (givesOf ((h, z) : Sensed start) i k) 0 * nearAt i z x

/-- **What a cell takes up** of a signal. -/
noncomputable def takesAt (k : Fin model.names.signals) (z : Number start → ℝ)
    (h : start.alive → Fin model.names.signals → ℝ) (i : start.alive) : ℝ :=
  max (-givesOf ((h, z) : Sensed start) i k) 0

/-- **How fast the cells break a signal down** at a place. -/
noncomputable def losesAt (k : Fin model.names.signals) (z : Number start → ℝ)
    (h : start.alive → Fin model.names.signals → ℝ) (x : ℝ³) : ℝ :=
  ∑ i, breaksOf ((h, z) : Sensed start) i k * aroundAt i z x

/-- How much of the space at a place a cell fills. -/
noncomputable def fillsAt (i : start.alive) (z : Number start → ℝ) (x : ℝ³) : ℝ :=
  (cellOf z i).pressed.capsuleVolume * aroundAt i z x

/-- **The diffusivity of a signal among the cells** at a place, up to the walls. -/
noncomputable def spreadsAt (k : Fin model.names.signals) (z : Number start → ℝ) (x : ℝ³) : ℝ :=
  model.coupled.D k * crowdedDiffusivity
    (∑ i, hindrance (model.inside (start.cell i).mark.strain) * fillsAt i z x) (∑ i, fillsAt i z x)

/-- What a cell covers is not negative. -/
theorem fillsAt_nonneg (i : start.alive) (z : Number start → ℝ) (x : ℝ³) : 0 ≤ fillsAt i z x :=
  mul_nonneg (cellOf z i).pressed.capsuleVolume_pos.le (tentUpTo_nonneg _ _ _ _ _)

/-- The hindered part of what the cells fill is no more than the whole. -/
theorem sum_hindrance_mem (z : Number start → ℝ) (x : ℝ³) :
    ∑ i, hindrance (model.inside (start.cell i).mark.strain) * fillsAt i z x ∈
      Icc 0 (∑ i, fillsAt i z x) :=
  ⟨Finset.sum_nonneg fun i _ => mul_nonneg (model.hindrance_inside_mem _).1 (fillsAt_nonneg i z x),
    Finset.sum_le_sum fun i _ => mul_le_of_le_one_left (fillsAt_nonneg i z x)
      (model.hindrance_inside_mem _).2⟩

/-- The diffusivity among the cells is at most that without them. -/
theorem spreadsAt_mem (k : Fin model.names.signals) (z : Number start → ℝ) (x : ℝ³) :
    spreadsAt k z x ∈ Icc 0 (model.coupled.D k) := by
  have := crowdedDiffusivity_mem_Icc (κ := start.alive) Finset.univ
    (d := fun i => model.inside (start.cell i).mark.strain) (φ := fun i => fillsAt i z x)
    (least := 0) ⟨le_rfl, zero_le_one⟩
    (fun i _ => ⟨(model.inside_mem _).1.le, (model.inside_mem _).2⟩) fun i _ => fillsAt_nonneg i z x
  exact ⟨mul_nonneg (model.coupled.D_pos k).le this.1,
    mul_le_of_le_one_right (model.coupled.D_pos k).le this.2⟩

/-- **A face of a run has nearly the diffusivity of the model.** Two sites hold the volumes `φ` and
`φ'` of cells, and hindered volumes `S` and `S'`. If these are within `δ` of what the cells fill at
a place `x` of their face, the harmonic mean of the diffusivities of the sites is as near to that of
the model there. -/
theorem abs_faceShare_sub_spreadsAt_le (k : Fin model.names.signals) (z : Number start → ℝ)
    (x : ℝ³) {S S' φ φ' δ : ℝ} (S_mem : S ∈ Icc 0 φ) (S'_mem : S' ∈ Icc 0 φ')
    (φ_near : |φ - ∑ i, fillsAt i z x| ≤ δ) (φ'_near : |φ' - ∑ i, fillsAt i z x| ≤ δ)
    (S_near : |S - ∑ i, hindrance (model.inside (start.cell i).mark.strain) * fillsAt i z x| ≤ δ)
    (S'_near : |S' - ∑ i, hindrance (model.inside (start.cell i).mark.strain) * fillsAt i z x| ≤
      δ)
    (open_site : 0 ≤ crowdedDiffusivity S φ) (open_site' : 0 ≤ crowdedDiffusivity S' φ') :
    |model.coupled.D k * faceShare (crowdedDiffusivity S φ) (crowdedDiffusivity S' φ') -
      spreadsAt k z x| ≤ model.coupled.D k * (6 * δ) := by
  have D_nonneg := (model.coupled.D_pos k).le
  have fills := sum_hindrance_mem z x
  unfold spreadsAt
  rw [← mul_sub, abs_mul, abs_of_nonneg D_nonneg]
  refine mul_le_mul_of_nonneg_left (abs_faceShare_sub_le open_site open_site'
    ((abs_crowdedDiffusivity_sub_le S_mem.1 fills.1 fills.2).trans (by linarith))
    ((abs_crowdedDiffusivity_sub_le S'_mem.1 fills.1 fills.2).trans (by linarith))) D_nonneg

/-! ### They follow the cells -/

/-- The weights of a tent about a cell, whose radius does not change. -/
private theorem exists_tentAt_le (bounded : Bornology.IsBounded model.device.Ω) (R : Rod → ℝ)
    (R_pos : ∀ rod, 0 < R rod) (i : start.alive) {ρ : ℝ}
    (keeps : ∀ z : Number start → ℝ, R (cellOf z i).rest = ρ) :
    ∃ W ≥ 0, ∀ z : Number start → ℝ,
      (∀ x ∈ model.device.Ω, (model.tentOf R R_pos).w (cellOf z i).rest x =
        tentUpTo model.device ρ (model.environment.device.region.seat (centerOf z i)) 0 x) ∧
      (∀ x ∈ closure model.device.Ω,
        |tentUpTo model.device ρ (model.environment.device.region.seat (centerOf z i)) 0 x| ≤ W) ∧
      ∀ z', ∀ x ∈ closure model.device.Ω,
        |tentUpTo model.device ρ (model.environment.device.region.seat (centerOf z i)) 0 x -
          tentUpTo model.device ρ (model.environment.device.region.seat (centerOf z' i)) 0 x| ≤
            W * ‖z - z'‖ := by
  have ρ_pos : 0 < ρ := keeps 0 ▸ R_pos _
  obtain ⟨W, W_nonneg, tent⟩ := exists_tentUpTo_le model.device bounded
    model.environment.device.region.seat model.environment.device.region.seat_mem R R_pos
      (fun _ => 0) (norm_zero_le_tent R_pos) (greatest := ρ) ρ_pos
  refine ⟨3 * W, by positivity, fun z => ?_⟩
  obtain ⟨same, le, -, near⟩ := tent (cellOf z i).rest (keeps z).ge (keeps z).le
  rw [keeps] at same le near
  refine ⟨same, fun x x_mem => (le x x_mem).trans (by linarith), fun z' x x_mem => ?_⟩
  have moved := near (cellOf z' i).rest (keeps z').ge (keeps z').le x x_mem
  rw [keeps, dist_self, sub_self, abs_zero, add_zero, add_zero] at moved
  refine moved.trans ?_
  have seats := model.lipschitzWith_seat.dist_le_mul (cellOf z i).rest.x (cellOf z' i).rest.x
  rw [NNReal.coe_one, one_mul] at seats
  refine (mul_le_mul_of_nonneg_left (seats.trans (dist_centerOf_le z z' i)) W_nonneg).trans_eq ?_
  ring

variable (bounded : Bornology.IsBounded model.device.Ω) {R : ℝ}
include bounded

/-- **The weights of exchange are those of the kernel**, and they follow the cells. -/
theorem nearAt_follows (i : start.alive) :
    (∀ (z : Number start → ℝ), ∀ x ∈ model.device.Ω,
      model.exchangeKernel.w (cellOf z i).rest x = nearAt i z x) ∧
      FollowsOn R (closure model.device.Ω) (nearAt i) := by
  obtain ⟨W, W_nonneg, tent⟩ := exists_tentAt_le bounded (fun rod => 5 / 2 * rod.r)
    (fun rod => mul_pos (by norm_num) rod.r_pos) i
      (ρ := 5 / 2 * (start.cell i).rest.r) (fun _ => rfl)
  exact ⟨fun z => (tent z).1, W, W_nonneg, fun x x_mem z z' _ _ =>
    ⟨(tent z).2.1 x x_mem, (tent z).2.2 z' x x_mem⟩⟩

/-- **So are those by which the cells cover space.** -/
theorem aroundAt_follows (i : start.alive) :
    (∀ (z : Number start → ℝ), ∀ x ∈ model.device.Ω,
      model.crowdKernel.w (cellOf z i).rest x = aroundAt i z x) ∧
      FollowsOn R (closure model.device.Ω) (aroundAt i) := by
  obtain ⟨W, W_nonneg, tent⟩ := exists_tentAt_le bounded
    (fun _ => (model.degradationRadius : ℚ)) (fun _ => Rat.cast_pos.mpr model.degradationRadius.2)
      i (fun _ => rfl)
  exact ⟨fun z => (tent z).1, W, W_nonneg, fun x x_mem z z' _ _ =>
    ⟨(tent z).2.1 x x_mem, (tent z).2.2 z' x x_mem⟩⟩

/-- **How much a cell fills follows the cells.** -/
theorem fillsAt_follows (i : start.alive) :
    FollowsOn R (closure model.device.Ω) (fillsAt i) := by
  refine .mul (.number ?_) (aroundAt_follows bounded i).2
  have volume_eq (z : Number start → ℝ) : (cellOf z i).pressed.capsuleVolume =
      lengthOf z i * (Real.pi * (start.cell i).rest.r ^ 2) +
        4 / 3 * Real.pi * (start.cell i).rest.r ^ 3 := by
    rw [← pressed_cellOf_l, mul_comm]
    rfl
  simp only [volume_eq]
  have length : IsLipschitzWithin R fun z : Number start → ℝ => lengthOf z i :=
    .of_le zero_le_one fun z z' => (abs_max_sub_max_le_abs _ _ _).trans
      ((norm_le_pi_norm (z - z') (i, .length)).trans_eq (one_mul _).symm)
  exact (length.smul (.const _)).add (.const _)

/-- **The diffusivity follows the cells**, up to the walls. -/
theorem exists_spreadsAt_follows (k : Fin model.names.signals) :
    ∃ K ≥ 0, ∀ x ∈ closure model.device.Ω, ∀ z z' : Number start → ℝ, ‖z‖ ≤ R → ‖z'‖ ≤ R →
      |spreadsAt k z x - spreadsAt k z' x| ≤ K * ‖z - z'‖ := by
  obtain ⟨A, A_nonneg, whole⟩ := FollowsOn.sum fun i : start.alive =>
    fillsAt_follows (R := R) bounded i
  obtain ⟨B, B_nonneg, part⟩ := FollowsOn.sum fun i : start.alive =>
    (FollowsOn.number (.const (hindrance (model.inside (start.cell i).mark.strain)))).mul
      (fillsAt_follows (R := R) bounded i)
  have D_nonneg := (model.coupled.D_pos k).le
  refine ⟨model.coupled.D k * (3 * (B + A)), by positivity, fun x x_mem z z' z_le z'_le => ?_⟩
  unfold spreadsAt
  rw [← mul_sub, abs_mul, abs_of_nonneg D_nonneg, mul_assoc]
  refine mul_le_mul_of_nonneg_left ((abs_crowdedDiffusivity_sub_le (sum_hindrance_mem z x).1
    (sum_hindrance_mem z' x).1 (sum_hindrance_mem z' x).2).trans ?_) D_nonneg
  linarith [(whole x x_mem z z' z_le z'_le).2, (part x x_mem z z' z_le z'_le).2]

/-- **In the fluid it is the diffusivity of the document.** -/
theorem spreadsAt_eq (k : Fin model.names.signals) (z : Number start → ℝ) {x : ℝ³}
    (x_mem : x ∈ model.device.Ω) : spreadsAt k z x = model.coupled.D k *
      model.shareAmong (fun i => (cellOf z i).pressed) (fun i => (start.cell i).mark.strain) x := by
  have same (i : start.alive) : fillsAt i z x =
      (cellOf z i).pressed.capsuleVolume * model.crowdKernel.w (cellOf z i).pressed x :=
    congrArg _ ((aroundAt_follows (R := 0) bounded i).1 z x x_mem).symm
  simp only [spreadsAt, shareAmong, same]

/-- **It has no jump** in time or from place to place, along a course of the cells without one. -/
theorem continuousOn_spreadsAt (k : Fin model.names.signals) {z : ℝ → Number start → ℝ} {T : ℝ}
    (continuous : ContinuousOn z (Icc 0 T)) :
    ContinuousOn (fun p : ℝ × ℝ³ => spreadsAt k (z p.1) p.2)
      (Icc 0 T ×ˢ closure model.device.Ω) := by
  obtain ⟨M, z_le⟩ := isCompact_Icc.exists_bound_of_continuousOn continuous
  have fills (i : start.alive) : ContinuousOn (fun p : ℝ × ℝ³ => fillsAt i (z p.1) p.2)
      (Icc 0 T ×ˢ closure model.device.Ω) := by
    obtain ⟨K, K_nonneg, le⟩ := fillsAt_follows (R := M) bounded i
    rintro ⟨t, x⟩ ⟨t_mem, x_mem⟩
    have place : ContinuousAt (fun p : ℝ × ℝ³ => fillsAt i (z t) p.2) (t, x) :=
      (continuous_const.mul ((continuous_tentUpTo model.device _ _ _).comp
        continuous_snd)).continuousAt
    have time : Filter.Tendsto (fun p : ℝ × ℝ³ => K * ‖z p.1 - z t‖)
        (nhdsWithin (t, x) (Icc 0 T ×ˢ closure model.device.Ω)) (nhds 0) := by
      have along : ContinuousOn (fun p : ℝ × ℝ³ => K * ‖z p.1 - z t‖)
          (Icc 0 T ×ˢ closure model.device.Ω) := continuousOn_const.mul
        ((continuous.comp continuousOn_fst fun p p_mem => p_mem.1).sub continuousOn_const).norm
      simpa using (along (t, x) ⟨t_mem, x_mem⟩).tendsto
    have moved := squeeze_zero_norm' (f := fun p : ℝ × ℝ³ =>
      fillsAt i (z p.1) p.2 - fillsAt i (z t) p.2) (by
        filter_upwards [self_mem_nhdsWithin] with p p_mem
        exact (le p.2 p_mem.2 _ _ (z_le _ p_mem.1) (z_le t t_mem)).2) time
    have both := moved.add (place.continuousWithinAt
      (s := Icc 0 T ×ˢ closure model.device.Ω)).tendsto
    simpa [ContinuousWithinAt] using both
  have whole : ContinuousOn (fun p : ℝ × ℝ³ => ∑ i, fillsAt i (z p.1) p.2)
      (Icc 0 T ×ˢ closure model.device.Ω) := continuousOn_finsetSum _ fun i _ => fills i
  have part : ContinuousOn (fun p : ℝ × ℝ³ =>
      ∑ i, hindrance (model.inside (start.cell i).mark.strain) * fillsAt i (z p.1) p.2)
        (Icc 0 T ×ˢ closure model.device.Ω) :=
    continuousOn_finsetSum _ fun i _ => continuousOn_const.mul (fills i)
  have greatest : ContinuousOn (fun p : ℝ × ℝ³ => max (∑ i, fillsAt i (z p.1) p.2) 1)
      (Icc 0 T ×ˢ closure model.device.Ω) := whole.sup continuousOn_const
  have ratio := part.div greatest fun p _ => (one_pos.trans_le (le_max_right _ _)).ne'
  refine continuousOn_const.mul ((continuousOn_const.sub (continuousOn_const.mul ratio)).div
    (continuousOn_const.add ratio) fun p _ => ?_)
  have := div_nonneg (sum_hindrance_mem (z p.1) p.2).1
    (zero_le_one.trans (le_max_right (∑ i, fillsAt i (z p.1) p.2) 1))
  positivity

section Rates

variable {limits : model.Limits} {reach : ℝ} (sound : model.isSound)
  (inRange : InRange limits reach start)
include sound inRange

/-- **What the cells release follows** their numbers and what they hear. -/
theorem releasesAt_follows (k : Fin model.names.signals) :
    FollowsOn (E := Sensed start) R (closure model.device.Ω) fun s => releasesAt k s.2 s.1 := by
  have gives : IsLipschitzWithin R (givesOf (start := start)) :=
    .of_locallyLipschitz ((locallyLipschitz_givesOf sound).at_self inRange)
  exact .sum fun i => (FollowsOn.number ((gives.apply i).apply k).max_zero).mul
    (nearAt_follows bounded i).2.comp_snd

/-- **So does how fast they break a signal down.** -/
theorem losesAt_follows (k : Fin model.names.signals) :
    FollowsOn (E := Sensed start) R (closure model.device.Ω) fun s => losesAt k s.2 s.1 := by
  have breaks : IsLipschitzWithin R (breaksOf (start := start)) :=
    .of_locallyLipschitz ((locallyLipschitz_breaksOf sound).at_self inRange)
  exact .sum fun i => (FollowsOn.number ((breaks.apply i).apply k)).mul
    (aroundAt_follows bounded i).2.comp_snd

omit bounded in
/-- **What a cell takes up follows** its numbers and what it hears, and is at most a multiple of
what it hears of the signal. -/
theorem exists_takesAt_follows : ∃ K ≥ 0, ∀ (k : Fin model.names.signals) (i : start.alive)
    (s s' : Sensed start), ‖s‖ ≤ R → ‖s'‖ ≤ R →
      |takesAt k s.2 s.1 i - takesAt k s'.2 s'.1 i| ≤ K * ‖s - s'‖ ∧
        (0 ≤ s.1 i k → takesAt k s.2 s.1 i ∈ Icc 0 (K * s.1 i k)) := by
  obtain ⟨A, A_nonneg, near⟩ : IsLipschitzWithin R (givesOf (start := start)) :=
    .of_locallyLipschitz ((locallyLipschitz_givesOf sound).at_self inRange)
  obtain ⟨B, B_nonneg, takes_le⟩ :=
    (moving sound inRange (Weights.none start model.device.volume)).exists_takes_le_read R
  refine ⟨A + B, by positivity, fun k i s s' s_le s'_le => ⟨?_, fun hears => ⟨le_max_right _ _,
    (takes_le s s_le i k hears).trans (mul_le_mul_of_nonneg_right (by linarith) hears)⟩⟩⟩
  refine (abs_max_sub_max_le_abs _ _ _).trans ?_
  rw [neg_sub_neg, abs_sub_comm]
  refine ((norm_le_pi_norm ((givesOf s - givesOf s') i) k).trans
    (norm_le_pi_norm (givesOf s - givesOf s') i)).trans ((near s s' s_le s'_le).trans ?_)
  exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)

omit bounded in
/-- A breakdown makes nothing. -/
theorem losesAt_nonneg (k : Fin model.names.signals) (z : Number start → ℝ)
    (h : start.alive → Fin model.names.signals → ℝ) (x : ℝ³) : 0 ≤ losesAt k z h x :=
  Finset.sum_nonneg fun i _ => mul_nonneg
    ((moving sound inRange (Weights.none start model.device.volume)).breaks_nonneg (h, z) i k)
      (tentUpTo_nonneg _ _ _ _ _)

end Rates

end Model
end MicroSimulator
