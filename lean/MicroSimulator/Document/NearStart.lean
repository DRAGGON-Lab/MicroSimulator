module

public import MicroSimulator.Cells.TentBound /- Kernel.exists_tent_near -/
public import MicroSimulator.Coupling.NearCourse /- IsNear, IsCourse.exists_near -/
public import MicroSimulator.Coupling.SharedBound /- exists_le_mul_read -/
public import MicroSimulator.Document.Between /- exchangeKernel, still -/

/-!
# Near starts of a document give near colonies

Two starts with the same cells differ in where the cells lie, in their radii, and in the lengths at
which they divide. All three enter the rates of the cells, and the first two enter the weights by
which a cell reads the signals and fills the space around it. A small change of them makes a small
change of each, and `Alike.eventually_isNear` says so for all that the cells can sense at once.

`MovingColony.IsCourse.exists_near` turns this into solutions that are near for as long as is asked,
by `Alike.solutionsNear`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology

namespace MicroSimulator.Model

open Document

variable {model : Model} {start : model.State} {limits : model.Limits} {reach : ℝ}

/-- **What varies continuously is near at all points of a ball at once.** -/
theorem eventually_norm_sub_le {X E F : Type*} [PseudoMetricSpace X] [NormedAddCommGroup E]
    [ProperSpace E] [NormedAddCommGroup F] {f : X × E → F} (continuous : Continuous f) (x₀ : X)
    (M : ℝ) {δ : ℝ} (δ_pos : 0 < δ) :
    ∀ᶠ x in 𝓝 x₀, ∀ s, ‖s‖ ≤ M → ‖f (x, s) - f (x₀, s)‖ ≤ δ := by
  obtain ⟨v, v_mem, near⟩ := (isCompact_closedBall (0 : E) M).mem_uniformity_of_prod
    (f := fun x s => f (x, s)) (s := univ) (q := x₀) continuous.continuousOn trivial
    (Metric.dist_mem_uniformity δ_pos)
  rw [nhdsWithin_univ] at v_mem
  filter_upwards [v_mem] with x x_mem s s_le
  have close := near x x_mem s (mem_closedBall_zero_iff.mpr s_le)
  exact (dist_eq_norm (f (x, s)) _ ▸ close : ‖_‖ < δ).le

namespace Alike

/-- The coordinates of colonies alike vary continuously. -/
theorem continuous_coordinates :
    Continuous (coordinates (limits := limits) (reach := reach) (start := start)) :=
  continuous_induced_dom

/-- The place of a cell varies continuously in colonies alike. -/
theorem continuous_x (i : start.alive) :
    Continuous fun alike : Alike limits reach start => (alike.cell i).rest.x :=
  (PiLp.continuous_toLp 2 _).comp ((continuous_apply i).comp continuous_coordinates).fst

/-- The radius of a cell varies continuously in colonies alike. -/
theorem continuous_r (i : start.alive) :
    Continuous fun alike : Alike limits reach start => (alike.cell i).rest.r :=
  ((continuous_apply i).comp continuous_coordinates).snd.fst

/-- The nearest point of a region varies continuously. -/
theorem _root_.MicroSimulator.Model.continuous_nearest (model : Model) :
    Continuous model.environment.device.region.nearest := by
  cases model.environment.device with
  | chamber _ lattice =>
    cases lattice with
    | none => exact continuous_id
    | some => exact continuous_nearestInBox _ _
  | substrate => exact continuous_nearestOverFloor
  | _ => exact continuous_id

/-- **Near cells weigh the space around them alike**, by a tent whose radius varies continuously. -/
theorem eventually_tent_near (bounded : Bornology.IsBounded model.device.Ω)
    (R : Rod → ℝ) (R_pos : ∀ rod, 0 < R rod)
    (R_continuous : ∀ i, Continuous fun alike : Alike limits reach start => R (alike.cell i).rest)
    (alike : Alike limits reach start) {δ : ℝ} (δ_pos : 0 < δ) :
    ∀ᶠ alike' in 𝓝 alike, ∀ i x, |(model.tentOf R R_pos).w (alike'.cell i).rest x -
      (model.tentOf R R_pos).w (alike.cell i).rest x| ≤ δ := by
  refine eventually_all.mpr fun i => ?_
  obtain ⟨η, η_pos, near⟩ := Kernel.exists_tent_near model.device bounded _
    model.environment.device.region.nearest_mem R R_pos (alike.cell i).rest δ_pos
  filter_upwards [Metric.tendsto_nhds.mp ((R_continuous i).tendsto alike) η η_pos,
    Metric.tendsto_nhds.mp ((model.continuous_nearest.comp (continuous_x i)).tendsto alike) η η_pos]
    with alike' R_near place_near
  exact near _ (Real.dist_eq _ _ ▸ R_near) place_near

variable (inRange : InRange limits reach start) (sound : model.isSound)

/-- **Near starts give near colonies.** -/
theorem eventually_isNear {μ : Measure ℝ³} {near around : Alike limits reach start → start.alive →
      Weight μ} {M δ : ℝ} (δ_pos : 0 < δ)
    (near_near : ∀ᶠ alike in 𝓝 (self inRange), ∀ i x,
      |(near alike i).w x - (near (self inRange) i).w x| ≤ δ)
    (around_near : ∀ᶠ alike in 𝓝 (self inRange), ∀ i x,
      |(around alike i).w x - (around (self inRange) i).w x| ≤ δ) :
    ∀ᶠ alike in 𝓝 (self inRange),
      (still inRange sound (near (self inRange)) (around (self inRange))).IsNear
        (still (start := alike.state) alike.inRange sound (near alike) (around alike)) M δ := by
  filter_upwards [near_near, around_near,
    eventually_norm_sub_le (locallyLipschitz_changeOf inRange sound).continuous (self inRange) M
      δ_pos,
    eventually_norm_sub_le (locallyLipschitz_givesOf inRange sound).continuous (self inRange) M
      δ_pos,
    eventually_norm_sub_le (locallyLipschitz_breaksOf inRange sound).continuous (self inRange) M
      δ_pos] with alike near_le around_le change_le gives_le breaks_le
  exact ⟨fun _ _ => near_le, fun _ _ => around_le, change_le, gives_le, breaks_le⟩

/-- **Near colonies take at most one multiple of what they read.** -/
theorem exists_takes_le {μ : Measure ℝ³} (near around : Alike limits reach start → start.alive →
      Weight μ) (M : ℝ) :
    ∃ L : ℝ, ∀ᶠ alike in 𝓝 (self inRange), ∀ s : Sensed start, ‖s‖ ≤ M → ∀ i k, 0 ≤ s.1 i k →
      (still (start := alike.state) alike.inRange sound (near alike) (around alike)).takes s i k ≤
        L * s.1 i k := by
  have gives (i : start.alive) (k : Fin model.names.signals) :
      LocallyLipschitz fun p : Alike limits reach start × Sensed start =>
        givesOf (start := p.1.state) p.2 i k :=
    locallyLipschitz_rateOf inRange (rule := fun strain => strain.exchange k)
      (keeps_exchange sound _ k)
  have one (i : start.alive) (k : Fin model.names.signals) := exists_le_mul_read (i := i) (k := k)
    (f := fun p : Alike limits reach start × Sensed start =>
      max (-givesOf (start := p.1.state) p.2 i k) 0)
    (locallyLipschitz_max_zero (LipschitzWith.id.neg.locallyLipschitz.comp (gives i k)))
    (fun alike s gone => max_le (neg_nonpos.mpr ((still (start := alike.state) alike.inRange sound
      (near alike) (around alike)).gives_nonneg s i k gone)) le_rfl) (self inRange) M
  choose L L_nonneg takes_le using one
  refine ⟨∑ i, ∑ k, L i k, ?_⟩
  filter_upwards [eventually_all.mpr fun i => eventually_all.mpr (takes_le i)]
    with alike takes_le s s_le i k read_nonneg
  refine (takes_le i k s s_le read_nonneg).trans (mul_le_mul_of_nonneg_right ?_ read_nonneg)
  exact (Finset.single_le_sum (f := L i) (fun k _ => L_nonneg i k) (Finset.mem_univ k)).trans
    (Finset.single_le_sum (f := fun i => ∑ k, L i k)
      (fun i _ => Finset.sum_nonneg fun k _ => L_nonneg i k) (Finset.mem_univ i))

/-! ### Near starts have near solutions -/

/-- **Near colonies alike have near courses**, in any device whose weights are near where the
colonies are. -/
theorem exists_course_near {device : Device Empty} [IsFiniteMeasure device.volume]
    (near around : Alike limits reach start → start.alive → Weight device.volume)
    (near_near : ∀ δ > 0, ∀ᶠ alike in 𝓝 (self inRange), ∀ i x,
      |(near alike i).w x - (near (self inRange) i).w x| ≤ δ)
    (around_near : ∀ δ > 0, ∀ᶠ alike in 𝓝 (self inRange), ∀ i x,
      |(around alike i).w x - (around (self inRange) i).w x| ≤ δ)
    {level : Fin model.names.signals → Empty → ℝ} (diffuses : ∀ k, device.Diffuses (level k))
    (bounded : Fin model.names.signals → Bornology.IsBounded device.Ω) {T : ℝ} (T_nonneg : 0 ≤ T)
    {c₀ : Fin model.names.signals → Lp ℝ 2 device.volume} {z₀ : Number start → ℝ}
    {p : ℝ → Fin model.names.signals → device.SoluteField} {z : ℝ → Number start → ℝ}
    (course : (still inRange sound (near (self inRange)) (around (self inRange))).IsCourse
      level model.coupled.D T c₀ z₀ p z) {ε : ℝ} (ε_pos : 0 < ε) :
    ∃ δ > 0, ∀ᶠ alike in 𝓝 (self inRange), ∀ c₀' z₀' p' z', ∀ T' ∈ Icc 0 T,
      (∀ k, ‖c₀' k - c₀ k‖ ≤ δ) → ‖z₀' - z₀‖ ≤ δ →
        (still (start := alike.state) alike.inRange sound (near alike) (around alike)).IsCourse
          level model.coupled.D T' c₀' z₀' p' z' →
            ∀ t ∈ Icc 0 T', (∀ k, ‖(p' t k).fst - (p t k).fst‖ < ε) ∧ ‖z' t - z t‖ < ε := by
  obtain ⟨M, course_near⟩ := course.exists_near diffuses model.coupled.D_pos bounded T_nonneg
  obtain ⟨L, takes_le⟩ := exists_takes_le inRange sound near around M
  obtain ⟨δ, δ_pos, course_near⟩ := course_near L ε ε_pos
  refine ⟨δ, δ_pos, ?_⟩
  filter_upwards [eventually_isNear inRange sound (M := M) δ_pos (near_near δ δ_pos)
    (around_near δ δ_pos), takes_le] with alike isNear takes_le
  exact course_near _ isNear takes_le

/-- **The solutions from near colonies alike are near** a motion for the time `T`: the signals to
within `ε` in the mean square, and the numbers of the cells to within `ε`. -/
def SolutionsNear (inRange : InRange limits reach start) (T : ℝ) (motion : MotionFrom start)
    (ε : ℝ) : Prop :=
  ∃ δ > 0, ∀ᶠ alike in 𝓝 (self inRange), (∀ k, ‖alike.c k - start.c k‖ ≤ δ) →
    ‖(numbersOf alike.cell : Number start → ℝ) - numbersOf start.cell‖ ≤ δ →
      ∀ T' ∈ Icc 0 T, ∀ motion' : MotionFrom alike.state,
        model.coupled.IsSolution T' alike.state motion' → ∀ t ∈ Icc 0 T',
          (∀ k, ‖(motion'.c t k).fst - (motion.c t k).fst‖ < ε) ∧
            ‖(numbersOf (motion'.cell t) : Number start → ℝ) - numbersOf (motion.cell t)‖ < ε

variable {T : ℝ} {motion : MotionFrom start} {ε : ℝ}

include sound

/-- A solution where there are no signals is a course of numbers alone, in any device. -/
theorem isCourse_numbers [none : IsEmpty (Fin model.names.signals)] {device : Device Empty}
    [IsFiniteMeasure device.volume] (weights : start.alive → Weight device.volume)
    (level : Fin model.names.signals → Empty → ℝ) (T_nonneg : 0 ≤ T)
    (solves : model.coupled.IsSolution T start motion) :
    (still inRange sound weights weights).IsCourse level model.coupled.D T
      isEmptyElim (numbersOf start.cell) (fun _ => isEmptyElim)
        fun t => numbersOf (motion.cell t) := by
  refine ⟨isEmptyElim, congrArg numbersOf solves.cell_start, fun _ _ => isEmptyElim,
    fun t t_mem j _ => numbersOf_nonneg solves t_mem j, fun j => ?_, isEmptyElim⟩
  refine (numbers_isSolution (ρ := fun _ _ => isEmptyElim) solves T_nonneg inRange.unpressed
    (fun _ _ _ => isEmptyElim) (fun _ _ _ => isEmptyElim) j).congr T_nonneg fun t _ => ?_
  exact congrArg (fun reads => changeOf (reads, numbersOf (motion.cell t)) j)
    (funext fun _ => funext isEmptyElim)

/-- Solutions are near where there are no signals. -/
theorem solutionsNear_of_isEmpty [none : IsEmpty (Fin model.names.signals)] (T_nonneg : 0 ≤ T)
    (solves : model.coupled.IsSolution T start motion) (ε_pos : 0 < ε) :
    SolutionsNear inRange T motion ε := by
  let box : Device Empty := .box (fun _ => 0) (fun _ => 1) nofun nofun
  have finite : IsFiniteMeasure box.volume := isFiniteMeasure_boxRegion
  let weights : Alike limits reach start → start.alive → Weight box.volume :=
    fun _ _ => .none box.volume
  have same : ∀ δ > 0, ∀ᶠ alike in 𝓝 (self inRange), ∀ i x,
      |(weights alike i).w x - (weights (self inRange) i).w x| ≤ δ :=
    fun δ δ_pos => .of_forall fun _ _ _ => by simpa [weights] using δ_pos.le
  obtain ⟨δ, δ_pos, course_near⟩ := exists_course_near inRange sound weights weights same same
    isEmptyElim isEmptyElim T_nonneg
    (isCourse_numbers inRange sound _ (fun _ => 0) T_nonneg solves) ε_pos
  refine ⟨δ, δ_pos, ?_⟩
  filter_upwards [course_near] with alike course_near _ z_near T' T'_mem motion' solves' t t_mem
  exact ⟨isEmptyElim, (course_near _ _ _ _ T' T'_mem isEmptyElim z_near
    (isCourse_numbers (start := alike.state) alike.inRange sound _ (fun _ => 0)
      T'_mem.1 solves') t t_mem).2⟩

/-- Solutions are near where there are signals, in a bounded device. -/
theorem solutionsNear_of_isBounded (covered : model.coversDevice)
    (bounded : Bornology.IsBounded model.device.Ω) (T_nonneg : 0 ≤ T)
    (solves : model.coupled.IsSolution T start motion) (ε_pos : 0 < ε) :
    SolutionsNear inRange T motion ε := by
  have finite : IsFiniteMeasure model.device.volume := ⟨by simpa using bounded.measure_lt_top⟩
  choose near near_eq using fun (alike : Alike limits reach start) (i : start.alive) =>
    exists_weight bounded (fun rod => 5 / 2 * rod.r)
      (fun rod => mul_pos (by norm_num) rod.r_pos) (alike.cell i).rest
  choose around around_eq using fun (alike : Alike limits reach start) (i : start.alive) =>
    exists_weight bounded (fun _ => (model.degradationRadius : ℚ))
      (fun _ => Rat.cast_pos.mpr model.degradationRadius.2) (alike.cell i).rest
  have near_near (δ : ℝ) (δ_pos : 0 < δ) : ∀ᶠ alike in 𝓝 (self inRange), ∀ i x,
      |(near alike i).w x - (near (self inRange) i).w x| ≤ δ := by
    simp only [near_eq]
    exact eventually_tent_near bounded _ _ (fun i => continuous_const.mul (continuous_r i)) _ δ_pos
  have around_near (δ : ℝ) (δ_pos : 0 < δ) : ∀ᶠ alike in 𝓝 (self inRange), ∀ i x,
      |(around alike i).w x - (around (self inRange) i).w x| ≤ δ := by
    simp only [around_eq]
    exact eventually_tent_near bounded _ _ (fun _ => continuous_const) _ δ_pos
  obtain ⟨δ, δ_pos, course_near⟩ := exists_course_near inRange sound near around near_near
    around_near (fun k => diffuses_device covered k _) (fun _ => bounded) T_nonneg
    (isCourse_isSolution inRange sound (near_eq (self inRange)) (around_eq (self inRange))
      T_nonneg solves) ε_pos
  refine ⟨δ, δ_pos, ?_⟩
  filter_upwards [course_near]
    with alike course_near c_near z_near T' T'_mem motion' solves' t t_mem
  exact course_near _ _ _ _ T' T'_mem c_near z_near (isCourse_isSolution (start := alike.state)
    alike.inRange sound (near_eq alike) (around_eq alike) T'_mem.1 solves') t t_mem

/-- **Near starts of a document have near solutions**, for as long as the solution from `start`
lasts. -/
theorem solutionsNear (covered : model.coversDevice) (T_nonneg : 0 ≤ T)
    (solves : model.coupled.IsSolution T start motion) (ε_pos : 0 < ε) :
    SolutionsNear inRange T motion ε := by
  rcases isEmpty_or_nonempty (Fin model.names.signals) with none | ⟨⟨k₀⟩⟩
  · exact solutionsNear_of_isEmpty inRange sound T_nonneg solves ε_pos
  · exact solutionsNear_of_isBounded inRange sound covered (isBounded_device covered k₀) T_nonneg
      solves ε_pos

end Alike

end MicroSimulator.Model
