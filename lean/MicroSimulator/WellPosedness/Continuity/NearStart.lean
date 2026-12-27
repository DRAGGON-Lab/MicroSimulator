module

public import MicroSimulator.Coupling.Colony.NearAnswer /- IsCourse.exists_near -/
public import MicroSimulator.Coupling.Colony.SharedBound /- exists_le_mul_read -/
public import MicroSimulator.WellPosedness.Uniqueness.Between /- isCourse_alone, exists_isSolution -/
public import MicroSimulator.WellPosedness.Uniqueness.History /- IsSolution.mono -/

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

/-- The radius of a cell varies continuously in colonies alike. -/
theorem continuous_r (i : start.alive) :
    Continuous fun alike : Alike limits reach start => (alike.cell i).rest.r :=
  ((continuous_apply i).comp continuous_coordinates).fst

/-- **Near cells weigh the space around them alike**: for a tent whose radius is near `r`, a change
of the place and of the radius by at most `η` changes no weight by more than `δ`. -/
theorem _root_.MicroSimulator.Model.exists_tentOf_near
    (bounded : Bornology.IsBounded model.device.Ω) (R : Rod → ℝ) (R_pos : ∀ rod, 0 < R rod) {r : ℝ}
    (r_pos : 0 < r) {δ : ℝ} (δ_pos : 0 < δ) :
    ∃ η > 0, ∀ rod rod' : Rod, |R rod - r| < η → |R rod' - r| < η → dist rod.x rod'.x < η →
      ∀ x, |(model.tentOf R R_pos).w rod x - (model.tentOf R R_pos).w rod' x| ≤ δ := by
  obtain ⟨K, K_nonneg, near⟩ := exists_tentOf_sub_le bounded R R_pos (least := r / 2)
    (greatest := 2 * r) (half_pos r_pos)
  refine ⟨min (r / 2) (δ / (3 * (K + 1))), by positivity, fun rod rod' close close' place x => ?_⟩
  have half := abs_lt.mp (close.trans_le (min_le_left _ _))
  have half' := abs_lt.mp (close'.trans_le (min_le_left _ _))
  refine (near rod rod' (by linarith) (by linarith) (by linarith) (by linarith) x).trans ?_
  have small := close.trans_le (min_le_right _ _)
  have small' := close'.trans_le (min_le_right _ _)
  have radii : |R rod - R rod'| ≤ |R rod - r| + |R rod' - r| := by
    rw [abs_sub_comm (R rod') r]
    exact abs_sub_le _ _ _
  have total : dist rod.x rod'.x + |R rod - R rod'| ≤ 3 * (δ / (3 * (K + 1))) := by
    linarith [place.trans_le (min_le_right (r / 2) (δ / (3 * (K + 1))))]
  calc K * (dist rod.x rod'.x + |R rod - R rod'|) ≤ (K + 1) * (3 * (δ / (3 * (K + 1)))) :=
        mul_le_mul (by linarith) total (by positivity) (by linarith)
    _ = δ := by field_simp

/-- **Colonies alike whose radii are near weigh the space around them alike**, wherever their
numbers have their cells. -/
theorem eventually_tent_near (bounded : Bornology.IsBounded model.device.Ω)
    (R : Rod → ℝ) (R_pos : ∀ rod, 0 < R rod)
    (keeps : ∀ (alike : Alike limits reach start) (z : Number start → ℝ) i,
      R (cellOf (start := alike.state) z i).rest = R (alike.cell i).rest)
    (R_continuous : ∀ i, Continuous fun alike : Alike limits reach start => R (alike.cell i).rest)
    (alike : Alike limits reach start) {δ : ℝ} (δ_pos : 0 < δ) :
    ∀ᶠ alike' in 𝓝 alike, ∀ (z : Number start → ℝ) i x,
      |(model.tentOf R R_pos).w (cellOf (start := alike'.state) z i).rest x -
        (model.tentOf R R_pos).w (cellOf (start := alike.state) z i).rest x| ≤ δ := by
  have each (i : start.alive) : ∀ᶠ alike' in 𝓝 alike, ∀ (z : Number start → ℝ) x,
      |(model.tentOf R R_pos).w (cellOf (start := alike'.state) z i).rest x -
        (model.tentOf R R_pos).w (cellOf (start := alike.state) z i).rest x| ≤ δ := by
    obtain ⟨η, η_pos, near⟩ := exists_tentOf_near bounded R R_pos (R_pos (alike.cell i).rest) δ_pos
    filter_upwards [Metric.tendsto_nhds.mp ((R_continuous i).tendsto alike) η η_pos]
      with alike' close z x
    refine near _ _ ?_ ?_ ?_ x
    · rw [keeps]
      exact Real.dist_eq _ _ ▸ close
    · rw [keeps, sub_self, abs_zero]
      exact η_pos
    · exact (dist_self (centerOf z i)).trans_lt η_pos
  filter_upwards [eventually_all.mpr each] with alike' near z i x
  exact near i z x

variable (inRange : InRange limits reach start) (sound : model.isSound)

/-- **What follows what the ports state is near whatever they state**, for all that the cells may
sense. -/
theorem eventually_settings_near {F : Type*} [NormedAddCommGroup F]
    {f : Alike limits reach start × model.Settings × Sensed start → F}
    (continuous : Continuous f) (M : ℝ) {δ : ℝ} (δ_pos : 0 < δ) :
    ∀ᶠ alike in 𝓝 (self inRange), ∀ now : model.Statement, IsStated now → ∀ s, ‖s‖ ≤ M →
      ‖f (alike, now.1, s) - f (self inRange, now.1, s)‖ ≤ δ := by
  obtain ⟨U, -, stated_le⟩ := model.exists_norm_statement_le
  filter_upwards [eventually_norm_sub_le continuous (self inRange) (max U M) δ_pos]
    with alike near now stated s s_le
  exact near (now.1, s) (max_le_max ((norm_fst_le now).trans (stated_le now stated)) s_le)

include sound in
/-- **The flows among near colonies are near**, whatever is stated. -/
theorem eventually_flowOf_near (M : ℝ) {δ : ℝ} (δ_pos : 0 < δ) :
    ∀ᶠ alike in 𝓝 (self inRange), ∀ now : model.Statement, IsStated now →
      ∀ s : Sensed start, ‖s‖ ≤ M →
        ‖flowOf (start := alike.state) s now.1 - flowOf (start := start) s now.1‖ ≤ δ :=
  eventually_settings_near inRange (locallyLipschitz_flowOf sound).continuous M δ_pos

include sound in
/-- **The ports of near colonies stand at near levels**, whatever is stated and for all signals. -/
theorem eventually_portsOf_near (M : ℝ) {δ : ℝ} (δ_pos : 0 < δ) :
    ∀ᶠ alike in 𝓝 (self inRange), ∀ now : model.Statement, IsStated now →
      ∀ z : Number start → ℝ, ‖z‖ ≤ M → ∀ k n,
        |portsOf alike.state k now z n - portsOf start k now z n| ≤ δ := by
  obtain ⟨B, -, stated_le⟩ := model.exists_norm_statement_le
  filter_upwards [eventually_all.mpr fun k => (Finset.eventually_all model.numbers).mpr fun n _ =>
    eventually_norm_sub_le (locallyLipschitz_portsOf sound k n).continuous (self inRange) (max B M)
      δ_pos] with alike near now stated z z_le k n
  by_cases n_mem : n ∈ model.numbers
  · exact near k n n_mem (now, z) (max_le_max (stated_le now stated) z_le)
  · rw [portsOf, portsOf, level_eq_zero k n_mem, level_eq_zero k n_mem, sub_zero, abs_zero]
    exact δ_pos.le

/-- **Signals diffuse among near colonies** nearly alike, all of them. -/
theorem eventually_slowedOf_near (bounded : Bornology.IsBounded model.device.Ω) (M : ℝ) {δ : ℝ}
    (δ_pos : 0 < δ) :
    ∀ᶠ alike in 𝓝 (self inRange), ∀ z : Number start → ℝ, ‖z‖ ≤ M → ∀ k,
      ‖slowedOf alike.state k z - slowedOf start k z‖ ≤ δ := by
  have close (k : Fin model.names.signals) := eventually_norm_sub_le
    (locallyLipschitz_slowedOf bounded k).continuous (self inRange) M δ_pos
  filter_upwards [eventually_all.mpr close] with alike near z z_le k
  exact near k (0, z) (by simpa [Prod.norm_def] using z_le)

include sound in
/-- **Near colonies have near rates** at all times. -/
theorem eventually_changeAt_near (M : ℝ) {δ : ℝ} (δ_pos : 0 < δ) :
    ∀ᶠ alike in 𝓝 (self inRange), ∀ now : model.Statement, IsStated now →
      ∀ s : Sensed start, ‖s‖ ≤ M →
        ‖(changeAt (start := alike.state) now.1 s : Number start → ℝ) - changeAt now.1 s‖ ≤ δ := by
  by_cases bounded : Bornology.IsBounded model.device.Ω
  · exact eventually_settings_near inRange (locallyLipschitz_changeOf_along sound
      (locallyLipschitz_felt sound bounded)).continuous M δ_pos
  · filter_upwards [eventually_norm_sub_le (locallyLipschitz_changeOf sound).continuous
      (self inRange) (max 0 M) δ_pos] with alike near _ _ s s_le
    unfold changeAt
    simp only [feltOf_eq_zero bounded]
    exact near (0, s) (max_le_max norm_zero.le s_le)

/-- **Near starts give near colonies.** -/
theorem eventually_isNear {μ : Measure ℝ³}
    {weights : ∀ alike : Alike limits reach start, Weights alike.state μ} {M δ : ℝ} (δ_pos : 0 < δ)
    (near_near : ∀ᶠ alike in 𝓝 (self inRange), ∀ (z : Number start → ℝ) (i : start.alive) x,
      |((weights alike).near z i).w x - ((weights (self inRange)).near z i).w x| ≤ δ)
    (around_near : ∀ᶠ alike in 𝓝 (self inRange), ∀ (z : Number start → ℝ) (i : start.alive) x,
      |((weights alike).around z i).w x - ((weights (self inRange)).around z i).w x| ≤ δ)
    (feed_eq : ∀ alike, (weights alike).feed = (weights (self inRange)).feed) :
    ∀ᶠ alike in 𝓝 (self inRange),
      (moving sound inRange (weights (self inRange))).IsNear
        (moving (start := alike.state) sound alike.inRange (weights alike)) M δ := by
  filter_upwards [near_near, around_near, eventually_changeAt_near inRange sound M δ_pos,
    eventually_norm_sub_le (locallyLipschitz_givesOf sound).continuous (self inRange) M
      δ_pos,
    eventually_norm_sub_le (locallyLipschitz_breaksOf sound).continuous (self inRange) M
      δ_pos] with alike near_le around_le change_le gives_le breaks_le
  exact ⟨fun z _ => near_le z, fun z _ => around_le z,
    fun t => change_le _ (isStated_statement t), gives_le, breaks_le,
    feed_eq alike⟩

/-- **Near colonies take at most one multiple of what they read.** -/
theorem exists_takes_le {μ : Measure ℝ³}
    (weights : ∀ alike : Alike limits reach start, Weights alike.state μ) (M : ℝ) :
    ∃ L : ℝ, ∀ᶠ alike in 𝓝 (self inRange), ∀ s : Sensed start, ‖s‖ ≤ M → ∀ i k, 0 ≤ s.1 i k →
      (moving (start := alike.state) sound alike.inRange (weights alike)).takes s i k ≤
        L * s.1 i k := by
  have gives (i : start.alive) (k : Fin model.names.signals) :
      LocallyLipschitz fun p : Alike limits reach start × Sensed start =>
        givesOf (start := p.1.state) p.2 i k :=
    locallyLipschitz_rateOf sound (rule := fun strain => strain.exchange k)
      (keeps_exchange sound _ k)
  have one (i : start.alive) (k : Fin model.names.signals) := exists_le_mul_read (i := i) (k := k)
    (f := fun p : Alike limits reach start × Sensed start =>
      max (-givesOf (start := p.1.state) p.2 i k) 0)
    (locallyLipschitz_max_zero (LipschitzWith.id.neg.locallyLipschitz.comp (gives i k)))
    (fun alike s gone => max_le (neg_nonpos.mpr ((moving (start := alike.state) sound alike.inRange
      (weights alike)).gives_nonneg s i k gone)) le_rfl) (self inRange) M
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
colonies are, and in flows that answer them alike. Their starts may lie at near times. -/
theorem exists_course_near {device : Device ℕ} [IsFiniteMeasure device.volume]
    (weights : ∀ alike : Alike limits reach start, Weights alike.state device.volume)
    (near_near : ∀ δ > 0, ∀ᶠ alike in 𝓝 (self inRange),
      ∀ (z : Number start → ℝ) (i : start.alive) x,
        |((weights alike).near z i).w x - ((weights (self inRange)).near z i).w x| ≤ δ)
    (around_near : ∀ δ > 0, ∀ᶠ alike in 𝓝 (self inRange),
      ∀ (z : Number start → ℝ) (i : start.alive) x,
        |((weights alike).around z i).w x - ((weights (self inRange)).around z i).w x| ≤ δ)
    (feed_eq : ∀ alike, (weights alike).feed = (weights (self inRange)).feed)
    {ports : Alike limits reach start →
      Fin model.names.signals → ℝ → (Number start → ℝ) → ℕ → ℝ}
    {slowed : Alike limits reach start → Fin model.names.signals → (Number start → ℝ) →
      Lp ℝ ⊤ device.volume} {α β T : ℝ} (T_nonneg : 0 ≤ T)
    (carries : ∀ alike k, device.CarriesAnswering (ports alike k) (slowed alike k) α β)
    (ports_near : ∀ M, ∀ δ > 0, ∀ᶠ alike in 𝓝 (self inRange), ∀ t z, ‖z‖ ≤ M → ∀ k n,
      |ports alike k t z n - ports (self inRange) k t z n| ≤ δ)
    (slowed_near : ∀ M, ∀ δ > 0, ∀ᶠ alike in 𝓝 (self inRange), ∀ z, ‖z‖ ≤ M → ∀ k,
      ‖slowed alike k z - slowed (self inRange) k z‖ ≤ δ)
    {flow : Alike limits reach start → ℝ → Sensed start → device.Flow}
    (answers : ∀ alike, IsTimedRate (flow alike))
    (supplies : ∀ t s, device.Supplies (flow (self inRange) t s).1)
    (flow_near : ∀ M, ∀ δ > 0, ∀ᶠ alike in 𝓝 (self inRange), ∀ t s, ‖s‖ ≤ M →
      ‖flow alike t s - flow (self inRange) t s‖ ≤ δ)
    {c₀ : Fin model.names.signals → Lp ℝ 2 device.volume} {z₀ : Number start → ℝ}
    {p : ℝ → Fin model.names.signals → device.SoluteField} {z : ℝ → Number start → ℝ}
    (course : (moving sound inRange (weights (self inRange))).IsAnsweredFrom
      (ports (self inRange)) (slowed (self inRange)) (flow (self inRange)) start.t T c₀ z₀
        p z) {ε : ℝ} (ε_pos : 0 < ε) :
    ∃ δ > 0, ∀ᶠ alike in 𝓝 (self inRange), ∀ c₀' z₀' p' z', ∀ T' ∈ Icc 0 T,
      |alike.t - start.t| ≤ δ → alike.t + T' ≤ start.t + T →
        (∀ k, ‖c₀' k - c₀ k‖ ≤ δ) → ‖z₀' - z₀‖ ≤ δ →
          (moving (start := alike.state) sound alike.inRange (weights alike)).IsAnsweredFrom
            (ports alike) (slowed alike) (flow alike) alike.t T' c₀' z₀' p' z' →
              ∀ t ∈ Icc 0 T', (∀ k, ‖(p' t k).fst - (p t k).fst‖ < ε) ∧ ‖z' t - z t‖ < ε := by
  obtain ⟨M, course_near⟩ := MovingColony.IsCourse.exists_near course (carries _) (answers _)
    supplies T_nonneg
  obtain ⟨L, takes_le⟩ := exists_takes_le inRange sound weights M
  obtain ⟨δ, δ_pos, course_near⟩ := course_near L ε ε_pos
  refine ⟨δ, δ_pos, ?_⟩
  filter_upwards [eventually_isNear inRange sound (M := M) δ_pos (near_near δ δ_pos)
    (around_near δ δ_pos) feed_eq, takes_le, flow_near M δ δ_pos,
    ports_near M δ δ_pos, slowed_near M δ δ_pos]
    with alike isNear takes_le flow_near ports_near slowed_near
  intro c₀' z₀' p' z' T' T'_mem t_near ends c₀_near z₀_near course'
  exact course_near _ _ _ _ isNear takes_le (answers alike) flow_near (carries alike) ports_near
    slowed_near alike.t c₀' z₀' p' z' T' T'_mem t_near ends c₀_near z₀_near course'

/-- The solutions from near colonies alike are near a motion for as long as the clock shows no more
than at its end. -/
private def SolutionsNearUntil (inRange : InRange limits reach start) (T : ℝ)
    (motion : MotionFrom start) (ε : ℝ) : Prop :=
  ∃ δ > 0, ∀ᶠ alike in 𝓝 (self inRange), |alike.t - start.t| ≤ δ →
    (∀ k, ‖alike.c k - start.c k‖ ≤ δ) →
      ‖(numbersOf alike.cell : Number start → ℝ) - numbersOf start.cell‖ ≤ δ →
        ∀ T' ∈ Icc 0 T, alike.t + T' ≤ start.t + T → ∀ motion' : MotionFrom alike.state,
          model.coupled.IsSolution T' alike.state motion' → ∀ t ∈ Icc 0 T',
            (∀ k, ‖(motion'.c t k).fst - (motion.c t k).fst‖ < ε) ∧
              ‖(numbersOf (motion'.cell t) : Number start → ℝ) - numbersOf (motion.cell t)‖ < ε

/-- **The solutions from near colonies alike are near** a motion for the time `T`: the signals to
within `ε` in the mean square, and the numbers of the cells to within `ε`. The clocks at the two
starts are near as well, since the push of the ports follows the clock. -/
def SolutionsNear (inRange : InRange limits reach start) (T : ℝ) (motion : MotionFrom start)
    (ε : ℝ) : Prop :=
  ∃ δ > 0, ∀ᶠ alike in 𝓝 (self inRange), |alike.t - start.t| ≤ δ →
    (∀ k, ‖alike.c k - start.c k‖ ≤ δ) →
      ‖(numbersOf alike.cell : Number start → ℝ) - numbersOf start.cell‖ ≤ δ →
        ∀ T' ∈ Icc 0 T, ∀ motion' : MotionFrom alike.state,
          model.coupled.IsSolution T' alike.state motion' → ∀ t ∈ Icc 0 T',
            (∀ k, ‖(motion'.c t k).fst - (motion.c t k).fst‖ < ε) ∧
              ‖(numbersOf (motion'.cell t) : Number start → ℝ) - numbersOf (motion.cell t)‖ < ε

variable {T : ℝ} {motion : MotionFrom start} {ε : ℝ}

include sound

/-- Solutions are near where there are no signals. -/
private theorem solutionsNear_of_isEmpty [none : IsEmpty (Fin model.names.signals)]
    (T_nonneg : 0 ≤ T) (solves : model.coupled.IsSolution T start motion) (ε_pos : 0 < ε) :
    SolutionsNearUntil inRange T motion ε := by
  let weights (alike : Alike limits reach start) : Weights alike.state emptyBox.volume := .none _ _
  have same (δ : ℝ) (δ_pos : 0 < δ) (x : ℝ) : |x - x| ≤ δ := by simpa using δ_pos.le
  obtain ⟨δ, δ_pos, course_near⟩ := exists_course_near inRange sound weights
    (fun δ δ_pos => .of_forall fun _ _ _ _ => same δ δ_pos _)
    (fun δ δ_pos => .of_forall fun _ _ _ _ => same δ δ_pos _)
    (fun _ => rfl) (ports := fun _ _ _ _ _ => 0)
    (slowed := fun _ _ _ => 0) (α := 1) (β := 1) T_nonneg (fun _ => isEmptyElim)
    (fun _ δ δ_pos => .of_forall fun _ _ _ _ => isEmptyElim)
    (fun _ δ δ_pos => .of_forall fun _ _ _ => isEmptyElim) (flow := fun _ => noStream)
    (fun _ => isTimedRate_noStream) (fun _ _ => Device.supplies_of_alone rfl _)
    (fun _ δ δ_pos => .of_forall fun _ _ _ _ => by simpa using δ_pos.le)
    (isCourse_alone inRange sound T_nonneg solves) ε_pos
  refine ⟨δ, δ_pos, ?_⟩
  filter_upwards [course_near]
    with alike course_near t_near _ z_near T' T'_mem ends motion' solves' t t_mem
  exact ⟨isEmptyElim, (course_near _ _ _ _ T' T'_mem t_near ends isEmptyElim z_near
    (isCourse_alone (start := alike.state) alike.inRange sound T'_mem.1 solves') t t_mem).2⟩

/-- Solutions are near where there are signals, in a bounded device. -/
private theorem solutionsNear_of_isBounded (covered : model.isCovered)
    (bounded : Bornology.IsBounded model.device.Ω) (T_nonneg : 0 ≤ T)
    (solves : model.coupled.IsSolution T start motion) (ε_pos : 0 < ε) :
    SolutionsNearUntil inRange T motion ε := by
  have finite : IsFiniteMeasure model.device.volume := model.device.isFiniteMeasure_volume bounded
  choose weights tents using fun alike : Alike limits reach start =>
    exists_weights bounded alike.state
  obtain ⟨α, β, diffuses⟩ := model.exists_diffusesAmong bounded
  have ports_near (M δ : ℝ) (δ_pos : 0 < δ) : ∀ᶠ alike in 𝓝 (self inRange),
      ∀ (t : ℝ) (z : Number start → ℝ), ‖z‖ ≤ M → ∀ k n,
        |portsOf alike.state k (model.statement t) z n -
          portsOf start k (model.statement t) z n| ≤ δ :=
    (eventually_portsOf_near inRange sound M δ_pos).mono
      fun _ near t => near _ (isStated_statement t)
  have flow_near (M δ : ℝ) (δ_pos : 0 < δ) : ∀ᶠ alike in 𝓝 (self inRange),
      ∀ (t : ℝ) (s : Sensed start), ‖s‖ ≤ M →
        ‖flowOf (start := alike.state) s (model.statement t).1 -
          flowOf (start := start) s (model.statement t).1‖ ≤ δ :=
    (eventually_flowOf_near inRange sound M δ_pos).mono
      fun _ near t => near (model.statement t) (isStated_statement t)
  have course (alike : Alike limits reach start) {T' : ℝ} (T'_nonneg : 0 ≤ T')
      {motion' : MotionFrom alike.state}
      (solves' : model.coupled.IsSolution T' alike.state motion') :
      IsCourseBy sound alike.inRange isProgram_statement (weights alike) alike.t T' alike.state.c
        (numbersOf alike.state.cell) motion'.c fun t => numbersOf (motion'.cell t) :=
    isCourse_isSolution alike.inRange sound (tents alike) covered bounded T'_nonneg solves'
  obtain ⟨δ, δ_pos, course_near⟩ := exists_course_near inRange sound weights
    (fun δ δ_pos => by
      simp only [(tents _).near_eq]
      exact eventually_tent_near bounded _ _ (fun _ _ _ => rfl)
        (fun i => continuous_const.mul (continuous_r i)) _ δ_pos)
    (fun δ δ_pos => by
      simp only [(tents _).around_eq]
      exact eventually_tent_near bounded (fun _ => (model.degradationRadius : ℚ))
        (fun _ => Rat.cast_pos.mpr model.degradationRadius.2) (fun _ _ _ => rfl)
          (fun _ => continuous_const) _ δ_pos)
    (fun alike => funext fun k => ((tents alike).feed_eq k).trans ((tents _).feed_eq k).symm)
    (ports := fun alike k t => portsOf alike.state k (model.statement t))
    (slowed := fun alike => slowedOf alike.state) T_nonneg
    (fun alike k => carries_of_isSound (start := alike.state) sound alike.inRange
      isProgram_statement bounded (diffuses alike.inRange k))
    ports_near
    (fun M _ => eventually_slowedOf_near inRange bounded M)
    (flow := fun alike t s => flowOf (start := alike.state) s (model.statement t).1)
    (fun alike => isTimedRate_flowOf (start := alike.state) sound isProgram_statement alike.inRange)
    (fun t s => supplies_flowOf sound inRange covered bounded (isStated_statement t) s)
    flow_near
    (course (self inRange) T_nonneg solves) ε_pos
  refine ⟨δ, δ_pos, ?_⟩
  filter_upwards [course_near]
    with alike course_near t_near c_near z_near T' T'_mem ends motion' solves' t t_mem
  exact course_near _ _ _ _ T' T'_mem t_near ends c_near z_near
    (course alike T'_mem.1 solves') t t_mem

/-- **Near starts of a document have near solutions**, for as long as the solution from `start`
lasts. A start that lies a little later may last beyond its end, so the proof lets it go on for a
while. -/
theorem solutionsNear (covered : model.isCovered) (T_nonneg : 0 ≤ T)
    (solves : model.coupled.IsSolution T start motion) (ε_pos : 0 < ε) :
    SolutionsNear inRange T motion ε := by
  have longer_nonneg : 0 ≤ T + 1 := by linarith
  obtain ⟨longer, solves_longer⟩ := exists_isSolution sound covered inRange longer_nonneg
  have same := eq_of_isSolution sound covered inRange T_nonneg
    (solves_longer.mono ⟨T_nonneg, by linarith⟩) solves
  have near : SolutionsNearUntil inRange (T + 1) longer ε := by
    rcases isEmpty_or_nonempty (Fin model.names.signals) with none | ⟨⟨k₀⟩⟩
    · exact solutionsNear_of_isEmpty inRange sound longer_nonneg solves_longer ε_pos
    · exact solutionsNear_of_isBounded inRange sound covered (isBounded_device sound k₀)
        longer_nonneg solves_longer ε_pos
  obtain ⟨δ, δ_pos, near⟩ := near
  refine ⟨min δ 1, by positivity, ?_⟩
  filter_upwards [near]
    with alike near t_near c_near z_near T' T'_mem motion' solves' t t_mem
  have le : min δ 1 ≤ δ := min_le_left _ _
  have soon := (abs_le.mp (t_near.trans (min_le_right _ _))).2
  obtain ⟨cell_same, c_same⟩ := same t ⟨t_mem.1, t_mem.2.trans T'_mem.2⟩
  have close := near (t_near.trans le) (fun k => (c_near k).trans le) (z_near.trans le) T'
    ⟨T'_mem.1, by linarith [T'_mem.2]⟩ (by linarith [T'_mem.2]) motion' solves' t t_mem
  rw [cell_same] at close
  simp only [c_same] at close
  exact close

end Alike

end MicroSimulator.Model
