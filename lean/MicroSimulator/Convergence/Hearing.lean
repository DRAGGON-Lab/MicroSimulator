module

public import MicroSimulator.Convergence.SignalLaws /- releasesAt, spreadsAt -/
public import MicroSimulator.Convergence.Snug /- isFit_device -/
public import MicroSimulator.Convergence.Stirring /- exists_stirring -/
public import MicroSimulator.Coupling.Colony.HeardConvergence /- Hearing, IsRun -/
public import MicroSimulator.Coupling.Corners.Driven /- exists_isDrivenSignal -/
public import MicroSimulator.WellPosedness.Boundedness.Quantities /- isBounded_device -/
public import MicroSimulator.WellPosedness.Equations.AnsweringPorts /- isGradual_portsOf -/
public import MicroSimulator.WellPosedness.Equations.Signals /- isCourse_isSolution -/

/-!
# A document whose cells hear signals

The cells of a document release signals, take them up, and break them down, and what they hear
decides how they grow and what they express. The flow that they stir carries the signals. The engine
steps all of this together on one grid. The theorem that such runs converge, `Hearing.converges`,
asks that what the cells make of a signal follow their numbers and what they hear, and that each
signal be driven by it. The cells of a document do this along every course on which nothing jumps
that the ports and the media state, `Model.exists_hearing`. The levels in the ports then change at a
bounded rate, since they follow lines and the numbers of the cells. A reservoir behind a port is fed
and runs over, and its level is that of the solution at its mouth.
-/

@[expose] public section

open MeasureTheory Set
open MicroSimulator.Lattice (Direction)
open scoped NNReal RealInnerProductSpace

namespace MicroSimulator.Model

open Document MovingColony

variable {model : Model} {start : model.State}

/-- What the cells of a motion hear. -/
noncomputable def heardOf (motion : MotionFrom start) (t : ℝ) (i : start.alive)
    (k : Fin model.names.signals) : ℝ :=
  model.exchangeKernel.read (motion.cell t i).rest (motion.c t k).fst

variable {limits : model.Limits} {reach T : ℝ} {motion : MotionFrom start}

/-- It is what cells with these numbers sense. -/
theorem heardOf_eq (inRange : InRange limits reach start)
    (solves : model.coupled.IsSolution T start motion) {t : ℝ} (t_mem : t ∈ Icc 0 T) :
    heardOf motion t = (sensedOf motion.c (fun t => numbersOf (motion.cell t)) t).1 :=
  funext fun i => funext fun k =>
    congrArg (fun cell : model.names.Cell => model.exchangeKernel.read cell.rest (motion.c t k).fst)
      (congrFun (cell_eq solves inRange.unpressed t_mem) i)

/-- The levels along a course from the time `a`, which stand still before it and after it. -/
noncomputable def levelsAlong (now : ℝ → model.Statement) (a : ℝ) (z : ℝ → Number start → ℝ) {T : ℝ}
    (T_nonneg : 0 ≤ T) (k : Fin model.names.signals) (t : ℝ) : ℕ → ℝ :=
  portsOf start k (now (a + projIcc 0 T T_nonneg t)) (z (projIcc 0 T T_nonneg t))

section Course

variable (sound : model.isSound) (covered : model.isCovered) (inRange : InRange limits reach start)
  (T_nonneg : 0 ≤ T) [IsFiniteMeasure model.device.volume]
  {weights : Weights start model.device.volume} (tents : weights.AreTents)
  {now : ℝ → model.Statement} (program : IsProgram now) {a : ℝ}
  (steady : ContinuousOn (fun t => now (a + t)) (Icc 0 T))
  {c₀ : Fin model.names.signals → Lp ℝ 2 model.device.volume} {z₀ : Number start → ℝ}
  {c : ℝ → Fin model.names.signals → model.device.SoluteField} {z : ℝ → Number start → ℝ}
  (course : IsCourseBy sound inRange program weights a T c₀ z₀ c z)

include sound inRange program steady in
omit [IsFiniteMeasure model.device.volume] in
seal portsOf in
/-- **Where nothing that is stated jumps, the levels change at a bounded rate.** -/
theorem exists_lipschitzWith_levelsAlong {S : ℝ≥0}
    (gentle : (fun t => z (projIcc 0 T T_nonneg t)) ∈ gentle (Number start) S)
    (k : Fin model.names.signals) :
    ∃ C : ℝ≥0, ∀ n, LipschitzWith C fun t => levelsAlong now a z T_nonneg k t n := by
  have each (n : ℕ) : ∃ C : ℝ≥0, LipschitzWith C fun t => levelsAlong now a z T_nonneg k t n := by
    let still (t : ℝ) : Number start → ℝ := z (projIcc 0 T T_nonneg t)
    let level (t : ℝ) : ℝ := portsOf start k (now (a + t)) (still t) n
    have along : ContinuousOn (fun t => (now (a + t), still t)) (Icc 0 T) :=
      steady.prodMk gentle.1.continuous.continuousOn
    have follows : Continuous fun p : model.Statement × (Number start → ℝ) =>
        portsOf start k p.1 p.2 n := (locallyLipschitz_portsOf_self sound inRange k n).continuous
    have continuous : ContinuousOn level (Icc 0 T) :=
      (follows.comp_continuousOn along).congr fun _ _ => rfl
    have gradual := isGradual_portsOf sound inRange program k S a n
    obtain ⟨C, lipschitz⟩ := gradual.exists_lipschitzOnWith ⟨still, gentle⟩ continuous
    refine ⟨C, .of_dist_le_mul fun t t' => ?_⟩
    have moved := lipschitz.dist_le_mul _ (projIcc 0 T T_nonneg t).2 _ (projIcc 0 T T_nonneg t').2
    simp only [still, projIcc_val] at moved
    refine moved.trans (mul_le_mul_of_nonneg_left ?_ C.2)
    exact ((LipschitzWith.projIcc T_nonneg).dist_le_mul t t').trans_eq (one_mul _)
  choose C lipschitz using each
  refine ⟨∑ n ∈ model.numbers, C n, fun n => ?_⟩
  by_cases n_mem : n ∈ model.numbers
  · exact (lipschitz n).weaken (Finset.single_le_sum (fun _ _ => bot_le) n_mem)
  · have none (t : ℝ) : levelsAlong now a z T_nonneg k t n = 0 := portsOf_eq_zero k n_mem _ _
    simp only [none]
    exact LipschitzWith.const' _

include tents course

/-- What the colony senses along a course is what its cells hear, and their numbers. -/
theorem sensed_eq {t : ℝ} (t_mem : t ∈ Icc 0 T) :
    (movingBy sound inRange program weights).sensed c z t = sensedOf c z t :=
  senses_contents inRange sound tents program (course.c_nonneg t t_mem) (z t)

/-- What is sensed along a course has no jump. -/
theorem continuousOn_sensedOf (T_nonneg : 0 ≤ T) : ContinuousOn (sensedOf c z) (Icc 0 T) :=
  (course.continuousOn_sensed_later T_nonneg).congr fun _ t_mem =>
    (sensed_eq sound inRange tents program course t_mem).symm

/-- **The numbers change** as the document says, by what the ports state and what is sensed. -/
theorem integrates_numbers (T_nonneg : 0 ≤ T) :
    Integrates T z fun t => changeAt (now (a + t)).1 (sensedOf c z t) :=
  integrates_pi.mpr fun j => ((isCourse_later_iff.mp course).2.2.2.2.1 j).congr T_nonneg
    fun t t_mem => congrFun (congrArg (changeAt (now (a + t)).1)
      (sensed_eq sound inRange tents program course t_mem)) j

/-- What is made of a signal in the fluid is what the laws of the cells say. -/
private theorem signalRate_eq (bounded : Bornology.IsBounded model.device.Ω) {t : ℝ}
    (t_mem : t ∈ Icc 0 T) (k : Fin model.names.signals) :
    (movingBy sound inRange program weights).signalRate 2
      ((movingBy sound inRange program weights).sensed c z t) k (c t k).fst
        =ᵐ[volume.restrict model.device.Ω]
        madeBy (releasesAt k (z t) (sensedOf c z t).1)
          (fun i => takesAt k (z t) (sensedOf c z t).1 i / (sensedOf c z t).1 i k)
            (fun i => nearAt i (z t)) (c t k).fst (losesAt k (z t) (sensedOf c z t).1)
              (c t k).fst := by
  rw [sensed_eq sound inRange tents program course t_mem]
  filter_upwards [ae_mono model.device.restrict_le_volume
    ((movingBy sound inRange program weights).coeFn_signalRate (sensedOf c z t) k (c t k).fst),
      ae_restrict_mem model.device.open_Ω.measurableSet] with x same x_mem
  have fed : ((movingBy sound inRange program weights).feed k).w x = 0 := by
    change (weights.feed k).w x = 0
    rw [tents.feed_eq k]
    exact Device.atMouths_of_mem _ x_mem
  have near_eq (i : start.alive) :
      ((movingBy sound inRange program weights).near (z t) i).w x = nearAt i (z t) x :=
    (congrFun (tents.near_eq _ i) x).trans ((nearAt_follows (R := 0) bounded i).1 _ x x_mem)
  have around_eq (i : start.alive) :
      ((movingBy sound inRange program weights).around (z t) i).w x = aroundAt i (z t) x :=
    (congrFun (tents.around_eq _ i) x).trans ((aroundAt_follows (R := 0) bounded i).1 _ x x_mem)
  rw [same, fed, add_zero]
  change ∑ i, (_ * ((movingBy sound inRange program weights).near (z t) i).w x -
    _ / _ * (((movingBy sound inRange program weights).near (z t) i).w x * _) -
      _ * (((movingBy sound inRange program weights).around (z t) i).w x * _)) = _
  simp only [near_eq, around_eq, madeBy, releasesAt, takesAt, losesAt, Finset.sum_mul,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  let s : Sensed start := ((sensedOf c z t).1, z t)
  change max (givesOf s i k) 0 * _ - max (-givesOf s i k) 0 / _ * _ - breaksOf s i k * _ = _
  ring

omit [IsFiniteMeasure model.device.volume] course in
/-- What is made of a signal in a reservoir is what it is fed, since no cell reaches it. -/
private theorem signalRate_mouth [IsFiniteMeasure model.device.volume] (s : Sensed start)
    (k : Fin model.names.signals) (f : Lp ℝ 2 model.device.volume) {j : ℕ}
    (j_mem : j ∈ model.device.reservoirs.held) :
    (movingBy sound inRange program weights).signalRate 2 s k f
      (model.device.reservoirs.mouth j) = model.device.reservoirs.renewal j * model.feed k j := by
  have spaced := areApart (opensApart_of_isSound sound)
  have same := model.device.reservoirs.of_ae_measure (ae_mono (Measure.le_add_left le_rfl)
    ((movingBy sound inRange program weights).coeFn_signalRate s k f)) j_mem
  have outside := model.device.reservoirs.of_ae_measure model.device.ae_reservoirs_notMem j_mem
  have near_eq (i : start.alive) : ((movingBy sound inRange program weights).near s.2 i).w
      (model.device.reservoirs.mouth j) = 0 :=
    (congrFun (tents.near_eq _ i) _).trans (model.exchangeKernel.supported _ _ outside)
  have around_eq (i : start.alive) : ((movingBy sound inRange program weights).around s.2 i).w
      (model.device.reservoirs.mouth j) = 0 :=
    (congrFun (tents.around_eq _ i) _).trans (model.coupled.crowdKernel.supported _ _ outside)
  have fed : ((movingBy sound inRange program weights).feed k).w
      (model.device.reservoirs.mouth j) =
        model.device.reservoirs.renewal j * model.feed k j := by
    change (weights.feed k).w _ = _
    rw [tents.feed_eq k]
    exact Device.atMouths_mouth spaced _ j_mem
  rw [same]
  beta_reduce
  rw [fed]
  simp only [near_eq, around_eq, mul_zero, zero_mul, sub_zero, Finset.sum_const_zero, zero_add]

include steady

/-- **Each signal of a course is driven** by what is made of it, less what runs over, and by its
flux. -/
private theorem exists_driven (bounded : Bornology.IsBounded model.device.Ω)
    {v : ℝ → model.device.VelocityField} (v_continuous : ContinuousOn v (Icc 0 T))
    (v_eq : v = fun t => (fluidMotionOf (sensedOf c z t) (now (a + t)).1).1) {M : ℝ}
    (le : ∀ k, ∀ t ∈ Icc 0 T, ∀ᵐ x ∂model.device.volume, |(c t k).fst x| ≤ M)
    (k : Fin model.names.signals) :
    ∃ E : ℝ → model.device.SoluteField,
      (∀ t ∈ Icc 0 T, (E t).fst =ᵐ[model.device.volume] fun x =>
        (movingBy sound inRange program weights).signalRate 2
          ((movingBy sound inRange program weights).sensed c z t) k (c t k).fst x -
            model.device.overflow (v t).fst x * (c t k).fst x) ∧
        model.device.IsDrivenSignal T M (levelsAlong now a z T_nonneg k) v
          (fun t => spreadsAt k (z t)) (fun t => c t k) E := by
  have z_continuous : ContinuousOn z (Icc 0 T) := course.continuousOn_numbers T_nonneg
  obtain ⟨α, β, among⟩ := exists_diffusesAmong (model := model) bounded
  obtain ⟨S, gentle⟩ := course.exists_gentle T_nonneg
  let s (t : ℝ) : Sensed start := (movingBy sound inRange program weights).sensed c z t
  let flow (t : ℝ) := flowOf (s t) (now (a + t)).1
  have flows : MemLp flow 2 (volume.restrict (Icc 0 T)) := course.memLp_answer_later
    (flow := fun t s => flowOf s (now (a + t)).1)
      ((isTimedRate_flowOf sound program inRange).later a) T_nonneg
  let rate (t : ℝ) := (movingBy sound inRange program weights).signalRate 2 (s t) k (c t k).fst
  have signal : model.device.IsCarried (fun t => portsOf start k (now (a + t)) (z t))
      (fun t => slowedOf start k (z t)) 0 flow T (fun t => c t k) rate :=
    (isCourse_later_iff.mp course).2.2.2.2.2 k
  have diffuses := (among inRange k).along measurableSet_Icc z_continuous
  have square : MemLp rate 2 (volume.restrict (Icc 0 T)) :=
    course.memLp_signalRate_later T_nonneg k
  have lipschitz :=
    exists_lipschitzWith_levelsAlong sound inRange T_nonneg program steady gentle k
  have places := continuousOn_spreadsAt bounded k z_continuous
  have v_same : ∀ t ∈ Icc 0 T, (v t).fst = (flow t).1 := by
    intro t t_mem
    have here : s t = sensedOf c z t := sensed_eq sound inRange tents program course t_mem
    simp only [flow]
    rw [v_eq, here]
    rfl
  have slowed : ∀ t ∈ Icc 0 T, slowedOf start k (z t) =ᵐ[volume.restrict model.device.Ω]
      spreadsAt k (z t) := by
    intro t t_mem
    filter_upwards [ae_mono model.device.restrict_le_volume (coeFn_slowedOf k (z t)),
      ae_restrict_mem model.device.open_Ω.measurableSet] with x same x_mem
    rw [same, spreadsAt_eq bounded k _ x_mem]
  have levels : ∀ t ∈ Icc 0 T, levelsAlong now a z T_nonneg k t =
      portsOf start k (now (a + t)) (z t) := by
    intro t t_mem
    simp only [levelsAlong, projIcc_of_mem T_nonneg t_mem]
  have unused : ∃ numbers : Finset ℕ, ∀ n ∉ numbers, ∀ t, levelsAlong now a z T_nonneg k t n = 0 :=
    ⟨model.numbers, fun n n_notMem t => level_eq_zero _ n_notMem _ _⟩
  obtain ⟨E, drives, driven⟩ := signal.exists_isDrivenSignal (g := rate) (u := flow)
    (areApart (opensApart_of_isSound sound)) T_nonneg diffuses flows square v_continuous v_same
      places slowed levels lipschitz unused (le k)
  exact ⟨E, fun t t_mem => v_same t t_mem ▸ drives t t_mem, driven⟩

end Course

/-- One constant for all that the cells do to signals. -/
private theorem exists_all_follow (bounded : Bornology.IsBounded model.device.Ω)
    (sound : model.isSound) (inRange : InRange limits reach start) (R : ℝ) : ∃ K ≥ 0,
    (∀ i : start.alive, ∀ x ∈ closure model.device.Ω, ∀ z z' : Number start → ℝ,
      ‖z‖ ≤ R → ‖z'‖ ≤ R → |nearAt i z x| ≤ K ∧ |nearAt i z x - nearAt i z' x| ≤ K * ‖z - z'‖) ∧
    (∀ k, ∀ x ∈ closure model.device.Ω, ∀ s s' : Sensed start, ‖s‖ ≤ R → ‖s'‖ ≤ R →
      |releasesAt k s.2 s.1 x - releasesAt k s'.2 s'.1 x| ≤ K * ‖s - s'‖) ∧
    (∀ (k : Fin model.names.signals) (i : start.alive) (s s' : Sensed start),
      ‖s‖ ≤ R → ‖s'‖ ≤ R → |takesAt k s.2 s.1 i - takesAt k s'.2 s'.1 i| ≤ K * ‖s - s'‖ ∧
        (0 ≤ s.1 i k → takesAt k s.2 s.1 i ∈ Icc 0 (K * s.1 i k))) ∧
    (∀ k, ∀ x ∈ closure model.device.Ω, ∀ s s' : Sensed start, ‖s‖ ≤ R → ‖s'‖ ≤ R →
      |losesAt k s.2 s.1 x| ≤ K ∧
        |losesAt k s.2 s.1 x - losesAt k s'.2 s'.1 x| ≤ K * ‖s - s'‖) ∧
    (∀ k, ∀ x ∈ closure model.device.Ω, ∀ z z' : Number start → ℝ, ‖z‖ ≤ R → ‖z'‖ ≤ R →
      |spreadsAt k z x - spreadsAt k z' x| ≤ K * ‖z - z'‖) ∧
    ∀ now : model.Statement, IsStated now → ∀ z z' : Number start → ℝ, ‖z‖ ≤ R → ‖z'‖ ≤ R →
      ∀ k n, |portsOf start k now z n - portsOf start k now z' n| ≤ K * ‖z - z'‖ := by
  obtain ⟨K₁, K₁_nonneg, nears⟩ := FollowsOn.exists_forall fun i : start.alive =>
    (nearAt_follows (R := R) bounded i).2
  obtain ⟨K₂, K₂_nonneg, releases⟩ := FollowsOn.exists_forall fun k =>
    releasesAt_follows (R := R) bounded sound inRange k
  obtain ⟨K₃, K₃_nonneg, loses⟩ := FollowsOn.exists_forall fun k =>
    losesAt_follows (R := R) bounded sound inRange k
  obtain ⟨K₄, K₄_nonneg, takes⟩ := exists_takesAt_follows (R := R) sound inRange
  choose D' D'_nonneg spreads using fun k : Fin model.names.signals =>
    exists_spreadsAt_follows (start := start) (R := R) bounded k
  have D'_sum : 0 ≤ ∑ k, D' k := Finset.sum_nonneg fun k _ => D'_nonneg k
  have D'_le (k) : D' k ≤ ∑ k, D' k :=
    Finset.single_le_sum (fun k _ => D'_nonneg k) (Finset.mem_univ k)
  obtain ⟨B, -, stated_le⟩ := model.exists_norm_statement_le
  obtain ⟨P, P_nonneg, ports⟩ := exists_portsOf_sub_le sound inRange (max B R)
  have more {E : Type _} [SeminormedAddCommGroup E] {a K : ℝ} (e : E)
      (le : a ≤ K * ‖e‖) (K_le : K ≤ K₁ + K₂ + K₃ + K₄ + ∑ k, D' k + P) :
      a ≤ (K₁ + K₂ + K₃ + K₄ + ∑ k, D' k + P) * ‖e‖ :=
    le.trans (mul_le_mul_of_nonneg_right K_le (norm_nonneg e))
  refine ⟨K₁ + K₂ + K₃ + K₄ + ∑ k, D' k + P, by positivity,
    fun i x x_mem z z' z_le z'_le => ?_, fun k x x_mem s s' s_le s'_le => ?_,
    fun k i s s' s_le s'_le => ?_,
    fun k x x_mem s s' s_le s'_le => ?_, fun k x x_mem z z' z_le z'_le => ?_,
    fun now stated z z' z_le z'_le k n => ?_⟩
  · have both := nears i x x_mem z z' z_le z'_le
    exact ⟨both.1.trans (by linarith), more _ both.2 (by linarith)⟩
  · exact more _ (releases k x x_mem s s' s_le s'_le).2 (by linarith)
  · have both := takes k i s s' s_le s'_le
    exact ⟨more _ both.1 (by linarith), fun hears => ⟨(both.2 hears).1,
      (both.2 hears).2.trans (mul_le_mul_of_nonneg_right (by linarith) hears)⟩⟩
  · have both := loses k x x_mem s s' s_le s'_le
    exact ⟨both.1.trans (by linarith), more _ both.2 (by linarith)⟩
  · exact more _ (spreads k x x_mem z z' z_le z'_le) (by linarith [D'_le k])
  · have now_le := (stated_le now stated).trans (le_max_left B R)
    have moved := ports now now z z' now_le now_le (z_le.trans (le_max_right _ _))
      (z'_le.trans (le_max_right _ _)) k n
    rw [sub_self, norm_zero, zero_add] at moved
    exact more (z - z') moved (by linarith)

/-- **The cells of a document hear its signals** along every course on which nothing jumps that is
stated. -/
theorem exists_hearing (sound : model.isSound) (covered : model.isCovered)
    (bounded : Bornology.IsBounded model.device.Ω) (inRange : InRange limits reach start)
    (T_nonneg : 0 ≤ T)
    [IsFiniteMeasure model.device.volume] {weights : Weights start model.device.volume}
    (tents : weights.AreTents) {now : ℝ → model.Statement} (program : IsProgram now) {a : ℝ}
    (steady : ContinuousOn (fun t => now (a + t)) (Icc 0 T))
    {c₀ : Fin model.names.signals → Lp ℝ 2 model.device.volume} {z₀ : Number start → ℝ}
    {c : ℝ → Fin model.names.signals → model.device.SoluteField} {z : ℝ → Number start → ℝ}
    (course : IsCourseBy sound inRange program weights a T c₀ z₀ c z)
    (cells : Stirring (Spot start) (Number start → ℝ)
      (start.alive → Fin model.names.signals → ℝ) model.device kernelAt T)
    (z_eq : cells.z = z)
    (u_eq : cells.u = fun t => (fluidMotionOf (sensedOf c z t) (now (a + t)).1).1)
    (heard_eq : cells.heard = fun t => (sensedOf c z t).1) :
    ∃ hearing : Hearing (σ := ℕ) (κ := Fin model.names.signals) cells,
      (hearing.p = fun k t => c t k) ∧ hearing.level = levelsAlong now a z T_nonneg ∧
      hearing.spreads = spreadsAt ∧ hearing.near = nearAt ∧ hearing.releases = releasesAt ∧
      hearing.takes = takesAt ∧ hearing.loses = losesAt ∧
      (hearing.feed = fun k j => (model.feed k j : ℝ)) ∧
      ∀ now : model.Statement, IsStated now → ∀ s ∈ Icc 0 T, ∀ y : Number start → ℝ,
        ‖y - cells.z s‖ ≤ cells.r → ∀ k n,
          |portsOf start k now y n - portsOf start k now (cells.z s) n| ≤
            hearing.rate * ‖y - cells.z s‖ := by
  have z_continuous : ContinuousOn z (Icc 0 T) := course.continuousOn_numbers T_nonneg
  let h (t : ℝ) : start.alive → Fin model.names.signals → ℝ := (sensedOf c z t).1
  -- the course and what is heard have a bound
  obtain ⟨B, s_le⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (continuousOn_sensedOf sound inRange tents program course T_nonneg)
  let R : ℝ := B + cells.r
  have r_pos := cells.r_pos
  have here (t) (t_mem : t ∈ Icc 0 T) : ‖((h t, z t) : Sensed start)‖ ≤ B := s_le t t_mem
  have within {t} (t_mem : t ∈ Icc 0 T) {y : Number start → ℝ}
      {h' : start.alive → Fin model.names.signals → ℝ} (y_near : ‖y - z t‖ ≤ cells.r)
      (h_near : ‖h' - h t‖ ≤ cells.r) : ‖((h', y) : Sensed start)‖ ≤ R := by
    have := norm_le_norm_add_norm_sub' ((h', y) : Sensed start) (h t, z t)
    have near : ‖((h', y) : Sensed start) - (h t, z t)‖ ≤ cells.r := max_le h_near y_near
    linarith [here t t_mem]
  have inside {t} (t_mem : t ∈ Icc 0 T) : ‖((h t, z t) : Sensed start)‖ ≤ R :=
    (here t t_mem).trans (by simp only [R]; linarith)
  have numbers {t} (t_mem : t ∈ Icc 0 T) {y : Number start → ℝ} (y_near : ‖y - z t‖ ≤ cells.r) :
      ‖y‖ ≤ R := (norm_snd_le ((h t, y) : Sensed start)).trans
        (within t_mem y_near (by simpa using r_pos.le))
  have apart (y : Number start → ℝ) (h' : start.alive → Fin model.names.signals → ℝ) (t : ℝ) :
      ‖((h', y) : Sensed start) - (h t, z t)‖ ≤ ‖y - z t‖ + ‖h' - h t‖ :=
    max_le (le_add_of_nonneg_left (norm_nonneg _)) (le_add_of_nonneg_right (norm_nonneg _))
  obtain ⟨K, K_nonneg, nears, releases, takes, loses, spreads, ports⟩ :=
    exists_all_follow (start := start) bounded sound inRange R
  choose M c_le using fun k => (course.signals k).bounded
  let M' : ℝ := ∑ k, |M k|
  have M_le (k) : M k ≤ M' := (le_abs_self _).trans
    (Finset.single_le_sum (f := fun k => |M k|) (fun k _ => abs_nonneg _) (Finset.mem_univ k))
  -- what drives each signal
  choose drive drive_eq driven using exists_driven sound inRange T_nonneg tents program
    steady course bounded cells.continuous_u u_eq fun k t t_mem => (c_le k t t_mem).mono
      fun _ le => le.trans (M_le k)
  have spaced := areApart (opensApart_of_isSound sound)
  refine ⟨{
    p := fun k t => c t k
    drive := drive
    level := levelsAlong now a z T_nonneg
    spreads := spreadsAt
    near := nearAt
    releases := releasesAt
    takes := takesAt
    feed := fun k j => (model.feed k j : ℝ)
    loses := losesAt
    rate := K
    most := M'
    rate_nonneg := K_nonneg
    most_nonneg := Finset.sum_nonneg fun k _ => abs_nonneg _
    driven := fun k => by rw [z_eq]; exact driven k
    p_nonneg := fun k t t_mem => (Lp.coeFn_nonneg _).mpr (course.c_nonneg t t_mem k)
    heard_eq := ?_
    made := ?_
    fed := ?_
    overflow_nonneg := ?_
    near_measurable := fun i t _ => (continuous_tentUpTo model.device _ _ _).aestronglyMeasurable
    near_mem := ?_
    near_follows := ?_
    releases_follow := ?_
    takes_mem := ?_
    takes_follow := ?_
    loses_mem := ?_
    loses_follow := ?_
    spreads_follow := ?_ }, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  · intro t t_mem i k
    rw [heard_eq, z_eq]
    change model.exchangeKernel.read _ _ = _
    rw [model.exchangeKernel.read_eq, model.device.integral_volume fun x outside => by
      rw [model.exchangeKernel.supported _ x outside, zero_smul]]
    exact setIntegral_congr_fun model.device.open_Ω.measurableSet fun x x_mem =>
      congrArg (· * _) ((nearAt_follows (R := 0) bounded i).1 (z t) x x_mem)
  · intro k t t_mem
    rw [heard_eq, z_eq]
    filter_upwards [ae_mono model.device.restrict_le_volume (drive_eq k t t_mem),
      signalRate_eq sound inRange tents program course bounded t_mem k,
      ae_mono model.device.restrict_le_volume
        (Device.coeFn_sum_spot (device := model.device) (Device.overflowFrom (cells.u t).fst)),
      ae_restrict_mem model.device.open_Ω.measurableSet] with x drives made spills x_mem
    rw [drives, made, Device.overflow_eq, spills, Device.atMouths_of_mem _ x_mem, zero_mul,
      sub_zero]
  · intro k t t_mem j j_mem
    have drives := model.device.reservoirs.of_ae_measure (ae_mono (Measure.le_add_left le_rfl)
      (drive_eq k t t_mem)) j_mem
    rw [drives]
    beta_reduce
    rw [signalRate_mouth sound inRange tents program _ k _ j_mem,
      Device.overflow_mouth spaced _ j_mem]
  · intro t t_mem j j_mem
    have supplies := (supplies_flowOf sound inRange covered bounded (program.stated (a + t))
      (sensedOf c z t)).overflow_nonneg
    have same : (cells.u t).fst = (flowOf (sensedOf c z t) (now (a + t)).1).1 := by
      rw [u_eq]
      rfl
    rw [← Device.overflow_mouth spaced _ j_mem, same]
    exact model.device.reservoirs.of_ae_measure (ae_mono (Measure.le_add_left le_rfl)
      ((Lp.coeFn_nonneg _).mpr supplies)) j_mem
  · intro t t_mem y y_near i x x_mem
    rw [z_eq] at y_near
    have y_le := numbers t_mem y_near
    exact ⟨tentUpTo_nonneg _ _ _ _ _, ((le_abs_self _).trans
      (nears i x (subset_closure x_mem) y y y_le y_le).1)⟩
  · intro t t_mem y y_near i x x_mem
    rw [z_eq] at y_near ⊢
    exact (nears i x (subset_closure x_mem) y (z t) (numbers t_mem y_near)
      ((norm_snd_le _).trans (inside t_mem))).2
  · intro k t t_mem y y_near h' _ h_near x x_mem
    rw [z_eq] at y_near ⊢
    rw [heard_eq] at h_near ⊢
    exact (releases k x (subset_closure x_mem) (h', y) (h t, z t)
      (within t_mem y_near h_near) (inside t_mem)).trans
        (mul_le_mul_of_nonneg_left (apart y h' t) K_nonneg)
  · intro k t t_mem y y_near h' h_nonneg h_near i
    rw [z_eq] at y_near
    rw [heard_eq] at h_near
    exact (takes k i (h', y) (h', y) (within t_mem y_near h_near)
      (within t_mem y_near h_near)).2 (h_nonneg i k)
  · intro k t t_mem y y_near h' _ h_near i
    rw [z_eq] at y_near ⊢
    rw [heard_eq] at h_near ⊢
    exact (takes k i (h', y) (h t, z t) (within t_mem y_near h_near)
      (inside t_mem)).1.trans (mul_le_mul_of_nonneg_left (apart y h' t) K_nonneg)
  · intro k t t_mem y y_near h' _ h_near x x_mem
    rw [z_eq] at y_near
    rw [heard_eq] at h_near
    have s_le := within t_mem y_near h_near
    exact ⟨losesAt_nonneg sound inRange k y h' x, ((le_abs_self _).trans
      (loses k x (subset_closure x_mem) (h', y) (h', y) s_le s_le).1)⟩
  · intro k t t_mem y y_near h' _ h_near x x_mem
    rw [z_eq] at y_near ⊢
    rw [heard_eq] at h_near ⊢
    exact (loses k x (subset_closure x_mem) (h', y) (h t, z t)
      (within t_mem y_near h_near) (inside t_mem)).2.trans
        (mul_le_mul_of_nonneg_left (apart y h' t) K_nonneg)
  · intro k t t_mem y y_near x x_mem
    rw [z_eq] at y_near ⊢
    exact (spreads k x x_mem y (z t) (numbers t_mem y_near)
      ((norm_snd_le _).trans (inside t_mem)))
  · intro now stated s s_mem y y_near k n
    have same : cells.z s = z s := congrFun z_eq s
    exact ports now stated y _ (numbers s_mem (same ▸ y_near))
      (same ▸ (norm_snd_le _).trans (inside s_mem)) k n

/-- What the cells of a solution hear has no jump. -/
theorem continuousOn_heardOf (sound : model.isSound) (covered : model.isCovered)
    (inRange : InRange limits reach start)
    (T_nonneg : 0 ≤ T) (solves : model.coupled.IsSolution T start motion) :
    ContinuousOn (heardOf motion) (Icc 0 T) := by
  rcases isEmpty_or_nonempty (Fin model.names.signals) with none | ⟨⟨k⟩⟩
  · exact (continuousOn_const (c := 0)).congr fun _ _ => Subsingleton.elim _ _
  have bounded := isBounded_device sound k
  have finite := model.device.isFiniteMeasure_volume bounded
  obtain ⟨weights, tents⟩ := exists_weights bounded start
  have course := isCourse_isSolution inRange sound tents covered bounded T_nonneg solves
  exact (continuousOn_sensedOf sound inRange tents isProgram_statement course T_nonneg).fst.congr
    fun t t_mem => heardOf_eq inRange solves t_mem

end MicroSimulator.Model
