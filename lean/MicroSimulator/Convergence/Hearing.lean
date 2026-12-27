module

public import MicroSimulator.Convergence.SignalLaws /- releasesAt, spreadsAt -/
public import MicroSimulator.Convergence.Snug /- isTight_device -/
public import MicroSimulator.Convergence.Stirring /- exists_stirring -/
public import MicroSimulator.Coupling.Colony.HeardConvergence /- Hearing.converges -/
public import MicroSimulator.Coupling.Corners.Driven /- exists_isDrivenSignal -/
public import MicroSimulator.WellPosedness.Equations.AnsweringPorts /- isGradual_portsOf -/
public import MicroSimulator.WellPosedness.Equations.Signals /- isCourse_isSolution -/

/-!
# A document whose cells hear signals

The cells of a document release signals, take them up, and break them down, and what they hear
decides how they grow and what they express. The flow that they stir carries the signals. The engine
steps all of this together on one grid. The theorem that such runs converge, `Hearing.converges`,
asks that what the cells make of a signal follow their numbers and what they hear, and that each
signal be driven by it. The cells of a document do this along every solution between two events,
`Model.exists_hearing`, so the runs of a document converge to its solution with its signals,
`Model.exists_run_near_signals`.

The conditions are those of the engine's plain case. The flow answers the cells, and their speed of
swimming follows no signal, so that it changes with their numbers alone. No port opens onto a
reservoir. The levels of the media in the ports have no jump between the events, and then they
change at a bounded rate, since they follow lines and the numbers of the cells.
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

/-- The levels along a motion, which stand still before it and after it. -/
noncomputable def levelsAlong (motion : MotionFrom start) {T : ℝ} (T_nonneg : 0 ≤ T)
    (k : Fin model.names.signals) (t : ℝ) : ℕ → ℝ :=
  portsOf start k (start.t + projIcc 0 T T_nonneg t)
    (numbersOf (motion.cell (projIcc 0 T T_nonneg t)))

variable {limits : model.Limits} {reach T : ℝ} {motion : MotionFrom start}

section Levels

variable (sound : model.isSound) (inRange : InRange limits reach start) (T_nonneg : 0 ≤ T)
include sound inRange

/-- **Levels that do not jump change at a bounded rate.** -/
theorem exists_lipschitzWith_levelsAlong {S : ℝ≥0}
    (gentle : (fun t => (numbersOf (motion.cell (projIcc 0 T T_nonneg t)) : Number start → ℝ)) ∈
      gentle (Number start) S) (k : Fin model.names.signals)
    (steady : ∀ n, ContinuousOn
      (fun t => portsOf start k (start.t + t) (numbersOf (motion.cell t)) n) (Icc 0 T)) :
    ∃ C : ℝ≥0, ∀ n, LipschitzWith C fun t => levelsAlong motion T_nonneg k t n := by
  have each (n : ℕ) : ∃ C : ℝ≥0, LipschitzWith C fun t => levelsAlong motion T_nonneg k t n := by
    obtain ⟨C, lipschitz⟩ := (isGradual_portsOf sound inRange k S start.t n).exists_lipschitzOnWith
      (T := T) ⟨_, gentle⟩ ((steady n).congr fun t t_mem => by
        simp only [projIcc_of_mem T_nonneg t_mem])
    refine ⟨C, .of_dist_le_mul fun t t' => ?_⟩
    have moved := lipschitz.dist_le_mul _ (projIcc 0 T T_nonneg t).2 _ (projIcc 0 T T_nonneg t').2
    simp only [projIcc_val] at moved
    refine moved.trans (mul_le_mul_of_nonneg_left ?_ C.2)
    exact ((LipschitzWith.projIcc T_nonneg).dist_le_mul t t').trans_eq (one_mul _)
  choose C lipschitz using each
  refine ⟨∑ n ∈ model.numbers, C n, fun n => ?_⟩
  by_cases n_mem : n ∈ model.numbers
  · exact (lipschitz n).weaken (Finset.single_le_sum (fun _ _ => bot_le) n_mem)
  · have none (t : ℝ) : levelsAlong motion T_nonneg k t n = 0 := level_eq_zero _ n_mem _ _
    simp only [none]
    exact LipschitzWith.const' _

end Levels

section Solution

variable (sound : model.isSound) (answers : model.answers) (covered : model.isCovered)
  (inRange : InRange limits reach start) (T_nonneg : 0 ≤ T)
  (solves : model.coupled.IsSolution T start motion)
  [IsFiniteMeasure model.device.volume] {weights : Weights start model.device.volume}
  (tents : weights.AreTents)
include solves tents

/-- What the colony senses along a solution is what its cells hear, and their numbers. -/
private theorem sensed_eq {t : ℝ} (t_mem : t ∈ Icc 0 T) :
    (moving sound inRange weights).sensed motion.c (fun t => numbersOf (motion.cell t)) t =
      (heardOf motion t, numbersOf (motion.cell t)) := by
  refine (senses_contents inRange sound tents (fun k => solves.c_nonneg k t t_mem) _).trans ?_
  refine Prod.ext (funext fun i => funext fun k => ?_) rfl
  exact congrArg (fun cell : model.names.Cell => model.exchangeKernel.read cell.rest _)
    (congrFun (cell_eq solves inRange.unpressed t_mem) i).symm

/-- What is made of a signal, where no port opens onto a reservoir, is what the laws of the cells
say. -/
private theorem signalRate_eq (alone : model.device.reservoirs = .none model.device.port)
    (bounded : Bornology.IsBounded model.device.Ω) {t : ℝ} (t_mem : t ∈ Icc 0 T)
    (k : Fin model.names.signals) :
    (moving sound inRange weights).signalRate 2 ((moving sound inRange weights).sensed motion.c
      (fun t => numbersOf (motion.cell t)) t) k (motion.c t k).fst =ᵐ[model.device.volume]
        madeBy (releasesAt k (numbersOf (motion.cell t)) (heardOf motion t))
          (fun i => takesAt k (numbersOf (motion.cell t)) (heardOf motion t) i /
            heardOf motion t i k) (fun i => nearAt i (numbersOf (motion.cell t)))
            (motion.c t k).fst (losesAt k (numbersOf (motion.cell t)) (heardOf motion t))
              (motion.c t k).fst := by
  rw [sensed_eq sound inRange solves tents t_mem]
  filter_upwards [(moving sound inRange weights).coeFn_signalRate
    (heardOf motion t, numbersOf (motion.cell t)) k (motion.c t k).fst,
    model.device.ae_mem_of_alone alone] with x same x_mem
  have fed : ((moving sound inRange weights).feed k).w x = 0 := by
    change (weights.feed k).w x = 0
    rw [tents.feed_eq k]
    change model.device.atMouths _ x = 0
    have none : model.device.reservoirs.held = ∅ := by rw [alone]; rfl
    simp [Device.atMouths, none]
  have near_eq (i : start.alive) : ((moving sound inRange weights).near
      (numbersOf (motion.cell t)) i).w x = nearAt i (numbersOf (motion.cell t)) x :=
    (congrFun (tents.near_eq _ i) x).trans ((nearAt_follows (R := 0) bounded i).1 _ x x_mem)
  have around_eq (i : start.alive) : ((moving sound inRange weights).around
      (numbersOf (motion.cell t)) i).w x = aroundAt i (numbersOf (motion.cell t)) x :=
    (congrFun (tents.around_eq _ i) x).trans ((aroundAt_follows (R := 0) bounded i).1 _ x x_mem)
  rw [same, fed, add_zero]
  simp only [near_eq, around_eq, madeBy, releasesAt, takesAt, losesAt, Finset.sum_mul,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  change max (givesOf _ i k) 0 * _ - max (-givesOf _ i k) 0 / _ * _ - breaksOf _ i k * _ = _
  ring

include covered

/-- **Each signal of a solution is driven** by what is made of it and by its flux. -/
private theorem exists_driven (deaf : IsDeaf start)
    (alone : model.device.reservoirs = .none model.device.port)
    (bounded : Bornology.IsBounded model.device.Ω)
    (steady : ∀ k n, ContinuousOn
      (fun t => portsOf start k (start.t + t) (numbersOf (motion.cell t)) n) (Icc 0 T))
    {v : ℝ → model.device.VelocityField} (v_continuous : ContinuousOn v (Icc 0 T))
    (v_eq : v = fun t => (fluidMotionOf ((0, numbersOf (motion.cell t)) : Sensed start)
      (model.settings (start.t + t))).1) {M : ℝ}
    (le : ∀ k, ∀ t ∈ Icc 0 T, ∀ᵐ x ∂model.device.volume, |(motion.c t k).fst x| ≤ M)
    (k : Fin model.names.signals) :
    ∃ E : ℝ → model.device.SoluteField,
      (∀ t, (E t).fst = (moving sound inRange weights).signalRate 2
        ((moving sound inRange weights).sensed motion.c (fun t => numbersOf (motion.cell t)) t) k
          (motion.c t k).fst) ∧
        model.device.IsDrivenSignal T M (levelsAlong motion T_nonneg k) v
          (fun t => spreadsAt k (numbersOf (motion.cell t))) (fun t => motion.c t k) E := by
  have course := isCourse_isSolution inRange sound tents covered bounded T_nonneg solves
  have z_continuous : ContinuousOn (fun t => (numbersOf (motion.cell t) : Number start → ℝ))
    (Icc 0 T) := course.continuousOn_numbers T_nonneg
  obtain ⟨α, β, among⟩ := exists_diffusesAmong (model := model) bounded
  obtain ⟨S, gentle⟩ := course.exists_gentle T_nonneg
  have flows := MovingColony.IsCourse.memLp_answer_later
    (flow := fun t s => flowOf s (model.settings (start.t + t))) course
      ((isTimedRate_flowOf sound inRange).later start.t) T_nonneg
  let rate (t : ℝ) := (moving sound inRange weights).signalRate 2 ((moving sound inRange
    weights).sensed motion.c (fun t => numbersOf (motion.cell t)) t) k (motion.c t k).fst
  let flow (t : ℝ) := flowOf ((moving sound inRange weights).sensed motion.c
    (fun t => numbersOf (motion.cell t)) t) (model.settings (start.t + t))
  have signal : model.device.IsCarried
      (fun t => portsOf start k (start.t + t) (numbersOf (motion.cell t)))
      (fun t => slowedOf start k (numbersOf (motion.cell t))) 0 flow T
      (fun t => motion.c t k) rate := (isCourse_later_iff.mp course).2.2.2.2.2 k
  have diffuses := (among inRange k).along measurableSet_Icc z_continuous
  have square : MemLp rate 2 (volume.restrict (Icc 0 T)) :=
    course.memLp_signalRate_later T_nonneg k
  have lipschitz := exists_lipschitzWith_levelsAlong sound inRange T_nonneg gentle k (steady k)
  have places := continuousOn_spreadsAt bounded k z_continuous
  have v_same : ∀ t ∈ Icc 0 T, (v t).fst = (flowOf ((moving sound inRange weights).sensed motion.c
      (fun t => numbersOf (motion.cell t)) t) (model.settings (start.t + t))).1 := by
    intro t t_mem
    rw [v_eq, sensed_eq sound inRange solves tents t_mem, deaf]
    rfl
  have slowed : ∀ t ∈ Icc 0 T, slowedOf start k (numbersOf (motion.cell t))
      =ᵐ[model.device.volume] spreadsAt k (numbersOf (motion.cell t)) := by
    intro t t_mem
    filter_upwards [coeFn_slowedOf k (numbersOf (motion.cell t)),
      model.device.ae_mem_of_alone alone] with x same x_mem
    rw [same, spreadsAt_eq bounded k _ x_mem]
  have levels : ∀ t ∈ Icc 0 T, levelsAlong motion T_nonneg k t =
      portsOf start k (start.t + t) (numbersOf (motion.cell t)) := by
    intro t t_mem
    simp only [levelsAlong, projIcc_of_mem T_nonneg t_mem]
  have unused : ∃ numbers : Finset ℕ, ∀ n ∉ numbers, ∀ t, levelsAlong motion T_nonneg k t n = 0 :=
    ⟨model.numbers, fun n n_notMem t => level_eq_zero _ n_notMem _ _⟩
  exact signal.exists_isDrivenSignal (g := rate) (u := flow) alone T_nonneg diffuses flows square
    v_continuous v_same places slowed levels lipschitz unused (le k)

end Solution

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
    ∀ k, ∀ x ∈ closure model.device.Ω, ∀ z z' : Number start → ℝ, ‖z‖ ≤ R → ‖z'‖ ≤ R →
      |spreadsAt k z x - spreadsAt k z' x| ≤ K * ‖z - z'‖ := by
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
  have more {E : Type _} [SeminormedAddCommGroup E] {a K : ℝ} (e : E)
      (le : a ≤ K * ‖e‖) (K_le : K ≤ K₁ + K₂ + K₃ + K₄ + ∑ k, D' k) :
      a ≤ (K₁ + K₂ + K₃ + K₄ + ∑ k, D' k) * ‖e‖ :=
    le.trans (mul_le_mul_of_nonneg_right K_le (norm_nonneg e))
  refine ⟨K₁ + K₂ + K₃ + K₄ + ∑ k, D' k, by positivity, fun i x x_mem z z' z_le z'_le => ?_,
    fun k x x_mem s s' s_le s'_le => ?_, fun k i s s' s_le s'_le => ?_,
    fun k x x_mem s s' s_le s'_le => ?_, fun k x x_mem z z' z_le z'_le => ?_⟩
  · have both := nears i x x_mem z z' z_le z'_le
    exact ⟨both.1.trans (by linarith), more _ both.2 (by linarith)⟩
  · exact more _ (releases k x x_mem s s' s_le s'_le).2 (by linarith)
  · have both := takes k i s s' s_le s'_le
    exact ⟨more _ both.1 (by linarith), fun hears => ⟨(both.2 hears).1,
      (both.2 hears).2.trans (mul_le_mul_of_nonneg_right (by linarith) hears)⟩⟩
  · have both := loses k x x_mem s s' s_le s'_le
    exact ⟨both.1.trans (by linarith), more _ both.2 (by linarith)⟩
  · exact more _ (spreads k x x_mem z z' z_le z'_le) (by linarith [D'_le k])

/-- **The cells of a document hear its signals** along a solution between two events. -/
theorem exists_hearing (sound : model.isSound) (answers : model.answers)
    (covered : model.isCovered) (deaf : IsDeaf start)
    (alone : model.device.reservoirs = .none model.device.port)
    (inRange : InRange limits reach start) (T_nonneg : 0 ≤ T)
    (solves : model.coupled.IsSolution T start motion)
    (steady : ∀ k n, ContinuousOn
      (fun t => portsOf start k (start.t + t) (numbersOf (motion.cell t)) n) (Icc 0 T))
    (cells : Stirring (Spot start) (Number start → ℝ)
      (start.alive → Fin model.names.signals → ℝ) model.device kernelAt T)
    (z_eq : cells.z = fun t => numbersOf (motion.cell t))
    (u_eq : cells.u = fun t => (fluidMotionOf ((0, numbersOf (motion.cell t)) : Sensed start)
      (model.settings (start.t + t))).1)
    (heard_eq : cells.heard = heardOf motion) :
    ∃ hearing : Hearing (σ := ℕ) (κ := Fin model.names.signals) cells,
      (hearing.p = fun k t => motion.c t k) ∧ hearing.level = levelsAlong motion T_nonneg ∧
      hearing.spreads = spreadsAt ∧ hearing.near = nearAt ∧ hearing.releases = releasesAt ∧
      hearing.takes = takesAt ∧ hearing.loses = losesAt := by
  have bounded := model.isBounded_of_answers answers
  have finite := isFiniteMeasure_of_answers answers
  obtain ⟨weights, tents⟩ := exists_weights bounded start
  have course := isCourse_isSolution inRange sound tents covered bounded T_nonneg solves
  let z (t : ℝ) : Number start → ℝ := numbersOf (motion.cell t)
  have z_continuous : ContinuousOn z (Icc 0 T) := course.continuousOn_numbers T_nonneg
  have c_nonneg (t) (t_mem : t ∈ Icc 0 T) (k) := solves.c_nonneg k t t_mem
  have rods (t) (t_mem : t ∈ Icc 0 T) (i) : cellOf (z t) i = motion.cell t i :=
    (congrFun (cell_eq solves inRange.unpressed t_mem) i).symm
  have senses {t} (t_mem : t ∈ Icc 0 T) := sensed_eq sound inRange solves tents t_mem
  -- the course and what is heard have a bound
  obtain ⟨A, z_le⟩ := isCompact_Icc.exists_bound_of_continuousOn z_continuous
  obtain ⟨B, s_le⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (course.continuousOn_sensed T_nonneg)
  have B_nonneg : 0 ≤ B := (norm_nonneg _).trans (s_le 0 ⟨le_rfl, T_nonneg⟩)
  let R : ℝ := B + cells.r
  have r_pos := cells.r_pos
  have here (t) (t_mem : t ∈ Icc 0 T) : ‖((heardOf motion t, z t) : Sensed start)‖ ≤ B :=
    senses t_mem ▸ s_le t t_mem
  have within {t} (t_mem : t ∈ Icc 0 T) {y : Number start → ℝ}
      {h : start.alive → Fin model.names.signals → ℝ} (y_near : ‖y - z t‖ ≤ cells.r)
      (h_near : ‖h - heardOf motion t‖ ≤ cells.r) : ‖((h, y) : Sensed start)‖ ≤ R := by
    have := norm_le_norm_add_norm_sub' ((h, y) : Sensed start) (heardOf motion t, z t)
    have near : ‖((h, y) : Sensed start) - (heardOf motion t, z t)‖ ≤ cells.r :=
      max_le h_near y_near
    linarith [here t t_mem]
  have inside {t} (t_mem : t ∈ Icc 0 T) : ‖((heardOf motion t, z t) : Sensed start)‖ ≤ R :=
    (here t t_mem).trans (by simp only [R]; linarith)
  have numbers {t} (t_mem : t ∈ Icc 0 T) {y : Number start → ℝ} (y_near : ‖y - z t‖ ≤ cells.r) :
      ‖y‖ ≤ R := (norm_snd_le ((heardOf motion t, y) : Sensed start)).trans
        (within t_mem y_near (by simpa using r_pos.le))
  have apart (y : Number start → ℝ) (h : start.alive → Fin model.names.signals → ℝ) (t : ℝ) :
      ‖((h, y) : Sensed start) - (heardOf motion t, z t)‖ ≤
        ‖y - z t‖ + ‖h - heardOf motion t‖ :=
    max_le (le_add_of_nonneg_left (norm_nonneg _)) (le_add_of_nonneg_right (norm_nonneg _))
  obtain ⟨K, K_nonneg, nears, releases, takes, loses, spreads⟩ :=
    exists_all_follow (start := start) bounded sound inRange R
  choose M c_le using solves.c_bounded
  let M' : ℝ := ∑ k, |M k|
  have M_le (k) : M k ≤ M' := (le_abs_self _).trans
    (Finset.single_le_sum (f := fun k => |M k|) (fun k _ => abs_nonneg _) (Finset.mem_univ k))
  -- what drives each signal
  choose drive drive_eq driven using exists_driven sound covered inRange T_nonneg solves tents deaf
    alone bounded steady cells.continuous_u u_eq fun k t t_mem => (c_le k t t_mem).mono
      fun _ le => le.trans (M_le k)
  refine ⟨{
    p := fun k t => motion.c t k
    drive := drive
    level := levelsAlong motion T_nonneg
    spreads := spreadsAt
    near := nearAt
    releases := releasesAt
    takes := takesAt
    loses := losesAt
    rate := K
    most := M'
    rate_nonneg := K_nonneg
    most_nonneg := Finset.sum_nonneg fun k _ => abs_nonneg _
    driven := fun k => by rw [z_eq]; exact driven k
    p_nonneg := fun k t t_mem => (Lp.coeFn_nonneg _).mpr (c_nonneg t t_mem k)
    heard_eq := ?_
    made := ?_
    near_measurable := fun i t _ => (continuous_tentUpTo model.device _ _ _).aestronglyMeasurable
    near_mem := ?_
    near_follows := ?_
    releases_follow := ?_
    takes_mem := ?_
    takes_follow := ?_
    loses_mem := ?_
    loses_follow := ?_
    spreads_follow := ?_ }, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · intro t t_mem i k
    rw [heard_eq, z_eq]
    change model.exchangeKernel.read _ _ = _
    rw [model.exchangeKernel.read_eq, model.device.integral_volume fun x outside => by
      rw [model.exchangeKernel.supported _ x outside, zero_smul], ← rods t t_mem i]
    exact setIntegral_congr_fun model.device.open_Ω.measurableSet fun x x_mem =>
      congrArg (· * _) ((nearAt_follows (R := 0) bounded i).1 (z t) x x_mem)
  · intro k t t_mem
    rw [drive_eq, heard_eq, z_eq]
    exact signalRate_eq sound inRange solves tents alone bounded t_mem k
  · intro t t_mem y y_near i x x_mem
    rw [z_eq] at y_near
    have y_le := numbers t_mem y_near
    exact ⟨tentUpTo_nonneg _ _ _ _ _, ((le_abs_self _).trans
      (nears i x (subset_closure x_mem) y y y_le y_le).1)⟩
  · intro t t_mem y y_near i x x_mem
    rw [z_eq] at y_near ⊢
    exact (nears i x (subset_closure x_mem) y (z t) (numbers t_mem y_near)
      ((norm_snd_le _).trans (inside t_mem))).2
  · intro k t t_mem y y_near h _ h_near x x_mem
    rw [z_eq] at y_near ⊢
    rw [heard_eq] at h_near ⊢
    exact (releases k x (subset_closure x_mem) (h, y) (heardOf motion t, z t)
      (within t_mem y_near h_near) (inside t_mem)).trans
        (mul_le_mul_of_nonneg_left (apart y h t) K_nonneg)
  · intro k t t_mem y y_near h h_nonneg h_near i
    rw [z_eq] at y_near
    rw [heard_eq] at h_near
    exact (takes k i (h, y) (h, y) (within t_mem y_near h_near)
      (within t_mem y_near h_near)).2 (h_nonneg i k)
  · intro k t t_mem y y_near h _ h_near i
    rw [z_eq] at y_near ⊢
    rw [heard_eq] at h_near ⊢
    exact (takes k i (h, y) (heardOf motion t, z t) (within t_mem y_near h_near)
      (inside t_mem)).1.trans (mul_le_mul_of_nonneg_left (apart y h t) K_nonneg)
  · intro k t t_mem y y_near h _ h_near x x_mem
    rw [z_eq] at y_near
    rw [heard_eq] at h_near
    have s_le := within t_mem y_near h_near
    exact ⟨losesAt_nonneg sound inRange k y h x, ((le_abs_self _).trans
      (loses k x (subset_closure x_mem) (h, y) (h, y) s_le s_le).1)⟩
  · intro k t t_mem y y_near h _ h_near x x_mem
    rw [z_eq] at y_near ⊢
    rw [heard_eq] at h_near ⊢
    exact (loses k x (subset_closure x_mem) (h, y) (heardOf motion t, z t)
      (within t_mem y_near h_near) (inside t_mem)).2.trans
        (mul_le_mul_of_nonneg_left (apart y h t) K_nonneg)
  · intro k t t_mem y y_near x x_mem
    rw [z_eq] at y_near ⊢
    exact (spreads k x x_mem y (z t) (numbers t_mem y_near)
      ((norm_snd_le _).trans (inside t_mem)))

/-- What the cells of a solution hear has no jump. -/
private theorem continuousOn_heardOf (sound : model.isSound) (covered : model.isCovered)
    (bounded : Bornology.IsBounded model.device.Ω) (inRange : InRange limits reach start)
    (T_nonneg : 0 ≤ T) (solves : model.coupled.IsSolution T start motion) :
    ContinuousOn (heardOf motion) (Icc 0 T) := by
  have finite := model.device.isFiniteMeasure_volume bounded
  obtain ⟨weights, tents⟩ := exists_weights bounded start
  have course := isCourse_isSolution inRange sound tents covered bounded T_nonneg solves
  have senses : ContinuousOn (fun t => ((heardOf motion t, numbersOf (motion.cell t)) :
      Sensed start)) (Icc 0 T) :=
    (MovingColony.IsCourse.continuousOn_sensed_later course T_nonneg).congr
      fun t t_mem => (sensed_eq sound inRange solves tents t_mem).symm
  exact senses.fst

/-- **The runs of a document with signals converge to its solution**, up to the corners of its
device and between two events. Along a solution the cells, the flow that they stir, and the signals
that they make and hear are a `Stirring` and its `Hearing`, whose laws are those of the document. In
a run whose grid is fine, whose steps are short, and whose solves are exact enough, the numbers of
the cells are within `ε` of those of the solution at every step, and so is each signal by amount.
What the cells read of the flow is as near, but for an error that each solve shrinks by the factor
`q`. What the cells make of a reading greater than `R` does not matter, since none is. -/
theorem exists_run_near_signals (sound : model.isSound) (answers : model.answers)
    (covered : model.isCovered) (alike : model.swimsAlike) (clings : model.Clings)
    (faces : model.environment.device.facesOneWay)
    (alone : model.device.reservoirs = .none model.device.port)
    {axis : ℕ → Fin 3} (snug : model.device.IsSnug axis) (lies : model.device.LiesAcross axis)
    (inRange : InRange limits reach start) (T_pos : 0 < T)
    (steady : ∀ n, ContinuousOn (fun t => model.stated n (start.t + t)) (Icc 0 T))
    (solves : model.coupled.IsSolution T start motion)
    (steady_levels : ∀ k n, ContinuousOn
      (fun t => portsOf start k (start.t + t) (numbersOf (motion.cell t)) n) (Icc 0 T))
    {H G α D₁ : ℝ} (H_pos : 0 < H) (α_pos : 0 < α) :
    ∃ (cells : Stirring (Spot start) (Number start → ℝ)
        (start.alive → Fin model.names.signals → ℝ) model.device kernelAt T)
      (hearing : Hearing (σ := ℕ) (κ := Fin model.names.signals) cells),
      ((cells.z = fun t => numbersOf (motion.cell t)) ∧
        (cells.seen = fun t => seenAt (start.t + t) (numbersOf (motion.cell t))) ∧
        cells.stating = model.stating ∧ (cells.P = fun t =>
          ((model.environment.viscosity : ℚ) : ℝ)⁻¹ • model.heldAt (start.t + t)) ∧
        (∀ t ∈ Icc 0 T, ∀ n ∈ model.stating,
          model.device.entering n (cells.u t).fst = model.broughtAt (start.t + t) n) ∧
        cells.rod = rodAt ∧ cells.ζ = dragAt ∧ cells.give = giveAt ∧
        cells.heard = heardOf motion ∧ (cells.f = fun _ y φ h => rateBy (h, y) φ) ∧
        cells.μ = (model.environment.viscosity : ℚ)) ∧
      ((hearing.p = fun k t => motion.c t k) ∧ hearing.level = levelsAlong motion T_pos.le ∧
        hearing.spreads = spreadsAt ∧ hearing.near = nearAt ∧ hearing.releases = releasesAt ∧
        hearing.takes = takesAt ∧ hearing.loses = losesAt) ∧
      ∃ q ≥ 0, q < 1 ∧ ∃ B ≥ 0, ∃ R, ∀ ε > 0, ∃ d₀ > 0, ∀ {g : FluidGrid ℝ} {o : ℝ³}
        {held : ℕ → g.shape.Face → ℝ} {p : ℕ → Spot start → g.FluidSite → ℝ}
        {behind : g.FluidSite → Direction → Behind g.FluidSite ℕ} {d Δt : ℝ} {N : ℕ}
        {fed : ℕ → Spot start → ℝ³} {U : ℕ → g.shape.Face → ℝ} {Q : ℕ → g.shape.Sites → ℝ}
        {Z : ℕ → Number start → ℝ} {hear : ℕ → start.alive → Fin model.names.signals → ℝ}
        {w : ℕ → start.alive → g.FluidSite → ℝ}
        {m lam c : ℕ → Fin model.names.signals → g.FluidSite → ℝ}
        {grid : ℕ → Fin model.names.signals → TransportGrid g.FluidSite}
        {D : ℕ → Fin model.names.signals → g.FluidSite → Direction → ℝ}
        {ℓ : ℕ → Fin model.names.signals → ℕ → ℝ},
          d ≤ d₀ → cells.IsRun axis g o held p H G R d Δt N fed U Q Z hear →
            hearing.IsRun g o behind α D₁ d Δt N U Z hear w m lam c grid D ℓ → ∀ n ≤ N,
              ‖Z n - numbersOf (motion.cell (n * Δt))‖ ≤ ε ∧
                ‖(fun c => g.siteRead (p n c) (U n)) -
                  seenAt (start.t + n * Δt) (numbersOf (motion.cell (n * Δt)))‖ ≤ ε + B * q ^ n ∧
                ∀ k, (∏ a, g.h a) * ∑ i,
                  |c n k i - g.siteMean o (motion.c (n * Δt) k).fst i| ≤ ε := by
  have T_nonneg := T_pos.le
  have bounded := model.isBounded_of_answers answers
  have law : Integrates T (fun t => (numbersOf (motion.cell t) : Number start → ℝ)) fun t =>
      changeAt (start.t + t) ((heardOf motion t, numbersOf (motion.cell t)) : Sensed start) :=
    integrates_pi.mpr fun j => numbers_isSolution solves inRange.unpressed T_nonneg
      (ρ := heardOf motion) (fun _ _ _ _ => rfl)
        (fun t t_mem _ k => read_nonneg (solves.c_nonneg k t t_mem) _) j
  obtain ⟨cells, z_eq, u_eq, stating_eq, P_eq, seen_eq, rod_eq, -, ζ_eq, give_eq,
    heard_eq, f_eq, μ_eq⟩ := exists_stirring (flowOf_eq alike) sound answers clings
      inRange T_nonneg steady
      (continuousOn_heardOf sound covered bounded inRange T_nonneg solves) law
  obtain ⟨hearing, p_eq, others⟩ := exists_hearing sound answers covered (flowOf_eq alike) alone
    inRange T_nonneg solves steady_levels cells z_eq u_eq heard_eq
  obtain ⟨q, q_nonneg, q_lt, B, B_nonneg, R, near⟩ := hearing.converges snug
    (isTight_device (opensApart_of_isSound sound) faces) alone
      (fun _ => nonempty_solutes (opensApart_of_isSound sound) _) bounded finite_ports
        model.isCompact_port (fun _ _ => disjoint_ports sound) lies T_pos (G := G) (D₁ := D₁)
          H_pos α_pos
  refine ⟨cells, hearing, ⟨z_eq, seen_eq, stating_eq, P_eq, u_eq ▸ fun t _ n n_mem =>
    intake_flowOf_of_statesSpeed (opensApart_of_isSound sound) (hasWays_of_isCovered covered) _
      n_mem _, rod_eq, ζ_eq, give_eq, heard_eq, f_eq, μ_eq⟩, ⟨p_eq, others⟩, q, q_nonneg, q_lt,
    B, B_nonneg, R, fun ε ε_pos => ?_⟩
  obtain ⟨d₀, d₀_pos, close⟩ := near ε ε_pos
  refine ⟨d₀, d₀_pos, fun d_le run hears n n_le => ?_⟩
  have all := close d_le run hears n n_le
  rw [z_eq, seen_eq, p_eq] at all
  exact all

end MicroSimulator.Model
