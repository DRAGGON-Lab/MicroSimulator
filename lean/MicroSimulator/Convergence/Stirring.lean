module

public import MicroSimulator.Convergence.Answers /- rateBy, giveAt -/
public import MicroSimulator.Convergence.Grip /- grip -/
public import MicroSimulator.Convergence.Spots /- exists_weightAt_le -/
public import MicroSimulator.Coupling.Colony.StirredFlow /- Stirring.converges -/
public import MicroSimulator.Flow.Shallow.WeakFlow /- IsShallowFlow.of_balance -/
public import MicroSimulator.Flow.Stokes.WeakFlow /- IsWeakFlow.of_balance -/
public import MicroSimulator.WellPosedness.Equations.AnsweringPorts /- flowOf_eq -/
public import MicroSimulator.WellPosedness.Equations.Courses /- numbers_isSolution -/

/-!
# A document whose cells stir the flow

A colony that drags on the fluid is a state that follows a flow which answers it. The engine solves
the flow on a grid, reads it at the spots of the cells, and steps the cells by what they read. The
theorem that such runs converge, `Stirring.converges`, asks much of the cells: that their weights,
their drags, and their rates follow their numbers, and that they give back no more of a difference
than they read. The cells of a document do all of this, `Model.exists_stirring`, along every course
of their numbers and of what they hear and whatever the ports state, as long as it does not jump. A
flow that does not answer the cells is the case in which they have no drag. They read it and it
carries them, and the ports alone drive it.

The fluid may cling to the walls or slip along them between a floor and a ceiling, `Model.grip`. A
port that holds a pressure does so in a run too, and one that states a speed brings in that speed
times its open area, at whatever pressure this takes.
-/

@[expose] public section

open MeasureTheory Set
open scoped RealInnerProductSpace

namespace MicroSimulator.Model

open Document

variable {model : Model} {start : model.State}

/-- **What a colony reads at its spots** of the flow among its cells, between ports that
state `P`. -/
noncomputable def seenAt (P : model.Settings) (s : Sensed start) (c : Spot start) : ℝ³ :=
  (kernelAt c).read (rodAt c s.2) (fluidMotionOf s P).1.fst

/-- **The pressure that a port holds** where the ports state `P`, and zero where it states a
speed. -/
noncomputable def heldAt (P : model.Settings) (n : ℕ) : ℝ :=
  if n ∈ model.stating then 0 else model.forPort P n

/-- **What a port brings in** where it states a speed: that speed times its open area. -/
noncomputable def broughtAt (P : model.Settings) (n : ℕ) : ℝ :=
  model.forPort P n * model.device.portArea n

/-- **What the ports push** that hold a pressure: the slope of a concentration that stands at their
pressures. -/
private theorem snd_pushes_eq (P : model.Settings) :
    (model.pushes P).2 = -(∑ n ∈ model.numbers, heldAt P n • model.device.mark n).snd := by
  rw [pushes_eq, Prod.snd_sum, Device.snd_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun n _ => ?_
  by_cases n_mem : n ∈ model.stating <;> simp [pushOne, heldAt, n_mem]

/-- **What the flow balances**: the ports against the gap and against bodies in it, which are the
cells where the flow answers them. Where it does not there are none. -/
private theorem exists_bodies (P : model.Settings) (s : Sensed start)
    (same : ∀ (c : Spot start), ∀ x ∈ model.device.Ω,
      (kernelAt c).w (rodAt c s.2) x = weightAt c s.2 x) :
    ∃ (ι : Type) (_ : Fintype ι) (body : ι → Body) (W : ι → ℝ),
      (∀ k x, model.dragKernel.w (body k).rod x ≤ W k) ∧
      (∀ Φ ∈ model.freeMotions, ⟪model.resistance.op
          (fluidMotionOf s P).1, Φ⟫ =
        ⟪(model.pushes P).2, Φ.fst⟫ - ∑ k, ((body k).ζ *
          (∫ x in model.device.Ω, model.dragKernel.w (body k).rod x *
            ⟪(fluidMotionOf s P).1.fst x, Φ.fst x⟫) -
              ⟪(body k).F, model.dragKernel.read (body k).rod Φ.fst⟫)) ∧
      (∀ x ∈ model.device.Ω,
        ∑ c, dragAt c s.2 * weightAt c s.2 x / (model.environment.viscosity : ℚ) =
        ((model.environment.viscosity : ℚ) : ℝ)⁻¹ *
          ∑ k, (body k).ζ * model.dragKernel.w (body k).rod x) ∧
      ∀ x ∈ model.device.Ω,
        ∑ c, (dragAt c s.2 * weightAt c s.2 x / (model.environment.viscosity : ℚ)) •
          giveAt c s.2 (seenAt P s) s.1 = ((model.environment.viscosity : ℚ) : ℝ)⁻¹ •
            ∑ k, model.dragKernel.w (body k).rod x • (body k).F := by
  by_cases answers : model.answers
  swap
  · have motion_eq : fluidMotionOf s P =
        model.resistance.driven model.stating (model.pushes P) :=
      dite_eq_right answers
    refine ⟨Empty, inferInstance, nofun, nofun, nofun, fun Φ Φ_mem => ?_, fun x _ => ?_,
      fun x _ => ?_⟩
    · rw [motion_eq, Finset.univ_eq_empty, Finset.sum_empty, sub_zero, ← Device.inner_bare]
      exact (model.resistance.resisted_driven (model.pushes P)).balance Φ Φ_mem
    · simp [dragAt_of_alone answers]
    · simp [dragAt_of_alone answers]
  have := isFiniteMeasure_of_answers answers
  let body (i : start.alive) : Body :=
    ⟨(cellOf s.2 i).pressed, dragOf s.2 i, dragOf s.2 i • giveAt (.inl i) s.2 (seenAt P s) s.1⟩
  have solves := (resisted_among_iff (body := body) (fun i => dragKernel_le answers _)
    (standingOf answers s.2) (returnOf s) (fun _ => rfl) (fun _ => rfl) (fun i => by
      change dragOf s.2 i • giveAt (.inl i) s.2 (seenAt P s) s.1 = dragOf s.2 i • _ - _
      simp only [giveAt, answers, ite_true]
      change dragOf s.2 i • (_ - (1 / dragOf s.2 i) • _) = dragOf s.2 i • _ - _
      rw [smul_sub, smul_smul, mul_one_div_cancel (dragOf_pos s.2 i).ne', one_smul]
      rfl)).mpr (resisted_fluidMotionOf answers s P)
  refine ⟨start.alive, inferInstance, body, _, fun i => dragKernel_le answers _, solves.2,
    fun x x_mem => ?_, fun x x_mem => ?_⟩
  · simp only [Fintype.sum_sum_type, dragAt, answers, ite_true, zero_mul, zero_div,
      Finset.sum_const_zero, add_zero, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← same _ x x_mem]
    exact div_eq_inv_mul _ _
  · simp only [Fintype.sum_sum_type, dragAt, answers, ite_true, zero_mul, zero_div, zero_smul,
      Finset.sum_const_zero, add_zero, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← same _ x x_mem, smul_smul, smul_smul]
    refine congrArg (· • _) ?_
    change dragOf s.2 i * model.dragKernel.w (cellOf s.2 i).pressed x / _ = _
    ring

/-- **The flow among the cells is one of the kind that the document states**, by the drag of the
cells and the velocities that they give. -/
private theorem isFlow (sound : model.isSound) (bounded : Bornology.IsBounded model.device.Ω)
    (P : model.Settings) (s : Sensed start) (same : ∀ (c : Spot start), ∀ x ∈ model.device.Ω,
      (kernelAt c).w (rodAt c s.2) x = weightAt c s.2 x) :
    model.grip.IsFlow model.device model.stating
      (((model.environment.viscosity : ℚ) : ℝ)⁻¹ • heldAt P)
      (fun x => ∑ c, dragAt c s.2 * weightAt c s.2 x / (model.environment.viscosity : ℚ))
      (fun x => ∑ c, (dragAt c s.2 * weightAt c s.2 x / (model.environment.viscosity : ℚ)) •
        giveAt c s.2 (seenAt P s) s.1) (fluidMotionOf s P).1 := by
  have := model.device.isFiniteMeasure_volume bounded
  have opens := opensApart_of_isSound sound
  obtain ⟨ι, _, body, W, le, solves, drag, force⟩ := exists_bodies P s same
  set U := fluidMotionOf s P
  obtain ⟨ψ, stands⟩ := exists_isTestSolute opens (heldAt P)
  have untied : model.device.untied.IsTestSolute (heldAt P) ψ :=
    ⟨stands.smooth, stands.compact, stands.at_port⟩
  have level := Device.sum_mark_mem model.port_eq_empty
    (fun _ => nonempty_solutes_untied opens _) (heldAt P)
  by_cases clings : model.Clings
  · rw [grip, ite_eq_left clings]
    refine Device.IsWeakFlow.of_balance (viscosity_pos model) clings.2.choose_spec.choose_spec
      untied level le ((free_resistance clings).le U.2) (fun Φ Φ_mem free => ?_) drag force
    rw [Device.Resistance.inner_viscous, ← inner_resistance clings, ← snd_pushes_eq]
    exact solves Φ ((model.resistance.mem_holding_iff
      ⟨Φ, (free_resistance clings).ge Φ_mem⟩).mpr free)
  · rw [grip, ite_eq_right clings]
    have shallow : model.resistance = .byPlace _
        (model.environment.device.measurable_resistance model.environment.viscosity)
        (model.environment.device.resistance_mem model.environment.viscosity) :=
      dite_eq_right clings
    have flow := Device.IsShallowFlow.of_balance (T := model.stating)
      (model.environment.device.measurable_resistance model.environment.viscosity)
      (model.environment.device.resistance_mem model.environment.viscosity)
      untied level le (U := U.1) (shallow ▸ U.2) (fun Φ Φ_mem free => by
        rw [← snd_pushes_eq]
        rw [← shallow] at Φ_mem ⊢
        exact solves Φ ((model.resistance.mem_holding_iff ⟨Φ, Φ_mem⟩).mpr free))
      (fun x _ => rfl) fun x _ => rfl
    refine flow.scale _ (fun x x_mem => ?_) force
    beta_reduce
    rw [drag x x_mem, mul_add]
    have := (viscosity_pos model).ne'
    field_simp

/-- What the flow among the cells is like varies continuously along a course of their numbers. -/
private theorem continuousOn_motion (sound : model.isSound)
    {limits : model.Limits} {reach : ℝ} (inRange : InRange limits reach start) {T : ℝ}
    {P : ℝ → model.Settings} (steady : ContinuousOn P (Icc 0 T))
    {s : ℝ → Sensed start} (continuous : ContinuousOn s (Icc 0 T)) :
    ContinuousOn (fun t => (fluidMotionOf (s t) (P t)).1) (Icc 0 T) := by
  have motions : Continuous fun p : model.Settings × Sensed start => (fluidMotionOf p.2 p.1).1 :=
    (LocallyLipschitz.at_self (limits := limits) (reach := reach)
      (locallyLipschitz_fluidMotionOf sound) inRange).continuous
  exact (motions.comp_continuousOn (steady.prodMk continuous)).congr fun _ _ => rfl

/-- So do the rates of the cells in it. -/
private theorem continuousOn_changeAt (sound : model.isSound)
    (bounded : Bornology.IsBounded model.device.Ω)
    {limits : model.Limits} {reach : ℝ} (inRange : InRange limits reach start) {T : ℝ}
    {P : ℝ → model.Settings} (steady : ContinuousOn P (Icc 0 T))
    {s : ℝ → Sensed start} (continuous : ContinuousOn s (Icc 0 T)) :
    ContinuousOn (fun t => changeAt (P t) (s t)) (Icc 0 T) := by
  have rates : Continuous fun p : model.Settings × Sensed start =>
      changeOf (fun i => model.felt (flowOf p.2 p.1).1 (cellOf p.2.2 i).pressed) p.2 :=
    (LocallyLipschitz.at_self (limits := limits) (reach := reach)
      (locallyLipschitz_changeOf_along sound (locallyLipschitz_felt sound bounded))
        inRange).continuous
  exact (rates.comp_continuousOn (steady.prodMk continuous)).congr fun _ _ => rfl

/-- One constant bounds how fast what the cells give and their rates follow what they sense, for
numbers and signals of a size of at most `R`, and what they read. -/
private theorem exists_answers_follow (sound : model.isSound)
    {limits : model.Limits} {reach : ℝ} (inRange : InRange limits reach start) (R : ℝ) :
    ∃ F ≥ 0, (∀ c (s s' : Sensed start), ‖s‖ ≤ R → ‖s'‖ ≤ R → ∀ φ φ', ‖φ'‖ ≤ R →
      ‖giveAt c s.2 φ s.1 - giveAt c s'.2 φ' s'.1‖ ≤ F * (‖s - s'‖ + ‖φ - φ'‖)) ∧
      ∀ s s' : Sensed start, ‖s‖ ≤ R → ‖s'‖ ≤ R → ∀ φ φ', ‖φ'‖ ≤ R →
        ‖rateBy s φ - rateBy s' φ'‖ ≤ F * (‖s - s'‖ + ‖φ - φ'‖) := by
  choose G G_nonneg gives using fun c : Spot start =>
    LocallyLipschitz.exists_le_of_linear (f := fun (s : Sensed start) φ => giveAt c s.2 φ s.1)
      (locallyLipschitz_giveAt sound inRange c) (fun s => giveAt_smul_sub c s.2 s.1) R
  obtain ⟨F, F_nonneg, rates⟩ :=
    (locallyLipschitz_rateBy sound inRange).exists_le_of_linear rateBy_smul_sub R
  have G_sum : 0 ≤ ∑ c, G c := Finset.sum_nonneg fun c _ => G_nonneg c
  refine ⟨∑ c, G c + F, by positivity, fun c s s' s_le s'_le φ φ' φ'_le => ?_,
    fun s s' s_le s'_le φ φ' φ'_le => ?_⟩
  · refine (gives c s s' s_le s'_le φ φ' φ'_le).trans
      (mul_le_mul_of_nonneg_right ?_ (by positivity))
    linarith [Finset.single_le_sum (fun c _ => G_nonneg c) (Finset.mem_univ c)]
  · exact (rates s s' s_le s'_le φ φ' φ'_le).trans
      (mul_le_mul_of_nonneg_right (by linarith) (by positivity))

/-- **The cells of a document stir its flow** as `Stirring` asks, along every course of their
numbers that obeys the laws of the document, by what they hear and between ports that state `P`. -/
theorem exists_stirring (sound : model.isSound)
    (bounded : Bornology.IsBounded model.device.Ω)
    {limits : model.Limits} {reach : ℝ} (inRange : InRange limits reach start) {T : ℝ}
    (T_nonneg : 0 ≤ T)
    {P : ℝ → model.Settings} (steady : ContinuousOn P (Icc 0 T))
    {h : ℝ → start.alive → Fin model.names.signals → ℝ} (hears : ContinuousOn h (Icc 0 T))
    {z : ℝ → Number start → ℝ}
    (law : Integrates T z fun t => changeAt (P t) ((h t, z t) : Sensed start)) :
    ∃ cells : Stirring (Spot start) (Number start → ℝ)
        (start.alive → Fin model.names.signals → ℝ) model.device kernelAt T,
      cells.z = z ∧ cells.grip = model.grip ∧ (cells.u = fun t =>
        (fluidMotionOf ((h t, z t) : Sensed start) (P t)).1) ∧
      cells.stating = model.stating ∧ (cells.P = fun t =>
        ((model.environment.viscosity : ℚ) : ℝ)⁻¹ • heldAt (P t)) ∧
      (cells.seen = fun t => seenAt (P t) (h t, z t)) ∧ cells.rod = rodAt ∧
      cells.weight = weightAt ∧ cells.ζ = dragAt ∧ cells.give = giveAt ∧
      cells.heard = h ∧ (cells.f = fun _ y φ h => rateBy (h, y) φ) ∧
      cells.μ = (model.environment.viscosity : ℚ) := by
  have finite := model.device.isFiniteMeasure_volume bounded
  have continuous := law.continuousOn T_nonneg
  have moves := continuousOn_motion sound inRange steady (hears.prodMk continuous)
  have held (n : ℕ) : ContinuousOn (fun t => heldAt (P t) n) (Icc 0 T) := by
    by_cases n_mem : n ∈ model.stating
    · simpa only [heldAt, n_mem, ite_true] using continuousOn_const
    · simp only [heldAt, n_mem, ite_false, forPort]
      split_ifs with here
      · exact continuousOn_pi.mp steady ⟨n, here⟩
      · exact continuousOn_const
  obtain ⟨W, W_nonneg, weights⟩ := exists_weightAt_le (start := start) bounded
  -- the course and what is read along it have a bound
  obtain ⟨A, z_le⟩ := isCompact_Icc.exists_bound_of_continuousOn continuous
  obtain ⟨B, u_le⟩ := isCompact_Icc.exists_bound_of_continuousOn moves
  obtain ⟨C, h_le⟩ := isCompact_Icc.exists_bound_of_continuousOn hears
  let S : ℝ := W * √(model.device.volume.real univ)
  let R : ℝ := max (max (A + 1) (C + 1)) (S * |B|)
  have near {t : ℝ} (t_mem : t ∈ Icc 0 T) {y : Number start → ℝ} (y_near : ‖y - z t‖ ≤ 1) :
      ‖y‖ ≤ R := by
    have := norm_le_norm_add_norm_sub' y (z t)
    exact (by linarith [z_le t t_mem] : ‖y‖ ≤ A + 1).trans
      ((le_max_left _ _).trans (le_max_left _ _))
  have hearing {t : ℝ} (t_mem : t ∈ Icc 0 T) {h' : start.alive → Fin model.names.signals → ℝ}
      (near : ‖h' - h t‖ ≤ 1) : ‖h'‖ ≤ R := by
    have := norm_le_norm_add_norm_sub' h' (h t)
    exact (by linarith [h_le t t_mem] : ‖h'‖ ≤ C + 1).trans
      ((le_max_right _ _).trans (le_max_left _ _))
  have apart (y : Number start → ℝ) (h' : start.alive → Fin model.names.signals → ℝ) (t : ℝ) :
      ‖((h', y) : Sensed start) - (h t, z t)‖ ≤ ‖y - z t‖ + ‖h' - h t‖ :=
    max_le (le_add_of_nonneg_left (norm_nonneg _)) (le_add_of_nonneg_right (norm_nonneg _))
  have here {t : ℝ} (t_mem : t ∈ Icc 0 T) : ‖z t‖ ≤ R := near t_mem (by simp)
  have seen_le {t : ℝ} (t_mem : t ∈ Icc 0 T) : ‖seenAt (P t) (h t, z t)‖ ≤ R := by
    refine (pi_norm_le_iff_of_nonneg ((by positivity : 0 ≤ S * |B|).trans (le_max_right _ _))).mpr
      fun c => ?_
    have weight (x : ℝ³) : (kernelAt c).w (rodAt c (z t)) x ≤ W := by
      by_cases x_mem : x ∈ model.device.Ω
      · obtain ⟨same, le, -⟩ := weights c (z t)
        rw [same x x_mem]
        exact (le_abs_self _).trans (le x (subset_closure x_mem))
      · rw [(kernelAt c).supported _ x x_mem]
        exact W_nonneg
    have flow_le : ‖(fluidMotionOf ((h t, z t) : Sensed start)
        (P t)).1.fst‖ ≤ |B| :=
      (WithLp.norm_fst_le _ _).trans ((u_le t t_mem).trans (le_abs_self B))
    exact ((Kernel.norm_read_le _ weight _).trans
      (mul_le_mul_of_nonneg_left flow_le (by positivity))).trans (le_max_right _ _)
  -- everything follows the numbers there
  obtain ⟨least, least_pos, least_le⟩ := exists_le_dragAt inRange R
  choose K K_nonneg drags using fun c : Spot start =>
    IsLipschitzWithin.of_locallyLipschitz (R := R) (locallyLipschitz_dragAt inRange c)
  obtain ⟨F, F_nonneg, gives, rates⟩ := exists_answers_follow sound inRange R
  have K_le (i) : K i ≤ ∑ i, K i :=
    Finset.single_le_sum (fun i _ => K_nonneg i) (Finset.mem_univ i)
  have K_sum : 0 ≤ ∑ i, K i := Finset.sum_nonneg fun i _ => K_nonneg i
  refine ⟨{
    z := z
    u := fun t => (fluidMotionOf ((h t, z t) : Sensed start) (P t)).1
    grip := model.grip
    stating := model.stating
    P := fun t => ((model.environment.viscosity : ℚ) : ℝ)⁻¹ • heldAt (P t)
    seen := fun t => seenAt (P t) (h t, z t)
    heard := h
    rod := rodAt
    weight := weightAt
    ζ := dragAt
    give := giveAt
    f := fun _ y φ h => rateBy (h, y) φ
    μ := (model.environment.viscosity : ℚ)
    r := 1
    L := W + ∑ i, K i + F
    W := W
    least := least
    μ_pos := viscosity_pos model
    r_pos := one_pos
    L_nonneg := by positivity
    W_nonneg := W_nonneg
    least_pos := least_pos
    seen_eq := fun _ _ _ => rfl
    law := law
    continuous_rate :=
      continuousOn_changeAt sound bounded inRange steady (hears.prodMk continuous)
    continuous_heard := hears
    continuous_u := moves
    continuous_P := fun n => continuousOn_const.mul (held n)
    flow := fun t _ => isFlow sound bounded (P t) (h t, z t) fun c => (weights c (z t)).1
    weight_eq := fun _ _ y _ c => (weights c y).1
    weight_le := fun _ _ y _ c => (weights c y).2.1
    weight_steady := fun _ _ y _ c x _ x' _ => ((weights c y).2.2.1 x x').trans
      (mul_le_mul_of_nonneg_right (by linarith) dist_nonneg)
    weight_follows := fun t _ y _ c x x_mem => ((weights c y).2.2.2 (z t) x x_mem).trans
      (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
    ζ_ge := fun c => ?_
    ζ_follows := fun t t_mem y y_near c => ?_
    give_follows := fun t t_mem y y_near φ h' h_near c => ?_
    give_contracts := fun _ _ y _ φ φ' h => sum_giveAt_sub_le y φ φ' h
    f_follows := fun t t_mem y y_near φ h' h_near => ?_ },
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact (least_le c).imp_right fun le t t_mem y y_near => le y (near t_mem y_near)
  · exact (drags c y (z t) (near t_mem y_near) (here t_mem)).trans
      (mul_le_mul_of_nonneg_right (by linarith [K_le c]) (norm_nonneg _))
  · refine (gives c (h', y) (h t, z t) (max_le (hearing t_mem h_near) (near t_mem y_near))
      (max_le (hearing t_mem (by simp)) (here t_mem)) φ _ (seen_le t_mem)).trans
        (mul_le_mul (by linarith) ?_ (by positivity) (by positivity))
    linarith [apart y h' t]
  · refine (rates (h', y) (h t, z t) (max_le (hearing t_mem h_near) (near t_mem y_near))
      (max_le (hearing t_mem (by simp)) (here t_mem)) φ _ (seen_le t_mem)).trans
        (mul_le_mul (by linarith) ?_ (by positivity) (by positivity))
    linarith [apart y h' t]

/-! ### The ports of a document -/

/-- Only finitely many ports open. -/
theorem finite_ports : {n | (model.device.port n).Nonempty}.Finite :=
  model.numbers.finite_toSet.subset fun n some => by
    by_contra n_notMem
    exact some.ne_empty (model.port_eq_empty n n_notMem)

/-- No two of them meet. -/
theorem disjoint_ports (sound : model.isSound) {n m : ℕ} (ne : n ≠ m) :
    Disjoint (model.device.port n) (model.device.port m) := by
  obtain ⟨φ, test⟩ := exists_isTestSolute (opensApart_of_isSound sound) fun n => (n : ℝ)
  obtain ⟨_, near⟩ := test.at_port
  refine disjoint_left.mpr fun x x_mem x_mem' => ne (Nat.cast_injective (R := ℝ) ?_)
  exact ((near n).self_of_nhdsSet x x_mem).symm.trans ((near m).self_of_nhdsSet x x_mem')

end MicroSimulator.Model
