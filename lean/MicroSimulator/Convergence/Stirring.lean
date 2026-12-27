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
than they read. The cells of a document do all of this, `Model.exists_stirring`, so the runs of a
document converge to its solution, `Model.exists_run_near`. A flow that does not answer the cells is
the case in which they have no drag. They read it and it carries them, and the ports alone drive it.

This is said of a document that has no signals. Its fluid may cling to the walls or slip along them
between a floor and a ceiling, `Model.grip`. A port that
holds a pressure does so in a run too, and one that states a speed brings in that speed times its
open area, at whatever pressure this takes. The time is that between two events, in which what the
ports state has no jump.
-/

@[expose] public section

open MeasureTheory Set
open scoped RealInnerProductSpace

namespace MicroSimulator.Model

open Document

variable {model : Model} {start : model.State}

/-- **What a colony reads at its spots** of the flow among its cells, at the time `t`. -/
noncomputable def seenAt (t : ℝ) (z : Number start → ℝ) (c : Spot start) : ℝ³ :=
  (kernelAt c).read (rodAt c z) (fluidMotionOf ((0, z) : Sensed start) (model.settings t)).1.fst

/-- **The flow does not follow what the cells hear**, but only their numbers. It would if their
swimming followed a signal, since the swimmers push the fluid. -/
def IsDeaf (start : model.State) : Prop :=
  ∀ (s : Sensed start) (P : model.Settings), flowOf s P = flowOf ((0, s.2) : Sensed start) P

/-- It does not where the cells swim alike, whatever they hear, nor where it answers no cell. -/
theorem isDeaf (alike : model.answers → model.swimsAlike) : IsDeaf start := fun s P => by
  by_cases answers : model.answers
  · exact flowOf_eq (alike answers) s P
  · unfold flowOf fluidMotionOf
    rw [dite_eq_right answers, dite_eq_right answers]

/-- **The rates of the cells are those of what they read at their spots**, where the flow does not
follow what they hear. -/
theorem rateBy_seenAt (deaf : IsDeaf start) (t : ℝ) (s : Sensed start) :
    rateBy s (seenAt t s.2) = changeAt t s := by
  have flows := deaf s (model.settings t)
  unfold changeAt feltOf
  rw [flows]
  rfl

variable (model) in
/-- **The pressure that a port holds** at the time `t`, and zero where it states a speed. -/
noncomputable def heldAt (t : ℝ) (n : ℕ) : ℝ := if n ∈ model.stating then 0 else model.stated n t

variable (model) in
/-- **What a port brings in** where it states a speed: that speed times its open area. -/
noncomputable def broughtAt (t : ℝ) (n : ℕ) : ℝ := model.stated n t * model.device.portArea n

/-- **What the ports push** that hold a pressure: the slope of a concentration that stands at their
pressures. -/
private theorem pushes_eq (t : ℝ) : (model.pushes (model.settings t)).2 =
    -(∑ n ∈ model.numbers, model.heldAt t n • model.device.mark n).snd := by
  rw [show model.pushes (model.settings t) = model.push t from rfl, push_eq, Prod.snd_sum,
    Device.snd_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun n _ => ?_
  by_cases n_mem : n ∈ model.stating <;> simp [pushOne, heldAt, n_mem]

/-- **What the flow balances**: the ports against the gap and against bodies in it, which are the
cells where the flow answers them. Where it does not there are none. -/
private theorem exists_bodies (t : ℝ) (z : Number start → ℝ)
    (same : ∀ (c : Spot start), ∀ x ∈ model.device.Ω,
      (kernelAt c).w (rodAt c z) x = weightAt c z x) :
    ∃ (ι : Type) (_ : Fintype ι) (body : ι → Body) (W : ι → ℝ),
      (∀ k x, model.dragKernel.w (body k).rod x ≤ W k) ∧
      (∀ Φ ∈ model.freeMotions, ⟪model.resistance.op
          (fluidMotionOf ((0, z) : Sensed start) (model.settings t)).1, Φ⟫ =
        ⟪(model.pushes (model.settings t)).2, Φ.fst⟫ - ∑ k, ((body k).ζ *
          (∫ x in model.device.Ω, model.dragKernel.w (body k).rod x *
            ⟪(fluidMotionOf ((0, z) : Sensed start) (model.settings t)).1.fst x, Φ.fst x⟫) -
              ⟪(body k).F, model.dragKernel.read (body k).rod Φ.fst⟫)) ∧
      (∀ x ∈ model.device.Ω, ∑ c, dragAt c z * weightAt c z x / (model.environment.viscosity : ℚ) =
        ((model.environment.viscosity : ℚ) : ℝ)⁻¹ *
          ∑ k, (body k).ζ * model.dragKernel.w (body k).rod x) ∧
      ∀ x ∈ model.device.Ω,
        ∑ c, (dragAt c z * weightAt c z x / (model.environment.viscosity : ℚ)) •
          giveAt c z (seenAt t z) = ((model.environment.viscosity : ℚ) : ℝ)⁻¹ •
            ∑ k, model.dragKernel.w (body k).rod x • (body k).F := by
  set s : Sensed start := (0, z)
  by_cases answers : model.answers
  swap
  · have motion_eq : fluidMotionOf s (model.settings t) =
        model.resistance.driven model.stating (model.pushes (model.settings t)) :=
      dite_eq_right answers
    refine ⟨Empty, inferInstance, nofun, nofun, nofun, fun Φ Φ_mem => ?_, fun x _ => ?_,
      fun x _ => ?_⟩
    · rw [motion_eq, Finset.univ_eq_empty, Finset.sum_empty, sub_zero, ← Device.inner_bare]
      exact (model.resistance.resisted_driven (model.pushes (model.settings t))).balance Φ Φ_mem
    · simp [dragAt_of_alone answers]
    · simp [dragAt_of_alone answers]
  have := isFiniteMeasure_of_answers answers
  let body (i : start.alive) : Body :=
    ⟨(cellOf z i).pressed, dragOf z i, dragOf z i • giveAt (.inl i) z (seenAt t z)⟩
  have solves := (resisted_among_iff (body := body) (fun i => dragKernel_le answers _)
    (standingOf answers z) (returnOf s) (fun _ => rfl) (fun _ => rfl) (fun i => by
      change dragOf z i • giveAt (.inl i) z (seenAt t z) = dragOf z i • _ - _
      simp only [giveAt, answers, ite_true]
      change dragOf z i • (_ - (1 / dragOf z i) • _) = dragOf z i • _ - _
      rw [smul_sub, smul_smul, mul_one_div_cancel (dragOf_pos z i).ne', one_smul]
      rfl)).mpr (resisted_fluidMotionOf answers s (model.settings t))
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
    change dragOf z i * model.dragKernel.w (cellOf z i).pressed x / _ = _
    ring

/-- **The flow among the cells is one of the kind that the document states**, by the drag of the
cells and the velocities that they give. -/
private theorem isFlow (sound : model.isSound) (bounded : Bornology.IsBounded model.device.Ω)
    (t : ℝ) (z : Number start → ℝ) (same : ∀ (c : Spot start), ∀ x ∈ model.device.Ω,
      (kernelAt c).w (rodAt c z) x = weightAt c z x) :
    model.grip.IsFlow model.device model.stating
      (((model.environment.viscosity : ℚ) : ℝ)⁻¹ • model.heldAt t)
      (fun x => ∑ c, dragAt c z * weightAt c z x / (model.environment.viscosity : ℚ))
      (fun x => ∑ c, (dragAt c z * weightAt c z x / (model.environment.viscosity : ℚ)) •
        giveAt c z (seenAt t z)) (fluidMotionOf ((0, z) : Sensed start) (model.settings t)).1 := by
  have := model.device.isFiniteMeasure_volume bounded
  have opens := opensApart_of_isSound sound
  obtain ⟨ι, _, body, W, le, solves, drag, force⟩ := exists_bodies t z same
  set U := fluidMotionOf ((0, z) : Sensed start) (model.settings t)
  obtain ⟨ψ, stands⟩ := exists_isTestSolute opens (model.heldAt t)
  have untied : model.device.untied.IsTestSolute (model.heldAt t) ψ :=
    ⟨stands.smooth, stands.compact, stands.at_port⟩
  have level := Device.sum_mark_mem model.port_eq_empty
    (fun _ => nonempty_solutes_untied opens _) (model.heldAt t)
  by_cases clings : model.Clings
  · rw [grip, ite_eq_left clings]
    refine Device.IsWeakFlow.of_balance (viscosity_pos model) clings.2.choose_spec.choose_spec
      untied level le ((free_resistance clings).le U.2) (fun Φ Φ_mem free => ?_) drag force
    rw [Device.Resistance.inner_viscous, ← inner_resistance clings, ← pushes_eq]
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
        rw [← pushes_eq]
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
    (steady : ∀ n, ContinuousOn (fun t => model.stated n (start.t + t)) (Icc 0 T))
    {z : ℝ → Number start → ℝ} (continuous : ContinuousOn z (Icc 0 T)) :
    ContinuousOn (fun t => (fluidMotionOf ((0, z t) : Sensed start)
      (model.settings (start.t + t))).1) (Icc 0 T) := by
  have motions : Continuous fun p : model.Settings × Sensed start => (fluidMotionOf p.2 p.1).1 :=
    (LocallyLipschitz.at_self (limits := limits) (reach := reach)
      (locallyLipschitz_fluidMotionOf sound) inRange).continuous
  have settings : ContinuousOn (fun t => model.settings (start.t + t)) (Icc 0 T) :=
    continuousOn_pi.mpr fun n => steady n
  have along : ContinuousOn (fun t => (model.settings (start.t + t), ((0, z t) : Sensed start)))
      (Icc 0 T) := settings.prodMk (continuousOn_const.prodMk continuous)
  exact (motions.comp_continuousOn along).congr fun _ _ => rfl

/-- So do the rates of the cells in it. -/
private theorem continuousOn_changeAt (sound : model.isSound)
    (bounded : Bornology.IsBounded model.device.Ω)
    {limits : model.Limits} {reach : ℝ} (inRange : InRange limits reach start) {T : ℝ}
    (steady : ∀ n, ContinuousOn (fun t => model.stated n (start.t + t)) (Icc 0 T))
    {s : ℝ → Sensed start} (continuous : ContinuousOn s (Icc 0 T)) :
    ContinuousOn (fun t => changeAt (start.t + t) (s t)) (Icc 0 T) := by
  have rates : Continuous fun p : model.Settings × Sensed start =>
      changeOf (fun i => model.felt (flowOf p.2 p.1).1 (cellOf p.2.2 i).pressed) p.2 :=
    (LocallyLipschitz.at_self (limits := limits) (reach := reach)
      (locallyLipschitz_changeOf_along sound (locallyLipschitz_felt sound bounded))
        inRange).continuous
  have settings : ContinuousOn (fun t => model.settings (start.t + t)) (Icc 0 T) :=
    continuousOn_pi.mpr fun n => steady n
  have along : ContinuousOn (fun t => (model.settings (start.t + t), s t)) (Icc 0 T) :=
    settings.prodMk continuous
  exact (rates.comp_continuousOn along).congr fun _ _ => rfl

/-- **The cells of a document stir its flow** as `Stirring` asks, along every course of their
numbers that obeys the laws of the document, by what they hear. -/
theorem exists_stirring (deaf : IsDeaf start) (sound : model.isSound)
    (bounded : Bornology.IsBounded model.device.Ω)
    {limits : model.Limits} {reach : ℝ} (inRange : InRange limits reach start) {T : ℝ}
    (T_nonneg : 0 ≤ T)
    (steady : ∀ n, ContinuousOn (fun t => model.stated n (start.t + t)) (Icc 0 T))
    {h : ℝ → start.alive → Fin model.names.signals → ℝ} (hears : ContinuousOn h (Icc 0 T))
    {z : ℝ → Number start → ℝ}
    (law : Integrates T z fun t => changeAt (start.t + t) ((h t, z t) : Sensed start)) :
    ∃ cells : Stirring (Spot start) (Number start → ℝ)
        (start.alive → Fin model.names.signals → ℝ) model.device kernelAt T,
      cells.z = z ∧ cells.grip = model.grip ∧ (cells.u = fun t =>
        (fluidMotionOf ((0, z t) : Sensed start) (model.settings (start.t + t))).1) ∧
      cells.stating = model.stating ∧ (cells.P = fun t =>
        ((model.environment.viscosity : ℚ) : ℝ)⁻¹ • model.heldAt (start.t + t)) ∧
      (cells.seen = fun t => seenAt (start.t + t) (z t)) ∧ cells.rod = rodAt ∧
      cells.weight = weightAt ∧ cells.ζ = dragAt ∧ cells.give = giveAt ∧
      cells.heard = h ∧ (cells.f = fun _ y φ h => rateBy (h, y) φ) ∧
      cells.μ = (model.environment.viscosity : ℚ) := by
  have finite := model.device.isFiniteMeasure_volume bounded
  have continuous := law.continuousOn T_nonneg
  have moves := continuousOn_motion sound inRange steady continuous
  have held (n : ℕ) : ContinuousOn (fun t => model.heldAt (start.t + t) n) (Icc 0 T) := by
    by_cases n_mem : n ∈ model.stating
    · simpa only [heldAt, n_mem, ite_true] using continuousOn_const
    · simpa only [heldAt, n_mem, ite_false] using steady n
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
  have here {t : ℝ} (t_mem : t ∈ Icc 0 T) : ‖z t‖ ≤ R := near t_mem (by simp)
  have seen_le {t : ℝ} (t_mem : t ∈ Icc 0 T) : ‖seenAt (start.t + t) (z t)‖ ≤ R := by
    refine (pi_norm_le_iff_of_nonneg ((by positivity : 0 ≤ S * |B|).trans (le_max_right _ _))).mpr
      fun c => ?_
    have weight (x : ℝ³) : (kernelAt c).w (rodAt c (z t)) x ≤ W := by
      by_cases x_mem : x ∈ model.device.Ω
      · obtain ⟨same, le, -⟩ := weights c (z t)
        rw [same x x_mem]
        exact (le_abs_self _).trans (le x (subset_closure x_mem))
      · rw [(kernelAt c).supported _ x x_mem]
        exact W_nonneg
    have flow_le : ‖(fluidMotionOf ((0, z t) : Sensed start)
        (model.settings (start.t + t))).1.fst‖ ≤ |B| :=
      (WithLp.norm_fst_le _ _).trans ((u_le t t_mem).trans (le_abs_self B))
    exact ((Kernel.norm_read_le _ weight _).trans
      (mul_le_mul_of_nonneg_left flow_le (by positivity))).trans (le_max_right _ _)
  -- everything follows the numbers there
  obtain ⟨least, least_pos, least_le⟩ := exists_le_dragAt inRange R
  choose K K_nonneg drags using fun c : Spot start =>
    IsLipschitzWithin.of_locallyLipschitz (R := R) (locallyLipschitz_dragAt inRange c)
  choose G G_nonneg gives using fun c : Spot start =>
    (locallyLipschitz_giveAt sound inRange c).exists_le_of_linear (giveAt_smul_sub c) R
  obtain ⟨F, F_nonneg, rates⟩ :=
    (locallyLipschitz_rateBy sound inRange).exists_le_of_linear rateBy_smul_sub R
  have K_le (i) : K i ≤ ∑ i, K i :=
    Finset.single_le_sum (fun i _ => K_nonneg i) (Finset.mem_univ i)
  have G_le (c) : G c ≤ ∑ c, G c :=
    Finset.single_le_sum (fun c _ => G_nonneg c) (Finset.mem_univ c)
  have K_sum : 0 ≤ ∑ i, K i := Finset.sum_nonneg fun i _ => K_nonneg i
  have G_sum : 0 ≤ ∑ c, G c := Finset.sum_nonneg fun c _ => G_nonneg c
  refine ⟨{
    z := z
    u := fun t => (fluidMotionOf ((0, z t) : Sensed start) (model.settings (start.t + t))).1
    grip := model.grip
    stating := model.stating
    P := fun t => ((model.environment.viscosity : ℚ) : ℝ)⁻¹ • model.heldAt (start.t + t)
    seen := fun t => seenAt (start.t + t) (z t)
    heard := h
    rod := rodAt
    weight := weightAt
    ζ := dragAt
    give := giveAt
    f := fun _ y φ h => rateBy (h, y) φ
    μ := (model.environment.viscosity : ℚ)
    r := 1
    L := W + ∑ i, K i + ∑ c, G c + F
    W := W
    least := least
    μ_pos := viscosity_pos model
    r_pos := one_pos
    L_nonneg := by positivity
    W_nonneg := W_nonneg
    least_pos := least_pos
    seen_eq := fun _ _ _ => rfl
    law := by
      simpa only [← rateBy_seenAt deaf] using law
    continuous_rate := by
      simpa only [← rateBy_seenAt deaf] using
        continuousOn_changeAt sound bounded inRange steady (hears.prodMk continuous)
    continuous_u := moves
    continuous_P := fun n => continuousOn_const.mul (held n)
    flow := fun t _ => isFlow sound bounded _ _ fun c => (weights c (z t)).1
    weight_eq := fun _ _ y _ c => (weights c y).1
    weight_le := fun _ _ y _ c => (weights c y).2.1
    weight_steady := fun _ _ y _ c x _ x' _ => ((weights c y).2.2.1 x x').trans
      (mul_le_mul_of_nonneg_right (by linarith) dist_nonneg)
    weight_follows := fun t _ y _ c x x_mem => ((weights c y).2.2.2 (z t) x x_mem).trans
      (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
    ζ_ge := fun c => ?_
    ζ_follows := fun t t_mem y y_near c => ?_
    give_follows := fun t t_mem y y_near φ c => ((gives c y (z t) (near t_mem y_near)
      (here t_mem) φ _ (seen_le t_mem))).trans
        (mul_le_mul_of_nonneg_right (by linarith [G_le c]) (by positivity))
    give_contracts := fun _ _ y _ φ φ' => sum_giveAt_sub_le y φ φ'
    f_follows := fun t t_mem y y_near φ h' h_near => ?_ },
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact (least_le c).imp_right fun le t t_mem y y_near => le y (near t_mem y_near)
  · exact (drags c y (z t) (near t_mem y_near) (here t_mem)).trans
      (mul_le_mul_of_nonneg_right (by linarith [K_le c]) (norm_nonneg _))
  · refine (rates (h', y) (h t, z t) (max_le (hearing t_mem h_near) (near t_mem y_near))
      (max_le (hearing t_mem (by simp)) (here t_mem)) φ _ (seen_le t_mem)).trans
        (mul_le_mul (by linarith) ?_ (by positivity) (by positivity))
    have both : ‖(h', y) - (h t, z t)‖ ≤ ‖y - z t‖ + ‖h' - h t‖ :=
      max_le (le_add_of_nonneg_left (norm_nonneg _)) (le_add_of_nonneg_right (norm_nonneg _))
    linarith

/-! ### Runs of a document -/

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

/-- **The runs of a document converge to its solution.** Along a solution between two events the
cells and what they read of the flow are the course of a `Stirring` whose drags, rates, and given
velocities are those of the document. The numbers of the cells in a run are within `ε` of those of
the solution at every step, and so is what they read, but for an error that each solve shrinks by
the factor `q`, if the grid is fine, the steps are short, and the solves are exact enough.
What the cells make of a reading greater than `R` does not matter, since none is. -/
theorem exists_run_near (sound : model.isSound)
    (bounded : Bornology.IsBounded model.device.Ω)
    (through : model.environment.device.hasWays)
    [IsEmpty (Fin model.names.signals)]
    {axis : ℕ → Fin 3} (suits : model.grip.Suits model.device axis)
    (lies : model.device.LiesAcross axis)
    {limits : model.Limits} {reach : ℝ} (inRange : InRange limits reach start) {T : ℝ}
    (T_nonneg : 0 ≤ T)
    (steady : ∀ n, ContinuousOn (fun t => model.stated n (start.t + t)) (Icc 0 T))
    {motion : MotionFrom start} (solves : model.coupled.IsSolution T start motion) {H G : ℝ}
    (H_pos : 0 < H) :
    ∃ cells : Stirring (Spot start) (Number start → ℝ)
        (start.alive → Fin model.names.signals → ℝ) model.device kernelAt T,
      ((cells.z = fun t => numbersOf (motion.cell t)) ∧
        (cells.seen = fun t => seenAt (start.t + t) (numbersOf (motion.cell t))) ∧
        cells.stating = model.stating ∧ (cells.P = fun t =>
          ((model.environment.viscosity : ℚ) : ℝ)⁻¹ • model.heldAt (start.t + t)) ∧
        (∀ t ∈ Icc 0 T, ∀ n ∈ model.stating,
          model.device.entering n (cells.u t).fst = model.broughtAt (start.t + t) n) ∧
        cells.rod = rodAt ∧ cells.ζ = dragAt ∧ cells.give = giveAt ∧
        (cells.f = fun _ y φ h => rateBy (h, y) φ) ∧ cells.μ = (model.environment.viscosity : ℚ)) ∧
      ∃ q ≥ 0, q < 1 ∧ ∃ B ≥ 0, ∃ R, ∀ ε > 0, ∃ d₀ > 0, ∀ {g : FluidGrid ℝ} {o : ℝ³}
        {held : ℕ → g.shape.Face → ℝ} {d Δt : ℝ} {N : ℕ} {fed : ℕ → Spot start → ℝ³}
        {U : ℕ → g.shape.Face → ℝ} {Q : ℕ → g.shape.Sites → ℝ} {Z : ℕ → Number start → ℝ},
          d ≤ d₀ → cells.IsRun axis g o held (fun n c => siteWeightAt g o c (Z n)) H G R d Δt N
            fed U Q Z (fun _ => 0) → ∀ n ≤ N, ‖Z n - numbersOf (motion.cell (n * Δt))‖ ≤ ε ∧
              (n < N → ‖(fun c => g.siteRead (siteWeightAt g o c (Z n)) (U n)) -
                seenAt (start.t + n * Δt) (numbersOf (motion.cell (n * Δt)))‖ ≤ ε + B * q ^ n) := by
  have law : Integrates T (fun t => (numbersOf (motion.cell t) : Number start → ℝ)) fun t =>
      changeAt (start.t + t) ((0, numbersOf (motion.cell t)) : Sensed start) :=
    integrates_pi.mpr fun j => numbers_isSolution solves inRange.unpressed T_nonneg
      (ρ := fun _ => 0) (fun _ _ _ k => isEmptyElim k) (fun _ _ _ k => isEmptyElim k) j
  obtain ⟨cells, z_eq, grip_eq, u_eq, stating_eq, P_eq, seen_eq, rod_eq, -, ζ_eq, give_eq, heard_eq,
    f_eq, μ_eq⟩ := exists_stirring (h := fun _ => 0) (fun s P => congrArg (flowOf · P)
      (Prod.ext (Subsingleton.elim _ _) rfl)) sound bounded inRange T_nonneg steady
      continuousOn_const law
  obtain ⟨q, q_nonneg, q_lt, B, B_nonneg, R, near⟩ := cells.converges (grip_eq ▸ suits)
    bounded finite_ports model.isCompact_port
      (fun _ _ => disjoint_ports sound) lies T_nonneg (G := G) H_pos
  refine ⟨cells, ⟨z_eq, seen_eq, stating_eq, P_eq, u_eq ▸ fun t _ n n_mem =>
    intake_flowOf_of_statesSpeed (opensApart_of_isSound sound) through _ n_mem _, rod_eq, ζ_eq,
    give_eq, f_eq, μ_eq⟩,
    q, q_nonneg, q_lt, B, B_nonneg, R, fun ε ε_pos => ?_⟩
  obtain ⟨d₀, d₀_pos, close⟩ := near ε ε_pos
  refine ⟨d₀, d₀_pos, fun d_le run n n_le => ?_⟩
  have both := close d_le run (fun _ _ => by
    simpa [heard_eq] using run.Δt_pos.le.trans run.Δt_le) n n_le
  rw [z_eq, seen_eq] at both
  exact both

end MicroSimulator.Model
