module

public import MicroSimulator.Document.Meaning.Supply /- supplies -/
public import MicroSimulator.Mechanics.HoldingBack /- holdBack, pushBack -/
public import MicroSimulator.WellPosedness.Equations.Moves /- swimmingOf, crowdedBy -/
public import MicroSimulator.WellPosedness.Equations.Numbers /- cellOf, placeOf, pushOf -/

/-!
# The flow among the cells of a document

Where the flow of a document answers its cells, each cell stands in the way of the fluid. It is an
`Obstruction`, with the weights of the drag kernel, the mean drag of the cell, and what the cell
holds back, and it pushes the fluid besides. `Model.solves_iff` says that the law of flow of the
document is the balance of the ports and the pushes against the gap and these obstructions. The
balance has one solution.

So the flow is a function of the push of the ports and of what the cells sense, `Model.flowOf`. The
numbers of the cells enter it, and so does what they read of the signals, since that tells how fast
they swim. It varies continuously with all of these (`Model.locallyLipschitz_flowOf`). In a document
whose flow does not answer the cells it is the flow that the ports drive.
-/

@[expose] public section

open MeasureTheory Set
open scoped RealInnerProductSpace

namespace MicroSimulator.Model

open Document

variable {model : Model}

/-! ### A cell in the way of the fluid -/

/-- A device whose flow answers the cells has a finite volume. -/
theorem isFiniteMeasure_of_answers (answers : model.answers) :
    IsFiniteMeasure model.device.volume :=
  ⟨by simpa using (model.isBounded_of_answers answers).measure_lt_top⟩

/-- **The weights by which a cell acts on the fluid** are bounded, and follow its center. -/
theorem exists_dragKernel_le (answers : model.answers) : ∃ W : ℝ, 0 ≤ W ∧
    (∀ rod x, model.dragKernel.w rod x ≤ W) ∧ ∀ (rod rod' : Rod) x,
      |model.dragKernel.w rod x - model.dragKernel.w rod' x| ≤ W * dist rod.x rod'.x := by
  have bounded := model.isBounded_of_answers answers
  have reach (rod) : model.flowReach rod = model.averagingRadius := ite_eq_left answers
  obtain ⟨W, W_nonneg, W_le⟩ := Kernel.exists_tent_le model.device bounded
    model.environment.device.region.seat model.environment.device.region.seat_mem model.flowReach
      model.flowReach_pos (fun _ => 0) (norm_zero_le_tent model.flowReach_pos)
        (greatest := model.averagingRadius) model.averagingRadius_pos
  obtain ⟨K, K_nonneg, near⟩ := Kernel.exists_tent_sub_le model.device bounded
    model.environment.device.region.seat model.environment.device.region.seat_mem model.flowReach
      model.flowReach_pos (fun _ => 0) (norm_zero_le_tent model.flowReach_pos)
        (greatest := model.averagingRadius) model.averagingRadius_pos
  refine ⟨max W K, le_max_of_le_left W_nonneg, fun rod x =>
    (W_le rod (reach rod).ge (reach rod).le x).trans (le_max_left _ _), fun rod rod' x => ?_⟩
  refine (near rod rod' (reach rod).ge (reach rod).le (reach rod').ge (reach rod').le x).trans ?_
  have seats := model.lipschitzWith_seat.dist_le_mul rod.x rod'.x
  rw [NNReal.coe_one, one_mul] at seats
  rw [reach, reach, dist_self, sub_self, abs_zero, add_zero, add_zero]
  exact mul_le_mul (le_max_right _ _) seats dist_nonneg (le_max_of_le_left W_nonneg)

/-- No weight is above some bound. -/
theorem dragKernel_le (answers : model.answers) (rod : Rod) (x : ℝ³) :
    model.dragKernel.w rod x ≤ (exists_dragKernel_le answers).choose :=
  (exists_dragKernel_le answers).choose_spec.2.1 rod x

/-- **A cell in the way of the fluid**: the shape `rod`, at the place `x` and under the crowding
`c`, for what its contacts do. -/
noncomputable def obstruction (answers : model.answers) (rod : Rod) (held : Prop) [Decidable held]
    {x : RodPlace ℝ³} (place : IsPlace x) {c : ℝ} (crowd : 0 ≤ c) (g : ContactForce) :
    Obstruction model.device where
  w := model.dragKernel.weights (dragKernel_le answers rod)
  ζ := meanDragIn (model.environment.viscosity : ℚ) c x
  R := holdBack held (model.environment.viscosity : ℚ) (model.environment.friction : ℚ) c x g
  w_nonneg := by
    filter_upwards [model.dragKernel.coeFn_weights (dragKernel_le answers rod)] with x same
    rw [same]
    exact model.dragKernel.nonneg rod x
  integral_w_le :=
    ((integral_congr_ae (model.dragKernel.coeFn_weights (dragKernel_le answers rod))).trans
      (model.device.integral_volume (model.dragKernel.supported rod))).trans_le
        (Kernel.setIntegral_tent_le_one model.device model.environment.device.region.seat
          model.environment.device.region.seat_mem model.flowReach model.flowReach_pos (fun _ => 0)
            (norm_zero_le_tent model.flowReach_pos) rod)
  ζ_nonneg := meanDragIn_nonneg (viscosity_pos model) place crowd
  R_nonneg := inner_holdBack_nonneg held (viscosity_pos model) (friction_nonneg model) place crowd g

/-- Cells of the same shape, at the same place, that bear the same, stand alike in the way. -/
theorem obstruction_congr (answers : model.answers) {rod rod' : Rod} {held held' : Prop}
    [Decidable held] [Decidable held'] {x x' : RodPlace ℝ³} {place : IsPlace x}
    {place' : IsPlace x'} {c c' : ℝ} {crowd : 0 ≤ c} {crowd' : 0 ≤ c'} {g g' : ContactForce}
    (rod_eq : rod = rod') (held_iff : held ↔ held') (x_eq : x = x') (c_eq : c = c')
    (g_eq : g = g') :
    obstruction answers rod held place crowd g =
      obstruction answers rod' held' place' crowd' g' := by
  obtain rfl := propext held_iff
  subst rod_eq x_eq c_eq g_eq
  congr

/-! ### The law of flow is a balance -/

section Instant

variable (now : Instant model.device (Fin model.names.signals) (Fin model.names.species)
  model.names.Chance (Mark model.names)) (i : now.alive)

/-- A rod has a place that a cell can have. -/
theorem _root_.MicroSimulator.Rod.isPlace (rod : Rod) : IsPlace rod.place :=
  ⟨rod.unit_p.le, rod.l_nonneg, rod.r_pos⟩

/-- **How each cell of a colony stands in the way** of the fluid. -/
noncomputable def standing (answers : model.answers) : Obstruction model.device :=
  obstruction answers (now.rod i) (model.holds (now.cell i).mark = true) (now.rod i).isPlace
    (crowdedBy_nonneg (model := model) now.toPosture i) (now.g i)

/-- **The push of each cell** on the fluid. -/
noncomputable def returning : ℝ³ :=
  pushBack (model.holds (now.cell i).mark = true) (model.environment.viscosity : ℚ)
    (model.environment.friction : ℚ) (crowdedBy (model := model) now.toPosture i) (now.rod i).place
      (swimmingOf (model := model) now.toPosture i) (now.g i)

/-- **What the fluid does to a cell** is what the cell holds back of the velocity that it reads, and
its push. -/
theorem force_eq (answers : model.answers) :
    (model.coupled.balance now i).Z ((model.coupled.balance now i).u -
        model.coupled.velocity now i) =
      (standing now i answers).R (model.dragKernel.read (now.rod i) now.u) + returning now i := by
  by_cases held : model.holds (now.cell i).mark = true
  · have still : model.coupled.velocity now i = 0 := ite_eq_left held
    have force := fluidForce_of_held (μ := (model.environment.viscosity : ℚ))
      (κ := (model.environment.friction : ℚ)) (c := crowdedBy (model := model) now.toPosture i)
      (x := (now.rod i).place) (g := now.g i) (model.coupled.resistance now i) rfl rfl rfl held
      (model.dragKernel.read (now.rod i) now.u) (swimmingOf (model := model) now.toPosture i)
    rw [still, sub_zero]
    exact force
  · have moves : model.coupled.velocity now i = (model.coupled.balance now i).v :=
      ite_eq_right held
    have force := fluidForce_of_free (μ := (model.environment.viscosity : ℚ))
      (κ := (model.environment.friction : ℚ)) (c := crowdedBy (model := model) now.toPosture i)
      (x := (now.rod i).place) (g := now.g i) (model.coupled.resistance now i) rfl rfl rfl held rfl
      (model.dragKernel.read (now.rod i) now.u) (swimmingOf (model := model) now.toPosture i)
    rw [moves]
    exact force

/-- **The law of flow of a document whose flow answers the cells** is the balance of its ports and
of the pushes of its cells against the gap and the cells in it. -/
theorem solves_iff (answers : model.answers) [IsFiniteMeasure model.device.volume]
    (t : ℝ) : model.coupled.flow.Solves t (model.coupled.body now) now.u ↔
      ∃ U : model.device.VelocityField, U.fst = now.u ∧
        Resisted (model.resistance.among fun i => standing now i answers).op model.freeMotions
          (model.push t).1.1 (Device.bare
            ((model.push t).2 - ∑ i, (standing now i answers).spread (returning now i))) U := by
  have law : model.coupled.flow = .resisted model.resistance model.freeMotions
      (fun t => (model.push t).1.1) (fun t => (model.push t).2) model.dragKernel :=
    ite_eq_left answers
  rw [law]
  exact FlowLaw.solves_resisted_iff (body := model.coupled.body now)
    (fun i => dragKernel_le answers (now.rod i)) (fun i => standing now i answers)
      (fun i => returning now i) (fun _ => rfl) (fun _ => rfl)
        fun i => congrArg (_ - ·) (force_eq now i answers)

end Instant

/-! ### The flow as a function of what the cells sense -/

variable {start : model.State}

/-- The place of a cell by its numbers is one that a cell can have. -/
theorem isPlace_placeOf (z : Number start → ℝ) (i : start.alive) : IsPlace (placeOf z i) :=
  ⟨norm_heldInBall_le zero_le_one _, lengthOf_nonneg z i, (start.cell i).rest.r_pos⟩

/-- **How a cell with the numbers `z` stands in the way.** -/
noncomputable def standingOf (answers : model.answers) (z : Number start → ℝ) (i : start.alive) :
    Obstruction model.device :=
  obstruction answers (cellOf z i).pressed (model.holds (start.cell i).mark = true)
    (isPlace_placeOf z i) (model.crowding_nonneg (placeOf z) i) (pushOf z i)

/-- **The push on the fluid** of a cell that senses `s`. -/
noncomputable def returnOf (s : Sensed start) (i : start.alive) : ℝ³ :=
  pushBack (model.holds (start.cell i).mark = true) (model.environment.viscosity : ℚ)
    (model.environment.friction : ℚ) (crowdOf s.2 i) (placeOf s.2 i) (swimOf s i) (pushOf s.2 i)

/-- **There is one motion of the fluid among cells** that sense `s`, where the ports state `P`. -/
theorem existsUnique_motion (answers : model.answers) [IsFiniteMeasure model.device.volume]
    (s : Sensed start) (P : model.Settings) :
    ∃! U, Resisted (model.resistance.among (standingOf answers s.2)).op model.freeMotions
      (model.pushes P).1.1 (Device.bare
        ((model.pushes P).2 - ∑ i, (standingOf answers s.2 i).spread (returnOf s i))) U :=
  existsUnique_among _ _ (model.resistance.holding_le) _ _

/-- **The motion of the fluid among cells** that sense `s`, where the ports state `P`. -/
noncomputable def fluidMotionOf (s : Sensed start) (P : model.Settings) : model.resistance.free :=
  if answers : model.answers then
    have := isFiniteMeasure_of_answers answers
    ⟨(existsUnique_motion answers s P).choose, by
      have solves := (existsUnique_motion answers s P).choose_spec.1
      have sum := Submodule.add_mem _ (model.resistance.holding_le solves.sub_mem)
        (model.pushes P).1.2
      rwa [sub_add_cancel] at sum⟩
  else model.resistance.driven model.stating (model.pushes P)

/-- **The flow among cells** that sense `s`, where the ports state `P`. -/
noncomputable def flowOf (s : Sensed start) (P : model.Settings) : model.device.Flow :=
  model.resistance.velocity (fluidMotionOf s P)

/-- It is the motion that balances the ports and the cells. -/
theorem resisted_fluidMotionOf (answers : model.answers) [IsFiniteMeasure model.device.volume]
    (s : Sensed start) (P : model.Settings) :
    Resisted (model.resistance.among (standingOf answers s.2)).op model.freeMotions
      (model.pushes P).1.1 (Device.bare
        ((model.pushes P).2 - ∑ i, (standingOf answers s.2 i).spread (returnOf s i)))
          (fluidMotionOf s P).1 := by
  unfold fluidMotionOf
  rw [dite_eq_left answers]
  exact (existsUnique_motion answers s P).choose_spec.1

/-- Where the flow does not answer the cells it is the one that the ports drive. -/
theorem flowOf_eq_fluid (alone : ¬ model.answers) (s : Sensed start)
    (P : model.Settings) : flowOf s P = model.drives P :=
  congrArg model.resistance.velocity (dite_eq_right alone)

/-- In a device without end it is still. -/
theorem flowOf_eq_zero (endless : ¬ Bornology.IsBounded model.device.Ω) (s : Sensed start)
    (P : model.Settings) : flowOf s P = 0 := by
  rw [flowOf_eq_fluid fun answers => endless (model.isBounded_of_answers answers)]
  exact model.isBounded_or_still.resolve_left endless P

/-- A flow answers the cells only where the document says so. -/
theorem enabled_of_answers (answers : model.answers) : model.flowFeedback.enabled := by
  unfold Model.answers at answers
  split at answers
  · exact answers
  · simp at answers

/-- **Whatever the cells sense, a port that states a speed brings in** that speed times its open
area. -/
theorem intake_flowOf_of_statesSpeed (opens : model.opensApart)
    (through : model.environment.device.hasWays) (s : Sensed start) {n : ℕ}
    (n_mem : n ∈ model.stating) (P : model.Settings) :
    model.device.intake n (flowOf s P) = model.forPort P n * model.device.portArea n := by
  by_cases answers : model.answers
  · have := isFiniteMeasure_of_answers answers
    have free := (model.resistance.mem_holding_iff
      (fluidMotionOf s P - (model.pushes P).1)).mp
        (resisted_fluidMotionOf answers s P).sub_mem n n_mem
    rw [map_sub, map_sub, sub_eq_zero] at free
    exact free.trans (intake_pushes opens through n_mem P)
  · rw [flowOf_eq_fluid answers]
    exact (Device.Resistance.intake_driven _ _ n_mem).trans
      (intake_pushes opens through n_mem P)

/-- Whatever the cells sense, no reservoir runs dry at any time. The flow among them keeps to the
speeds that the ports state. -/
theorem supplies_flowOf_settings (sound : model.isSound) (covered : model.isCovered)
    (bounded : Bornology.IsBounded model.device.Ω) (s : Sensed start) (t : ℝ) :
    model.device.Supplies (flowOf s (model.settings t)).1 := by
  have opens := opensApart_of_isSound sound
  have through := hasWays_of_isCovered covered
  exact supplies opens bounded (facts sound).supplied (t := t)
    (fun n n_mem => (intake_flowOf_of_statesSpeed opens through s n_mem _).trans
      (by rw [forPort_settings]))
      fun alone => flowOf_eq_fluid (fun answers => alone (enabled_of_answers answers)) s _

/-! ### It varies continuously -/

variable {limits : model.Limits} {reach : ℝ}

/-- What is steady for the places of a colony and two more quantities, along the push of the ports
too. -/
private theorem steady_push {F V W : Type*} [NormedAddCommGroup F] [NormedAddCommGroup V]
    [NormedAddCommGroup W] {f : (start.alive → RodPlace ℝ³) × V × W → F}
    (steady : ∀ R, IsSteady
      (coloniesWithin start.alive limits.thinnest limits.thickest R ×ˢ {C : V × W | ‖C‖ ≤ R}) f)
    {C : Alike limits reach start × model.Settings × Sensed start → V} (hC : LocallyLipschitz C)
    {D : Alike limits reach start × model.Settings × Sensed start → W} (hD : LocallyLipschitz D) :
    LocallyLipschitz fun p : Alike limits reach start × model.Settings × Sensed start =>
      f (placeOf (start := p.1.state) p.2.2.2, C p, D p) :=
  locallyLipschitz_steady_pair steady (LipschitzWith.prod_fst.locallyLipschitz.prodMk
    (LipschitzWith.prod_snd.comp LipschitzWith.prod_snd).locallyLipschitz) hC hD

/-- What the ports state, along all that the flow follows. -/
private theorem locallyLipschitz_settings : LocallyLipschitz
    fun p : Alike limits reach start × model.Settings × Sensed start => p.2.1 :=
  (LipschitzWith.prod_fst.comp LipschitzWith.prod_snd).locallyLipschitz

section Follows

variable (answers : model.answers) (i : start.alive)

/-- The weights of a cell follow its center. -/
private theorem locallyLipschitz_w [IsFiniteMeasure model.device.volume] : LocallyLipschitz
    fun p : Alike limits reach start × model.Settings × Sensed start =>
      (standingOf (start := p.1.state) answers p.2.2.2 i).w := by
  have center : LocallyLipschitz fun p : Alike limits reach start × model.Settings × Sensed start =>
      centerOf (start := p.1.state) p.2.2.2 i :=
    LocallyLipschitz.at_any (W := model.Settings)
      (locallyLipschitz_toLp fun j => locallyLipschitz_number_alike (i, .place j))
  refine center.of_dist_le (C := (exists_dragKernel_le answers).choose) fun p q => ?_
  rw [dist_eq_norm]
  exact Kernel.norm_weights_sub_le _ (dragKernel_le answers _) (dragKernel_le answers _)
    ((exists_dragKernel_le answers).choose_spec.2.2 _ _)

/-- Its drag follows the places of all. -/
theorem locallyLipschitz_ζ : LocallyLipschitz
    fun p : Alike limits reach start × model.Settings × Sensed start =>
      (standingOf (start := p.1.state) answers p.2.2.2 i).ζ :=
  LocallyLipschitz.at_any (W := model.Settings) (locallyLipschitz_steady_place fun R =>
    isSteady_meanDragIn (x := fun x : start.alive → RodPlace ℝ³ => x i) limits.thinnest_pos
      (fun _ within => within i) (model.isSteady_crowding limits.thinnest_pos R i)
        (isSteady_length.ofCell i) ((isSteady_radius limits.thinnest_pos).ofCell i))

variable (sound : model.isSound)
include sound

/-- So does what it resists. -/
theorem locallyLipschitz_R : LocallyLipschitz
    fun p : Alike limits reach start × model.Settings × Sensed start =>
      (standingOf (start := p.1.state) answers p.2.2.2 i).R := by
  unfold standingOf obstruction
  simp only [Alike.holds_eq, Alike.pushOf_eq]
  exact LocallyLipschitz.at_any (W := model.Settings) (locallyLipschitz_steady (fun R =>
    Contacts.isSteady_holdBack _ (viscosity_pos model) (friction_nonneg model)
      limits.thinnest_pos (isRegular_of_isSound sound limits)
        (fun x => model.crowding_nonneg x i)
          (fun R => model.isSteady_crowding limits.thinnest_pos R i) R
            (fun j => (start.cell j).mark.who) i) .id (locallyLipschitz_pullOn i))

/-- And so does its push. -/
theorem locallyLipschitz_returnOf : LocallyLipschitz
    fun p : Alike limits reach start × model.Settings × Sensed start =>
      returnOf (start := p.1.state) p.2.2 i := by
  have pushed (p : Alike limits reach start × model.Settings × Sensed start) :=
    p.1.pushOf_eq i p.2.2.2
  unfold returnOf
  simp only [Alike.holds_eq, pushed]
  exact steady_push (fun R => Contacts.isSteady_pushBack _ (viscosity_pos model)
    (friction_nonneg model) limits.thinnest_pos (isRegular_of_isSound sound limits)
      (fun x => model.crowding_nonneg x i)
        (fun R => model.isSteady_crowding limits.thinnest_pos R i) R
          (fun j => (start.cell j).mark.who) i)
            (LocallyLipschitz.at_any (W := model.Settings) (locallyLipschitz_swimOf sound i))
              (LocallyLipschitz.at_any (W := model.Settings) (locallyLipschitz_pullOn i))

/-- The push of a cell, spread by its weights, follows both. -/
private theorem locallyLipschitz_thrown [IsFiniteMeasure model.device.volume] : LocallyLipschitz
    fun p : Alike limits reach start × model.Settings × Sensed start =>
      (standingOf (start := p.1.state) answers p.2.2.2 i).spread
        (returnOf (start := p.1.state) p.2.2 i) :=
  LocallyLipschitz.clm_apply
    (T := fun p : Alike limits reach start × model.Settings × Sensed start =>
      (standingOf (start := p.1.state) answers p.2.2.2 i).spread)
    (Obstruction.locallyLipschitz_spread (locallyLipschitz_w answers i))
      (locallyLipschitz_returnOf i sound)

omit i in
/-- The force on the fluid, of the ports and of all the cells, follows them. -/
private theorem locallyLipschitz_force [IsFiniteMeasure model.device.volume] : LocallyLipschitz
    fun p : Alike limits reach start × model.Settings × Sensed start =>
      (model.pushes p.2.1).2 - ∑ i : start.alive,
        (standingOf (start := p.1.state) answers p.2.2.2 i).spread
          (returnOf (start := p.1.state) p.2.2 i) := by
  have ports : LocallyLipschitz
      fun p : Alike limits reach start × model.Settings × Sensed start => (model.pushes p.2.1).2 :=
    (LipschitzWith.prod_snd.comp model.pushes.lipschitzWith).locallyLipschitz.comp
      locallyLipschitz_settings
  have cells : LocallyLipschitz fun p : Alike limits reach start × model.Settings × Sensed start =>
      ∑ i : start.alive, (standingOf (start := p.1.state) answers p.2.2.2 i).spread
        (returnOf (start := p.1.state) p.2.2 i) :=
    .finset_sum _ fun i _ => locallyLipschitz_thrown answers i sound
  exact ports.sub cells

omit i in
include answers in
/-- The motion among the cells of a document whose flow answers them varies continuously. -/
theorem locallyLipschitz_answer [IsFiniteMeasure model.device.volume] : LocallyLipschitz
    fun p : Alike limits reach start × model.Settings × Sensed start =>
      (fluidMotionOf (start := p.1.state) p.2.2 p.2.1).1 :=
  locallyLipschitz_among (X := Alike limits reach start × model.Settings × Sensed start)
    (ι := start.alive)
    (cells := fun p => standingOf (start := p.1.state) answers p.2.2.2)
    (K := model.freeMotions)
    (v := fun p => (model.pushes p.2.1).1.1)
    (f := fun p => (model.pushes p.2.1).2 - ∑ i : start.alive,
      (standingOf (start := p.1.state) answers p.2.2.2 i).spread
        (returnOf (start := p.1.state) p.2.2 i))
    model.resistance model.resistance.holding_le
    (fun p => resisted_fluidMotionOf (start := p.1.state) answers p.2.2 p.2.1)
      (fun i => locallyLipschitz_w answers i) (locallyLipschitz_ζ answers)
        (fun i => locallyLipschitz_R answers i sound)
          ((LipschitzWith.subtype_val _).locallyLipschitz.comp
            ((LipschitzWith.prod_fst.comp model.pushes.lipschitzWith).locallyLipschitz.comp
              locallyLipschitz_settings))
              (locallyLipschitz_force answers sound)

omit i in
/-- **The motion of the fluid varies continuously** with the colony, with what the ports state, and
with what the cells sense, whether it answers them or not. -/
theorem locallyLipschitz_fluidMotionOf : LocallyLipschitz
    fun p : Alike limits reach start × model.Settings × Sensed start =>
      (fluidMotionOf (start := p.1.state) p.2.2 p.2.1).1 := by
  by_cases answers : model.answers
  · have finite := isFiniteMeasure_of_answers answers
    exact locallyLipschitz_answer answers sound
  · have alone (p : Alike limits reach start × model.Settings × Sensed start) :
        (fluidMotionOf (start := p.1.state) p.2.2 p.2.1).1 =
          (model.resistance.driven model.stating (model.pushes p.2.1)).1 :=
      congrArg Subtype.val (dite_eq_right answers)
    simp only [alone]
    exact (LipschitzWith.subtype_val _).locallyLipschitz.comp
      (((model.resistance.driven model.stating).lipschitzWith.comp
        model.pushes.lipschitzWith).locallyLipschitz.comp locallyLipschitz_settings)

omit i in
/-- **The flow among the cells varies continuously** with the colony, with what the ports state,
and with what the cells sense. -/
theorem locallyLipschitz_flowOf : LocallyLipschitz
    fun p : Alike limits reach start × model.Settings × Sensed start =>
      flowOf (start := p.1.state) p.2.2 p.2.1 := by
  by_cases answers : model.answers
  · have finite := isFiniteMeasure_of_answers answers
    have motions : LocallyLipschitz
        fun p : Alike limits reach start × model.Settings × Sensed start =>
          fluidMotionOf (start := p.1.state) p.2.2 p.2.1 := locallyLipschitz_answer answers sound
    exact model.resistance.velocity.lipschitzWith.locallyLipschitz.comp motions
  · have alone (p : Alike limits reach start × model.Settings × Sensed start) :
        flowOf (start := p.1.state) p.2.2 p.2.1 =
          model.drives p.2.1 := congrArg model.resistance.velocity (dite_eq_right answers)
    simp only [alone]
    exact model.drives.lipschitzWith.locallyLipschitz.comp locallyLipschitz_settings

end Follows

end MicroSimulator.Model
