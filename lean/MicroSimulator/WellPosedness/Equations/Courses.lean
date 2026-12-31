module

public import MicroSimulator.Coupling.Colony.MovingCourse /- IsCourse -/
public import MicroSimulator.Transport.Signals.Fed /- Device.fed -/
public import MicroSimulator.WellPosedness.Equations.Evolution /- drifts, rotates -/
public import MicroSimulator.WellPosedness.Equations.Moving /- Model.moving -/
public import MicroSimulator.WellPosedness.Equations.Slowing /- slowedOf -/

/-!
# Solutions of a document are courses

`CoupledModel.IsSolution` demands of a motion each law of the coupled model, and `IsCourse` demands
of numbers and signals the laws of a colony that moves. For a covered document the two are the same.
The flow follows from what the cells sense, `Model.Senses.solves_iff`. So what is left of a cell are
its numbers, `Model.numbersOf`, and the cell that has them is the cell itself,
`Model.cellOf_numbersOf`.

The numbers of an axis are three, and it has length one. A course keeps it so, by
`Model.unit_of_integrates`: a turn is across the axis, so it changes the length only where that is
not one.

`Model.isSolution_motionOf` makes a solution of numbers and signals that obey the laws, and
`Model.numbers_isSolution` finds the laws of the numbers in a solution. For the signals,
`Model.transport_eq` shows that the law of transport is the weak equation of a signal that the cells
change at the rate of `MovingColony.signalRate`.
-/

@[expose] public section

open MeasureTheory Set
open scoped Gradient RealInnerProductSpace

namespace MicroSimulator.Model

open Document

variable {model : Model} {start : model.State}

/-! ### Numbers and cells -/

/-- **The numbers of given cells.** -/
noncomputable def numbersOf
    (cell : start.alive → model.names.Cell)
    (j : Number start) : ℝ :=
  match j.2 with
  | .place k => (cell j.1).rest.x k
  | .axis k => (cell j.1).rest.p k
  | .length => (cell j.1).pressed.l
  | .compression => (cell j.1).C
  | .species q => (cell j.1).q q * (cell j.1).rest.B
  | .waited sort => (cell j.1).waited sort

/-- **Numbers that cells can have**: every axis has length one, no number is negative that may not
be, and nothing is pressed where nothing pushes. -/
structure IsOfCells (z : Number start → ℝ) : Prop where
  /-- an axis has length one -/
  unit : ∀ i, ‖axisOf z i‖ = 1
  /-- no other number is negative, but for those of a place -/
  nonneg : ∀ j, ¬ j.2.IsSigned → 0 ≤ z j
  /-- nothing is pressed where nothing pushes -/
  unpressed : model.mechanics.enabled = false → ∀ i, z (i, .compression) = 0

/-- The compression of such a cell is its number. -/
theorem IsOfCells.compressionOf_eq {z : Number start → ℝ} (ofCells : IsOfCells z)
    (i : start.alive) : compressionOf z i = z (i, .compression) := by
  unfold compressionOf
  split_ifs with pushes
  · exact max_eq_left (ofCells.nonneg (i, .compression) not_false)
  · exact (ofCells.unpressed (Bool.eq_false_iff.mpr pushes) i).symm

/-- **A cell that differs from the start only in its numbers is the one that has them.** -/
theorem cellOf_numbersOf
    {cell : start.alive → model.names.Cell}
    {i : start.alive} (pressed : (cell i).IsPressed)
    (unpressed : model.mechanics.enabled = false → (cell i).C = 0)
    (r_eq : (cell i).rest.r = (start.cell i).rest.r)
    (mark : (cell i).mark = (start.cell i).mark)
    (chances : (cell i).chances = (start.cell i).chances) (q_nonneg : ∀ q, 0 ≤ (cell i).q q) :
    cellOf (numbersOf cell) i = cell i := by
  have C_eq : compressionOf (numbersOf cell) i = (cell i).C := by
    unfold compressionOf
    split_ifs with pushes
    · exact max_eq_left pressed.1
    · exact (unpressed (Bool.eq_false_iff.mpr pushes)).symm
  have l_eq : lengthOf (numbersOf cell) i + compressionOf (numbersOf cell) i =
      (cell i).rest.l := by
    rw [C_eq]
    change max (cell i).pressed.l 0 + _ = _
    rw [max_eq_left (cell i).pressed.l_nonneg, pressed.l_eq, sub_add_cancel]
  have axis : (if ‖axisOf (numbersOf cell) i‖ = 1 then axisOf (numbersOf cell) i
      else (start.cell i).rest.p) = (cell i).rest.p := ite_eq_left (cell i).rest.unit_p
  have rest : rodOf (numbersOf cell) i = (cell i).rest := by
    have x_eq : centerOf (numbersOf cell) i = (cell i).rest.x := rfl
    unfold rodOf
    simp only [axis, l_eq, x_eq, ← r_eq]
  have B_pos := (cell i).rest.B_pos
  have q_eq : (fun q => max (numbersOf cell (i, .species q)) 0 / (rodOf (numbersOf cell) i).B) =
      (cell i).q := by
    funext q
    change max ((cell i).q q * (cell i).rest.B) 0 / _ = _
    rw [rest, max_eq_left (mul_nonneg (q_nonneg q) B_pos.le), mul_div_cancel_right₀ _ B_pos.ne']
  have waited_eq : (fun sort => numbersOf cell (i, .waited sort)) = (cell i).waited := rfl
  unfold cellOf
  rw [q_eq, rest, C_eq, waited_eq]
  generalize cell i = this at *
  obtain ⟨_, _, _, _, _, _⟩ := this
  simp only at mark chances
  subst mark chances
  rfl

/-- The cell that has numbers that cells can have has these numbers. -/
theorem numbersOf_cellOf {z : Number start → ℝ} (ofCells : IsOfCells z) :
    numbersOf (cellOf z) = z := by
  funext j
  obtain ⟨i, j | j | _ | _ | q | _⟩ := j
  · rfl
  · exact congrFun (congrArg WithLp.ofLp (ite_eq_left (ofCells.unit i))) j
  · exact (pressed_cellOf_l z i).trans (max_eq_left (ofCells.nonneg (i, .length) not_false))
  · exact ofCells.compressionOf_eq i
  · change max (z (i, .species q)) 0 / (cellOf z i).rest.B * (cellOf z i).rest.B = _
    rw [div_mul_cancel₀ _ (cellOf z i).rest.B_pos.ne']
    exact max_eq_left (ofCells.nonneg (i, .species q) not_false)
  · rfl

/-- The numbers of cells are such numbers. -/
theorem isOfCells_numbersOf
    {cell : start.alive → model.names.Cell}
    (pressed : ∀ i, (cell i).IsPressed)
    (unpressed : model.mechanics.enabled = false → ∀ i, (cell i).C = 0)
    (q_nonneg : ∀ i q, 0 ≤ (cell i).q q) : IsOfCells (numbersOf cell) where
  unit i := (cell i).rest.unit_p
  nonneg j unsigned := by
    obtain ⟨i, j | j | _ | _ | q | _⟩ := j
    · exact absurd trivial unsigned
    · exact absurd trivial unsigned
    · exact (cell i).pressed.l_nonneg
    · exact (pressed i).1
    · exact mul_nonneg (q_nonneg i q) (cell i).rest.B_pos.le
    · exact absurd trivial unsigned
  unpressed := unpressed

/-! ### What is read along a motion -/

variable {T t : ℝ} {motion : MotionFrom start}

/-- **The motion has the cells that have the numbers, and the cells sense the numbers and what they
read of the signals.** -/
structure Senses (motion : MotionFrom start) (t : ℝ) (s : Sensed start) : Prop where
  /-- the cells are those that have the numbers -/
  cell_eq : motion.cell t = cellOf s.2
  /-- they bear what pushes them -/
  bears : model.Bears (postureAt motion t)
  /-- an axis has length one -/
  unit : ∀ i, ‖axisOf s.2 i‖ = 1
  /-- they read the signals -/
  read_eq : ∀ i k, model.exchangeKernel.read (cellOf s.2 i).rest (motion.c t k).fst = s.1 i k
  /-- what they read is not negative -/
  read_nonneg : ∀ i k, 0 ≤ s.1 i k

namespace Senses

variable {s : Sensed start} (senses : Senses motion t s)
include senses

/-- The rod of a cell is that of its numbers. -/
theorem rod_eq (i : start.alive) : motion.rod t i = (cellOf s.2 i).pressed :=
  (senses.bears.rod_eq i).trans (congrArg Cell.pressed (congrFun senses.cell_eq i))

/-- A cell lies where its numbers have it. -/
theorem place_eq (i : start.alive) : (motion.rod t i).place = placeOf s.2 i := by
  rw [senses.rod_eq i]
  exact place_cellOf s.2 i (senses.unit i)

/-- A cell is of the strain that it had at the start. -/
theorem markStrain_eq (i : start.alive) :
    (motion.cell t i).mark.strain = (start.cell i).mark.strain := by
  rw [congrFun senses.cell_eq i]
  rfl

/-- A cell keeps its mark. -/
theorem mark_eq (i : start.alive) : (motion.cell t i).mark = (start.cell i).mark := by
  rw [congrFun senses.cell_eq i]
  rfl

/-- Others push and pull a cell as they did at the start. -/
theorem who_eq (i : start.alive) : (motion.cell t i).mark.who = (start.cell i).mark.who :=
  congrArg Mark.who (senses.mark_eq i)

/-- What pushes on a cell is what pushes at these places. -/
theorem push_eq (i : start.alive) : motion.g t i = pushOf s.2 i :=
  (senses.bears.forces_eq i).trans
    (congrArg₂ (fun (kind : start.alive → Fin model.names.strains × Tips) x =>
      model.contacts.on kind x i (model.pulled (motion.cell t i).mark (x i)))
        (funext senses.who_eq) (funext senses.place_eq) |>.trans
          (congrArg (fun mark => model.contacts.on _ _ i (model.pulled mark (placeOf s.2 i)))
            (senses.mark_eq i)))

/-- A cell is as crowded as its numbers have it. -/
theorem crowdedBy_eq (i : start.alive) : crowdedBy (postureAt motion t) i = crowdOf s.2 i :=
  congrArg (fun x => model.crowding x i) (funext senses.place_eq)

/-- The cells that stay where they are are those that did so at the start. -/
theorem holds_eq (i : start.alive) :
    model.holds ((postureAt motion t).cell i).mark = model.holds (start.cell i).mark :=
  (congrArg (fun cell : start.alive → model.names.Cell => model.holds (cell i).mark)
    senses.cell_eq :)

/-- A cell feels of the fluid what its numbers have it feel. -/
theorem felt_eq (i : start.alive) :
    model.felt (flowOf s (model.settings (start.t + t))).1 (motion.rod t i) =
      feltOf s i (model.settings (start.t + t)) :=
  congrArg _ (senses.rod_eq i)

/-- A cell turns as its numbers have it. -/
theorem rotating_eq (i : start.alive) :
    rotating (flowOf s (model.settings (start.t + t))).1 (postureAt motion t) i =
      turnOf s.2 i (feltOf s i (model.settings (start.t + t))).2 := by
  unfold rotating turnOf
  rw [senses.holds_eq, senses.crowdedBy_eq i, ← senses.felt_eq i]
  exact congrArg (ite _ 0) (congrArg₂ (turn _ _ _ · _) (senses.place_eq i) (senses.push_eq i))

/-- Its load presses it so. -/
theorem shortening_eq (ofCells : IsOfCells s.2) (i : start.alive) :
    shortening (postureAt motion t) i = pressOf s.2 i := by
  have C_eq : (motion.cell t i).C = compressionOf s.2 i :=
    congrArg Cell.C (congrFun senses.cell_eq i)
  have whole : shortening (postureAt motion t) i = press (model.environment.viscosity : ℚ)
      (model.mechanics.axialStiffness : ℚ) (crowdOf s.2 i) (placeOf s.2 i) (compressionOf s.2 i)
        (pushOf s.2 i) := by
    unfold shortening
    rw [senses.crowdedBy_eq i, show (postureAt motion t).cell i = motion.cell t i from rfl, C_eq]
    exact congrArg₂ (fun x g => press _ _ _ x _ g) (senses.place_eq i) (senses.push_eq i)
  rw [whole]
  unfold pressOf
  split_ifs with pushes
  · rfl
  · have none := Bool.eq_false_iff.mpr pushes
    have free : pushOf s.2 i = ⟨0, 0, 0, 0⟩ := by
      unfold pushOf pullOn
      rw [contacts_eq_none model none, model.pulled_eq_zero none, Contacts.on_none]
    rw [free, ofCells.compressionOf_eq i, ofCells.unpressed none i]
    simp [press, yieldRate]

/-- The reading is that of the document, but for the time, which no rule reads. -/
theorem readingOf_eq (i : start.alive) :
    readingOf s i = { model.reading (motion.posture start.t t) i with t := start.t } := by
  have c_eq (k : Fin model.names.signals) : max (s.1 i k) 0 =
      model.exchangeKernel.read (motion.rod t i) (motion.c t k).fst := by
    rw [max_eq_left (senses.read_nonneg i k), ← senses.read_eq i k, senses.rod_eq i]
    rfl
  have cell_eq : cellOf s.2 i = motion.cell t i := (congrFun senses.cell_eq i).symm
  unfold readingOf
  simp only [c_eq, ← senses.rod_eq i]
  rw [cell_eq]
  rfl

/-- The strain of a cell is that of the start. -/
theorem strain_eq (i : start.alive) :
    model.strain (motion.cell t i).mark.strain = strainAt i := by
  rw [congrFun senses.cell_eq i]
  rfl

/-- A cell swims as fast as its numbers have it. -/
theorem swimming_eq (i : start.alive) : swimmingOf (postureAt motion t) i = swimOf s i := by
  unfold swimOf
  rw [senses.readingOf_eq i, ← senses.strain_eq i]
  rfl

/-- A cell moves as its numbers have it. -/
theorem drifting_eq (i : start.alive) :
    drifting (flowOf s (model.settings (start.t + t))).1 (postureAt motion t) i =
      driftOf s i (feltOf s i (model.settings (start.t + t))).1 := by
  have axis : (motion.rod t i).p = heldInBall 1 (axisOf s.2 i) :=
    congrArg (fun x : RodPlace ℝ³ => x.2.1) (senses.place_eq i)
  have carries : carrying (flowOf s (model.settings (start.t + t))).1 (postureAt motion t) i =
      carryOf s i (feltOf s i (model.settings (start.t + t))).1 := by
    unfold carrying carryOf
    rw [senses.swimming_eq i, ← senses.felt_eq i]
    exact congrArg (fun p => (model.felt (flowOf s (model.settings (start.t + t))).1
      (motion.rod t i)).1 + swimOf s i • p) axis
  unfold drifting driftOf
  rw [senses.holds_eq, senses.crowdedBy_eq i, carries]
  exact congrArg (ite _ 0) (congrArg₂ (drift _ _ _ · _) (senses.place_eq i) (senses.push_eq i))

/-- A cell tumbles at the rate that its numbers have. -/
theorem tumbling_eq (i : start.alive) : model.tumbling (postureAt motion t) i = tumbleOf s i := by
  unfold tumbling tumbleOf
  rw [senses.holds_eq, senses.readingOf_eq i, ← senses.strain_eq i]
  rfl

/-- Its reactions happen at the rates that its numbers have. -/
theorem reacting_eq (i : start.alive) (strain : Fin model.names.strains)
    (j : Fin model.names.reactions) :
    model.reacting (postureAt motion t) i strain j = reactOf s i strain j := by
  have mark : ((postureAt motion t).cell i).mark.strain = (start.cell i).mark.strain ∧
      ((postureAt motion t).cell i).mark.property = (start.cell i).mark.property := by
    change (motion.cell t i).mark.strain = _ ∧ (motion.cell t i).mark.property = _
    rw [congrFun senses.cell_eq i]
    exact ⟨rfl, rfl⟩
  unfold reacting reactOf
  rw [senses.readingOf_eq i, mark.1, mark.2]
  rfl

/-- Its neighbors change its strain at the rates that its numbers have. -/
theorem meeting_eq (i : start.alive) (target : Fin model.names.strains) :
    model.meeting (postureAt motion t) i target = meetOf s i target := by
  have places : (fun j => ((postureAt motion t).rod j).place) = placeOf s.2 :=
    funext senses.place_eq
  have strains (j : start.alive) :
      ((postureAt motion t).cell j).mark.strain = (start.cell j).mark.strain := by
    change (motion.cell t j).mark.strain = _
    rw [congrFun senses.cell_eq j]
    rfl
  exact (congrArg₂ (fun x s => (model.strain ((postureAt motion t).cell i).mark.strain).meeting
    target x s i) places (funext strains)).trans
      (congrArg (fun strain : Strain model.names => strain.meeting target _ _ i)
        (congrArg model.strain (strains i)))

/-- A cell sheds at the rates that its numbers have. -/
theorem shedding_eq (i : start.alive) (m : Fin model.names.strains) :
    model.shedding (postureAt motion t) i m = shedOf s i m := by
  unfold shedding shedOf
  rw [senses.readingOf_eq i, ← senses.strain_eq i, ← congrFun senses.cell_eq i]
  rfl

/-- Links bind at the rate that its numbers have. -/
theorem binding_eq (i : start.alive) (up : Bool) :
    model.binding (postureAt motion t) i up = bindOf s i up :=
  congrArg₂ (fun (mark : Mark model.names) x => if model.linkLaw.strength = 0 then 0 else
    ((model.environment.adhesion.bindingRate : ℚ) : ℝ) *
      model.contacts.touch (model.environment.adhesion.reach : ℚ) x up *
        (model.environment.adhesion.sites - mark.links up : ℕ))
    (senses.mark_eq i) (senses.place_eq i)

/-- And they let go at the rate that its numbers have. -/
theorem unbinding_eq (i : start.alive) (up : Bool) :
    model.unbinding (postureAt motion t) i up = unbindOf s i up :=
  congrArg₂ (fun (mark : Mark model.names) x => (mark.links up : ℝ) *
    bellRate (model.environment.adhesion.unbindingRate : ℚ)
      (model.environment.adhesion.forceScale : ℚ) ‖model.linkLaw.force (mark.linkedAt up) x up‖)
    (senses.mark_eq i) (senses.place_eq i)

/-- The random events of a cell have the rates that its numbers have. -/
theorem hazard_eq (i : start.alive) (sort : model.names.Chance) :
    model.hazard (postureAt motion t) i sort = hazardOf s i sort := by
  cases sort
  exacts [senses.tumbling_eq i, senses.reacting_eq i _ _, senses.meeting_eq i _,
    senses.shedding_eq i _, senses.binding_eq i _, senses.unbinding_eq i _]

/-- The cell grows as its numbers have it. -/
theorem growing_eq (i : start.alive) : model.growing (postureAt motion t) i = growthOf s i := by
  unfold growthOf
  rw [senses.readingOf_eq i, ← senses.strain_eq i, ← senses.push_eq i]
  rfl

/-- The cell gains biomass so. -/
theorem gain_eq (i : start.alive) : model.coupled.gain (motion.instant start.t t) i =
    growthOf s i * (cellOf s.2 i).rest.B := by
  rw [Model.gain_eq, ← congrFun senses.cell_eq i]
  exact congrArg (· * _) (senses.growing_eq i)

/-- It lengthens so. -/
theorem elongation_eq (i : start.alive) :
    rateAt motion i t * (motion.cell t i).rest.L = growthOf s i * (cellOf s.2 i).rest.L := by
  rw [congrFun senses.cell_eq i]
  exact congrArg (· * _) (senses.growing_eq i)

/-- The rate of a rule is so. -/
theorem rate_eq (i : start.alive) (rule : Strain model.names → Option (Rule model.names)) :
    (model.strain (motion.cell t i).mark.strain).valueOf
      (model.coupled.reading (motion.instant start.t t) i)
      (model.coupled.gain (motion.instant start.t t) i)
      (rule (model.strain (motion.cell t i).mark.strain)) = rateOf s i (rule (strainAt i)) := by
  unfold rateOf
  rw [senses.gain_eq i, senses.readingOf_eq i, senses.strain_eq i]
  rfl

/-- Its chemistry is so. -/
theorem expression_eq (i : start.alive) (q : Fin model.names.species)
    (w : start.alive → Felt) :
    model.coupled.rules.expression (model.coupled.reading (motion.instant start.t t) i)
      (model.coupled.gain (motion.instant start.t t) i) q * (motion.cell t i).rest.B =
      changeOf w s (i, .species q) := by
  refine congrArg₂ (· * ·) (senses.rate_eq i fun strain => strain.expression q) ?_
  rw [congrFun senses.cell_eq i]

/-- It gives so. -/
theorem exchange_eq (i : start.alive) (k : Fin model.names.signals) :
    model.coupled.exchange (motion.instant start.t t) i k = givesOf s i k :=
  senses.rate_eq i fun strain => strain.exchange k

/-- It breaks down so. -/
theorem degradation_eq (i : start.alive) (k : Fin model.names.signals) :
    model.coupled.rules.degradation (model.coupled.reading (motion.instant start.t t) i) k *
      (motion.cell t i).rest.B = breaksOf s i k := by
  unfold breaksOf
  rw [senses.readingOf_eq i, ← senses.strain_eq i, ← congrFun senses.cell_eq i]
  rfl

/-- A cell stands in the way of the fluid as its numbers have it. -/
theorem standing_eq (answers : model.answers) (i : start.alive) :
    standing (motion.instant start.t t) i answers = standingOf answers s.2 i :=
  obstruction_congr answers (senses.rod_eq i) (by rw [← senses.holds_eq i]; rfl)
    (senses.place_eq i) (senses.crowdedBy_eq i) (senses.push_eq i)

/-- A cell pushes the fluid so. -/
theorem returning_eq (i : start.alive) :
    returning (motion.instant start.t t) i = returnOf s i := by
  unfold returning returnOf
  refine pushBack_congr (by rw [← senses.holds_eq i]; rfl) (senses.crowdedBy_eq i)
    (senses.place_eq i) (senses.swimming_eq i) (senses.push_eq i)

/-- **The fluid of a motion obeys its law if it flows as what the cells sense has it.** -/
theorem solves_iff : model.coupled.flow.Solves (start.t + t)
    (model.coupled.body (motion.instant start.t t)) (motion.u t) ↔
      motion.u t = (flowOf s (model.settings (start.t + t))).1 := by
  by_cases answers : model.answers
  · have finite := isFiniteMeasure_of_answers answers
    have same := congrArg₂
      (fun (cells : start.alive → Obstruction model.device) (pushes : start.alive → ℝ³) =>
        ∃ U : model.device.VelocityField, U.fst = motion.u t ∧
          Resisted (model.resistance.among cells).op model.freeMotions
            (model.push (start.t + t)).1.1 (Device.bare ((model.push (start.t + t)).2 -
              ∑ i, (cells i).spread (pushes i))) U)
      (funext (senses.standing_eq answers)) (funext senses.returning_eq)
    refine (Model.solves_iff (motion.instant start.t t) answers (start.t + t)).trans
      ((Iff.of_eq same).trans ?_)
    have flows := resisted_fluidMotionOf answers s (model.settings (start.t + t))
    exact ⟨fun ⟨U, U_eq, solves⟩ => U_eq.symm.trans
      (congrArg Device.pace ((existsUnique_motion answers s _).unique solves flows)),
        fun same => ⟨_, same.symm, flows⟩⟩
  · have law : model.coupled.flow = .given fun t => (model.fluid t).1 := ite_eq_right answers
    rw [law, flowOf_eq_fluid answers]
    rfl

end Senses

/-! ### An axis keeps its length -/

/-- **An axis whose numbers obey the laws keeps the length one.** -/
theorem unit_of_integrates {limits : model.Limits} {reach : ℝ}
    (inRange : InRange limits reach start) (sound : model.isSound) {s : ℝ → Sensed start}
    {w : ℝ → start.alive → Felt} {U : ℝ} (w_le : ∀ t ∈ Icc 0 T, ∀ i, ‖w t i‖ ≤ U) (T_nonneg : 0 ≤ T)
    (numbers : ∀ j, Integrates T (fun t => (s t).2 j) fun t => changeOf (w t) (s t) j)
    (unit : ∀ i, ‖axisOf (s 0).2 i‖ = 1) (t_mem : t ∈ Icc 0 T) (i : start.alive) :
    ‖axisOf (s t).2 i‖ = 1 := by
  -- the places stay in a ball
  have continuous : ContinuousOn (fun t => (s t).2) (Icc 0 T) :=
    continuousOn_pi.mpr fun j => (numbers j).continuousOn T_nonneg
  obtain ⟨R, R_le⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((continuous_placeOf inRange).comp_continuousOn continuous)
  -- and so does what the links of the cell do
  obtain ⟨P, P_le⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((continuous_pullOn inRange i).comp_continuousOn continuous)
  obtain ⟨A, A_nonneg, near⟩ := Contacts.exists_inner_turn_le (viscosity_pos model)
    (friction_nonneg model) limits.thinnest_pos (isRegular_of_isSound sound limits)
      (max (max R P) U) (fun j => (start.cell j).mark.who) i
  have law : Integrates T (fun t => axisOf (s t).2 i) fun t =>
      turnOf (s t).2 i (w t i).2 :=
    integrates_coordinates.mpr fun j => numbers (i, .axis j)
  refine law.norm_eq_one (unit i) A_nonneg (fun u u_mem => ?_) t_mem
  unfold turnOf
  split_ifs
  · rw [inner_zero_right, abs_zero]
    positivity
  · exact near _ (placeOf_mem (Alike.self inRange, (0, (s u).2))
      ((R_le u u_mem).trans ((le_max_left _ _).trans (le_max_left _ _)))) _
        ((P_le u u_mem).trans ((le_max_right _ _).trans (le_max_left _ _))) _
        (model.crowding_nonneg _ i) _
        ((norm_snd_le _).trans ((w_le u u_mem i).trans (le_max_right _ _))) _ rfl

/-- **Numbers that obey the laws are those of cells**, if they start so and no length, compression,
or amount is negative. -/
theorem isOfCells_of_integrates {limits : model.Limits} {reach : ℝ}
    (inRange : InRange limits reach start) (sound : model.isSound) {s : ℝ → Sensed start}
    {w : ℝ → start.alive → Felt} {U : ℝ} (w_le : ∀ t ∈ Icc 0 T, ∀ i, ‖w t i‖ ≤ U) (T_nonneg : 0 ≤ T)
    (numbers : ∀ j, Integrates T (fun t => (s t).2 j) fun t => changeOf (w t) (s t) j)
    (z_start : (s 0).2 = numbersOf start.cell)
    (nonneg : ∀ t ∈ Icc 0 T, ∀ j, ¬ j.2.IsSigned → 0 ≤ (s t).2 j) (t_mem : t ∈ Icc 0 T) :
    IsOfCells (s t).2 where
  unit := unit_of_integrates inRange sound w_le T_nonneg numbers
    (fun i => by rw [z_start]; exact (start.cell i).rest.unit_p) t_mem
  nonneg := nonneg t t_mem
  unpressed none i := by
    have still : ∀ u, changeOf (w u) (s u) (i, .compression) = 0 := fun u =>
      ite_eq_right (Bool.eq_false_iff.mp none)
    have law := (numbers (i, .compression)).eq t t_mem
    simp only [still, intervalIntegral.integral_zero, add_zero] at law
    rw [law, z_start]
    exact inRange.unpressed none i

/-! ### Numbers and signals make a motion -/

/-- **What cells with the numbers `z` sense** among the signals `p`. -/
noncomputable def sensedOf (p : ℝ → Fin model.names.signals → model.device.SoluteField)
    (z : ℝ → Number start → ℝ) (t : ℝ) : Sensed start :=
  (fun i k => model.exchangeKernel.read (cellOf (z t) i).rest (p t k).fst, z t)

/-- **The motion of cells with the numbers `z`**, among the signals `p`. -/
noncomputable def motionOf (p : ℝ → Fin model.names.signals → model.device.SoluteField)
    (z : ℝ → Number start → ℝ) : MotionFrom start where
  cell t := cellOf (z t)
  rod t i := (cellOf (z t) i).pressed
  g t := model.pushing (fun i => (start.cell i).mark) fun i => (cellOf (z t) i).pressed
  u t := (flowOf (sensedOf p z t) (model.settings (start.t + t))).1
  c := p

variable {p : ℝ → Fin model.names.signals → model.device.SoluteField} {z : ℝ → Number start → ℝ}
  {ρ : ℝ → start.alive → Fin model.names.signals → ℝ}

/-- The cells of such a motion sense what they are to sense. -/
theorem senses_motionOf (unit : ∀ i, ‖axisOf (z t) i‖ = 1)
    (read_nonneg : ∀ i k, 0 ≤ (sensedOf p z t).1 i k) :
    Senses (motionOf p z) t (sensedOf p z t) :=
  ⟨rfl, ⟨fun _ => rfl, fun _ => rfl⟩, unit, fun _ _ => rfl, read_nonneg⟩

/-- **Numbers and signals that obey the laws make a solution.** -/
theorem isSolution_motionOf (T_nonneg : 0 ≤ T) (pressed : ∀ i, (start.cell i).IsPressed)
    (unpressed : model.mechanics.enabled = false → ∀ i, (start.cell i).C = 0)
    (q_nonneg : ∀ i q, 0 ≤ (start.cell i).q q)
    (read_nonneg : ∀ t ∈ Icc 0 T, ∀ i k, 0 ≤ (sensedOf p z t).1 i k)
    (z_start : z 0 = numbersOf start.cell) (ofCells : ∀ t ∈ Icc 0 T, IsOfCells (z t))
    (numbers : ∀ j, Integrates T (fun t => z t j) fun t =>
      changeAt (model.settings (start.t + t)) (sensedOf p z t) j)
    (c_start : ∀ k, (p 0 k).fst = start.c k)
    (c_continuous : ∀ k, ContinuousOn (fun t => (p t k).fst) (Icc 0 T))
    (square_integrable : ∀ k, MemLp (fun t => p t k) 2 (volume.restrict (Icc 0 T)))
    (c_mem : ∀ k, ∀ᵐ t, t ∈ Icc 0 T → p t k ∈ model.device.solutes (model.level k
      (model.statement (start.t + t))
      (flowOf (sensedOf p z t) (model.settings (start.t + t))).1))
    (c_nonneg : ∀ k, ∀ t ∈ Icc 0 T, 0 ≤ (p t k).fst)
    (c_bounded : ∀ k, ∃ M, ∀ t ∈ Icc 0 T, ∀ᵐ x ∂model.device.volume, |(p t k).fst x| ≤ M)
    (transports : ∀ k φ, model.device.IsTestSolute 0 φ →
      Integrates T (fun t => ∫ x, (p t k).fst x * φ x ∂model.device.volume)
        fun t => model.coupled.transport ((motionOf p z).instant start.t t) k φ) :
    model.coupled.IsSolution T start (motionOf p z) := by
  have senses (t) (t_mem : t ∈ Icc 0 T) : Senses (motionOf p z) t (sensedOf p z t) :=
    senses_motionOf (ofCells t t_mem).unit (read_nonneg t t_mem)
  have yields (i : start.alive) : Integrates T (fun t => ((motionOf p z).cell t i).C)
      fun t => pressOf (z t) i :=
    (numbers (i, .compression)).congr_ae T_nonneg
      (fun t t_mem => ((ofCells t t_mem).compressionOf_eq i).symm) (.of_forall fun _ _ => rfl)
  exact
  { cell_start := by
      funext i
      change cellOf (z 0) i = _
      rw [z_start]
      exact cellOf_numbersOf (pressed i) (fun none => unpressed none i) rfl rfl rfl
        (q_nonneg i)
    c_start := c_start
    mark := fun _ _ _ => rfl
    radius := fun _ _ _ => rfl
    rod_x := fun _ _ _ => rfl
    rod_p := fun _ _ _ => rfl
    rod_r := fun _ _ _ => rfl
    rod_l := fun t _ i => (isPressed_cellOf (z t) i).l_eq
    C_nonneg := fun t _ i => compressionOf_nonneg (z t) i
    contact := fun _ _ _ => rfl
    flow := .of_forall fun t t_mem => (senses t t_mem).solves_iff.mpr rfl
    moves := fun i => (integrates_coordinates.mpr fun j => numbers (i, .place j)).congr T_nonneg
      fun t t_mem => ((velocity_eq ((motionOf p z).instant start.t t) i).trans
        ((senses t t_mem).drifting_eq i)).symm
    turns := fun i => (integrates_coordinates.mpr fun j => numbers (i, .axis j)).congr_ae T_nonneg
      (fun t t_mem => (ite_eq_left ((ofCells t t_mem).unit i)).symm) (.of_forall fun t t_mem =>
        ((turning_eq ((motionOf p z).instant start.t t) i).trans
          ((senses t t_mem).rotating_eq i)).symm)
    elongates := fun i => by
      refine ((numbers (i, .length)).add (yields i)).congr_ae T_nonneg (fun t t_mem => ?_)
        (.of_forall fun t t_mem => ?_)
      · exact congrArg (· + _) (max_eq_left ((ofCells t t_mem).nonneg (i, .length) not_false)).symm
      · rw [show model.coupled.elongation ((motionOf p z).instant start.t t) i =
          rateAt (motionOf p z) i t * ((motionOf p z).cell t i).rest.L from mul_right_comm _ _ _,
          (senses t t_mem).elongation_eq i]
        exact sub_add_cancel _ _
    yields := fun i => (yields i).congr T_nonneg fun t t_mem =>
      ((senses t t_mem).shortening_eq (ofCells t t_mem) i).symm
    expresses := fun i q => by
      refine (numbers (i, .species q)).congr_ae T_nonneg (fun t t_mem => ?_)
        (.of_forall fun t t_mem => ((senses t t_mem).expression_eq i q _).symm)
      exact (congrFun (numbersOf_cellOf (ofCells t t_mem)) (i, .species q)).symm
    species_nonneg := fun t _ i q =>
      div_nonneg (le_max_right _ _) (cellOf (z t) i).rest.B_pos.le
    chances := fun _ _ _ => rfl
    waits := fun i sort => (numbers (i, .waited sort)).congr T_nonneg fun t t_mem =>
      ((senses t t_mem).hazard_eq i sort).symm
    c_continuous := c_continuous
    square_integrable := square_integrable
    c_mem := c_mem
    c_nonneg := c_nonneg
    c_bounded := c_bounded
    transports := transports }

/-! ### A solution has numbers -/

section Solution

variable (solves : model.coupled.IsSolution T start motion)
  (unpressed : model.mechanics.enabled = false → ∀ i, (start.cell i).C = 0)
include solves unpressed

/-- **The cells of a solution are those that have its numbers.** -/
theorem cell_eq (t_mem : t ∈ Icc 0 T) : motion.cell t = cellOf (numbersOf (motion.cell t)) := by
  funext i
  exact (cellOf_numbersOf (solves.isPressed t_mem i)
    (fun none => C_eq solves none (unpressed none) t_mem i) (solves.radius t t_mem i)
    (solves.mark t t_mem i) (solves.chances t t_mem i)
    fun q => solves.species_nonneg t t_mem i q).symm

/-- The numbers of a solution are those of cells. -/
theorem isOfCells_isSolution (t_mem : t ∈ Icc 0 T) :
    IsOfCells (numbersOf (motion.cell t) : Number start → ℝ) :=
  isOfCells_numbersOf (solves.isPressed t_mem)
    (fun none => C_eq solves none (unpressed none) t_mem) (solves.species_nonneg t t_mem)

/-- **The cells of a solution sense its numbers** and what they read of its signals. -/
theorem senses_isSolution (t_mem : t ∈ Icc 0 T)
    (read_eq : ∀ i k, model.exchangeKernel.read (motion.cell t i).rest (motion.c t k).fst = ρ t i k)
    (read_nonneg : ∀ i k, 0 ≤ ρ t i k) : Senses motion t (ρ t, numbersOf (motion.cell t)) := by
  have same := cell_eq solves unpressed t_mem
  refine ⟨same, bears solves t_mem, fun i => (motion.cell t i).rest.unit_p, fun i k => ?_,
    read_nonneg⟩
  refine Eq.trans ?_ (read_eq i k)
  exact congrArg (fun cell : model.names.Cell => model.exchangeKernel.read cell.rest _)
    (congrFun same i).symm

/-- **The fluid of a solution flows** as what its cells sense has it. -/
theorem flow_isSolution
    (read_eq : ∀ t ∈ Icc 0 T, ∀ i k,
      model.exchangeKernel.read (motion.cell t i).rest (motion.c t k).fst = ρ t i k)
    (read_nonneg : ∀ t ∈ Icc 0 T, ∀ i k, 0 ≤ ρ t i k) : ∀ᵐ t, t ∈ Icc 0 T →
      motion.u t = (flowOf (ρ t, numbersOf (motion.cell t)) (model.settings (start.t + t))).1 := by
  filter_upwards [solves.flow] with t flowing t_mem
  exact (senses_isSolution solves unpressed t_mem (read_eq t t_mem)
    (read_nonneg t t_mem)).solves_iff.mp (flowing t_mem)

/-- **The numbers of a solution change at their rates.** -/
theorem numbers_isSolution (T_nonneg : 0 ≤ T)
    (read_eq : ∀ t ∈ Icc 0 T, ∀ i k,
      model.exchangeKernel.read (motion.cell t i).rest (motion.c t k).fst = ρ t i k)
    (read_nonneg : ∀ t ∈ Icc 0 T, ∀ i k, 0 ≤ ρ t i k) (j : Number start) :
    Integrates T (fun t => numbersOf (motion.cell t) j) fun t =>
      changeAt (model.settings (start.t + t)) (ρ t, numbersOf (motion.cell t)) j := by
  have senses (t) (t_mem : t ∈ Icc 0 T) : Senses motion t (ρ t, numbersOf (motion.cell t)) :=
    senses_isSolution solves unpressed t_mem (read_eq t t_mem) (read_nonneg t t_mem)
  have presses (t) (t_mem : t ∈ Icc 0 T) (i : start.alive) :=
    (senses t t_mem).shortening_eq (isOfCells_isSolution solves unpressed t_mem) i
  have flows := flow_isSolution solves unpressed read_eq read_nonneg
  obtain ⟨i, j | j | _ | _ | q | _⟩ := j
  · refine (integrates_coordinates.mp (drifts solves i) j).congr_ae T_nonneg (fun _ _ => rfl) ?_
    filter_upwards [flows] with t flowing t_mem
    rw [flowing t_mem]
    exact congrFun (congrArg WithLp.ofLp ((senses t t_mem).drifting_eq i)) j
  · refine (integrates_coordinates.mp (rotates solves i) j).congr_ae T_nonneg (fun _ _ => rfl) ?_
    filter_upwards [flows] with t flowing t_mem
    rw [flowing t_mem]
    exact congrFun (congrArg WithLp.ofLp ((senses t t_mem).rotating_eq i)) j
  · refine ((lengthens solves i).add
      ((solves.yields i).map (-ContinuousLinearMap.id ℝ ℝ))).congr_ae T_nonneg
        (fun t t_mem => ?_) (.of_forall fun t t_mem => ?_)
    · exact ((solves.isPressed t_mem i).l_eq.trans (sub_eq_add_neg _ _)).symm
    · rw [(senses t t_mem).elongation_eq i]
      refine Eq.trans ?_ (sub_eq_add_neg _ _).symm
      exact congrArg (_ + -·) (presses t t_mem i)
  · exact (solves.yields i).congr T_nonneg fun t t_mem => presses t t_mem i
  · exact (solves.expresses i q).congr T_nonneg fun t t_mem =>
      (senses t t_mem).expression_eq i q _
  · rename_i sort
    exact (solves.waits i sort).congr T_nonneg fun t t_mem => (senses t t_mem).hazard_eq i sort

end Solution

/-! ### The law of transport -/

/-- **Weights by which the cells of a document read and cover the space around them**: those of its
two tents, at the place that the numbers give each cell. -/
structure Weights.AreTents (weights : Weights start model.device.volume) : Prop where
  /-- a cell reads by the exchange kernel -/
  near_eq : ∀ z i, (weights.near z i).w = model.exchangeKernel.w (cellOf z i).rest
  /-- it covers space by the crowd kernel -/
  around_eq : ∀ z i, (weights.around z i).w = model.coupled.crowdKernel.w (cellOf z i).rest
  /-- the reservoirs are fed as the document says -/
  feed_eq : ∀ k, weights.feed k = model.device.fed (model.feed k)

variable {limits : model.Limits} {reach : ℝ} (inRange : InRange limits reach start)
  (sound : model.isSound) [IsFiniteMeasure model.device.volume]
  {weights : Weights start model.device.volume}

/-- **The law of transport of a covered document** is the weak equation of a signal that diffuses
among the cells as they let it, and that they change at their signal rate. -/
theorem transport_eq
    (tents : weights.AreTents) {s : Sensed start} (senses : Senses motion t s)
    {w : model.device.Flow} (flowing : motion.u t =ᵐ[model.device.volume] w.1)
    (k : Fin model.names.signals) {φ : ℝ³ → ℝ} (test : model.device.IsTestSolute 0 φ) :
    model.coupled.transport (motion.instant start.t t) k φ =
      (∫ x, ⟪(motion.c t k).fst x • w.1 x - slowedOf start k s.2 x • (motion.c t k).snd x, ∇ φ x⟫
          ∂model.device.volume) -
        0 * (∫ x, (motion.c t k).fst x * φ x ∂model.device.volume) -
        (∫ x, model.device.overflow w.1 x * ((motion.c t k).fst x * φ x) ∂model.device.volume) +
        ∫ x, (moving sound inRange weights).signalRate 2 s k (motion.c t k).fst x * φ x
          ∂model.device.volume := by
  have near_read (i : start.alive) (f : ℝ³ → ℝ) :
      model.exchangeKernel.read (motion.rod t i) f =
        ∫ x, (weights.near s.2 i).w x * f x ∂model.device.volume := by
    rw [tents.near_eq s.2 i, senses.rod_eq i]
    exact model.exchangeKernel.read_eq _ _
  -- flow and diffusion
  have spreads : ∫ x, ⟪(motion.c t k).fst x • motion.u t x -
      (model.coupled.D k * model.coupled.slowing (motion.rod t) (fun i => (motion.cell t i).mark) x)
        • (motion.c t k).snd x, ∇ φ x⟫ ∂model.device.volume =
      ∫ x, ⟪(motion.c t k).fst x • w.1 x - slowedOf start k s.2 x • (motion.c t k).snd x, ∇ φ x⟫
        ∂model.device.volume := by
    refine integral_congr_ae ?_
    have rods : motion.rod t = fun i => (cellOf s.2 i).pressed := funext senses.rod_eq
    have strains : (fun i => (motion.cell t i).mark.strain) = fun i => (start.cell i).mark.strain :=
      funext fun i => congrArg (fun cell => cell.mark.strain) (congrFun senses.cell_eq i)
    filter_upwards [flowing, coeFn_slowedOf k s.2] with x same slowed
    rw [same, slowed, rods]
    change ⟪_ - (_ * model.shareAmong _ (fun i => (motion.cell t i).mark.strain) x) • _, _⟫ = _
    rw [strains]
  -- what the cells break down
  have broken : ∫ x, model.coupled.loss (motion.instant start.t t) k x *
      (motion.c t k).fst x * φ x ∂model.device.volume =
      ∑ i, breaksOf s i k * ∫ x, (weights.around s.2 i).w x * ((motion.c t k).fst x * φ x)
        ∂model.device.volume := by
    have part (i : start.alive) : Integrable (fun x => breaksOf s i k *
        ((weights.around s.2 i).w x * ((motion.c t k).fst x * φ x))) model.device.volume :=
      ((test.integrable_mul (motion.c t k).fst).bdd_mul (c := (weights.around s.2 i).most)
        (weights.around s.2 i).measurable (.of_forall fun x => by
          rw [Real.norm_of_nonneg ((weights.around s.2 i).nonneg x)]
          exact (weights.around s.2 i).le_most x)).const_mul _
    simp only [← integral_const_mul]
    rw [← integral_finsetSum _ fun i _ => part i]
    refine integral_congr_ae (.of_forall fun x => ?_)
    unfold CoupledModel.loss
    simp only [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    have weight : model.coupled.crowdKernel.w (motion.rod t i) x = (weights.around s.2 i).w x := by
      rw [tents.around_eq s.2 i, senses.rod_eq i]
      rfl
    change _ * _ * model.coupled.crowdKernel.w (motion.rod t i) x * _ * _ = _
    rw [weight, ← senses.degradation_eq i k, mul_assoc, mul_assoc]
    rfl
  -- what runs over from the reservoirs, and what they are fed
  have same : motion.u t = w.1 := Lp.ext flowing
  have fed : ∫ x, (weights.feed k).w x * φ x ∂model.device.volume =
      ∑ j ∈ model.device.reservoirs.held, model.device.reservoirs.size j *
        (model.device.reservoirs.renewal j * model.feed k j *
          φ (model.device.reservoirs.mouth j)) := by
    rw [tents.feed_eq k]
    exact Device.integral_atMouths_mul (areApart (opensApart_of_isSound sound)) _ φ
  rw [(moving sound inRange weights).integral_signalRate_mul s k _ test.integrable_mul,
    zero_mul, sub_zero]
  unfold CoupledModel.transport
  refine (congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· - ·) (congrArg₂ (· - ·) spreads broken)
    (congrArg (fun u => ∫ x, model.device.overflow u x * ((motion.c t k).fst x * φ x)
      ∂model.device.volume) same)) fed.symm) (Finset.sum_congr rfl fun i _ => ?_ :
    _ = ∑ i, (max (givesOf s i k) 0 * (∫ x, (weights.near s.2 i).w x * φ x ∂model.device.volume) -
      max (-givesOf s i k) 0 / s.1 i k * (∫ x, (weights.near s.2 i).w x *
        ((motion.c t k).fst x * φ x) ∂model.device.volume)))).trans ?_
  · rw [senses.exchange_eq i k]
    change _ * model.exchangeKernel.read (motion.rod t i) φ - _ *
      (model.exchangeKernel.read (motion.rod t i) (fun x => (motion.c t k).fst x * φ x) /
        model.exchangeKernel.read (motion.rod t i) (motion.c t k).fst) = _
    have reads : model.exchangeKernel.read (motion.rod t i) (motion.c t k).fst = s.1 i k := by
      rw [← senses.read_eq i k, senses.rod_eq i]
      rfl
    rw [reads, near_read, near_read]
    ring
  · have regroup (a b o f x y : ℝ) (y_eq : y = x - b) :
        a - b - o + f + x = a - o + (y + f) := by
      rw [y_eq]
      ring
    exact regroup _ _ _ _ _ _ (Finset.sum_sub_distrib _ _)

end MicroSimulator.Model
