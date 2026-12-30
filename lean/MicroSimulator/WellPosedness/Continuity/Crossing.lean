module

public import MicroSimulator.WellPosedness.Continuity.HistoryPath /- advance, Passes -/

/-!
# Cells that grow cross their thresholds

A history depends continuously on its start where it crosses its thresholds cleanly,
`CoupledModel.CrossesCleanly`. One part of this is that a cell which reaches a threshold goes on
past it. This module proves that part from what the cell does at that instant.

* A cell that is lengthening when it reaches the length at which it divides is longer at once,
  `exists_past_divisionLength`. It lengthens if growth adds more than its load presses out of it,
  `lengthening`.
* A cell that has waited as long as was drawn for a random event has waited longer at once if the
  event has a positive rate, `exists_past_wait`.

Both rates are continuous in time, because what a cell senses is, so a rate that is positive at an
instant stays so for a while. `passes_of_rises` puts the two together.

The other part is that events of several cells at one instant do not disturb each other. What is due
to a cell depends on the cell alone, unless its joint lets go, `excessOf_congr`. So events are kept
apart wherever no cell to which one is due hangs by a joint, `keepsApart_of_free`.
-/

@[expose] public section

open MeasureTheory Set

namespace MicroSimulator.Model

open Document

variable {model : Model} {limits : model.Limits} {reach T : ℝ} {start : model.State}
  {motion : MotionFrom start}

/-- **How fast a cell gets longer** under its load: by its growth, less what the load presses out
of it. -/
noncomputable def lengthening (now : model.Posture) (i : now.alive) : ℝ :=
  model.growing now i * (now.cell i).rest.L - shortening now i

/-- What a posture says of a cell is what the state says whose posture it is. -/
theorem eq_of_settled (f : (now : model.Posture) → now.alive → ℝ) {state : model.State}
    {now : model.Posture} (same : now = settled state) (i : now.alive)
    (here : (i : Name) ∈ state.alive) : f now i = f (settled state) ⟨i, here⟩ := by
  subst same
  rfl

section Rates

variable (sound : model.isSound) (covered : model.isCovered)
  (inRange : InRange limits reach start) (T_nonneg : 0 ≤ T)
  (solves : model.coupled.IsSolution T start motion)
include sound covered inRange T_nonneg solves

/-- A cell gets longer at a rate that is continuous in time. -/
theorem continuousOn_lengthening (i : start.alive) :
    ContinuousOn (fun t => lengthening (postureAt motion t) i) (Icc 0 T) := by
  obtain ⟨s, continuous, senses, numbers⟩ := exists_senses sound covered inRange T_nonneg solves
  have varies : Continuous fun s : Sensed start =>
      growthOf s i * (cellOf s.2 i).rest.L - pressOf s.2 i :=
    ((locallyLipschitz_mul (locallyLipschitz_growthOf sound i)
      (((locallyLipschitz_lengthOf i).add (locallyLipschitz_compressionOf i)).add
        (locallyLipschitz_mul (.const 2) (locallyLipschitz_r i)))).sub
          (locallyLipschitz_pressOf sound i)).continuous.comp
            (Continuous.prodMk_right (Alike.self inRange))
  refine (varies.comp_continuousOn continuous).congr fun t t_mem => ?_
  have ofCells : IsOfCells (s t).2 :=
    numbers t ▸ isOfCells_isSolution solves inRange.unpressed t_mem
  exact congrArg₂ (· - ·) ((senses t t_mem).elongation_eq i)
    ((senses t t_mem).shortening_eq ofCells i)

/-- The rate of a random event is continuous in time. -/
theorem continuousOn_hazard (i : start.alive) (sort : model.names.Chance) :
    ContinuousOn (fun t => model.hazard (postureAt motion t) i sort) (Icc 0 T) := by
  obtain ⟨s, continuous, senses, _⟩ := exists_senses sound covered inRange T_nonneg solves
  have varies : Continuous fun s : Sensed start => hazardOf s i sort :=
    (locallyLipschitz_hazardOf sound i sort).continuous.comp
      (Continuous.prodMk_right (Alike.self inRange))
  exact (varies.comp_continuousOn continuous).congr fun t t_mem =>
    (senses t t_mem).hazard_eq i sort

omit sound covered inRange in
/-- The length of a cell under its load changes at that rate. -/
theorem integrates_length (i : start.alive) :
    Integrates T (fun t => (motion.cell t i).pressed.l) fun t =>
      lengthening (postureAt motion t) i := by
  refine ((lengthens solves i).add
    ((solves.yields i).map (-ContinuousLinearMap.id ℝ ℝ))).congr_ae T_nonneg
      (fun t t_mem => ?_) (.of_forall fun t _ => (sub_eq_add_neg _ _).symm)
  exact ((solves.isPressed t_mem i).l_eq.trans (sub_eq_add_neg _ _)).symm

end Rates

section Crossing

variable (sound : model.isSound) (covered : model.isCovered)
  (inRange : InRange limits reach start) {draws : Draws model.names.Chance} (i : start.alive)
include sound covered inRange

/-- **A cell that is lengthening is longer at once.** -/
theorem exists_longer (longer : 0 < lengthening (settled start) i) :
    ∃ δ > 0, ∀ t ∈ Ioc 0 δ,
      (start.cell i).pressed.l < ((advance start t).cell i).pressed.l := by
  have solves := isSolution_solutionOf sound covered inRange zero_le_one
  have same := postureAt_zero sound covered ⟨reach, inRange⟩ zero_le_one solves
  obtain ⟨δ, ⟨δ_pos, δ_le⟩, more⟩ := (integrates_length zero_le_one solves i).exists_lt one_pos
    (continuousOn_lengthening sound covered inRange zero_le_one solves i)
      (longer.trans_eq (eq_of_settled lengthening same i i.2).symm)
  refine ⟨δ, δ_pos, fun t t_mem => ?_⟩
  have now : t ∈ Icc (0 : ℝ) 1 := ⟨t_mem.1.le, t_mem.2.trans δ_le⟩
  have first := eq_of_settled (fun now i => (now.cell i).pressed.l) same i i.2
  have second := eq_of_settled (fun now i => (now.cell i).pressed.l)
    (postureAt_eq_advance sound covered inRange solves now) i i.2
  exact (first.symm.trans_lt (more t t_mem)).trans_eq second

/-- **A cell that is lengthening when it reaches the length at which it divides goes past it.** -/
theorem exists_past_divisionLength (due : 0 ≤ excessOf draws start i (.inl .divisionLength))
    (longer : 0 < lengthening (settled start) i) :
    ∃ δ > 0, ∀ t ∈ Ioc 0 δ, 0 < excessOf draws (advance start t) i (.inl .divisionLength) := by
  have solves := isSolution_solutionOf sound covered inRange zero_le_one
  have same := postureAt_zero sound covered ⟨reach, inRange⟩ zero_le_one solves
  obtain ⟨δ, ⟨δ_pos, δ_le⟩, more⟩ := (integrates_length zero_le_one solves i).exists_lt one_pos
    (continuousOn_lengthening sound covered inRange zero_le_one solves i)
      (longer.trans_eq (eq_of_settled lengthening same i i.2).symm)
  have margin (t : ℝ) (now : t ∈ Icc (0 : ℝ) 1) :
      excessOf draws (advance start t) i (.inl .divisionLength) =
        (model.strain (start.cell i).mark.strain).divisionLength.elim (-1) fun _ =>
          min (((solutionOf start 1).cell t i).pressed.l - (start.cell i).mark.divisionLength)
            (((solutionOf start 1).cell t i).pressed.l - 2 * (start.cell i).rest.r) := by
    rw [← excess_eq_excessOf (postureAt_eq_advance sound covered inRange solves now) i,
      ← solves.mark t now i, ← solves.radius t now i]
    rfl
  have at_start := margin 0 ⟨le_rfl, zero_le_one⟩
  rw [advance_zero sound covered inRange] at at_start
  refine ⟨δ, δ_pos, fun t t_mem => ?_⟩
  have longer := more t t_mem
  rw [margin t ⟨t_mem.1.le, t_mem.2.trans δ_le⟩]
  rw [at_start] at due
  revert due
  cases (model.strain (start.cell i).mark.strain).divisionLength with
  | none => exact fun due => absurd due (by simp)
  | some =>
    simp only [Option.elim_some, le_min_iff, lt_min_iff]
    intro due
    exact ⟨by linarith [due.1], by linarith [due.2]⟩

/-- **A cell that has waited as long as was drawn has waited longer at once**, if the event for
which it waits has a positive rate. -/
theorem exists_past_wait {sort : model.names.Chance}
    (due : 0 ≤ excessOf draws start i (.inr sort))
    (passes : 0 < model.hazard (settled start) i sort) :
    ∃ δ > 0, ∀ t ∈ Ioc 0 δ, 0 < excessOf draws (advance start t) i (.inr sort) := by
  have solves := isSolution_solutionOf sound covered inRange zero_le_one
  have same := postureAt_zero sound covered ⟨reach, inRange⟩ zero_le_one solves
  obtain ⟨δ, ⟨δ_pos, δ_le⟩, more⟩ := (solves.waits i sort).exists_lt one_pos
    (continuousOn_hazard sound covered inRange zero_le_one solves i sort)
      (passes.trans_eq (eq_of_settled (model.hazard · · sort) same i i.2).symm)
  have excess (t : ℝ) (now : t ∈ Icc (0 : ℝ) 1) :
      excessOf draws (advance start t) i (.inr sort) =
        ((solutionOf start 1).cell t i).waited sort - draws.wait i (start.cell i) sort := by
    rw [← excess_eq_excessOf (postureAt_eq_advance sound covered inRange solves now) i]
    unfold Draws.wait
    rw [← solves.chances t now i]
    rfl
  have at_start := excess 0 ⟨le_rfl, zero_le_one⟩
  rw [advance_zero sound covered inRange] at at_start
  refine ⟨δ, δ_pos, fun t t_mem => ?_⟩
  rw [excess t ⟨t_mem.1.le, t_mem.2.trans δ_le⟩]
  linarith [more t t_mem]

/-- **A cell comes to a cause of an event from below** at a rate that is positive when it gets
there. It is known of two causes: the length at which a cell divides, and the wait for a random
event. -/
def Rises (state : model.State) (i : state.alive) : model.Condition ⊕ model.names.Chance → Prop
  | .inl .divisionLength => 0 < lengthening (settled state) i
  | .inr sort => 0 < model.hazard (settled state) i sort
  | _ => False

/-- **A state passes its events** if each that is due has one cause, to which the cell rises, and is
not on an edge. -/
theorem passes_of_rises (ready : ∀ i : start.alive, IsDueTo draws start i →
    ∃ cause, (∀ other, 0 ≤ excessOf draws start i other → other = cause) ∧
      ¬ IsOnEdge draws start i cause ∧ Rises start i cause) : Passes draws start := by
  intro name due
  obtain ⟨cause, one, decided, rises⟩ := ready ⟨name, due.mem⟩ due
  have past : 0 ≤ excessOf draws start name cause := by
    obtain ⟨other, past⟩ := due
    exact one other past ▸ past
  refine ⟨cause, one, fun i own => ?_, ?_⟩
  · obtain rfl : i = ⟨name, due.mem⟩ := Subtype.ext own
    exact decided
  · match cause, rises with
    | .inl .divisionLength, rises =>
      exact exists_past_divisionLength sound covered inRange ⟨name, due.mem⟩ past rises
    | .inr _, rises => exact exists_past_wait sound covered inRange ⟨name, due.mem⟩ past rises

end Crossing

/-! ### Events at one instant -/

section Apart

variable {state state' : model.State} {draws : Draws model.names.Chance} {name : Name}

/-- **What is due to a cell depends on the cell alone**, the time, and the signals, unless its joint
lets go. -/
theorem excessOf_congr (clock : state.t = state'.t) (signals : state.c = state'.c)
    (same : look state name = look state' name) {cause : model.Condition ⊕ model.names.Chance}
    (other : cause ≠ .inl .joint) :
    excessOf draws state name cause = excessOf draws state' name cause := by
  by_cases here : name ∈ state.alive
  · have here' : name ∈ state'.alive := mem_of_look (same.symm.trans (look_of_mem here))
    have cell_eq : state.cell ⟨name, here⟩ = state'.cell ⟨name, here'⟩ :=
      Option.some.inj ((look_of_mem here).symm.trans (same.trans (look_of_mem here')))
    have reading_eq : model.reading (settled state) ⟨name, here⟩ =
        model.reading (settled state') ⟨name, here'⟩ := by
      simp only [reading, settled, clock, signals, cell_eq]
    rw [excessOf_eq ⟨name, here⟩, excessOf_eq ⟨name, here'⟩]
    cases cause with
    | inr sort =>
      exact congrArg (fun cell => cell.waited sort - draws.wait name cell sort) cell_eq
    | inl kind =>
      have strain_eq : model.strainOf (settled state) ⟨name, here⟩ =
          model.strainOf (settled state') ⟨name, here'⟩ :=
        congrArg (fun cell : model.names.Cell => model.strain cell.mark.strain) cell_eq
      change model.margin (settled state) ⟨name, here⟩ kind =
        model.margin (settled state') ⟨name, here'⟩ kind
      cases kind with
      | joint => exact absurd rfl other
      | death | change => simp only [margin, strain_eq, reading_eq]
      | divisionLength | divisionCondition | detach =>
        simp only [margin, strain_eq, reading_eq]
        simp only [settled, cell_eq]
  · have gone : name ∉ state'.alive := fun here' =>
      here (mem_of_look (same.trans (look_of_mem here')))
    cases cause <;> simp only [excessOf, marginOf, dite_eq_right here, dite_eq_right gone]

/-- A joint that a cell does not have is not pulled apart. -/
theorem marginOf_joint_of_free (i : state.alive) (free : (state.cell i).mark.tips.upper = none) :
    marginOf state i .joint < 0 := by
  rw [marginOf_eq]
  refine not_le.mp fun past => ?_
  obtain ⟨_, held, _⟩ := Contacts.exists_of_past (contacts := model.contacts)
    (who := fun j => (state.cell j).mark.who) (x := fun j => (state.cell j).pressed.place)
      (i := i) past
  have held : (state.cell i).mark.tips.upper.isSome := held
  rw [free] at held
  exact absurd held (by simp)

/-- **Events at one instant are kept apart where no joint is in question**: where no cell to which
an event is due is joined to another by its upper tip. -/
theorem keepsApart_of_free (inRange : InRange limits reach state)
    (free : ∀ i : state.alive, IsDueTo draws state i → (state.cell i).mark.tips.upper = none) :
    KeepsApart draws state := by
  intro name due other different due' cause
  have same := look_leave_other inRange due due' different.symm
  by_cases joint : cause = .inl .joint
  · subst joint
    have here := mem_of_look (same.trans (look_of_mem due'.mem))
    have cell_eq := Option.some.inj
      ((look_of_mem here).symm.trans (same.trans (look_of_mem due'.mem)))
    have upper := free ⟨other, due'.mem⟩ due'
    exact iff_of_false
      (not_le.mpr (marginOf_joint_of_free ⟨other, here⟩ (by rw [cell_eq]; exact upper)))
      (not_le.mpr (marginOf_joint_of_free ⟨other, due'.mem⟩ upper))
  · exact iff_of_eq (congrArg (0 ≤ ·)
      (excessOf_congr (leave_t draws) leave_c same joint))

end Apart

end MicroSimulator.Model
