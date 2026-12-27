module

public import MicroSimulator.WellPosedness.Uniqueness.Between /- isCourse_isSolution, exists_weight -/

/-!
# Events have a first time

An event ends a stretch at the first time that a condition is met. There is such a time if the times
at which some condition is met form a closed set, and they do if every margin varies continuously
while the colony moves. `Model.isClosed_due` proves this for a sound document.

A margin is a function of what a cell reads, and `Expression.locallyLipschitz_margin` says that it
varies continuously with that. What a cell reads varies continuously in time: its numbers are
integrals, and the amounts of the signals follow Duhamel's equation, whose solutions do not jump.
-/

@[expose] public section

open MeasureTheory Set

namespace MicroSimulator

namespace Model

open Document

variable {model : Model} {start : model.State} {limits : model.Limits} {reach T : ℝ}
  {motion : MotionFrom start}

/-! ### Margins are continuous in what is sensed -/

/-- The margin of a condition that the strain of a cell may state, where the cell senses `s`. -/
noncomputable def conditionOf (s : Sensed start) (i : start.alive)
    (condition : Option (Rule model.names)) : ℝ :=
  (strainAt i).marginOf (readingOf s i) condition

/-- **The margin of each condition** of a cell that senses `s`. -/
noncomputable def marginAt (s : Sensed start) (i : start.alive) : model.Condition → ℝ
  | .divisionLength => (strainAt i).divisionLength.elim (-1) fun _ =>
    min ((cellOf s.2 i).pressed.l - (start.cell i).mark.divisionLength)
      ((cellOf s.2 i).pressed.l - 2 * (start.cell i).rest.r)
  | .divisionCondition => min (conditionOf s i (strainAt i).divisionCondition)
    ((cellOf s.2 i).pressed.l - 2 * (start.cell i).rest.r)
  | .death => conditionOf s i (strainAt i).death
  | .change k => conditionOf s i ((strainAt i).changeCondition k)
  | .joint => model.contacts.past (fun j => (start.cell j).mark.who) (placeOf s.2) i
  | .detach up => model.slipping (start.cell i).mark (placeOf s.2 i) up

/-- The margins of a motion are those of what its cells sense. -/
theorem margin_eq {t : ℝ} {s : Sensed start} (senses : Senses motion t s) (i : start.alive)
    (kind : model.Condition) : model.margin (postureAt motion t) i kind = marginAt s i kind := by
  have cell_eq : (postureAt motion t).cell i = cellOf s.2 i := congrFun senses.cell_eq i
  have strain_eq : model.strainOf (postureAt motion t) i = strainAt i := senses.strain_eq i
  have condition_eq (condition : Option (Rule model.names)) :
      (strainAt i).marginOf (model.reading (postureAt motion t) i) condition =
        conditionOf s i condition := by
    unfold conditionOf
    rw [senses.readingOf_eq i]
    rfl
  cases kind with
  | joint =>
    exact congrArg₂ (fun who x => model.contacts.past who x i) (funext senses.who_eq)
      (funext senses.place_eq)
  | detach up =>
    exact congrArg₂ (model.slipping · · up) (senses.mark_eq i) (senses.place_eq i)
  | divisionLength | divisionCondition =>
    simp only [margin, marginAt, strain_eq, condition_eq, cell_eq]
    rfl
  | death | change =>
    simp only [margin, marginAt, strain_eq, condition_eq]

/-- **How far a cell that senses `s` is past a cause** of an event: a condition, or the wait for its
next random event of a sort. -/
noncomputable def excessAt (draws : Draws model.names.Chance) (s : Sensed start) (i : start.alive) :
    model.Condition ⊕ model.names.Chance → ℝ
  | .inl kind => marginAt s i kind
  | .inr sort => s.2 (i, .waited sort) - draws.wait i (start.cell i) sort

/-- In a motion it is as far past as its numbers have it. -/
theorem excess_eq {draws : Draws model.names.Chance} {t : ℝ} {s : Sensed start}
    (senses : Senses motion t s) (i : start.alive) (cause : model.Condition ⊕ model.names.Chance) :
    model.events.excess draws (postureAt motion t) i cause = excessAt draws s i cause := by
  cases cause with
  | inl kind => exact margin_eq senses i kind
  | inr sort =>
    have cell_eq : (postureAt motion t).cell i = cellOf s.2 i := congrFun senses.cell_eq i
    change ((postureAt motion t).cell i).waited sort -
      draws.wait i ((postureAt motion t).cell i) sort = _
    rw [cell_eq]
    rfl

section Margins

variable (sound : model.isSound)
include sound

/-- The margin of a sound condition varies continuously. -/
theorem locallyLipschitz_conditionOf (i : start.alive) {condition : Option (Rule model.names)}
    (holds : condition.all fun rule =>
      rule.isSoundCondition ((strainAt i).rules (rangeAt i) none)) :
    LocallyLipschitz fun p : Alike limits reach start × Sensed start =>
      conditionOf (start := p.1.state) p.2 i condition := by
  unfold conditionOf
  simp only [strainAt_alike]
  cases condition with
  | none => exact .const _
  | some rule =>
    have reads := readsOf (limits := limits) (reach := reach) sound i
    exact Expression.locallyLipschitz_margin reads.levels_nonneg
      (reads.known (absent := none) (by simp) fun _ mem => reads.growthRate (by simp) mem) holds

/-- **Every margin varies continuously** with the colony and with what its cells sense. -/
theorem continuous_marginAt_alike (i : start.alive) (kind : model.Condition) :
    Continuous fun p : Alike limits reach start × Sensed start =>
      marginAt (start := p.1.state) p.2 i kind := by
  have strain := isSound_strain sound (start.cell i).mark.strain
  obtain ⟨division, death⟩ := And.intro (Strain.facts strain).divisionCondition
    (Strain.facts strain).death
  have length : Continuous fun p : Alike limits reach start × Sensed start =>
      (cellOf (start := p.1.state) p.2.2 i).pressed.l := by
    simp only [pressed_cellOf_l]
    exact (locallyLipschitz_lengthOf i).continuous
  have room : Continuous fun p : Alike limits reach start × Sensed start =>
      (cellOf (start := p.1.state) p.2.2 i).pressed.l - 2 * (p.1.cell i).rest.r :=
    length.sub (continuous_const.mul (locallyLipschitz_r i).continuous)
  have divisionLength : Continuous fun p : Alike limits reach start × Sensed start =>
      (p.1.cell i).mark.divisionLength :=
    (LipschitzWith.prod_fst.comp (LipschitzWith.prod_snd.comp
      (Alike.lipschitz_coordinates i))).continuous
  unfold marginAt
  simp only [strainAt_alike]
  cases kind with
  | divisionLength =>
    cases (strainAt i).divisionLength with
    | none => exact continuous_const
    | some => exact (length.sub divisionLength).min room
  | divisionCondition =>
    exact (locallyLipschitz_conditionOf sound i division).continuous.min room
  | death => exact (locallyLipschitz_conditionOf sound i death).continuous
  | change k =>
    exact (locallyLipschitz_conditionOf sound i ((Strain.facts strain).change k)).continuous
  | joint =>
    simp only [Alike.who_eq]
    exact (Contacts.continuous_past model.contacts (fun j => (start.cell j).mark.who) i).comp
      (locallyLipschitz_placeOf (limits := limits) (reach := reach)).continuous
  | detach up =>
    unfold slipping
    simp only [Alike.links_eq]
    split_ifs
    · exact continuous_const
    · exact (model.linkLaw.locallyLipschitz_tension
        ((LipschitzWith.eval i).locallyLipschitz.comp locallyLipschitz_placeOf)
          ((LipschitzWith.eval up).locallyLipschitz.comp (locallyLipschitz_linkedAt i))
            up).continuous.sub continuous_const

/-- Every margin of one colony varies continuously with what its cells sense. -/
theorem continuous_marginAt (inRange : InRange limits reach start) (i : start.alive)
    (kind : model.Condition) :
    Continuous fun s : Sensed start => marginAt s i kind :=
  (continuous_marginAt_alike sound i kind).comp
    (Continuous.prodMk_right (Alike.self inRange))

end Margins

/-! ### What is sensed is continuous in time -/

/-- **What the cells sense varies continuously** in a solution, their own numbers among it. -/
theorem exists_senses (sound : model.isSound) (covered : model.isCovered)
    (inRange : InRange limits reach start) (T_nonneg : 0 ≤ T)
    (solves : model.coupled.IsSolution T start motion) :
    ∃ s : ℝ → Sensed start, ContinuousOn s (Icc 0 T) ∧
      (∀ t ∈ Icc 0 T, Senses motion t (s t)) ∧ ∀ t, (s t).2 = numbersOf (motion.cell t) := by
  have reads (t) (t_mem : t ∈ Icc 0 T) (i k) :=
    read_nonneg (solves.c_nonneg k t t_mem) (motion.cell t i).rest
  let s (t : ℝ) : Sensed start :=
    (fun i k => model.exchangeKernel.read (motion.cell t i).rest (motion.c t k).fst,
      numbersOf (motion.cell t))
  refine ⟨s, ?_, fun t t_mem => senses_isSolution (ρ := fun t => (s t).1) solves
    inRange.unpressed t_mem (fun _ _ => rfl) (reads t t_mem), fun _ => rfl⟩
  rcases isEmpty_or_nonempty (Fin model.names.signals) with none | ⟨⟨k₀⟩⟩
  · refine (continuousOn_const (c := fun _ => isEmptyElim)).prodMk
      (continuousOn_pi.mpr fun j => ?_) |>.congr fun t _ =>
        Prod.ext (funext fun _ => funext isEmptyElim) rfl
    exact (numbers_isSolution (ρ := fun t => (s t).1) solves inRange.unpressed T_nonneg
      (fun _ _ _ _ => rfl) reads j).continuousOn T_nonneg
  · have bounded := isBounded_device sound k₀
    have finite : IsFiniteMeasure model.device.volume := model.device.isFiniteMeasure_volume bounded
    obtain ⟨weights, tents⟩ := exists_weights bounded start
    have course := isCourse_isSolution inRange sound tents covered bounded T_nonneg solves
    obtain ⟨R, within⟩ := course.exists_le T_nonneg
    refine (((moving sound inRange weights).isLipschitzWithin_senses R).continuousOn_comp
      (course.continuousOn_contents T_nonneg) within).congr fun t t_mem => ?_
    refine Eq.trans ?_ (senses_contents inRange sound tents isProgram_statement
      (fun k => solves.c_nonneg k t t_mem) _).symm
    exact congrArg (fun cell : start.alive → model.names.Cell =>
      ((fun i k => model.exchangeKernel.read (cell i).rest (motion.c t k).fst),
        numbersOf (motion.cell t)))
        (cell_eq solves inRange.unpressed t_mem)

/-! ### The times at which an event is due -/

/-- There are finitely many kinds of condition. -/
instance : Finite model.Condition := by
  refine Finite.of_injective
    (β := Option (Option (Option (Option (Fin model.mostChanges ⊕ Bool)))))
    (fun kind => match kind with
      | .divisionLength => none | .divisionCondition => some none | .death => some (some none)
      | .joint => some (some (some none)) | .change k => some (some (some (some (.inl k))))
      | .detach up => some (some (some (some (.inr up))))) ?_
  intro a b
  cases a <;> cases b <;> simp

/-- **The times at which an event is due are closed.** -/
theorem isClosed_due {draws : Draws model.names.Chance} (sound : model.isSound)
    (covered : model.isCovered) (inRange : InRange limits reach start) (T_nonneg : 0 ≤ T)
    (solves : model.coupled.IsSolution T start motion) :
    IsClosed {t ∈ Icc 0 T | ∃ i, model.events.IsDue draws (postureAt motion t) i} := by
  obtain ⟨s, continuous, senses, _⟩ := exists_senses sound covered inRange T_nonneg solves
  have same : {t ∈ Icc 0 T | ∃ i, model.events.IsDue draws (postureAt motion t) i} =
      ⋃ i : start.alive, ⋃ cause : model.Condition ⊕ model.names.Chance,
        {t ∈ Icc 0 T | 0 ≤ excessAt draws (s t) i cause} := by
    ext t
    simp only [mem_ofPred_eq, mem_iUnion]
    constructor
    · rintro ⟨t_mem, i, cause, past⟩
      exact ⟨i, cause, t_mem, (excess_eq (senses t t_mem) i cause) ▸ past⟩
    · rintro ⟨i, cause, t_mem, past⟩
      exact ⟨t_mem, i, cause, past.trans_eq (excess_eq (senses t t_mem) i cause).symm⟩
  rw [same]
  refine isClosed_iUnion_of_finite fun i => isClosed_iUnion_of_finite fun cause => ?_
  have varies : Continuous fun s : Sensed start => excessAt draws s i cause := by
    cases cause with
    | inl kind => exact continuous_marginAt sound inRange i kind
    | inr sort => exact ((continuous_apply _).comp continuous_snd).sub continuous_const
  exact (varies.comp_continuousOn continuous).preimage_isClosed_of_isClosed isClosed_Icc
    isClosed_Ici

end Model

end MicroSimulator
