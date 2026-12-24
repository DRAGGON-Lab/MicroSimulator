module

public import MicroSimulator.Coupling.History.OneHistory /- Proceeds, existsUnique_stop -/
public import MicroSimulator.WellPosedness.Uniqueness.Due /- isClosed_due -/

/-!
# A valid document has one history

`Model.existsUnique_reaches` is the first of the three demands of well-posedness, for every document
that passes validation: from each state that the model may start from, and for almost all draws, it
reaches exactly one state at every time.

The draws left out are those in which some cell would wait no time at all for a random event, or in
which the waits of one cell add up to a finite time. They have probability zero. For the others a
colony in range is a good state in the sense of `CoupledModel.Proceeds`, and each of the five facts
asked for there is a theorem about documents. There is one motion from it by `Between`, a first
time at which an event is due by `Due`, a colony in range after the event by `Passage`, and a bound
on the number of events by `Bounds`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set

namespace MicroSimulator

namespace Model

open Document

variable {model : Model} {draws : Draws model.names.Chance}

/-- An event takes no time. -/
theorem jump_t (now : model.Posture) (i : now.alive) (u : ℕ → unitInterval) :
    (model.jump now i u).t = now.t := by
  unfold jump
  dsimp only
  split_ifs <;> rfl

/-- So does a random event. -/
theorem after_t (now : model.Posture) (i : now.alive) :
    (model.events.after draws now i).t = now.t := by
  unfold Events.after
  split_ifs
  exacts [jump_t _ _ _, model.chance_t _ _ _ _, rfl]

/-- **A sound document goes on** from every colony in range, for draws whose waits do not run
out. -/
theorem proceeds (sound : model.isSound) (covered : model.coversDevice)
    (endless : draws.IsEndless) (limits : model.Limits) :
    model.coupled.Proceeds draws fun state => ∃ reach, InRange limits reach state where
  exists_isSolution := fun _ ⟨_, inRange⟩ _ T_nonneg =>
    exists_isSolution sound covered inRange T_nonneg
  posture_eq := fun _ ⟨_, inRange⟩ _ _ _ solves solves' _ t_mem =>
    posture_eq_of_isSolution sound covered inRange (t_mem.1.trans t_mem.2) solves solves' t_mem
  isClosed_due := fun _ ⟨_, inRange⟩ _ _ T_nonneg solves =>
    isClosed_due sound covered inRange T_nonneg solves
  jump := fun _ ⟨_, inRange⟩ _ _ T_nonneg solves _ next => by
    have within := inRange_postureAt solves sound inRange ⟨T_nonneg, le_rfl⟩
    exact ⟨⟨_, within.after next.1⟩, after_t _ _⟩
  exists_card_le := fun _ ⟨_, inRange⟩ T => by
    obtain ⟨_, most, bound⟩ := exists_bound sound covered endless inRange T
    exact ⟨most, fun N stretch joined short => (bound N stretch joined short).1⟩

/-- A valid document is sound once its assignments are written out, and its device is covered. -/
theorem isSound_of_validates (valid : model.validates) :
    model.resolved.isSound ∧ model.resolved.coversDevice := by
  obtain ⟨rest, sound⟩ := Bool.and_eq_true_iff.mp valid
  obtain ⟨_, cover⟩ := Bool.and_eq_true_iff.mp rest
  simp only [isCovered, Bool.and_eq_true] at cover
  exact ⟨sound, by tauto⟩

/-- **A sound document has one history**: from each start, and for almost all draws, it reaches
exactly one state at every time. -/
theorem existsUnique_reaches (sound : model.isSound) (covered : model.coversDevice) :
    ∀ start ∈ model.starts, ∀ᵐ draws ∂Draws.law, ∀ T ≥ start.t,
      ∃! stop, model.coupled.Reaches draws start T stop := by
  intro start allowed
  obtain ⟨limits, reach, inRange⟩ := IsStart.exists_inRange sound allowed
  filter_upwards [Draws.ae_isEndless] with draws endless T later
  exact (proceeds sound covered endless limits).existsUnique_stop ⟨reach, inRange⟩ later

end Model

end MicroSimulator
