module

public import MicroSimulator.Coupling.OneHistory /- Proceeds, existsUnique_stop -/
public import MicroSimulator.Document.Due /- isClosed_due -/

/-!
# A valid document has one history

`Model.existsUnique_reaches` is the first of the three demands of well-posedness, for every document
that passes validation: from each state that the model may start from, and for almost all draws, it
reaches exactly one state at every time.

The draws left out are those in which some cell would wait no time at all for a random event. They
have probability zero. For the others a colony in range is a good state in the sense of
`CoupledModel.Proceeds`, and each of the five facts asked for there is a theorem about documents.
There is one motion from it by `Between`, a first time at which an event is due by `Due`, a colony
in range after the event by `Passage`, and a bound on the number of events by `Bounds`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set

namespace MicroSimulator

/-- **Almost all draws have only positive waits.** -/
theorem Draws.ae_waits_pos : ∀ᵐ draws ∂Draws.law, ∀ name, 0 < (draws name).1 := by
  refine ae_all_iff.mpr fun name => ?_
  have probability := isProbabilityMeasure_expMeasure one_pos
  have wait : ∀ᵐ x ∂(expMeasure 1).prod
      (Measure.infinitePi fun _ : ℕ => (volume : Measure unitInterval)), 0 < x.1 := by
    refine Measure.quasiMeasurePreserving_fst.ae (p := fun x : ℝ => 0 < x) ?_
    have positive : ∀ᵐ x : ℝ ∂volume, x ≠ 0 := by simp [ae_iff]
    refine (ae_withDensity_iff (measurable_exponentialPDFReal 1).ennreal_ofReal).mpr ?_
    filter_upwards [positive] with x x_ne some
    by_contra not_pos
    exact some (exponentialPDF_of_neg (lt_of_le_of_ne (not_lt.mp not_pos) x_ne))
  exact (measurePreserving_eval_infinitePi (fun _ : Name × ℕ => (expMeasure 1).prod
    (Measure.infinitePi fun _ : ℕ => (volume : Measure unitInterval)))
      name).quasiMeasurePreserving.ae wait

namespace Model

open Document

variable {model : Model} {draws : Draws}

/-- An event takes no time. -/
theorem jump_t (now : model.Posture) (i : now.alive) (u : ℕ → unitInterval) :
    (model.jump now i u).t = now.t := by
  unfold jump
  dsimp only
  split_ifs <;> rfl

/-- **A sound document goes on** from every colony in range, for draws whose waits are positive. -/
theorem proceeds (sound : model.isSound) (covered : model.coversDevice)
    (waits : ∀ name, 0 < (draws name).1) (limits : model.Limits) :
    model.coupled.Proceeds draws fun state => ∃ reach, InRange limits reach state where
  exists_isSolution := fun _ ⟨_, inRange⟩ _ T_nonneg =>
    exists_isSolution sound covered inRange T_nonneg
  posture_eq := fun _ ⟨_, inRange⟩ _ _ _ solves solves' _ t_mem =>
    posture_eq_of_isSolution sound covered inRange (t_mem.1.trans t_mem.2) solves solves' t_mem
  isClosed_due := fun _ ⟨_, inRange⟩ _ _ T_nonneg solves =>
    isClosed_due waits sound covered inRange T_nonneg solves
  jump := fun _ ⟨_, inRange⟩ _ _ T_nonneg solves _ next u => by
    have within := inRange_postureAt solves sound inRange ⟨T_nonneg, le_rfl⟩
    exact ⟨⟨_, within.jump (within.orderly.exists_margin waits next.1) u⟩, jump_t _ _ u⟩
  exists_card_le := fun _ ⟨_, inRange⟩ T => by
    obtain ⟨_, most, bound⟩ := exists_bound sound covered waits inRange T
    exact ⟨most, fun N stretch joined short => (bound N stretch joined short).1⟩

/-- A valid document is sound, and its device is covered. -/
theorem isSound_of_validates (valid : model.validates) : model.isSound ∧ model.coversDevice := by
  obtain ⟨cover, sound⟩ := Bool.and_eq_true_iff.mp valid
  simp only [isCovered, Bool.and_eq_true] at cover
  exact ⟨sound, by tauto⟩

/-- **A valid document has one history**: from each start, and for almost all draws, it reaches
exactly one state at every time. -/
theorem existsUnique_reaches (valid : model.validates) :
    ∀ start ∈ model.starts, ∀ᵐ draws ∂Draws.law, ∀ T ≥ start.t,
      ∃! stop, model.coupled.Reaches draws start T stop := by
  intro start allowed
  obtain ⟨sound, covered⟩ := isSound_of_validates valid
  obtain ⟨limits, reach, inRange⟩ := IsStart.exists_inRange allowed
  filter_upwards [Draws.ae_waits_pos] with draws waits T later
  exact (proceeds sound covered waits limits).existsUnique_stop ⟨reach, inRange⟩ later

end Model

end MicroSimulator
