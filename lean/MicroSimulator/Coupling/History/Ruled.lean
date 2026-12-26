module

public import MicroSimulator.Coupling.History.OneHistory /- IsHistory, IsSolution.mono -/

/-!
# Models that differ only where no history goes

Two models may have the same laws and differ in the rules of their cells, in postures that no colony
reaches. They then have the same histories. A model whose cells grow the faster the longer they are
is hard to reason about, since a cell that never divided would be infinitely long in finite time. If
every cell divides before it is longer than some number, the model has the histories of one in which
growth takes no cell for longer than that, and such a model is easier.

`CoupledModel.ruledBy` is a model with other rules and events. `CoupledModel.Agrees` says that they
give the same in a posture. `IsSolution.ruledBy` and `IsHistory.ruledBy` carry solutions and
histories over, where they agree in every posture along the way. `AgreesFrom.crossesCleanly` does so
for what it takes that a history depends continuously on its start.
-/

@[expose] public section

open MeasureTheory Set

namespace MicroSimulator.CoupledModel

variable {σ κ ξ η M : Type*} [DecidableEq η] {device : Device σ}

/-- **The model with other rules and events**, and the same laws. -/
def ruledBy (model : CoupledModel device κ ξ η M) (rules : CellRules κ ξ η M)
    (events : Events device κ ξ η M) : CoupledModel device κ ξ η M :=
  { model with rules := rules, events := events }

/-- **Rules agree with those of a model in a posture**: its cells grow, swim, and exchange alike,
the same events are due to them, and these leave the same. -/
structure Agrees (model : CoupledModel device κ ξ η M) (rules : CellRules κ ξ η M)
    (events : Events device κ ξ η M) (kinds : model.events.Kind ≃ events.Kind)
    (now : Posture device κ ξ η M) : Prop where
  /-- the cells grow alike -/
  growth : ∀ (i : now.alive) u dc, rules.growth (model.reading ⟨now, u, dc⟩ i) =
    model.rules.growth (model.reading ⟨now, u, dc⟩ i)
  /-- they swim alike -/
  swimming : ∀ (i : now.alive) u dc, rules.swimming (model.reading ⟨now, u, dc⟩ i) =
    model.rules.swimming (model.reading ⟨now, u, dc⟩ i)
  /-- they make the same -/
  expression : ∀ (i : now.alive) u dc, rules.expression (model.reading ⟨now, u, dc⟩ i) =
    model.rules.expression (model.reading ⟨now, u, dc⟩ i)
  /-- they release and take up the same -/
  exchange : ∀ (i : now.alive) u dc, rules.exchange (model.reading ⟨now, u, dc⟩ i) =
    model.rules.exchange (model.reading ⟨now, u, dc⟩ i)
  /-- they break the same down -/
  degradation : ∀ (i : now.alive) u dc, rules.degradation (model.reading ⟨now, u, dc⟩ i) =
    model.rules.degradation (model.reading ⟨now, u, dc⟩ i)
  /-- random events have the same rates -/
  hazard : events.hazard now = model.events.hazard now
  /-- the conditions are as far from their boundaries -/
  margin : ∀ i kind, events.margin now i (kinds kind) = model.events.margin now i kind
  /-- an event on a condition leaves the same -/
  jump : events.jump now = model.events.jump now
  /-- so does a random event -/
  chance : events.chance now = model.events.chance now
  /-- the same numbers leave it on an edge -/
  onEdge : ∀ i cause, events.OnEdge now i (cause.map kinds id) = model.events.OnEdge now i cause

namespace Agrees

variable {model : CoupledModel device κ ξ η M} {rules : CellRules κ ξ η M}
  {events : Events device κ ξ η M} {kinds : model.events.Kind ≃ events.Kind}

section Posture

variable {now : Posture device κ ξ η M} (agrees : model.Agrees rules events kinds now)
include agrees

/-- To agree goes both ways. -/
theorem symm : (model.ruledBy rules events).Agrees model.rules model.events kinds.symm now where
  growth i u dc := (agrees.growth i u dc).symm
  swimming i u dc := (agrees.swimming i u dc).symm
  expression i u dc := (agrees.expression i u dc).symm
  exchange i u dc := (agrees.exchange i u dc).symm
  degradation i u dc := (agrees.degradation i u dc).symm
  hazard := agrees.hazard.symm
  margin i kind := (agrees.margin i (kinds.symm kind)).symm.trans
    (congrArg (events.margin now i) (kinds.apply_symm_apply kind))
  jump := agrees.jump.symm
  chance := agrees.chance.symm
  onEdge i cause := by
    cases cause with
    | inl kind =>
      exact (agrees.onEdge i (.inl (kinds.symm kind))).symm.trans
        (congrArg (fun kind => events.OnEdge now i (.inl kind)) (kinds.apply_symm_apply kind))
    | inr sort => exact (agrees.onEdge i (.inr sort)).symm

variable {draws : Draws η}

/-- A cell is as far past each cause of an event. -/
theorem excess_eq (i : now.alive) (cause : model.events.Kind ⊕ η) :
    events.excess draws now i (cause.map kinds id) = model.events.excess draws now i cause := by
  cases cause with
  | inl kind => exact agrees.margin i kind
  | inr sort => rfl

/-- The same is due to it. -/
theorem isDue_iff (i : now.alive) :
    events.IsDue draws now i ↔ model.events.IsDue draws now i := by
  constructor
  · rintro ⟨cause, past⟩
    refine ⟨cause.map kinds.symm id, ?_⟩
    rw [← agrees.excess_eq, Sum.map_map, Equiv.self_comp_symm, Function.id_comp, Sum.map_id_id]
    exact past
  · rintro ⟨cause, past⟩
    exact ⟨cause.map kinds id, (agrees.excess_eq i cause).symm ▸ past⟩

/-- The same event is next. -/
theorem isNext_iff (i : now.alive) :
    events.IsNext draws now i ↔ model.events.IsNext draws now i := by
  simp only [Events.IsNext, agrees.isDue_iff]

/-- It leaves the same. -/
theorem after_eq (i : now.alive) :
    events.after draws now i = model.events.after draws now i := by
  have some : (∃ kind, 0 ≤ events.margin now i kind) ↔
      ∃ kind, 0 ≤ model.events.margin now i kind := by
    simp only [← agrees.margin]
    exact (kinds.surjective.exists (p := fun kind => 0 ≤ events.margin now i kind))
  unfold Events.after
  rw [agrees.jump, agrees.chance]
  by_cases past : ∃ kind, 0 ≤ model.events.margin now i kind
  · rw [ite_eq_left past, ite_eq_left (some.mpr past)]
  · rw [ite_eq_right past, ite_eq_right (mt some.mp past)]
    rfl

end Posture

section Instant

variable {now : Instant device κ ξ η M} (agrees : model.Agrees rules events kinds now.toPosture)
include agrees

/-- The cells lengthen as fast. -/
theorem elongation_eq (i : now.alive) :
    (model.ruledBy rules events).elongation now i = model.elongation now i :=
  congrArg (fun g => g * (now.cell i).rest.L * model.f (now.g i).load)
    (agrees.growth i now.u now.dc)

/-- They gain as much biomass. -/
theorem gain_eq (i : now.alive) : (model.ruledBy rules events).gain now i = model.gain now i :=
  congrArg (Real.pi * (now.cell i).rest.r ^ 2 * ·) (agrees.elongation_eq i)

/-- The forces on them balance alike. -/
theorem balance_eq (i : now.alive) :
    (model.ruledBy rules events).balance now i = model.balance now i :=
  congrArg (((model.resistance now i).balance (model.dragKernel.read (now.rod i) now.u)
    (now.g i).F).swimming ·) (agrees.swimming i now.u now.dc)

/-- They move as fast. -/
theorem velocity_eq (i : now.alive) :
    (model.ruledBy rules events).velocity now i = model.velocity now i := by
  unfold velocity
  rw [agrees.balance_eq]
  rfl

/-- They do the same to the fluid. -/
theorem body_eq : (model.ruledBy rules events).body now = model.body now := by
  funext i
  unfold body
  rw [agrees.balance_eq, agrees.velocity_eq]
  rfl

/-- They make as much of each species. -/
theorem made_eq (i : now.alive) (s : ξ) :
    (model.ruledBy rules events).rules.expression ((model.ruledBy rules events).reading now i)
        ((model.ruledBy rules events).gain now i) s =
      model.rules.expression (model.reading now i) (model.gain now i) s := by
  rw [agrees.gain_eq]
  exact congrFun (congrFun (agrees.expression i now.u now.dc) _) s

/-- They give the same to it. -/
theorem exchange_eq (i : now.alive) (k : κ) :
    (model.ruledBy rules events).exchange now i k = model.exchange now i k := by
  unfold CoupledModel.exchange
  rw [agrees.gain_eq]
  exact congrFun (congrFun (agrees.exchange i now.u now.dc) _) _

/-- The signals change alike. -/
theorem transport_eq (k : κ) (φ : ℝ³ → ℝ) :
    (model.ruledBy rules events).transport now k φ = model.transport now k φ := by
  have loss : (model.ruledBy rules events).loss now k = model.loss now k := by
    funext x
    exact Finset.sum_congr rfl fun i _ => congrArg
      (fun rate => rate * (now.cell i).rest.B * model.crowdKernel.w (now.rod i) x)
        (congrFun (agrees.degradation i now.u now.dc) k)
  unfold transport
  rw [loss]
  simp only [agrees.exchange_eq]
  rfl

end Instant

end Agrees

variable {model : CoupledModel device κ ξ η M} {rules : CellRules κ ξ η M}
  {events : Events device κ ξ η M} {kinds : model.events.Kind ≃ events.Kind}
  {draws : Draws η} {start : State device κ ξ η M} {T : ℝ}

/-- **A solution is one of the model with other rules**, if these agree in all of its postures. -/
theorem IsSolution.ruledBy (T_nonneg : 0 ≤ T) {motion : Motion device κ ξ η M start.alive}
    (solves : model.IsSolution T start motion)
    (agrees : ∀ t ∈ Icc 0 T, model.Agrees rules events kinds (motion.posture start.t t)) :
    (model.ruledBy rules events).IsSolution T start motion := by
  have agrees' t (t_mem : t ∈ Icc 0 T) :
      model.Agrees rules events kinds (motion.instant start.t t).toPosture := agrees t t_mem
  exact
    { cell_start := solves.cell_start
      c_start := solves.c_start
      mark := solves.mark
      chances := solves.chances
      radius := solves.radius
      rod_x := solves.rod_x
      rod_p := solves.rod_p
      rod_r := solves.rod_r
      rod_l := solves.rod_l
      C_nonneg := solves.C_nonneg
      contact := solves.contact
      flow := solves.flow.mono fun t law t_mem => by
        rw [(agrees' t t_mem).body_eq]
        exact law t_mem
      moves := fun i => (solves.moves i).congr T_nonneg fun t t_mem =>
        ((agrees' t t_mem).velocity_eq i).symm
      turns := solves.turns
      elongates := fun i => (solves.elongates i).congr T_nonneg fun t t_mem =>
        ((agrees' t t_mem).elongation_eq i).symm
      yields := solves.yields
      expresses := fun i s => (solves.expresses i s).congr T_nonneg fun t t_mem =>
        congrArg (· * (motion.cell t i).rest.B) ((agrees' t t_mem).made_eq i s).symm
      species_nonneg := solves.species_nonneg
      waits := fun i sort => (solves.waits i sort).congr T_nonneg fun t t_mem =>
        (congrFun (congrFun (agrees t t_mem).hazard i) sort).symm
      c_continuous := solves.c_continuous
      square_integrable := solves.square_integrable
      c_mem := solves.c_mem
      c_nonneg := solves.c_nonneg
      c_bounded := solves.c_bounded
      transports := fun k φ test => (solves.transports k φ test).congr T_nonneg fun t t_mem =>
        ((agrees' t t_mem).transport_eq k φ).symm }

/-- **A history is one of the model with other rules**, if these agree in all of its postures. -/
theorem IsHistory.ruledBy {N : ℕ} {stretch : ℕ → Stretch device κ ξ η M}
    (history : model.IsHistory draws start T N stretch)
    (agrees : ∀ j ≤ N, ∀ t ∈ Icc 0 (stretch j).length,
      model.Agrees rules events kinds ((stretch j).posture t)) :
    (model.ruledBy rules events).IsHistory draws start T N stretch where
  starts := history.starts
  length_nonneg := history.length_nonneg
  solves j j_le := (history.solves j j_le).ruledBy (history.length_nonneg j j_le) (agrees j j_le)
  jumps j j_lt := by
    have at_end := agrees j j_lt.le _ ⟨history.length_nonneg j j_lt.le, le_rfl⟩
    obtain ⟨i, next, start_eq⟩ := history.jumps j j_lt
    exact ⟨i, (at_end.isNext_iff i).mpr next, start_eq.trans (at_end.after_eq i).symm⟩
  quiet j j_le t t_mem i :=
    mt ((agrees j j_le t ⟨t_mem.1, t_mem.2.le⟩).isDue_iff i).mp (history.quiet j j_le t t_mem i)
  ends := history.ends
  settled i := mt ((agrees N le_rfl _ ⟨history.length_nonneg N le_rfl, le_rfl⟩).isDue_iff i).mp
    (history.settled i)

/-! ### Clean crossings -/

/-- **Rules agree with those of a model from the states in `S`**: at such a state, in all that
events at one instant leave of it, and for some time after. -/
structure AgreesFrom (model : CoupledModel device κ ξ η M) (rules : CellRules κ ξ η M)
    (events : Events device κ ξ η M) (kinds : model.events.Kind ≃ events.Kind) (draws : Draws η)
    (S : Set (State device κ ξ η M)) : Prop where
  /-- they agree in the state, whichever of the two a motion solves -/
  still : ∀ now ∈ S, ∀ motion, model.IsSolution 0 now motion ∨
    (model.ruledBy rules events).IsSolution 0 now motion →
      model.Agrees rules events kinds (motion.posture now.t 0)
  /-- an event that is due leaves such a state -/
  leaves : ∀ now ∈ S, ∀ motion, model.IsSolution 0 now motion →
    ∀ i, model.events.IsDue draws (motion.posture now.t 0) i →
      model.events.after draws (motion.posture now.t 0) i ∈ S
  /-- they agree for some time -/
  lasts : ∀ now ∈ S, ∀ δ > 0, ∀ motion, model.IsSolution δ now motion →
    ∃ ε ∈ Ioc 0 δ, ∀ t ∈ Icc 0 ε, model.Agrees rules events kinds (motion.posture now.t t)

namespace AgreesFrom

variable {S : Set (State device κ ξ η M)} (agrees : model.AgreesFrom rules events kinds draws S)
  {now : State device κ ξ η M}
include agrees

/-- A motion solves the laws of one at an instant if it solves those of the other. -/
theorem isSolution_iff (mem : now ∈ S) {motion : Motion device κ ξ η M now.alive} :
    (model.ruledBy rules events).IsSolution 0 now motion ↔ model.IsSolution 0 now motion := by
  have only {t : ℝ} (t_mem : t ∈ Icc (0 : ℝ) 0) : t = 0 := le_antisymm t_mem.2 t_mem.1
  constructor <;> intro solves
  · refine solves.ruledBy (rules := model.rules) (events := model.events) (kinds := kinds.symm)
      le_rfl fun t t_mem => ?_
    rw [only t_mem]
    exact (agrees.still now mem motion (.inr solves)).symm
  · refine solves.ruledBy (kinds := kinds) le_rfl fun t t_mem => ?_
    rw [only t_mem]
    exact agrees.still now mem motion (.inl solves)

/-- Events at one instant leave the same. -/
theorem leaves_iff {state : State device κ ξ η M} (mem : state ∈ S)
    (left : (model.ruledBy rules events).Leaves draws state now) :
    model.Leaves draws state now ∧ now ∈ S := by
  induction left with
  | none => exact ⟨.none, mem⟩
  | @event now _ motion solves i due step =>
    obtain ⟨before, within⟩ := step
    have solves' := (agrees.isSolution_iff within).mp solves
    have same := agrees.still now within motion (.inl solves')
    have due' := (same.isDue_iff i).mp due
    have after_eq := same.after_eq (draws := draws) i
    exact ⟨after_eq.symm ▸ .event before solves' due',
      after_eq.symm ▸ agrees.leaves now within motion solves' i due'⟩

omit agrees in
/-- Each cause of an event of one is a cause of the other. -/
private theorem exists_cause (cause : events.Kind ⊕ η) :
    ∃ cause' : model.events.Kind ⊕ η, cause = cause'.map kinds id := by
  cases cause with
  | inl kind => exact ⟨.inl (kinds.symm kind), by simp⟩
  | inr sort => exact ⟨.inr sort, rfl⟩

/-- A state passes its events with the one if it does with the other. -/
theorem passesEvents (mem : now ∈ S) (passes : model.PassesEvents draws now) :
    (model.ruledBy rules events).PassesEvents draws now := by
  intro motion solves i due
  have solves' := (agrees.isSolution_iff mem).mp solves
  have same := agrees.still now mem motion (.inl solves')
  obtain ⟨cause, only, inner, δ, δ_pos, further, goes, past⟩ :=
    passes motion solves' i ((same.isDue_iff i).mp due)
  obtain ⟨ε, ε_mem, along⟩ := agrees.lasts now mem δ δ_pos further goes
  refine ⟨cause.map kinds id, fun other due => ?_, fun edge => inner ?_, ε, ε_mem.1, further,
    (goes.mono ⟨ε_mem.1.le, ε_mem.2⟩).ruledBy ε_mem.1.le along, fun t t_mem => ?_⟩
  · obtain ⟨other, rfl⟩ := exists_cause (kinds := kinds) other
    exact congrArg (Sum.map kinds id) (only other (due.trans_eq (same.excess_eq i other)))
  · refine (iff_of_eq (congrFun (same.onEdge i cause) _)).mp ?_
    cases cause <;> exact edge
  · exact (past t ⟨t_mem.1, t_mem.2.trans ε_mem.2⟩).trans_eq
      ((along t ⟨t_mem.1.le, t_mem.2⟩).excess_eq i cause).symm

/-- A state keeps its events apart with the one if it does with the other. -/
theorem keepsApart (mem : now ∈ S) (apart : model.KeepsApart draws now) :
    (model.ruledBy rules events).KeepsApart draws now := by
  intro motion solves i due j other due' next next_eq further goes j' name_eq cause
  have solves' := (agrees.isSolution_iff mem).mp solves
  have same := agrees.still now mem motion (.inl solves')
  have next_eq' : next = model.events.after draws (motion.posture now.t 0) i :=
    next_eq.trans (same.after_eq i)
  have mem' : next ∈ S :=
    next_eq' ▸ agrees.leaves now mem motion solves' i ((same.isDue_iff i).mp due)
  have goes' := (agrees.isSolution_iff mem').mp goes
  have same' := agrees.still next mem' further (.inl goes')
  obtain ⟨cause, rfl⟩ := exists_cause (kinds := kinds) cause
  have kept := apart motion solves' i ((same.isDue_iff i).mp due) j other
    ((same.isDue_iff j).mp due') next next_eq' further goes' j' name_eq cause
  exact (iff_of_eq (congrArg (0 ≤ ·) (same'.excess_eq j' cause))).trans
    (kept.trans (iff_of_eq (congrArg (0 ≤ ·) (same.excess_eq j cause))).symm)

/-- **A history that crosses cleanly with the one does with the other.** -/
theorem crossesCleanly {N : ℕ} {stretch : ℕ → Stretch device κ ξ η M}
    (mem : ∀ j < N, (stretch j).stop ∈ S) (crosses : model.CrossesCleanly draws N stretch) :
    (model.ruledBy rules events).CrossesCleanly draws N stretch where
  passes j j_lt _ left :=
    have ⟨left', within⟩ := agrees.leaves_iff (mem j j_lt) left
    agrees.passesEvents within (crosses.passes j j_lt _ left')
  apart j j_lt _ left :=
    have ⟨left', within⟩ := agrees.leaves_iff (mem j j_lt) left
    agrees.keepsApart within (crosses.apart j j_lt _ left')
  length_pos := crosses.length_pos

end AgreesFrom

end MicroSimulator.CoupledModel
