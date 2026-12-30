module

public import MicroSimulator.Document.Check.DrawsLengths /- drawsLengths_facts -/
public import MicroSimulator.WellPosedness.Continuity.Commute /- advance, leave, look -/

/-!
# The length drawn for a cell decides nothing until she reaches it

Take two colonies that are the same but for the lengths at which their cells will divide. In a
document that `Model.drawsLengths` recognizes no rule reads these lengths. So until the next event
both do the same. Cells move, grow, and make their species alike, `velocity_relength` and
`elongation_relength`, they do the same to the fluid and the signals, `body_relength` and
`transport_relength`, random events come at the same rates, `hazard_relength`, and each cell is as
far from its death, `marginOf_death_relength`.

It follows that a solution of the equations for one colony, with the lengths of the other put in, is
one for the other, `isSolution_relength`. As there is only one solution, the state after a time is
the same but for these lengths, `advance_relength`.
-/

@[expose] public section

open MeasureTheory Set

namespace MicroSimulator.Model

open Document

variable {model : Model}

/-- **A cell with another length at which it divides.** -/
def withLength {names : Vocabulary} (cell : names.Cell) (D : ℝ) : names.Cell :=
  { cell with mark := { cell.mark with divisionLength := D } }

/-- The new length of a cell, by its name, its strain, and the length that it had. -/
def newLength (f : Name → Fin model.names.strains → ℝ → ℝ) (name : Name)
    (mark : Mark model.names) : ℝ :=
  f name mark.strain mark.divisionLength

/-- **A state with other lengths at which its cells divide.** -/
def relength (f : Name → Fin model.names.strains → ℝ → ℝ) (state : model.State) : model.State :=
  { state with cell := fun i => withLength (state.cell i) (newLength f i (state.cell i).mark) }

/-- The same of a posture. -/
def relengthPosture (f : Name → Fin model.names.strains → ℝ → ℝ) (now : model.Posture) :
    model.Posture :=
  { now with cell := fun i => withLength (now.cell i) (newLength f i (now.cell i).mark) }

/-- And of an instant. -/
def relengthInstant (f : Name → Fin model.names.strains → ℝ → ℝ)
    (now : Instant model.device (Fin model.names.signals) (Fin model.names.species)
      model.names.Chance (Mark model.names)) :
    Instant model.device (Fin model.names.signals) (Fin model.names.species)
      model.names.Chance (Mark model.names) :=
  { now with cell := fun i => withLength (now.cell i) (newLength f i (now.cell i).mark) }

/-- And of a motion. -/
def relengthMotion (f : Name → Fin model.names.strains → ℝ → ℝ) {start : model.State}
    (motion : MotionFrom start) :
    MotionFrom (relength f start) :=
  { motion with
    cell := fun t i => withLength (motion.cell t i) (newLength f i (motion.cell t i).mark) }

section Rules

variable {names : Vocabulary} {strain : Strain names} {reading : names.Reading} {D : ℝ}

/-- What a cell with another length reads. -/
def readingWith (reading : names.Reading) (D : ℝ) : names.Reading :=
  { reading with cell := withLength reading.cell D }

/-- A rule that ignores the length has the same value. -/
theorem elim_congr {rule : Option (Rule names)} (ignores : ruleIgnoresLength rule)
    {scope scope' : Scope (Fin names.signals) (Fin names.species) (Fin names.properties)}
    (signal : scope.signal = scope'.signal) (species : scope.species = scope'.species)
    (property : scope.property = scope'.property)
    (cell : ∀ terminal, terminal ≠ .divisionLength →
      scope.cell terminal = scope'.cell terminal) :
    rule.elim 0 (Expression.value scope) = rule.elim 0 (Expression.value scope') := by
  cases rule with
  | none => rfl
  | some rule => exact Expression.value_congr_length ignores signal species property cell

/-- Growth is as fast. -/
theorem growthRate_with (ignores : ruleIgnoresLength strain.growth) :
    strain.growthRate (readingWith reading D) = strain.growthRate reading := by
  refine elim_congr ignores rfl rfl rfl fun terminal other => ?_
  cases terminal <;> first | rfl | exact absurd rfl other

/-- Every other rule has the same value. -/
theorem valueOf_with (ignores : ruleIgnoresLength strain.growth) {rule : Option (Rule names)}
    (ignores' : ruleIgnoresLength rule) (gain : ℝ) :
    strain.valueOf (readingWith reading D) gain rule = strain.valueOf reading gain rule := by
  unfold Strain.valueOf
  rw [growthRate_with ignores]
  refine elim_congr ignores' rfl rfl rfl fun terminal other => ?_
  cases terminal <;> first | rfl | exact absurd rfl other

end Rules

section Rates

variable (drawn : model.drawsLengths) (f : Name → Fin model.names.strains → ℝ → ℝ)
  (now : Instant model.device (Fin model.names.signals) (Fin model.names.species)
    model.names.Chance (Mark model.names)) (i : now.alive)
include drawn

/-- Cells move as before. -/
theorem balance_relength :
    model.coupled.balance (relengthInstant f now) i = model.coupled.balance now i := by
  have fact := (drawsLengths_facts drawn).2 (now.cell i).mark.strain
  exact congrArg (((model.coupled.resistance now i).balance
    (model.coupled.dragKernel.read (now.rod i) now.u) (now.g i).F).swimming)
      (valueOf_with (reading := model.coupled.reading now i)
      (D := newLength f i (now.cell i).mark) fact.growth
        fact.swimming 0)

/-- They have the same velocity. -/
theorem velocity_relength :
    model.coupled.velocity (relengthInstant f now) i = model.coupled.velocity now i := by
  classical
  exact congrArg (fun balance => if model.coupled.Fixed (now.cell i).mark then 0 else balance.v)
    (balance_relength drawn f now i)

/-- They do the same to the fluid. -/
theorem body_relength :
    model.coupled.body (relengthInstant f now) i = model.coupled.body now i :=
  congrArg₂ (fun (balance : DragBalance) (v : ℝ³) =>
    ({  rod := now.rod i
        ζ := balance.meanDrag
        F := balance.meanDrag • model.coupled.dragKernel.read (now.rod i) now.u -
          balance.Z (balance.u - v) } : Body))
    (balance_relength drawn f now i) (velocity_relength drawn f now i)

/-- They grow as before. -/
theorem elongation_relength :
    model.coupled.elongation (relengthInstant f now) i = model.coupled.elongation now i := by
  have fact := (drawsLengths_facts drawn).2 (now.cell i).mark.strain
  exact congrArg (· * (now.cell i).rest.L * model.coupled.f (now.g i).load)
    (growthRate_with (reading := model.coupled.reading now i)
      (D := newLength f i (now.cell i).mark) fact.growth)

/-- They gain as much biomass. -/
theorem gain_relength :
    model.coupled.gain (relengthInstant f now) i = model.coupled.gain now i :=
  congrArg (Real.pi * (now.cell i).rest.r ^ 2 * ·) (elongation_relength drawn f now i)

/-- They give the fluid as much of each signal. -/
theorem exchange_relength (k : Fin model.names.signals) :
    model.coupled.exchange (relengthInstant f now) i k = model.coupled.exchange now i k := by
  have fact := (drawsLengths_facts drawn).2 (now.cell i).mark.strain
  unfold CoupledModel.exchange
  rw [gain_relength drawn]
  exact valueOf_with (reading := model.coupled.reading now i)
      (D := newLength f i (now.cell i).mark) fact.growth
      (fact.exchange k) _

/-- They break as much of it down. -/
theorem loss_relength (k : Fin model.names.signals) (x : ℝ³) :
    model.coupled.loss (relengthInstant f now) k x = model.coupled.loss now k x := by
  refine Finset.sum_congr rfl fun i _ => ?_
  have fact := (drawsLengths_facts drawn).2 (now.cell i).mark.strain
  exact congrArg (· * (now.cell i).rest.B * model.coupled.crowdKernel.w (now.rod i) x)
    (valueOf_with (reading := model.coupled.reading now i)
      (D := newLength f i (now.cell i).mark) fact.growth
      (fact.degradation k) 0)

/-- Signals change as before. -/
theorem transport_relength (k : Fin model.names.signals) (φ : ℝ³ → ℝ) :
    model.coupled.transport (relengthInstant f now) k φ = model.coupled.transport now k φ := by
  unfold CoupledModel.transport
  have loss := loss_relength drawn f now k
  have exchange := fun i => exchange_relength drawn f now i k
  simp only [loss]
  refine congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun i _ => ?_)
  exact congrArg (fun rate : ℝ => max rate 0 * model.coupled.exchangeKernel.read (now.rod i) φ -
    max (-rate) 0 * (model.coupled.exchangeKernel.read (now.rod i) (fun x => now.c k x * φ x) /
      model.coupled.exchangeKernel.read (now.rod i) (now.c k))) (exchange i)

/-- Random events come at the same rates. -/
theorem hazard_relength (now : model.Posture) (i : now.alive) (sort : model.names.Chance) :
    model.hazard (relengthPosture f now) i sort = model.hazard now i sort := by
  classical
  have facts := (drawsLengths_facts drawn).2
  have fact := facts (now.cell i).mark.strain
  cases sort with
  | tumble =>
    exact congrArg (fun rate => if model.holds (now.cell i).mark then 0 else max rate 0)
      (valueOf_with (reading := model.reading now i)
      (D := newLength f i (now.cell i).mark) fact.growth
        fact.tumbling 0)
  | react s j =>
    change model.reacting (relengthPosture f now) i s j = model.reacting now i s j
    unfold reacting
    cases stated : (model.strain s).reactions j with
    | none => rfl
    | some reaction =>
      exact congrArg (fun rate : ℝ => if (now.cell i).mark.strain = s ∧
        reaction.IsAllowed (now.cell i).mark.property then max rate 0 else 0)
          (valueOf_with (reading := model.reading now i)
      (D := newLength f i (now.cell i).mark) (facts s).growth
            (rule := some reaction.propensity) ((facts s).reactions j reaction stated) 0)
  | meet target => rfl
  | shed m =>
    exact congrArg (fun rate => max rate 0 * ((now.cell i).rest.B / (model.particleRod m 0).B))
      (valueOf_with (reading := model.reading now i)
      (D := newLength f i (now.cell i).mark) fact.growth
        (rule := (model.strain (now.cell i).mark.strain).shedding m)
          (by rw [fact.shedding]; rfl) 0)
  | bind up => rfl
  | unbind up => rfl

/-- **They are as far from their death.** -/
theorem margin_death_relength (now : model.Posture) (i : now.alive) :
    model.margin (relengthPosture f now) i .death = model.margin now i .death := by
  have fact := (drawsLengths_facts drawn).2 (now.cell i).mark.strain
  have growth := growthRate_with (reading := model.reading now i)
    (D := newLength f i (now.cell i).mark) fact.growth
  have ignores := fact.death
  change (model.strain (now.cell i).mark.strain).marginOf
    (readingWith (model.reading now i) (newLength f i (now.cell i).mark))
      (model.strain (now.cell i).mark.strain).death =
        (model.strain (now.cell i).mark.strain).marginOf (model.reading now i)
          (model.strain (now.cell i).mark.strain).death
  unfold Strain.marginOf
  rw [growth]
  cases stated : (model.strain (now.cell i).mark.strain).death with
  | none => rfl
  | some rule =>
    rw [stated] at ignores
    refine Expression.margin_congr_length ignores rfl rfl rfl fun terminal other => ?_
    cases terminal <;> first | rfl | exact absurd rfl other

/-- So it is in a state. -/
theorem marginOf_death_relength (state : model.State) (name : Name) :
    marginOf (relength f state) name .death = marginOf state name .death := by
  by_cases here : name ∈ state.alive
  · exact (marginOf_eq (state := relength f state) ⟨name, here⟩ .death).trans
      ((margin_death_relength drawn f (settled state) ⟨name, here⟩).trans
        (marginOf_eq ⟨name, here⟩ .death).symm)
  · have here' : name ∉ (relength f state).alive := here
    simp only [marginOf, dite_eq_right here, dite_eq_right here']

end Rates

section Course

variable (drawn : model.drawsLengths) (f : Name → Fin model.names.strains → ℝ → ℝ)
  {start : model.State} {T : ℝ}
include drawn

/-- **A course of a colony is one of that with other lengths.** -/
theorem isSolution_relength {motion : MotionFrom start}
    (solves : model.coupled.IsSolution T start motion) :
    model.coupled.IsSolution T (relength f start) (relengthMotion f motion) where
  cell_start := funext fun i => congrArg
    (fun cell : model.names.Cell => withLength cell (newLength f i cell.mark))
      (congrFun solves.cell_start i)
  c_start := solves.c_start
  mark t t_mem i := congrArg
    (fun mark : Mark model.names => { mark with divisionLength := newLength f i mark })
      (solves.mark t t_mem i)
  chances := solves.chances
  radius := solves.radius
  rod_x := solves.rod_x
  rod_p := solves.rod_p
  rod_r := solves.rod_r
  rod_l := solves.rod_l
  C_nonneg := solves.C_nonneg
  contact := solves.contact
  flow := by
    filter_upwards [solves.flow] with t law t_mem
    have body : model.coupled.body ((relengthMotion f motion).instant start.t t) =
        model.coupled.body (motion.instant start.t t) :=
      funext (body_relength drawn f (motion.instant start.t t))
    exact body ▸ law t_mem
  moves i := by
    have same := funext fun t => velocity_relength drawn f (motion.instant start.t t) i
    exact same ▸ solves.moves i
  turns := solves.turns
  elongates i := by
    have same := funext fun t => elongation_relength drawn f (motion.instant start.t t) i
    exact same ▸ solves.elongates i
  yields := solves.yields
  expresses i s := by
    have fact := (drawsLengths_facts drawn).2
    have same : (fun t => model.coupled.rules.expression
        (model.coupled.reading ((relengthMotion f motion).instant start.t t) i)
          (model.coupled.gain ((relengthMotion f motion).instant start.t t) i) s *
            (motion.cell t i).rest.B) = fun t => model.coupled.rules.expression
        (model.coupled.reading (motion.instant start.t t) i)
          (model.coupled.gain (motion.instant start.t t) i) s * (motion.cell t i).rest.B := by
      funext t
      have gain := gain_relength drawn f (motion.instant start.t t) i
      refine congrArg (· * (motion.cell t i).rest.B) ?_
      have strain := fact (motion.cell t i).mark.strain
      exact (congrArg (fun gain => model.coupled.rules.expression (model.coupled.reading
        ((relengthMotion f motion).instant start.t t) i) gain s) gain).trans
          (valueOf_with (reading := model.coupled.reading (motion.instant start.t t) i)
            (D := newLength f i (motion.cell t i).mark) strain.growth (strain.expression s) _)
    exact same ▸ solves.expresses i s
  species_nonneg := solves.species_nonneg
  waits i sort := by
    have same := funext fun t => hazard_relength drawn f (motion.posture start.t t) i sort
    exact same ▸ solves.waits i sort
  c_continuous := solves.c_continuous
  square_integrable := solves.square_integrable
  c_mem := solves.c_mem
  c_nonneg := solves.c_nonneg
  c_bounded := solves.c_bounded
  transports k φ test := by
    have same := funext fun t => transport_relength drawn f (motion.instant start.t t) k φ
    exact same ▸ solves.transports k φ test

variable (sound : model.isSound) (covered : model.isCovered) {limits : model.Limits} {reach : ℝ}
include sound covered

/-- **The state after a time is the same but for the lengths.** -/
theorem advance_relength (inRange : InRange limits reach start)
    {reach' : ℝ} (inRange' : InRange limits reach' (relength f start)) {t : ℝ} (t_nonneg : 0 ≤ t) :
    advance (relength f start) t = relength f (advance start t) := by
  have solves := isSolution_relength drawn f (isSolution_solutionOf sound covered inRange t_nonneg)
  exact (congrArg (fun now : model.Posture => now.toState)
    (postureAt_eq_advance sound covered inRange' solves ⟨t_nonneg, le_rfl⟩)).symm

end Course

end MicroSimulator.Model
