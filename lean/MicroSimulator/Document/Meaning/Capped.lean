module

public import MicroSimulator.Coupling.History.Ruled /- CoupledModel.ruledBy, Agrees -/
public import MicroSimulator.Document.Check.Capped /- Model.capped -/
public import MicroSimulator.Document.Meaning.Basic /- Model.coupled -/

/-!
# A colony of short cells does not notice a cap

A document and the one in which growth takes no cell for longer than a cap, `Model.capped`, have the
same laws, `coupled_capped`. Their rules give the same in every posture in which no growing cell is
longer than the cap, `agrees_capped`: its cells grow, swim, exchange, and divide alike.
-/

@[expose] public section

namespace MicroSimulator.Model

open Document

variable {model : Model} (cap : ℚ≥0)

/-- **The kinds of condition are the same** with a cap. -/
def cappedKind : model.Condition ≃ (model.capped cap).Condition where
  toFun
    | .divisionLength => .divisionLength
    | .divisionCondition => .divisionCondition
    | .death => .death
    | .change k => .change k
    | .joint => .joint
    | .detach up => .detach up
  invFun
    | .divisionLength => .divisionLength
    | .divisionCondition => .divisionCondition
    | .death => .death
    | .change k => .change k
    | .joint => .joint
    | .detach up => .detach up
  left_inv kind := by cases kind <;> rfl
  right_inv kind := by cases kind <;> rfl

/-! ### The laws -/

private theorem contacts_capped : (model.capped cap).contacts = model.contacts := by
  obtain ⟨_, _, ⟨device⟩⟩ := model
  cases device <;> rfl

private theorem particleRod_capped (m : Fin model.names.strains) (x : ℝ³) :
    (model.capped cap).particleRod m x = model.particleRod m x := by
  obtain ⟨_, _, ⟨device⟩⟩ := model
  cases device <;> rfl

private theorem particle_capped (m : Fin model.names.strains) (x : ℝ³) (u : ℕ → unitInterval) :
    (model.capped cap).particle m x u = model.particle m x u := by
  unfold particle
  rw [particleRod_capped]
  rfl

private theorem answers_capped : (model.capped cap).answers = model.answers := by
  obtain ⟨_, _, ⟨device⟩⟩ := model
  cases device with
  | chamber _ lattice _ _ => cases lattice <;> rfl
  | _ => rfl

private theorem crowding_capped : @crowding (model.capped cap) = @crowding model := by
  funext ι _ x i
  unfold crowding
  rw [answers_capped]
  rfl

private theorem dragKernel_capped : (model.capped cap).dragKernel = model.dragKernel := by
  have reach : (model.capped cap).flowReach = model.flowReach := by
    funext rod
    unfold flowReach
    rw [answers_capped]
    rfl
  unfold dragKernel tentOf tentBeside
  congr 1

private theorem flowLaw_capped : (model.capped cap).flowLaw = model.flowLaw := by
  unfold flowLaw
  rw [answers_capped, dragKernel_capped]
  rfl

/-- **A cap leaves the laws**: what differs is what the rules of the cells and their events are. -/
theorem coupled_capped : (model.capped cap).coupled =
    model.coupled.ruledBy (model.capped cap).rules (model.capped cap).events := by
  unfold coupled CoupledModel.ruledBy
  congr 1
  · simp only [contacts_capped]
    rfl
  · simp only [crowding_capped]
    rfl
  · exact flowLaw_capped cap
  · exact dragKernel_capped cap

/-! ### The rules and the events -/

/-- **Growth takes no cell of the strain `s` for longer** than the length `l` that it has: the
strain does not grow, or that is within the cap. -/
def IsSeen (s : Fin model.names.strains) (l : ℝ) : Prop :=
  (model.strain s).growth = none ∨ l ≤ cap

variable {cap}

/-- A cell within the cap grows as fast. -/
theorem growthRate_capped {s : Fin model.names.strains} {reading : model.names.Reading}
    (seen : model.IsSeen cap s reading.rod.l) :
    ((model.capped cap).strain s).growthRate reading = (model.strain s).growthRate reading := by
  rcases seen with none | within
  · change (model.strain s).growth.elim 0 _ = (model.strain s).growth.elim 0 _
    rw [none]
    rfl
  · have same : ((model.capped cap).strain s).lengthSeen reading.rod.l =
        (model.strain s).lengthSeen reading.rod.l := by
      change min reading.rod.l (((model.strain s).lengthCap.getD cap : ℚ≥0) : ℝ) = _
      unfold Strain.lengthSeen
      cases (model.strain s).lengthCap with
      | none => exact min_eq_left within
      | some cap => rfl
    have scopes : ((model.capped cap).strain s).growthScope reading =
        (model.strain s).growthScope reading := by
      unfold Strain.growthScope
      rw [same]
      rfl
    exact congrArg (fun scope => (model.strain s).growth.elim 0 (Expression.value scope)) scopes

/-- Its rules have the same values. -/
theorem valueOf_capped {s : Fin model.names.strains} {reading : model.names.Reading}
    (seen : model.IsSeen cap s reading.rod.l) (gain : ℝ) (rule : Option (Rule model.names)) :
    ((model.capped cap).strain s).valueOf reading gain rule =
      (model.strain s).valueOf reading gain rule :=
  congrArg (fun growth => rule.elim 0 (Expression.value (scope reading growth gain)))
    (growthRate_capped seen)

/-- Its conditions have the same margins. -/
theorem marginOf_capped {s : Fin model.names.strains} {reading : model.names.Reading}
    (seen : model.IsSeen cap s reading.rod.l) (condition : Option (Rule model.names)) :
    ((model.capped cap).strain s).marginOf reading condition =
      (model.strain s).marginOf reading condition :=
  congrArg (fun growth => condition.elim (-1) (Expression.margin (scope reading growth 0)))
    (growthRate_capped seen)

variable {now : model.Posture}

open Classical in
/-- Its random events have the same rates. -/
private theorem hazard_capped {i : now.alive}
    (seen : model.IsSeen cap (now.cell i).mark.strain (now.rod i).l) (sort : model.names.Chance) :
    (model.capped cap).hazard now i sort = model.hazard now i sort := by
  have value (gain rule) := valueOf_capped (reading := model.reading now i) seen gain rule
  cases sort with
  | tumble =>
    exact congrArg (fun rate => if model.holds (now.cell i).mark then 0 else max rate 0)
      (value 0 _)
  | react s j =>
    change (model.capped cap).reacting now i s j = model.reacting now i s j
    unfold reacting
    change ((model.strain s).reactions j).elim 0 _ = ((model.strain s).reactions j).elim 0 _
    cases (model.strain s).reactions j with
    | none => rfl
    | some reaction =>
      by_cases own : (now.cell i).mark.strain = s
      · subst own
        exact congrArg (fun rate : ℝ => if (now.cell i).mark.strain = (now.cell i).mark.strain ∧
          reaction.IsAllowed (now.cell i).mark.property then max rate 0 else 0) (value 0 _)
      · exact (ite_eq_right fun both => own both.1).trans
          (ite_eq_right fun both => own both.1).symm
  | meet target => rfl
  | shed m =>
    change (model.capped cap).shedding now i m = model.shedding now i m
    unfold shedding
    rw [particleRod_capped]
    exact congrArg (fun rate => max rate 0 * ((now.cell i).rest.B / (model.particleRod m 0).B))
      (value 0 ((model.strain (now.cell i).mark.strain).shedding m))
  | bind up =>
    change (model.capped cap).binding now i up = model.binding now i up
    unfold binding
    rw [contacts_capped]
    rfl
  | unbind up => rfl

/-- It is as far past each condition. -/
theorem margin_capped {i : now.alive}
    (seen : model.IsSeen cap (now.cell i).mark.strain (now.rod i).l) (kind : model.Condition) :
    (model.capped cap).margin now i (cappedKind cap kind) = model.margin now i kind := by
  have value (condition) := marginOf_capped (reading := model.reading now i) seen condition
  cases kind with
  | divisionLength => rfl
  | divisionCondition =>
    exact congrArg (min · ((now.cell i).pressed.l - 2 * (now.cell i).rest.r)) (value _)
  | death => exact value _
  | change k => exact value _
  | joint =>
    exact congrArg (fun contacts : Contacts (Fin model.names.strains) => contacts.past
      (fun j => (now.cell j).mark.who) (fun j => (now.rod j).place) i) (contacts_capped cap)
  | detach up => rfl

/-- Its mark changes alike where the same conditions are due. -/
private theorem changedMark_capped (mark : Mark model.names)
    {due : model.Condition → Prop} {due' : (model.capped cap).Condition → Prop}
    (same : ∀ kind, due' (cappedKind cap kind) ↔ due kind) :
    (model.capped cap).changedMark mark due' = model.changedMark mark due := by
  obtain rfl : due = fun kind => due' (cappedKind cap kind) :=
    funext fun kind => propext (same kind).symm
  rfl

/-- An event on a condition changes its mark alike. -/
private theorem changed_capped {i : now.alive}
    (seen : model.IsSeen cap (now.cell i).mark.strain (now.rod i).l) :
    (model.capped cap).changed now i = model.changed now i :=
  congrArg (fun mark : Mark model.names => { now.cell i with mark := mark })
    (changedMark_capped (cap := cap) (now.cell i).mark
      (due := fun kind => 0 ≤ model.margin now i kind)
      (due' := fun kind => 0 ≤ (model.capped cap).margin now i kind)
        fun kind => iff_of_eq (congrArg (0 ≤ ·) (margin_capped seen kind)))

/-- An event on a condition leaves the same. -/
private theorem jump_capped {i : now.alive}
    (seen : model.IsSeen cap (now.cell i).mark.strain (now.rod i).l) :
    (model.capped cap).jump now i = model.jump now i := by
  funext u
  have death : (model.capped cap).margin now i .death = model.margin now i .death :=
    margin_capped seen .death
  have length : (model.capped cap).margin now i .divisionLength =
    model.margin now i .divisionLength := margin_capped seen .divisionLength
  have condition : (model.capped cap).margin now i .divisionCondition =
    model.margin now i .divisionCondition := margin_capped seen .divisionCondition
  unfold jump
  dsimp only
  rw [changed_capped seen]
  simp only [death, length, condition]
  rfl

/-- A cell sheds the same. -/
private theorem shedBy_capped (cell : model.names.Cell) (m : Fin model.names.strains)
    (u : ℕ → unitInterval) :
    (model.capped cap).shedBy cell (.shed m) u = model.shedBy cell (.shed m) u :=
  congrArg (fun particle : ℝ³ → model.names.Cell =>
    if ((model.strain cell.mark.strain).shedding m).isSome then
      (model.keptPlace cell.pressed ((model.strain m).radius : ℚ)
        ((model.strain cell.mark.strain).jitter = .xy) u).map particle
    else none) (funext fun x => particle_capped cap m x u)

/-- **The rules of the two agree where no growing cell is longer than the cap.** -/
theorem agrees_capped (seen : ∀ i, model.IsSeen cap (now.cell i).mark.strain (now.rod i).l) :
    model.coupled.Agrees (model.capped cap).rules (model.capped cap).events (cappedKind cap)
      now where
  growth i u dc := growthRate_capped (reading := model.coupled.reading ⟨now, u, dc⟩ i) (seen i)
  swimming i u dc :=
    valueOf_capped (reading := model.coupled.reading ⟨now, u, dc⟩ i) (seen i) 0 _
  expression i u dc := funext fun gain => funext fun s =>
    valueOf_capped (reading := model.coupled.reading ⟨now, u, dc⟩ i) (seen i) gain
      ((model.strain (now.cell i).mark.strain).expression s)
  exchange i u dc := funext fun gain => funext fun k =>
    valueOf_capped (reading := model.coupled.reading ⟨now, u, dc⟩ i) (seen i) gain
      ((model.strain (now.cell i).mark.strain).exchange k)
  degradation i u dc := funext fun k =>
    valueOf_capped (reading := model.coupled.reading ⟨now, u, dc⟩ i) (seen i) 0
      ((model.strain (now.cell i).mark.strain).degradation k)
  hazard := funext fun i => funext (hazard_capped (seen i))
  margin i := margin_capped (seen i)
  jump := funext fun i => jump_capped (seen i)
  chance := funext fun i => funext fun sort => funext fun u => by
    cases sort with
    | shed m =>
      exact congrArg (fun born : Option model.names.Cell =>
        born.elim (now.toState.strike i (model.struck (now.cell i) (.shed m) u)) fun born =>
          now.toState.shed i (model.struck (now.cell i) (.shed m) u) (Name.shed i
            (Encodable.encode (Vocabulary.Chance.shed (names := model.names) m))
              ((now.cell i).chances (.shed m))) born) (shedBy_capped (now.cell i) m u)
    | _ => rfl
  onEdge i cause := by
    cases cause with
    | inl kind => exact congrArg (fun cell : model.names.Cell =>
        fun u => (model.strain cell.mark.strain).OnEdge u (now.cell i)) (changed_capped (seen i))
    | inr sort => cases sort <;> rfl

end MicroSimulator.Model
