module

public import MicroSimulator.Coupling.RandomState /- State.stronglyMeasurable_of_names -/
public import MicroSimulator.Document.Commute /- look_leave_of_divides -/
public import MicroSimulator.Document.Random /- Distribution.measurable_sample -/

/-!
# What an event leaves is measurable

An event leaves a state that depends on the state before and on the numbers drawn. Where the first
is a strongly measurable function of the draws, so is what the event of a cell leaves,
`Model.stronglyMeasurable_leave`.
-/

@[expose] public section

open Filter Topology MeasureTheory TopologicalSpace Set

namespace MicroSimulator

open Document

variable {Ω : Type*} [MeasurableSpace Ω]

/-- What holds in either of two cases is measurable if it is in each and the case is. -/
theorem measurableSet_ite {P A B : Ω → Prop} [DecidablePred P] (case : MeasurableSet {ω | P ω})
    (one : MeasurableSet {ω | A ω}) (two : MeasurableSet {ω | B ω}) :
    MeasurableSet {ω | if P ω then A ω else B ω} := by
  have : {ω | if P ω then A ω else B ω} =
      {ω | P ω} ∩ {ω | A ω} ∪ {ω | P ω}ᶜ ∩ {ω | B ω} := by
    ext ω
    by_cases here : P ω <;> simp [here]
  exact this ▸ (case.inter one).union (case.compl.inter two)

/-! ### Marks -/

/-- A topology that a map to a metric space and one to a discrete space give together comes from a
metric, if the two maps tell all points apart. -/
private theorem metrizable_inf_discrete {X Y Z : Type*} [TopologicalSpace Y] [MetrizableSpace Y]
    [discrete : TopologicalSpace Z] [DiscreteTopology Z] (f : X → Y) (g : X → Z)
    (apart : Function.Injective fun x => (f x, g x)) :
    @MetrizableSpace X (.induced f inferInstance ⊓ .induced g discrete) := by
  let : TopologicalSpace X := .induced f inferInstance ⊓ .induced g discrete
  refine IsEmbedding.metrizableSpace (f := fun x => (f x, g x)) ⟨⟨?_⟩, apart⟩
  exact ((induced_inf (g := fun x => (f x, g x)) (t₁ := .induced Prod.fst inferInstance)
    (t₂ := .induced Prod.snd discrete)).trans
      (congrArg₂ (· ⊓ ·) induced_compose induced_compose)).symm

section Marks

variable {names : Vocabulary}

/-- The topology of marks comes from a metric. -/
instance : MetrizableSpace (Mark names) := by
  refine @metrizable_inf_discrete _ _ _ _ _ ⊥ (@DiscreteTopology.mk _ ⊥ rfl)
    (fun mark : Mark names => (mark.strain, mark.divisionLength)) Mark.kept ?_
  rintro ⟨strain, property, length, fixed⟩ ⟨strain', property', length', fixed'⟩ same
  simp only [Mark.kept, Prod.mk.injEq] at same
  obtain ⟨⟨rfl, rfl⟩, rfl, rfl⟩ := same
  rfl

/-- A mark varies continuously with its division length and with the mark that it is made from. -/
theorem Mark.continuous_withLength :
    Continuous fun p : Mark names × ℝ => { p.1 with divisionLength := p.2 } := by
  refine continuous_iff_continuousAt.mpr fun p => ?_
  exact Mark.tendsto (continuous_fst.tendsto p).mark_strain (continuous_fst.tendsto p).mark_kept
    (continuous_snd.tendsto p)

/-- The strain of a mark varies continuously with it. -/
theorem Mark.continuous_strain : Continuous (Mark.strain : Mark names → _) :=
  continuous_iff_continuousAt.mpr fun _ =>
    tendsto_nhds_of_eventually_eq (tendsto_id (x := 𝓝 _)).mark_strain

end Marks

/-- **The direction after a tumble is measurable** in the numbers drawn. -/
theorem measurable_tumbleDirection (inPlane : Bool) :
    Measurable (tumbleDirection inPlane) := by
  have number (k : ℕ) : Measurable fun u : ℕ → unitInterval => (u k : ℝ) :=
    measurable_subtype_coe.comp (measurable_pi_apply k)
  have angle : Measurable fun u : ℕ → unitInterval => 2 * Real.pi * (u 0 : ℝ) :=
    (number 0).const_mul _
  have height : Measurable fun u : ℕ → unitInterval =>
      if inPlane then (0 : ℝ) else 2 * (u 1 : ℝ) - 1 := by
    cases inPlane
    · exact ((number 1).const_mul 2).sub_const 1
    · exact measurable_const
  have width := (measurable_const (a := (1 : ℝ)).sub (height.pow_const 2)).sqrt
  refine (PiLp.continuous_toLp 2 _).measurable.comp (measurable_pi_iff.mpr fun i => ?_)
  fin_cases i
  · exact width.mul (Real.measurable_cos.comp angle)
  · exact width.mul (Real.measurable_sin.comp angle)
  · exact height

/-! ### Daughters -/

section Daughters

variable {names : Vocabulary} (strain : Strain names) {u : Ω → ℕ → unitInterval}
  (numbers : Measurable u) {parent : Ω → Cell (Fin names.species) (Mark names)}
  (random : StronglyMeasurable parent) (second : Bool)

include numbers in
/-- The number drawn for one thing is measurable. -/
private theorem measurable_drawFor (k : ℕ) : Measurable fun ω => drawFor (u ω) second k :=
  (measurable_pi_apply _).comp numbers

include numbers in
/-- The part of a daughter is measurable. -/
private theorem measurable_part : Measurable fun ω => strain.part (u ω) second := by
  have share : Measurable fun ω => strain.share (u ω) := by
    have drawn : Measurable fun ω =>
        strain.divisionFraction.elim (1 / 2 : ℝ) (·.sample (u ω 0)) := by
      cases strain.divisionFraction with
      | none => exact measurable_const
      | some fraction =>
        exact fraction.measurable_sample.comp ((measurable_pi_apply 0).comp numbers)
    exact Measurable.ite ((measurableSet_lt measurable_const drawn).inter
      (measurableSet_lt drawn measurable_const)) drawn measurable_const
  cases second
  · exact share
  · exact share.const_sub 1

include numbers in
/-- The jitter of a daughter is measurable. -/
private theorem measurable_wobble : Measurable fun ω => strain.wobble (u ω) second := by
  have along (k : ℕ) : Measurable fun ω => (2 * (drawFor (u ω) second k : ℝ) - 1) / 1000 :=
    (((measurable_subtype_coe.comp (measurable_drawFor numbers second k)).const_mul 2).sub_const
      1).div_const 1000
  unfold Strain.wobble
  cases strain.jitter with
  | none => exact measurable_const
  | xy =>
    refine (PiLp.continuous_toLp 2 _).measurable.comp (measurable_pi_iff.mpr fun i => ?_)
    fin_cases i
    · exact along 0
    · exact along 1
    · exact measurable_const
  | xyz =>
    refine (PiLp.continuous_toLp 2 _).measurable.comp (measurable_pi_iff.mpr fun i => ?_)
    fin_cases i
    · exact along 0
    · exact along 1
    · exact along 2

include numbers in
/-- The turn of a daughter is strongly measurable. -/
private theorem stronglyMeasurable_turn {p : Ω → ℝ³} (random : StronglyMeasurable p) :
    StronglyMeasurable fun ω => strain.turn (u ω) (p ω) second := by
  have drawn : StronglyMeasurable fun ω => strain.drawnAxis (u ω) second :=
    ((measurable_tumbleDirection _).comp
      (measurable_pi_iff.mpr fun _ => measurable_drawFor numbers second _)).stronglyMeasurable
  have across : StronglyMeasurable fun ω => strain.drawnAcross (u ω) (p ω) second :=
    drawn.sub (StronglyMeasurable.smul (f := fun ω => inner ℝ (strain.drawnAxis (u ω) second) (p ω))
      (drawn.inner random) random)
  refine StronglyMeasurable.add (.sub ?_ random)
    (measurable_wobble strain numbers second).stronglyMeasurable
  unfold Strain.newAxis
  cases strain.divisionAxis with
  | same => exact random
  | any => exact drawn
  | across =>
    exact .ite (across.measurable (measurableSet_singleton 0)) random
      (across.norm.measurable.inv.stronglyMeasurable.smul across)

open Classical in
include numbers random in
/-- **A daughter that chance decides is strongly measurable** if its parent is. -/
theorem Document.Strain.stronglyMeasurable_daughter
    (other : Cell (Fin names.species) (Mark names)) :
    StronglyMeasurable fun ω => if room : 2 * (parent ω).rest.r ≤ (parent ω).pressed.l then
      strain.daughter (u ω) (parent ω) room second else other := by
  have parts := Cell.continuous_coordinates.comp_stronglyMeasurable random
  have x : StronglyMeasurable fun ω => (parent ω).rest.x := parts.fst.fst
  have p : StronglyMeasurable fun ω => (parent ω).rest.p := parts.fst.snd.fst
  have l : StronglyMeasurable fun ω => (parent ω).pressed.l :=
    (parts.fst.snd.snd.fst.add parts.fst.snd.snd.snd.snd.neg).sup stronglyMeasurable_const
  have r : StronglyMeasurable fun ω => (parent ω).rest.r := parts.fst.snd.snd.snd.fst
  have compression : StronglyMeasurable fun ω => strain.part (u ω) second * (parent ω).C :=
    (measurable_part strain numbers second).stronglyMeasurable.mul parts.fst.snd.snd.snd.snd
  have q (s) : StronglyMeasurable fun ω => (parent ω).q s :=
    (continuous_apply s).comp_stronglyMeasurable parts.snd.fst
  have mark : StronglyMeasurable fun ω => (parent ω).mark := parts.snd.snd.fst
  have room : MeasurableSet {ω | 2 * (parent ω).rest.r ≤ (parent ω).pressed.l} :=
    measurableSet_le (r.measurable.const_mul 2) l.measurable
  have length : StronglyMeasurable fun ω => strain.daughterLength (u ω) (parent ω) second :=
    (measurable_part strain numbers second).stronglyMeasurable.mul (l.sub (r.const_mul 2))
  have axis : StronglyMeasurable fun ω => (parent ω).rest.p +
      strain.turn (u ω) (parent ω).rest.p second :=
    p.add (stronglyMeasurable_turn strain numbers second p)
  have divides : StronglyMeasurable fun ω => strain.nextDivision (drawFor (u ω) second 3)
      (strain.daughterLength (u ω) (parent ω) second) := by
    unfold nextDivision
    cases strain.divisionLength with
    | none => exact stronglyMeasurable_const
    | some distribution =>
      have sample := (distribution.measurable_sample.comp
        (measurable_drawFor numbers second 3)).stronglyMeasurable
      simp only [Option.elim]
      split_ifs
      · exact length.add sample
      · exact stronglyMeasurable_const.add sample
  let cell (ω : Ω) : Cell (Fin names.species) (Mark names) :=
    if room : 2 * (parent ω).rest.r ≤ (parent ω).pressed.l then
      strain.daughter (u ω) (parent ω) room second else other
  have each {E : Type} [TopologicalSpace E] (F : Cell (Fin names.species) (Mark names) → E)
      {g : Ω → E} (measurable : StronglyMeasurable g)
      (eq : ∀ ω here, F (strain.daughter (u ω) (parent ω) here second) = g ω) :
      StronglyMeasurable fun ω => F (cell ω) :=
    stronglyMeasurable_dite room F measurable eq
  refine Cell.stronglyMeasurable (f := cell)
    (each (fun cell => cell.rest.x)
      (x.add ((((l.sub length).measurable.div_const 2).const_mul
        (side second)).stronglyMeasurable.smul p)) fun ω here => strain.x_daughter _ _ here second)
    (each (fun cell => cell.rest.p) (axis.norm.measurable.inv.stronglyMeasurable.smul axis)
      fun ω here => strain.p_daughter _ _ here second)
    (each (fun cell => cell.rest.l) ((length.add compression).sup stronglyMeasurable_const)
      fun ω here => strain.l_daughter _ _ here second)
    (each (fun cell => cell.rest.r) r fun ω here => strain.r_daughter _ _ here second)
    (each (fun cell => cell.C) compression fun ω here => strain.C_daughter _ _ here second)
    (fun s => ?_)
    (each (fun cell => cell.mark)
      (Mark.continuous_withLength.comp_stronglyMeasurable (mark.prodMk divides)) fun ω here => ?_)
    (each (fun cell => cell.events) (g := fun _ => 0) stronglyMeasurable_const fun _ _ => rfl)
    (each (fun cell => cell.chances) (g := fun _ => 0) stronglyMeasurable_const fun _ _ => rfl)
    (each (fun cell => cell.waited) (g := fun _ => 0) stronglyMeasurable_const fun _ _ => rfl)
  · have inherits : StronglyMeasurable fun ω => strain.inherits (u ω) (parent ω).q second s := by
      unfold Strain.inherits
      cases strain.inheritance s with
      | none => exact q s
      | some factor =>
        exact (measurable_const.max ((q s).measurable.mul (factor.measurable_sample.comp
          (measurable_drawFor numbers second (6 + s))))).stronglyMeasurable
    exact each (fun cell => cell.q s) inherits fun _ _ => rfl
  · rw [← strain.divisionLength_daughter _ _ here second]
    rfl

end Daughters

/-! ### Cells that tumble -/

/-- **A cell that tumbles is strongly measurable** if it is before and its new axis is. -/
theorem Cell.stronglyMeasurable_tumbled {ξ M : Type*} [Finite ξ] [TopologicalSpace M]
    [MetrizableSpace M] {parent : Ω → Cell ξ M} (random : StronglyMeasurable parent)
    {p : Ω → ℝ³} (unit : ∀ ω, ‖p ω‖ = 1) (axis : StronglyMeasurable p) :
    StronglyMeasurable fun ω => (parent ω).tumbled (p ω) (unit ω) := by
  have parts := Cell.continuous_coordinates.comp_stronglyMeasurable random
  exact Cell.stronglyMeasurable parts.fst.fst axis parts.fst.snd.snd.fst parts.fst.snd.snd.snd.fst
    parts.fst.snd.snd.snd.snd (fun s => (continuous_apply s).comp_stronglyMeasurable parts.snd.fst)
    parts.snd.snd.fst parts.snd.snd.snd.fst
    ((measurable_from_top (f := (· + 1))).comp
      parts.snd.snd.snd.snd.fst.measurable).stronglyMeasurable stronglyMeasurable_const

/-! ### What is left -/

namespace Model

variable {model : Model} {draws : Ω → Draws} (random_draws : Measurable draws)
  {state : Ω → model.State} (random : StronglyMeasurable state) (name : Name)

/-- The cell with a name is what is found under it. -/
theorem cellOr_eq_look (other : Cell (Fin model.names.species) (Mark model.names))
    (state : model.State) (name : Name) :
    State.cellOr other state name = (look state name).getD other := by
  by_cases here : name ∈ state.alive
  · rw [State.cellOr_of_mem other here, look_of_mem here]
    rfl
  · rw [State.cellOr_of_notMem other here, look_of_notMem here]
    rfl

/-- A living cell is found, and no other. -/
theorem mem_alive_iff (state : model.State) (name : Name) :
    name ∈ state.alive ↔ (look state name).isSome := by
  by_cases here : name ∈ state.alive
  · simp [look_of_mem here, here]
  · simp [look_of_notMem here, here]

include random in
/-- It is measurable whether a name is that of a living cell. -/
theorem measurableSet_mem_alive : MeasurableSet {ω | name ∈ (state ω).alive} := by
  have open_mem : IsOpen {state : model.State | name ∈ state.alive} :=
    isOpen_iff_eventually.mpr fun state here =>
      (State.eventually_alive_eq state).mono fun near same =>
        show name ∈ near.alive from same.symm ▸ here
  borelize model.State
  exact random.measurable open_mem.measurableSet

open Classical in
include random_draws random in
/-- **What the event of a cell leaves is strongly measurable**, where it is measurable for what the
cell is due. Where nothing is due the state stays as it is. -/
theorem stronglyMeasurable_leave
    (excesses : ∀ cause, MeasurableSet {ω | 0 ≤ excessOf (draws ω) (state ω) name cause}) :
    StronglyMeasurable fun ω =>
      if IsDueTo (draws ω) (state ω) name then leave (draws ω) (state ω) name else state ω := by
  rcases isEmpty_or_nonempty (Cell (Fin model.names.species) (Mark model.names)) with
    none | ⟨⟨other⟩⟩
  · have never (ω) : ¬ IsDueTo (draws ω) (state ω) name := fun due =>
      none.elim ((state ω).cell ⟨name, due.mem⟩)
    simpa only [never, ite_false] using random
  have margins (kind : Condition) : MeasurableSet {ω | 0 ≤ marginOf (state ω) name kind} :=
    excesses (some kind)
  -- the parent and the numbers that its event draws
  let parent (ω : Ω) := State.cellOr other (state ω) name
  have random_parent : StronglyMeasurable parent :=
    (State.continuous_cellOr other name).comp_stronglyMeasurable random
  have parts := Cell.continuous_coordinates.comp_stronglyMeasurable random_parent
  have events (k : ℕ) : MeasurableSet {ω | (parent ω).events = k} :=
    (parts.snd.snd.snd.fst.measurable) (measurableSet_singleton k)
  have strains (s) : MeasurableSet {ω | (parent ω).mark.strain = s} :=
    (Mark.continuous_strain.comp_stronglyMeasurable parts.snd.snd.fst).measurable
      (measurableSet_singleton s)
  have numbers : Measurable fun ω => drawnFor (draws ω) name (parent ω) :=
    (stronglyMeasurable_choose events (h := fun k ω => (draws ω (name, k)).2.2)
      (fun k => ((measurable_pi_apply _).comp random_draws).snd.snd.stronglyMeasurable)
        fun _ => rfl).measurable
  let daughter (second : Bool) (ω : Ω) : Cell (Fin model.names.species) (Mark model.names) :=
    if room : 2 * (parent ω).rest.r ≤ (parent ω).pressed.l then
      (model.strain (parent ω).mark.strain).daughter (drawnFor (draws ω) name (parent ω))
        (parent ω) room second else other
  have random_daughter (second : Bool) : StronglyMeasurable (daughter second) :=
    stronglyMeasurable_choose strains
      (fun s => (model.strain s).stronglyMeasurable_daughter numbers random_parent second other)
        fun _ => rfl
  -- the parent after a tumble
  have chances (k : ℕ) : MeasurableSet {ω | (parent ω).chances = k} :=
    (parts.snd.snd.snd.snd.fst.measurable) (measurableSet_singleton k)
  have numbers' : Measurable fun ω => (draws ω).ofChance name (parent ω) :=
    (stronglyMeasurable_choose chances (h := fun k ω => (draws ω (name, k)).2.1)
      (fun k => ((measurable_pi_apply _).comp random_draws).snd.fst.stronglyMeasurable)
        fun _ => rfl).measurable
  let tumbles (ω : Ω) : Cell (Fin model.names.species) (Mark model.names) :=
    (parent ω).tumbled _ (norm_tumbleDirection
      (model.strain (parent ω).mark.strain).tumblesInPlane ((draws ω).ofChance name (parent ω)))
  have random_tumbles : StronglyMeasurable tumbles :=
    Cell.stronglyMeasurable_tumbled random_parent _ (stronglyMeasurable_choose strains
      (h := fun s ω => tumbleDirection (model.strain s).tumblesInPlane
        ((draws ω).ofChance name (parent ω)))
      (fun s => ((measurable_tumbleDirection _).comp numbers').stronglyMeasurable) fun _ => rfl)
  -- whether it divides, is gone, or tumbles
  let divides (ω : Ω) : Prop := ∃ kind : Condition, kind.Divides ∧ 0 ≤ marginOf (state ω) name kind
  have random_divides : MeasurableSet {ω | divides ω} := by
    have : {ω | divides ω} =
        ⋃ kind : Condition, {ω | kind.Divides ∧ 0 ≤ marginOf (state ω) name kind} := by
      ext ω
      simp [divides]
    rw [this]
    exact .iUnion fun kind => (MeasurableSet.const _).inter (margins kind)
  let leaves (ω : Ω) : Prop := ∃ kind : Condition, 0 ≤ marginOf (state ω) name kind
  have random_leaves : MeasurableSet {ω | leaves ω} := by
    have : {ω | leaves ω} = ⋃ kind : Condition, {ω | 0 ≤ marginOf (state ω) name kind} := by
      ext ω
      simp [leaves]
    rw [this]
    exact .iUnion margins
  have random_due : MeasurableSet {ω | IsDueTo (draws ω) (state ω) name} := by
    have : {ω | IsDueTo (draws ω) (state ω) name} =
        ⋃ cause, {ω | 0 ≤ excessOf (draws ω) (state ω) name cause} := by
      ext ω
      simp [IsDueTo]
    rw [this]
    exact .iUnion excesses
  let after (ω : Ω) : model.State :=
    if IsDueTo (draws ω) (state ω) name then leave (draws ω) (state ω) name else state ω
  -- what is found under each name
  have found (ω : Ω) (found_name : Name) : look (after ω) found_name =
      if divides ω then
        if found_name = Name.daughter name (parent ω).events false then some (daughter false ω)
        else if found_name = Name.daughter name (parent ω).events true then some (daughter true ω)
        else if found_name = name then none else look (state ω) found_name
      else if leaves ω then
        if found_name = name then none else look (state ω) found_name
      else if IsDueTo (draws ω) (state ω) name then
        if found_name = name then some (tumbles ω) else look (state ω) found_name
      else look (state ω) found_name := by
    by_cases due : IsDueTo (draws ω) (state ω) name
    · have after_eq : after ω = leave (draws ω) (state ω) name := ite_eq_left due
      let i : (state ω).alive := ⟨name, due.mem⟩
      have parent_eq : parent ω = (state ω).cell i := State.cellOr_of_mem other due.mem
      rw [after_eq]
      rcases event_cases (state ω) name with
        ⟨kind, kind_divides, past⟩ | ⟨stays, kind, gone, past⟩ | stays
      · have here : divides ω := ⟨kind, kind_divides, past⟩
        have room := room_of_margin (i := i) kind_divides past
        have daughter_eq (second : Bool) : daughter second ω =
            (strainAt i).daughter (drawnFor (draws ω) i ((state ω).cell i)) ((state ω).cell i) room
              second := by
          have room' : 2 * (parent ω).rest.r ≤ (parent ω).pressed.l := parent_eq ▸ room
          refine (dite_eq_left room').trans ?_
          unfold strainAt
          congr 1 <;> rw [parent_eq]
        rw [ite_eq_left here, daughter_eq, daughter_eq, parent_eq]
        exact look_leave_of_divides (i := i) kind_divides past found_name
      · have not_here : ¬ divides ω := fun ⟨kind, kind_divides, past⟩ =>
          not_lt.mpr past (stays kind kind_divides)
        have here : leaves ω := ⟨kind, past⟩
        rw [ite_eq_right not_here, ite_eq_left here,
          show leave (draws ω) (state ω) name = _ from
            leave_of_leaves (i := i) (draws ω) stays gone past]
        exact look_remove i found_name
      · have not_here : ¬ divides ω := fun ⟨kind, _, past⟩ => not_lt.mpr past (stays kind)
        have not_gone : ¬ leaves ω := fun ⟨kind, past⟩ => not_lt.mpr past (stays kind)
        have tumbles_eq : tumbles ω = ((state ω).cell i).tumbled _
            (norm_heading (draws ω) (state ω) i) := by
          have turned (cell cell' : Cell (Fin model.names.species) (Mark model.names))
              (same : cell = cell') : cell.tumbled _ (norm_tumbleDirection
                (model.strain cell.mark.strain).tumblesInPlane ((draws ω).ofChance name cell)) =
                  cell'.tumbled _ (norm_tumbleDirection (model.strain
                    cell'.mark.strain).tumblesInPlane ((draws ω).ofChance name cell')) := by
            subst same
            rfl
          exact turned _ _ parent_eq
        rw [ite_eq_right not_here, ite_eq_right not_gone, ite_eq_left due, tumbles_eq]
        exact look_leave_of_tumbles (i := i) stays found_name
    · have not_here : ¬ divides ω := fun ⟨kind, _, past⟩ => due ⟨some kind, past⟩
      have not_gone : ¬ leaves ω := fun ⟨kind, past⟩ => due ⟨some kind, past⟩
      rw [ite_eq_right not_here, ite_eq_right not_gone, ite_eq_right due]
      exact congrArg (look · found_name) (ite_eq_right due)
  have named (second : Bool) (found_name : Name) :
      MeasurableSet {ω | found_name = Name.daughter name (parent ω).events second} :=
    parts.snd.snd.snd.fst.measurable
      (MeasurableSet.of_discrete (s := {k | found_name = Name.daughter name k second}))
  refine State.stronglyMeasurable_of_names (f := after) other (fun found_name => ?_)
    (fun found_name => ?_) ?_ ?_
  · have : {ω | found_name ∈ (after ω).alive} = {ω | if divides ω then
        if found_name = Name.daughter name (parent ω).events false then True
        else if found_name = Name.daughter name (parent ω).events true then True
        else if found_name = name then False else found_name ∈ (state ω).alive
      else if leaves ω then
        if found_name = name then False else found_name ∈ (state ω).alive
      else if IsDueTo (draws ω) (state ω) name then
        if found_name = name then True else found_name ∈ (state ω).alive
      else found_name ∈ (state ω).alive} := by
      ext ω
      simp only [mem_ofPred_eq, mem_alive_iff, found]
      split_ifs <;> simp
    rw [this]
    have old := measurableSet_mem_alive random found_name
    have less : MeasurableSet
        {ω | if found_name = name then False else found_name ∈ (state ω).alive} :=
      measurableSet_ite (.const _) (.const _) old
    exact measurableSet_ite random_divides (measurableSet_ite (named false found_name) (.const _)
      (measurableSet_ite (named true found_name) (.const _) less))
        (measurableSet_ite random_leaves less
          (measurableSet_ite random_due (measurableSet_ite (.const _) (.const _) old) old))
  · have eq : (fun ω => State.cellOr other (after ω) found_name) = fun ω => if divides ω then
        if found_name = Name.daughter name (parent ω).events false then daughter false ω
        else if found_name = Name.daughter name (parent ω).events true then daughter true ω
        else if found_name = name then other else State.cellOr other (state ω) found_name
      else if leaves ω then
        if found_name = name then other else State.cellOr other (state ω) found_name
      else if IsDueTo (draws ω) (state ω) name then
        if found_name = name then tumbles ω else State.cellOr other (state ω) found_name
      else State.cellOr other (state ω) found_name := by
      funext ω
      simp only [cellOr_eq_look, found]
      split_ifs <;> rfl
    rw [eq]
    have old : StronglyMeasurable fun ω => State.cellOr other (state ω) found_name :=
      (State.continuous_cellOr other found_name).comp_stronglyMeasurable random
    have less : StronglyMeasurable fun ω =>
        if found_name = name then other else State.cellOr other (state ω) found_name :=
      stronglyMeasurable_const.ite (.const _) old
    exact .ite random_divides (.ite (named false found_name) (random_daughter false)
      (.ite (named true found_name) (random_daughter true) less)) (.ite random_leaves less
        (.ite random_due (random_tumbles.ite (.const _) old) old))
  · have t_eq : (fun ω => (after ω).t) = fun ω => (state ω).t := by
      funext ω
      change (if _ then _ else _ : model.State).t = _
      split_ifs
      · exact leave_t _
      · rfl
    exact t_eq ▸ State.continuous_t.comp_stronglyMeasurable random
  · have c_eq : (fun ω => (after ω).c) = fun ω => (state ω).c := by
      funext ω
      change (if _ then _ else _ : model.State).c = _
      split_ifs
      · exact leave_c
      · rfl
    exact c_eq ▸ (continuous_induced_dom (f := State.coordinates)).snd.snd.comp_stronglyMeasurable
      random

end Model

end MicroSimulator
