module

public import MicroSimulator.WellPosedness.Continuity.NearState /- tendsto_marginOf -/

/-!
# What an event leaves is continuous in the state

Two states that are near can still leave states that are far apart, if in one the cell divides and
in the other it dies. That happens only where both conditions are met at once. Where an event has
one cause, the cells of near states that are due are due for the same one, and what they leave is
near, `Model.tendsto_leave`. A cell that only changes its strain becomes one of the same strain in
all of them, and one that lets go of its joint does so in all. The numbers drawn are the same,
because they belong to the name of the cell, and for a random event to the number of events of its
sort that the cell has had.

A daughter has its parent's axis, or one that is drawn, turned a little. The turn is so much shorter
than the axis that the two cannot cancel, so the new axis varies continuously. An axis drawn across
the parent's is the part of a drawn direction that lies across, and it varies continuously unless
that part is nothing. Then the division is on an edge, `Strain.OnEdge`. No other way to draw the
axis would avoid this: a field of directions across the axes of all parents, one for each, has a
jump somewhere, since a sphere has no continuous field of tangents without a zero.

Where a strain anchors its lineages, the daughter that stays is the one on the side of the split
where the lineage is attached. That side is the same for all near cells, unless the lineage is
attached just at the split, and then the division is on an edge as well.

A cell that sheds a particle tries places in turn until one is kept. Near cells keep the same try,
and the places are near, unless the number that decides is just the room at the place, or the
direction drawn is that of the axis. Then the event is on an edge, `Model.IsShedOnEdge`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology

namespace MicroSimulator

open Document

/-! ### Daughters -/

section Daughters

variable {names : Vocabulary} (strain : Strain names) (u : ℕ → unitInterval)

/-- **The daughter of a cell** with the name `name` that has room to divide. -/
noncomputable def Document.Strain.daughter
    (parent : names.Cell) (name : Name) (room : 2 * parent.rest.r ≤ parent.pressed.l)
    (second : Bool) : names.Cell :=
  let division := strain.division u parent.pressed room
  let rod := if second then division.second else division.first
  let share := (if second then 1 - division.α else division.α) * parent.C
  ⟨(rod.towards (parent.rest.p + strain.turn u parent.rest.p second)).lengthened share, share,
    strain.inherits u parent.q second,
    { parent.mark with
      property := strain.deals u (strain.biomassShare u parent) parent.mark.property second
      divisionLength := strain.nextDivision (drawFor u second 3) rod.l
      fixed := strain.keepsHeld u parent second
      tips := parent.mark.tips.daughter name strain.growsInChains second
      links := fun up => if up = second then parent.mark.links up else 0 }, 0, 0⟩

/-- **A jitter is shorter than an axis.** -/
theorem Document.Strain.norm_wobble_lt (second : Bool) : ‖strain.wobble u second‖ < 1 := by
  have small (k : ℕ) : ((2 * (drawFor u second k : ℝ) - 1) / 1000) ^ 2 ≤ 1 / 1000000 := by
    have nonneg := (drawFor u second k).2.1
    have le_one := (drawFor u second k).2.2
    rw [div_pow]
    have : (2 * (drawFor u second k : ℝ) - 1) ^ 2 ≤ 1 := by nlinarith
    rw [div_le_div_iff₀ (by norm_num) (by norm_num)]
    linarith
  have square : ‖strain.wobble u second‖ ^ 2 < 1 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    unfold wobble
    have := small 0
    have := small 1
    have := small 2
    cases strain.jitter <;> simp <;> linarith
  nlinarith [norm_nonneg (strain.wobble u second)]

/-- The share of the parent's length, less two caps, that a daughter receives. -/
noncomputable def Document.Strain.part (second : Bool) : ℝ :=
  if second then 1 - strain.share u else strain.share u

/-- The way that a daughter lies from the middle of its parent. -/
def side (second : Bool) : ℝ :=
  if second then 1 else -1

section Formulas

variable (parent : names.Cell) (name : Name)
  (room : 2 * parent.rest.r ≤ parent.pressed.l) (second : Bool)

/-- **The length that a daughter has under its load.** -/
noncomputable def Document.Strain.daughterLength : ℝ :=
  strain.part u second * (parent.pressed.l - 2 * parent.rest.r)

/-- The length of a daughter at rest. -/
theorem Document.Strain.l_daughter : (strain.daughter u parent name room second).rest.l =
    max (strain.daughterLength u parent second + strain.part u second * parent.C) 0 := by
  have α := strain.α_division u parent.pressed room
  cases second
  · exact congrArg (fun α => max (α * _ + α * _) 0) α
  · exact congrArg (fun α => max ((1 - α) * _ + (1 - α) * _) 0) α

/-- The place of a daughter. -/
theorem Document.Strain.x_daughter : (strain.daughter u parent name room second).rest.x =
    parent.rest.x + (side second *
      ((parent.pressed.l - strain.daughterLength u parent second) / 2)) • parent.rest.p := by
  have α := strain.α_division u parent.pressed room
  cases second
  · refine ((strain.division u parent.pressed room).x_first).trans ?_
    have length : (strain.division u parent.pressed room).first.l =
        strain.daughterLength u parent false := congrArg (· * _) α
    rw [length, sub_eq_add_neg, ← neg_smul]
    simp only [side, daughterShift, Bool.false_eq_true, ite_false, neg_one_mul]
    rfl
  · refine ((strain.division u parent.pressed room).x_second).trans ?_
    have length : (strain.division u parent.pressed room).second.l =
        strain.daughterLength u parent true := congrArg (fun α => (1 - α) * _) α
    rw [length]
    simp only [side, daughterShift, ite_true, one_mul]
    rfl

/-- The radius of a daughter. -/
theorem Document.Strain.r_daughter :
    (strain.daughter u parent name room second).rest.r = parent.rest.r := by
  cases second <;> rfl

/-- The compression of a daughter. -/
theorem Document.Strain.C_daughter :
    (strain.daughter u parent name room second).C = strain.part u second * parent.C := by
  have α := strain.α_division u parent.pressed room
  cases second
  · exact congrArg (· * _) α
  · exact congrArg (fun α => (1 - α) * _) α

/-- A daughter's axis before its jitter has length one. -/
theorem Document.Strain.norm_newAxis {p : ℝ³} (unit_p : ‖p‖ = 1) :
    ‖strain.newAxis u p second‖ = 1 := by
  unfold newAxis
  cases strain.divisionAxis with
  | same => exact unit_p
  | any => exact norm_tumbleDirection _ _
  | across =>
    dsimp only
    split_ifs with none
    · exact unit_p
    · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr none)]

/-- An axis and a turn give the new axis and its jitter. -/
theorem Document.Strain.add_turn (p : ℝ³) :
    p + strain.turn u p second = strain.newAxis u p second + strain.wobble u second := by
  unfold turn
  abel

/-- An axis and a jitter do not cancel. -/
theorem Document.Strain.p_add_turn_ne_zero :
    parent.rest.p + strain.turn u parent.rest.p second ≠ 0 := by
  rw [strain.add_turn]
  intro none
  have short := strain.norm_wobble_lt u second
  rw [← neg_eq_of_add_eq_zero_right none, norm_neg,
    strain.norm_newAxis u second parent.rest.unit_p] at short
  exact lt_irrefl _ short

/-- The axis of a daughter. -/
theorem Document.Strain.p_daughter : (strain.daughter u parent name room second).rest.p =
    ‖parent.rest.p + strain.turn u parent.rest.p second‖⁻¹ •
      (parent.rest.p + strain.turn u parent.rest.p second) :=
  ite_eq_right (strain.p_add_turn_ne_zero u parent second)

/-- The length at which a daughter divides. -/
theorem Document.Strain.divisionLength_daughter :
    (strain.daughter u parent name room second).mark.divisionLength =
      strain.nextDivision (drawFor u second 3) (strain.daughterLength u parent second) := by
  have α := strain.α_division u parent.pressed room
  cases second
  · exact congrArg (fun α => strain.nextDivision _ (α * _)) α
  · exact congrArg (fun α => strain.nextDivision _ ((1 - α) * _)) α

end Formulas

/-- **How many molecules a daughter takes** is the same for near shares of the biomass, unless the
number drawn for one is just the share. -/
theorem eventually_taken_eq {B : Type*} {l : Filter B} {f : B → ℝ} {share : ℝ}
    (tendsto : Tendsto f l (𝓝 share)) {n : ℕ} {u : ℕ → unitInterval}
    (decided : ∀ m < n, (u m : ℝ) ≠ share) : ∀ᶠ b in l, taken n (f b) u = taken n share u := by
  have each : ∀ᶠ b in l, ∀ m ∈ Finset.range n, ((u m : ℝ) < f b ↔ (u m : ℝ) < share) := by
    refine (Finset.eventually_all _).mpr fun m m_mem => ?_
    rcases (decided m (Finset.mem_range.mp m_mem)).lt_or_gt with less | more
    · exact (tendsto.eventually_const_lt less).mono fun _ near => iff_of_true near less
    · exact (tendsto.eventually_lt_const more).mono fun _ near =>
        iff_of_false near.not_gt more.not_gt
  refine each.mono fun b same => ?_
  unfold taken Reactions.dealt
  refine List.countP_congr fun v v_mem => ?_
  obtain ⟨m, m_mem, rfl⟩ := List.mem_map.mp v_mem
  simpa using same m (by simpa using m_mem)

variable {B : Type*} {l : Filter B} {f : B → names.Cell}
  {parent : names.Cell}

/-- **The turns of the daughters of near cells are near**, unless the division is on an edge. -/
theorem Document.Strain.tendsto_turn (tendsto : Tendsto f l (𝓝 parent))
    (decided : ¬ strain.OnEdge u parent) (second : Bool) :
    Tendsto (fun b => strain.turn u (f b).rest.p second) l
      (𝓝 (strain.turn u parent.rest.p second)) := by
  refine Tendsto.add_const _ (Tendsto.sub ?_ tendsto.cell_p)
  unfold newAxis
  cases axis : strain.divisionAxis with
  | same => exact tendsto.cell_p
  | any => exact tendsto_const_nhds
  | across =>
    dsimp only
    have some : strain.drawnAcross u parent.rest.p second ≠ 0 := fun none =>
      decided (.inl ⟨axis, second, none⟩)
    have near : Tendsto (fun b => strain.drawnAcross u (f b).rest.p second) l
        (𝓝 (strain.drawnAcross u parent.rest.p second)) :=
      tendsto_const_nhds.sub ((tendsto_const_nhds.inner tendsto.cell_p).smul tendsto.cell_p)
    rw [ite_eq_right some]
    exact ((near.norm.inv₀ (norm_ne_zero_iff.mpr some)).smul near).congr'
      ((near.eventually_ne some).mono fun _ some => (ite_eq_right some).symm)

/-- **The first daughter's share of the biomass varies continuously** with the cell. -/
theorem Document.Strain.tendsto_biomassShare (tendsto : Tendsto f l (𝓝 parent)) :
    Tendsto (fun b => strain.biomassShare u (f b)) l (𝓝 (strain.biomassShare u parent)) := by
  have caps := (tendsto_const_nhds (x := (2 : ℝ))).mul tendsto.cell_r
  have length := (((tendsto_const_nhds (x := strain.share u)).mul
    (tendsto.cell_pressed_l.sub caps)).add
      ((tendsto_const_nhds (x := strain.share u)).mul tendsto.cell_C)).max
        (tendsto_const_nhds (x := (0 : ℝ)))
  have disk := (tendsto_const_nhds (x := Real.pi)).mul (tendsto.cell_r.pow 2)
  have r_pos := parent.rest.r_pos
  have l_nonneg := parent.rest.l_nonneg
  refine (disk.mul (length.add caps)).div (disk.mul (tendsto.cell_l.add caps)) ?_
  exact (mul_pos (mul_pos Real.pi_pos (pow_pos r_pos 2)) (by linarith)).ne'

/-- **The daughters of near cells are dealt the same**, unless the division is on an edge. -/
theorem Document.Strain.eventually_deals_eq (tendsto : Tendsto f l (𝓝 parent))
    (decided : ¬ strain.OnEdge u parent) (second : Bool) :
    ∀ᶠ b in l, strain.deals u (strain.biomassShare u (f b)) (f b).mark.property second =
      strain.deals u (strain.biomassShare u parent) parent.mark.property second := by
  have near := strain.tendsto_biomassShare u tendsto
  have molecules : ∀ᶠ b in l, ∀ p ∈ strain.shares,
      taken (countOf (parent.mark.property p)) (strain.biomassShare u (f b))
          (strain.moleculesFor u p) =
        taken (countOf (parent.mark.property p)) (strain.biomassShare u parent)
          (strain.moleculesFor u p) := by
    refine eventually_all.mpr fun p => eventually_imp_distrib_left.mpr fun shared => ?_
    exact eventually_taken_eq near fun m m_lt same =>
      decided (.inr (.inl ⟨p, shared, m, m_lt, same⟩))
  filter_upwards [tendsto.cell_mark.mark_kept, molecules] with b kept same
  rw [show (f b).mark.property = parent.mark.property from congrArg Prod.fst kept]
  funext p
  unfold deals
  split
  · rfl
  · by_cases shared : p ∈ strain.shares
    · simp only [ite_eq_left shared, same p shared]
    · simp only [ite_eq_right shared]

/-- How far past the split a lineage is attached varies continuously with the cell. -/
theorem Document.Strain.tendsto_pastSplit (tendsto : Tendsto f l (𝓝 parent)) :
    Tendsto (fun b => strain.pastSplit u (f b)) l (𝓝 (strain.pastSplit u parent)) :=
  ((tendsto.cell_mark.mark_anchor.sub tendsto.cell_x).inner tendsto.cell_p).sub
    (((tendsto_const_nhds.mul (tendsto.cell_pressed_l.sub
      (tendsto_const_nhds.mul tendsto.cell_r))).add tendsto.cell_r).sub
        (tendsto.cell_pressed_l.div_const 2))

/-- **The same daughters of near cells are held in place**, unless the division is on an edge. -/
theorem Document.Strain.eventually_keepsHeld_eq (tendsto : Tendsto f l (𝓝 parent))
    (decided : ¬ strain.OnEdge u parent) (second : Bool) :
    ∀ᶠ b in l, strain.keepsHeld u (f b) second = strain.keepsHeld u parent second := by
  have near := strain.tendsto_pastSplit u tendsto
  have fixed := tendsto.cell_mark.mark_kept.mono fun b kept =>
    (show (f b).mark.fixed = parent.mark.fixed from congrArg (·.2.1) kept)
  unfold keepsHeld
  by_cases chosen : strain.anchors ∧ parent.mark.fixed
  · have apart : strain.pastSplit u parent ≠ 0 := fun none =>
      decided (.inr (.inr ⟨chosen.1, chosen.2, none⟩))
    have same : ∀ᶠ b in l,
        (0 < strain.pastSplit u (f b) ↔ 0 < strain.pastSplit u parent) := by
      rcases apart.lt_or_gt with before | after
      · exact (near.eventually_lt_const before).mono fun _ less =>
          iff_of_false less.not_gt before.not_gt
      · exact (near.eventually_const_lt after).mono fun _ more => iff_of_true more after
    filter_upwards [fixed, same] with b fixed same
    rw [fixed, decide_eq_decide.mpr same]
  · filter_upwards [fixed] with b fixed
    rw [fixed]
    cases anchors : strain.anchors <;> cases held : parent.mark.fixed <;> simp_all

/-- **The daughters of near cells are near**, where all have room to divide and the division is not
on an edge. -/
theorem Document.Strain.tendsto_daughter (tendsto : Tendsto f l (𝓝 parent))
    (decided : ¬ strain.OnEdge u parent) (name : Name)
    (room : 2 * parent.rest.r ≤ parent.pressed.l)
    (rooms : ∀ b, 2 * (f b).rest.r ≤ (f b).pressed.l) (second : Bool) :
    Tendsto (fun b => strain.daughter u (f b) name (rooms b) second) l
      (𝓝 (strain.daughter u parent name room second)) := by
  have len : Tendsto (fun b => strain.daughterLength u (f b) second) l
      (𝓝 (strain.daughterLength u parent second)) :=
    tendsto_const_nhds.mul (tendsto.cell_pressed_l.sub (tendsto_const_nhds.mul tendsto.cell_r))
  have axis := tendsto.cell_p.add (strain.tendsto_turn u tendsto decided second)
  refine Cell.tendsto ?_ ?_ ?_ ?_ ?_ (fun q => ?_) (Mark.tendsto ?_ ?_ ?_
    tendsto.cell_mark.mark_anchor tendsto.cell_mark.mark_linkedAt)
    (fun _ => .of_forall fun _ => rfl) fun _ => tendsto_const_nhds
  · simp only [Strain.x_daughter]
    exact tendsto.cell_x.add
      ((tendsto_const_nhds.mul ((tendsto.cell_pressed_l.sub len).div_const 2)).smul tendsto.cell_p)
  · simp only [Strain.p_daughter]
    exact (axis.norm.inv₀ (norm_ne_zero_iff.mpr (strain.p_add_turn_ne_zero u parent second))).smul
      axis
  · simp only [Strain.l_daughter]
    exact (len.add (tendsto_const_nhds.mul tendsto.cell_C)).max tendsto_const_nhds
  · simp only [Strain.r_daughter]
    exact tendsto.cell_r
  · simp only [Strain.C_daughter]
    exact tendsto_const_nhds.mul tendsto.cell_C
  · change Tendsto (fun b => strain.inherits u (f b).q second q) l
      (𝓝 (strain.inherits u parent.q second q))
    unfold inherits
    cases strain.inheritance q with
    | none => exact tendsto.cell_q q
    | some factor => exact tendsto_const_nhds.max ((tendsto.cell_q q).mul_const _)
  · exact tendsto.cell_mark.mark_strain
  · filter_upwards [strain.eventually_deals_eq u tendsto decided second,
      strain.eventually_keepsHeld_eq u tendsto decided second, tendsto.cell_mark.mark_kept]
      with b dealt held kept
    have tips : (f b).mark.tips = parent.mark.tips := congrArg (·.2.2.1) kept
    have links : (f b).mark.links = parent.mark.links := congrArg (·.2.2.2) kept
    exact Prod.ext dealt (Prod.ext held (Prod.ext
      (congrArg (Tips.daughter · name strain.growsInChains second) tips)
        (congrArg (fun links up => if up = second then links up else 0) links)))
  · simp only [Strain.divisionLength_daughter]
    unfold nextDivision
    cases strain.divisionLength with
    | none => exact tendsto_const_nhds
    | some length =>
      simp only [Option.elim]
      split_ifs
      · exact len.add_const _
      · exact tendsto_const_nhds

end Daughters

namespace Model

variable {model : Model}

/-! ### The kinds of event -/

/-- **The condition is one of the two on which a cell divides.** -/
def Condition.Divides : model.Condition → Prop
  | .divisionLength | .divisionCondition => True
  | .death | .change _ | .joint | .detach _ => False

/-- **A cell that is due to divide has room.** -/
theorem room_of_margin {state : model.State} {i : state.alive} {kind : model.Condition}
    (divides : kind.Divides) (due : 0 ≤ marginOf state i kind) :
    2 * (state.cell i).rest.r ≤ (state.cell i).pressed.l := by
  rw [marginOf_eq] at due
  cases kind with
  | divisionLength =>
    unfold margin at due
    cases length : (model.strainOf (settled state) i).divisionLength with
    | none =>
      rw [length] at due
      norm_num at due
    | some _ =>
      rw [length] at due
      exact sub_nonneg.mp (le_min_iff.mp due).2
  | divisionCondition => exact sub_nonneg.mp (le_min_iff.mp due).2
  | death | change | joint | detach => exact divides.elim

/-- **A cell that is due to die is gone**, whatever else it is due. -/
theorem leave_of_dies (draws : Draws model.names.Chance) {state : model.State} {i : state.alive}
    (dies : 0 ≤ marginOf state i .death) : leave draws state i = state.remove i := by
  rw [marginOf_eq] at dies
  have met : ∃ kind, 0 ≤ model.events.margin (settled state) i kind := ⟨.death, dies⟩
  rw [leave_eq]
  refine (ite_eq_left met).trans ?_
  change model.jump _ _ _ = _
  unfold jump
  exact (ite_eq_left dies).trans rfl

/-- **A cell that is due to divide leaves its daughters**, which are of the strain that it becomes
one of. -/
theorem leave_of_divides (draws : Draws model.names.Chance) {state : model.State} {i : state.alive}
    (lives : marginOf state i .death < 0) {kind : model.Condition} (divides : kind.Divides)
    (due : 0 ≤ marginOf state i kind) :
    leave draws state i = state.divide i
      ((model.strain (becoming state i).mark.strain).division (draws.ofDivision i)
        (state.cell i).pressed (room_of_margin divides due))
      ((model.strain (becoming state i).mark.strain).turn (draws.ofDivision i)
        (state.cell i).rest.p)
      ((model.strain (becoming state i).mark.strain).inherits (draws.ofDivision i)
        (state.cell i).q)
      fun second => ((model.strain (becoming state i).mark.strain).daughter (draws.ofDivision i)
        (becoming state i) i (room_of_margin divides due) second).mark := by
  have room := room_of_margin divides due
  rw [marginOf_eq] at lives
  have some : 0 ≤ model.margin (settled state) i .divisionLength ∨
      0 ≤ model.margin (settled state) i .divisionCondition := by
    rw [marginOf_eq] at due
    cases kind with
    | divisionLength => exact .inl due
    | divisionCondition => exact .inr due
    | death | change | joint | detach => exact divides.elim
  have met : ∃ kind, 0 ≤ model.events.margin (settled state) i kind :=
    ⟨kind, due.trans_eq (marginOf_eq i kind)⟩
  rw [leave_eq]
  refine (ite_eq_left met).trans ?_
  change model.jump _ _ _ = _
  have same : (fun kind => 0 ≤ marginOf state i kind) =
      fun kind => 0 ≤ model.margin (settled state) i kind := by
    simp only [marginOf_eq]
  unfold becoming
  rw [same]
  unfold jump
  exact (ite_eq_right (not_le.mpr lives)).trans ((dite_eq_left ⟨room, some⟩).trans rfl)

/-- **A cell that neither dies nor divides, and meets a condition, changes its strain or lets go of
its joint or of its links.** -/
theorem leave_of_changes (draws : Draws model.names.Chance) {state : model.State} {i : state.alive}
    (lives : marginOf state i .death < 0)
    (whole : ∀ kind : model.Condition, kind.Divides → marginOf state i kind < 0)
    {kind : model.Condition} (due : 0 ≤ marginOf state i kind) :
    leave draws state i = state.change i (becoming state i).mark := by
  have met : ∃ kind, 0 ≤ model.events.margin (settled state) i kind :=
    ⟨kind, due.trans_eq (marginOf_eq i _)⟩
  simp only [marginOf_eq] at lives whole
  rw [leave_eq]
  refine (ite_eq_left met).trans ?_
  change model.jump _ _ _ = _
  rw [← changed_settled]
  unfold jump
  refine (ite_eq_right (not_le.mpr lives)).trans ((dite_eq_right fun divides => ?_).trans rfl)
  exact divides.2.elim (not_le.mpr (whole .divisionLength trivial))
    (not_le.mpr (whole .divisionCondition trivial))

/-- **What a cell is after a random event** of the sort `sort`. -/
noncomputable def struckOf (draws : Draws model.names.Chance) (state : model.State)
    (i : state.alive) (sort : model.names.Chance) :
    model.names.Cell :=
  model.struck (state.cell i) sort (draws.ofChance i (state.cell i) sort)

/-- **What a cell sheds in a random event** of the sort `sort`, if anything. -/
noncomputable def bornOf (draws : Draws model.names.Chance) (state : model.State)
    (i : state.alive) (sort : model.names.Chance) : Option model.names.Cell :=
  model.shedBy (state.cell i) sort (draws.ofChance i (state.cell i) sort)

/-- **What a random event leaves**: the cell after the event, and what it sheds. -/
noncomputable def chanceOf (draws : Draws model.names.Chance) (state : model.State)
    (i : state.alive) (sort : model.names.Chance) : model.State :=
  (bornOf draws state i sort).elim (state.strike i (struckOf draws state i sort)) fun born =>
    state.shed i (struckOf draws state i sort)
      (Name.shed i (Encodable.encode sort) ((state.cell i).chances sort)) born

open Classical in
/-- **The sort of the random event that happens** among those that are due. Two are due at one
instant only for draws that almost never occur. -/
noncomputable def sortOf {names : Vocabulary} (due : names.Chance → Prop) : Option names.Chance :=
  if some : ∃ sort, due sort then Option.some some.choose else none

/-- Some sort of event happens if one is due. -/
theorem exists_sortOf {names : Vocabulary} {due : names.Chance → Prop} (some : ∃ sort, due sort) :
    ∃ sort, sortOf due = Option.some sort ∧ due sort :=
  ⟨some.choose, dite_eq_left some, some.choose_spec⟩

/-- The only one that is due happens. -/
theorem sortOf_eq {names : Vocabulary} {due : names.Chance → Prop} {sort : names.Chance}
    (past : due sort) (only : ∀ other ≠ sort, ¬ due other) : sortOf due = some sort := by
  obtain ⟨other, eq, past'⟩ := exists_sortOf ⟨sort, past⟩
  by_cases same : other = sort
  · exact same ▸ eq
  · exact absurd past' (only other same)

/-- **A cell that meets no condition has a random event that is due.** -/
theorem leave_of_sortOf (draws : Draws model.names.Chance) {state : model.State} {i : state.alive}
    (stays : ∀ kind : model.Condition, marginOf state i kind < 0) {sort : model.names.Chance}
    (happens : sortOf (fun sort => 0 ≤ excessOf draws state i (.inr sort)) = some sort) :
    leave draws state i = chanceOf draws state i sort := by
  simp only [marginOf_eq] at stays
  simp only [excessOf_eq] at happens
  have none : ¬ ∃ kind, 0 ≤ model.events.margin (settled state) i kind :=
    fun ⟨kind, past⟩ => not_lt.mpr past (stays kind)
  have waits : ∃ sort, 0 ≤ model.events.excess draws (settled state) i (.inr sort) := by
    by_contra never
    exact Option.some_ne_none _ (happens.symm.trans (dite_eq_right never))
  have same : waits.choose = sort := Option.some.inj ((dite_eq_left waits).symm.trans happens)
  rw [leave_eq]
  refine (ite_eq_right none).trans ((dite_eq_left waits).trans ?_)
  rw [same]
  rfl

/-- It has the only one that is due. -/
theorem leave_of_chance (draws : Draws model.names.Chance) {state : model.State} {i : state.alive}
    (stays : ∀ kind : model.Condition, marginOf state i kind < 0) {sort : model.names.Chance}
    (past : 0 ≤ excessOf draws state i (.inr sort))
    (only : ∀ other ≠ sort, excessOf draws state i (.inr other) < 0) :
    leave draws state i = chanceOf draws state i sort :=
  leave_of_sortOf draws stays
    (sortOf_eq past fun other different => not_le.mpr (only other different))

open Classical in
/-- **What an event of a given cause leaves**, whether or not it is due: a cell that dies is gone,
one that divides and has the room leaves its daughters, one that changes its strain or lets go is
changed, and one that has a random event is as that leaves it. -/
noncomputable def leaveFor (draws : Draws model.names.Chance) (state : model.State)
    (i : state.alive) : model.Condition ⊕ model.names.Chance → model.State
  | .inl .death => state.remove i
  | .inl kind =>
    if divides : kind.Divides ∧ 2 * (state.cell i).rest.r ≤ (state.cell i).pressed.l then
      state.divide i
        ((strainAt i).division (draws.ofDivision i) (state.cell i).pressed divides.2)
        ((strainAt i).turn (draws.ofDivision i) (state.cell i).rest.p)
        ((strainAt i).inherits (draws.ofDivision i) (state.cell i).q)
        fun second => ((strainAt i).daughter (draws.ofDivision i) (state.cell i) i divides.2
          second).mark
    else state.change i (model.changedMark (state.cell i).mark (· = kind))
  | .inr sort => chanceOf draws state i sort

/-- What an event for a condition other than death leaves, where the cell has the room to divide. -/
theorem leaveFor_of_divides (draws : Draws model.names.Chance) {state : model.State}
    {i : state.alive} {kind : model.Condition} (divides : kind.Divides)
    (room : 2 * (state.cell i).rest.r ≤ (state.cell i).pressed.l) :
    leaveFor draws state i (.inl kind) = state.divide i
      ((strainAt i).division (draws.ofDivision i) (state.cell i).pressed room)
      ((strainAt i).turn (draws.ofDivision i) (state.cell i).rest.p)
      ((strainAt i).inherits (draws.ofDivision i) (state.cell i).q)
      fun second => ((strainAt i).daughter (draws.ofDivision i) (state.cell i) i room
        second).mark := by
  cases kind with
  | divisionLength | divisionCondition => exact dite_eq_left ⟨divides, room⟩
  | death | change | joint | detach => exact divides.elim

/-- What it leaves where the cell neither dies nor divides. -/
theorem leaveFor_of_changes (draws : Draws model.names.Chance) {state : model.State}
    {i : state.alive} {kind : model.Condition} (whole : ¬ kind.Divides) (survives : kind ≠ .death) :
    leaveFor draws state i (.inl kind) =
      state.change i (model.changedMark (state.cell i).mark (· = kind)) := by
  cases kind with
  | death => exact absurd rfl survives
  | _ => exact dite_eq_right fun divides => whole divides.1

/-- A mark of which nothing is due stays as it is. -/
private theorem changedMark_of_not (mark : Mark model.names) {due : model.Condition → Prop}
    (none : ∀ kind, ¬ due kind) : model.changedMark mark due = mark := by
  unfold changedMark tipsIn
  simp only [none, nextOf_of_not fun _ => not_false, true_or, ite_true, ite_false]

/-- **What an event leaves is in range**, whether or not the event is due. -/
theorem InRange.leaveFor {limits : model.Limits} {reach : ℝ} {state : model.State}
    (within : InRange limits reach state) (draws : Draws model.names.Chance) (i : state.alive)
    (cause : model.Condition ⊕ model.names.Chance) :
    ∃ far, InRange limits far (leaveFor draws state i cause) := by
  cases cause with
  | inr sort => exact ⟨_, InRange.chance (now := settled state) within i sort _⟩
  | inl kind =>
    refine ⟨reach, ?_⟩
    have own (kind : model.Condition) : InRange limits reach
        (state.change i (model.changedMark (state.cell i).mark (· = kind))) :=
      within.of_cases i (draws.ofDivision i) _ rfl (within.orderly.change i _) rfl
        (State.biomass_change _ _).le fun j => by
          rcases State.cell_change i _ j with ⟨eq, _⟩ | eq
          exacts [.inr (.inl eq), .inl ⟨j.2, eq⟩]
    by_cases dies : kind = .death
    · subst dies
      refine within.of_cases i (draws.ofDivision i) (fun _ => False) rfl (within.orderly.remove i)
        rfl ?_ fun j => .inl ⟨Finset.mem_of_mem_erase j.2, rfl⟩
      change (state.remove i).biomass ≤ _
      rw [State.biomass_remove]
      exact sub_le_self _ (state.cell i).rest.B_pos.le
    by_cases divides : kind.Divides ∧ 2 * (state.cell i).rest.r ≤ (state.cell i).pressed.l
    swap
    · have eq : Model.leaveFor draws state i (.inl kind) =
          state.change i (model.changedMark (state.cell i).mark (· = kind)) := by
        cases kind with
        | death => exact absurd rfl dies
        | _ => exact dite_eq_right divides
      exact eq ▸ own kind
    obtain ⟨divides, room⟩ := divides
    rw [leaveFor_of_divides draws divides room]
    refine within.of_cases i (draws.ofDivision i) (fun _ => False)
      (changedMark_of_not _ fun _ => id).symm (within.orderly.divide _ _ _ _ _) rfl
        (State.biomass_divide _ _ _ _ (within.orderly.pressed i) (within.orderly.isFresh i)).le
          fun j => (divide_cases (within.orderly.pressed i) (draws.ofDivision i) rfl rfl
            (fun _ => le_rfl) room ?_ j).imp_right .inr
    dsimp only
    congr 1
    funext second
    cases second <;> rfl

/-- **An event that is due for one cause leaves what this cause does.** -/
theorem leave_eq_leaveFor (draws : Draws model.names.Chance) {state : model.State}
    {i : state.alive} {cause : model.Condition ⊕ model.names.Chance}
    (past : 0 ≤ excessOf draws state i cause)
    (only : ∀ other ≠ cause, excessOf draws state i other < 0) :
    leave draws state i = leaveFor draws state i cause := by
  cases cause with
  | inr sort =>
    exact leave_of_chance draws (fun kind => only (.inl kind) Sum.inl_ne_inr) past
      fun other different => only _ fun same => different (Sum.inr.inj same)
  | inl kind =>
    have only (other) (different : other ≠ kind) : marginOf state i other < 0 :=
      only (.inl other) fun same => different (Sum.inl.inj same)
    by_cases dies : kind = .death
    · subst dies
      exact leave_of_dies draws past
    have lives := only _ (Ne.symm dies)
    by_cases divides : kind.Divides
    · have stays : becoming state i = state.cell i :=
        becoming_of_not (fun k => only _ fun same => by simp [← same, Condition.Divides] at divides)
          (only _ fun same => by simp [← same, Condition.Divides] at divides)
            fun up => only _ fun same => by simp [← same, Condition.Divides] at divides
      rw [leave_of_divides draws lives divides past,
        leaveFor_of_divides draws divides (room_of_margin divides past)]
      simp only [stays]
    · have dues : (fun other => 0 ≤ marginOf state i other) = (· = kind) := by
        funext other
        refine propext ⟨fun past => ?_, fun same => same ▸ past⟩
        by_contra different
        exact absurd past (not_le.mpr (only _ different))
      rw [leaveFor_of_changes draws divides dies]
      refine (leave_of_changes draws lives (fun other divides' => only _ fun same =>
        divides (same ▸ divides')) past).trans ?_
      unfold becoming
      rw [dues]

/-! ### What is left is continuous -/

section Near

variable {limits : model.Limits} {reach : ℝ} {start : model.State}
  (draws : Draws model.names.Chance)
  {F : Filter (Alike limits reach start)} (near : F ≤ Alike.nearState limits reach start)
  (i : start.alive)
include near

/-- The time comes near. -/
private theorem tendsto_t : Tendsto (fun alike : Alike limits reach start => alike.t) F
    (𝓝 start.t) :=
  (Alike.tendsto_parts near).snd_nhds.fst_nhds

/-- The signals come near. -/
private theorem tendsto_c' : Tendsto (fun alike : Alike limits reach start => alike.c) F
    (𝓝 start.c) :=
  (Alike.tendsto_parts near).snd_nhds.snd_nhds

/-- What near states leave where the cell is gone is near. -/
private theorem tendsto_remove :
    Tendsto (fun alike : Alike limits reach start => alike.state.remove i) F
      (𝓝 (start.remove i)) :=
  State.tendsto_of_names (.of_forall fun _ => rfl)
    (fun j alike => alike.cell ⟨j, Finset.mem_of_mem_erase j.2⟩)
    (fun _ => Alike.tendsto_cell near _) (fun _ => .of_forall fun _ _ => rfl) (tendsto_t near)
    (tendsto_c' near)

/-- **What near states leave where the cell divides is near.** -/
private theorem tendsto_divide {kind : model.Condition} (divides : kind.Divides)
    (room : 2 * (start.cell i).rest.r ≤ (start.cell i).pressed.l)
    (decided : ¬ (strainAt i).OnEdge (draws.ofDivision i) (start.cell i))
    (spaces : ∀ᶠ alike in F, 2 * (alike.cell i).rest.r ≤ (alike.cell i).pressed.l) :
    Tendsto (fun alike => leaveFor draws alike.state i (.inl kind)) F
      (𝓝 (leaveFor draws start i (.inl kind))) := by
  classical
  have cell := Alike.tendsto_cell near i
  let u := draws.ofDivision i
  -- a cell with room, for every colony alike
  let parent (alike : Alike limits reach start) :
      model.names.Cell :=
    if 2 * (alike.cell i).rest.r ≤ (alike.cell i).pressed.l then alike.cell i else start.cell i
  have rooms (alike : Alike limits reach start) :
      2 * (parent alike).rest.r ≤ (parent alike).pressed.l := by
    unfold parent
    split_ifs with room'
    · exact room'
    · exact room
  have parent_eq : ∀ᶠ alike in F, parent alike = alike.cell i :=
    spaces.mono fun alike room => ite_eq_left room
  have parents : Tendsto parent F (𝓝 (start.cell i)) :=
    cell.congr' (parent_eq.mono fun _ same => same.symm)
  have daughters := (strainAt i).tendsto_daughter u parents decided i room rooms
  have left : ∀ᶠ alike in F, ∃ room : 2 * (alike.cell i).rest.r ≤ (alike.cell i).pressed.l,
      leaveFor draws alike.state i (.inl kind) = alike.state.divide i
        ((strainAt i).division u (alike.cell i).pressed room)
        ((strainAt i).turn u (alike.cell i).rest.p) ((strainAt i).inherits u (alike.cell i).q)
        fun second => ((strainAt i).daughter u (alike.cell i) i room second).mark := by
    filter_upwards [spaces] with alike room
    refine ⟨room, (leaveFor_of_divides (state := alike.state) (i := i) draws divides room).trans ?_⟩
    simp only [← strainAt_alike alike i]
    rfl
  rw [leaveFor_of_divides draws divides room]
  refine State.tendsto_of_names ?_ (fun j alike =>
    if ↑j = Name.daughter i false then (strainAt i).daughter u (parent alike) i
      (rooms alike) false
    else if ↑j = Name.daughter i true then (strainAt i).daughter u
      (parent alike) i (rooms alike) true
    else if here : ↑j ∈ start.alive then alike.cell ⟨j, here⟩ else alike.cell i)
    (fun j => ?_) (fun j => ?_) ?_ ?_
  · filter_upwards [left] with alike ⟨_, same⟩
    rw [same]
    simp only [State.divide]
  · simp only [State.divide]
    split_ifs
    · exact daughters false
    · exact daughters true
    · exact Alike.tendsto_cell near _
    · exact cell
  · filter_upwards [left, parent_eq] with alike ⟨due, same⟩ parent_eq
    rw [same]
    intro here
    simp only [State.divide, parent_eq]
    by_cases first : ↑j = Name.daughter i false
    · rw [ite_eq_left first, ite_eq_left first]
      rfl
    · rw [ite_eq_right first, ite_eq_right first]
      by_cases second : ↑j = Name.daughter i true
      · rw [ite_eq_left second, ite_eq_left second]
        rfl
      · rw [ite_eq_right second, ite_eq_right second]
  · exact (tendsto_t near).congr' (left.mono fun alike ⟨_, same⟩ => (congrArg State.t same).symm)
  · refine (tendsto_c' near).congr' (left.mono fun alike ⟨_, same⟩ => ?_)
    exact (congrArg State.c same).symm

/-- **What near states leave where the cell changes its strain, or lets go of its joint or of its
links, is near.** -/
private theorem tendsto_change {kind : model.Condition} (whole : ¬ kind.Divides)
    (survives : kind ≠ .death) :
    Tendsto (fun alike => leaveFor draws alike.state i (.inl kind)) F
      (𝓝 (leaveFor draws start i (.inl kind))) := by
  have cell := Alike.tendsto_cell near i
  let next (mark : Mark model.names) := model.changedMark mark (· = kind)
  rw [leaveFor_of_changes draws whole survives]
  refine Tendsto.congr (fun alike =>
    (leaveFor_of_changes (state := alike.state) (i := i) draws whole survives).symm) ?_
  refine State.tendsto_of_names (.of_forall fun _ => rfl)
    (fun j alike => (alike.state.change i (next (alike.cell i).mark)).cell j)
    (fun (j : start.alive) => ?_) (fun _ => .of_forall fun _ _ => rfl) (tendsto_t near)
    (tendsto_c' near)
  by_cases own : j = i
  · subst own
    rw [State.cell_change_self]
    simp only [show ∀ alike : Alike limits reach start,
      (alike.state.change j (next (alike.cell j).mark)).cell j = _ from
        fun alike => alike.state.cell_change_self j _]
    exact Cell.tendsto cell.cell_x cell.cell_p cell.cell_l cell.cell_r cell.cell_C
      cell.cell_q (((continuous_changedMark (· = kind)).tendsto _).comp cell.cell_mark)
      cell.cell_chances cell.cell_waited
  · rw [State.cell_change_of_ne _ _ _ own]
    simp only [show ∀ alike : Alike limits reach start,
      (alike.state.change i (next (alike.cell i).mark)).cell j = _ from
        fun alike => alike.state.cell_change_of_ne i _ own]
    exact Alike.tendsto_cell near j

/-- **Cells that are near are near after a random event** that draws the same numbers. -/
private theorem tendsto_struck (sort : model.names.Chance) (u : ℕ → unitInterval) :
    Tendsto (fun alike => model.struck (alike.cell i) sort u) F
      (𝓝 (model.struck (start.cell i) sort u)) := by
  have cell := Alike.tendsto_cell near i
  have chances (other) := (cell.cell_chances other).mono fun alike same =>
    show ((alike.cell i).struck sort).chances other = ((start.cell i).struck sort).chances other by
      by_cases own : other = sort
      · subst own
        simp only [Cell.struck, Function.update_self]
        exact congrArg (· + 1) same
      · simpa only [Cell.struck, Function.update_of_ne own] using same
  have waited (other) : Tendsto (fun alike => ((alike.cell i).struck sort).waited other) F
      (𝓝 (((start.cell i).struck sort).waited other)) := by
    by_cases own : other = sort
    · subst own
      simpa only [Cell.struck, Function.update_self] using tendsto_const_nhds
    · simpa only [Cell.struck, Function.update_of_ne own] using cell.cell_waited other
  have place : Tendsto (fun alike => (alike.cell i).pressed.place) F
      (𝓝 (start.cell i).pressed.place) :=
    cell.cell_x.prodMk_nhds (cell.cell_p.prodMk_nhds (cell.cell_pressed_l.prodMk_nhds cell.cell_r))
  cases sort with
  | tumble =>
    refine Cell.tendsto cell.cell_x ?_ cell.cell_l cell.cell_r cell.cell_C cell.cell_q
      cell.cell_mark chances waited
    refine tendsto_const_nhds.congr fun alike => ?_
    exact congrArg (fun strain => tumbleDirection strain.tumblesInPlane u)
      (strainAt_alike alike i).symm
  | react | meet | shed | bind | unbind =>
    exact Cell.tendsto cell.cell_x cell.cell_p cell.cell_l cell.cell_r cell.cell_C cell.cell_q
      (((continuous_markAfter _).tendsto _).comp (cell.cell_mark.prodMk_nhds place)) chances waited

/-- **What near cells shed is near**, for the same numbers: nothing, or particles that are near,
unless a place that is drawn is on an edge. -/
private theorem tendsto_shedBy (sort : model.names.Chance) (u : ℕ → unitInterval)
    (decided : ¬ model.IsChanceOnEdge (start.cell i) sort u) :
    (model.shedBy (start.cell i) sort u = none ∧
        ∀ᶠ alike in F, model.shedBy (alike.cell i) sort u = none) ∨
      ∃ born, model.shedBy (start.cell i) sort u = some born ∧
        ∃ g : Alike limits reach start → model.names.Cell,
          Tendsto g F (𝓝 born) ∧ ∀ᶠ alike in F, model.shedBy (alike.cell i) sort u = some (g alike)
            := by
  have cell := Alike.tendsto_cell near i
  cases sort with
  | tumble | react | meet | bind | unbind => exact .inl ⟨rfl, .of_forall fun _ => rfl⟩
  | shed m =>
    have strain (alike : Alike limits reach start) :
        (alike.cell i).mark.strain = (start.cell i).mark.strain := alike.strain_eq i
    unfold shedBy
    simp only [strain]
    by_cases states : ((model.strain (start.cell i).mark.strain).shedding m).isSome
    · simp only [ite_eq_left states]
      rcases tendsto_keptPlace (f := fun alike : Alike limits reach start => (alike.cell i).pressed)
        (rod := (start.cell i).pressed) cell.cell_x cell.cell_p cell.cell_pressed_l cell.cell_r
          decided with ⟨none, nones⟩ | ⟨x, eq, g, g_near, somes⟩
      · refine .inl ⟨by rw [none]; rfl, nones.mono fun alike none => ?_⟩
        rw [none]
        rfl
      · refine .inr ⟨model.particle m x u, by rw [eq]; rfl,
          fun alike => model.particle m (g alike) u,
          ?_, somes.mono fun alike some => ?_⟩
        · have place := ((model.continuous_x_particleRod m).tendsto x).comp g_near
          refine Cell.tendsto place ?_ ?_ ?_ tendsto_const_nhds (fun _ => tendsto_const_nhds)
            tendsto_const_nhds (fun _ => .of_forall fun _ => rfl) fun _ => tendsto_const_nhds
          · change Tendsto (fun alike => (model.particleRod m (g alike)).p) F
              (𝓝 (model.particleRod m x).p)
            simp only [p_particleRod]
            exact tendsto_const_nhds
          · change Tendsto (fun alike => (model.particleRod m (g alike)).l) F
              (𝓝 (model.particleRod m x).l)
            simp only [l_particleRod]
            exact tendsto_const_nhds
          · change Tendsto (fun alike => (model.particleRod m (g alike)).r) F
              (𝓝 (model.particleRod m x).r)
            simp only [r_particleRod]
            exact tendsto_const_nhds
        · rw [some]
          rfl
    · simp only [ite_eq_right states]
      exact .inl ⟨trivial, .of_forall fun _ => trivial⟩

/-- **What near states leave where a random event happens is near**, unless the event is on an
edge. -/
private theorem tendsto_chance {sort : model.names.Chance}
    (decided : ¬ model.IsChanceOnEdge (start.cell i) sort
      (draws.ofChance i (start.cell i) sort)) :
    Tendsto (fun alike => leaveFor draws alike.state i (.inr sort)) F
      (𝓝 (leaveFor draws start i (.inr sort))) := by
  have cell := Alike.tendsto_cell near i
  set u := draws.ofChance i (start.cell i) sort
  -- the cells that are there, after the event
  have strikes (j : start.alive) : Tendsto (fun alike : Alike limits reach start =>
      (alike.state.strike i (model.struck (alike.cell i) sort u)).cell j) F
        (𝓝 ((start.strike i (model.struck (start.cell i) sort u)).cell j)) := by
    by_cases own : j = i
    · subst own
      rw [State.cell_strike_self]
      simp only [show ∀ alike : Alike limits reach start,
        (alike.state.strike j (model.struck (alike.cell j) sort u)).cell j = _ from
          fun alike => alike.state.cell_strike_self j _]
      exact tendsto_struck near j sort u
    · rw [State.cell_strike_of_ne _ _ _ own]
      simp only [show ∀ alike : Alike limits reach start,
        (alike.state.strike i (model.struck (alike.cell i) sort u)).cell j = _ from
          fun alike => alike.state.cell_strike_of_ne i _ own]
      exact Alike.tendsto_cell near j
  have same : ∀ᶠ alike in F, (alike.cell i).chances sort = (start.cell i).chances sort ∧
      leaveFor draws alike.state i (.inr sort) = (model.shedBy (alike.cell i) sort u).elim
        (alike.state.strike i (model.struck (alike.cell i) sort u)) fun born =>
          alike.state.shed i (model.struck (alike.cell i) sort u)
            (Name.shed i (Encodable.encode sort) ((start.cell i).chances sort)) born := by
    filter_upwards [cell.cell_chances sort] with alike chances
    refine ⟨chances, ?_⟩
    have chances' : (alike.state.cell i).chances sort = (start.cell i).chances sort := chances
    have numbers : draws.ofChance i (alike.state.cell i) sort = u := by
      unfold u Draws.ofChance
      rw [chances']
    change chanceOf draws alike.state i sort = _
    unfold chanceOf bornOf struckOf
    rw [numbers, chances']
  change Tendsto _ _ (𝓝 (chanceOf draws start i sort))
  unfold chanceOf bornOf struckOf
  rcases tendsto_shedBy near i sort u decided with ⟨none, nones⟩ | ⟨born, eq, g, g_near, somes⟩
  · rw [none]
    refine Tendsto.congr' (f₁ := fun alike : Alike limits reach start =>
      alike.state.strike i (model.struck (alike.cell i) sort u)) ?_ ?_
    · filter_upwards [same, nones] with alike same none
      rw [same.2, none]
      rfl
    · exact State.tendsto_of_names (.of_forall fun _ => rfl)
        (fun j alike => (alike.state.strike i (model.struck (alike.cell i) sort u)).cell j)
        strikes (fun _ => .of_forall fun _ _ => rfl) (tendsto_t near) (tendsto_c' near)
  · classical
    rw [eq]
    set name := Name.shed i (Encodable.encode sort) ((start.cell i).chances sort)
    refine Tendsto.congr' (f₁ := fun alike : Alike limits reach start =>
      alike.state.shed i (model.struck (alike.cell i) sort u) name (g alike)) ?_ ?_
    · filter_upwards [same, somes] with alike same some
      rw [same.2, some]
      rfl
    · change Tendsto _ _ (𝓝 (start.shed i (model.struck (start.cell i) sort u) name born))
      refine State.tendsto_of_names (.of_forall fun _ => rfl) (fun j alike =>
        if here : ↑j ∈ start.alive then
          (alike.state.strike i (model.struck (alike.cell i) sort u)).cell ⟨j, here⟩
        else g alike) (fun j => ?_) (fun j => .of_forall fun alike here => ?_) (tendsto_t near)
          (tendsto_c' near)
      · by_cases here : ↑j ∈ start.alive
        · simp only [dite_eq_left here]
          rw [start.cell_shed_of_mem i _ j here]
          exact strikes ⟨j, here⟩
        · simp only [dite_eq_right here]
          rw [(start.cell_shed_of_notMem i _ j here).1]
          exact g_near
      · by_cases before : ↑j ∈ start.alive
        · rw [dite_eq_left before]
          exact alike.state.cell_shed_of_mem i _ ⟨j, here⟩ before
        · rw [dite_eq_right before]
          exact (alike.state.cell_shed_of_notMem i _ ⟨j, here⟩ before).1

/-- **What an event of a given cause leaves is continuous in the state**, unless the event is on an
edge. A cell that divides needs the room, in the near states too. -/
theorem tendsto_leaveFor {cause : model.Condition ⊕ model.names.Chance}
    (decided : ¬ IsOnEdge draws start i cause) (past : 0 ≤ excessOf draws start i cause)
    (only : ∀ other ≠ cause, excessOf draws start i other < 0)
    (spaces : ∀ kind : model.Condition, cause = .inl kind → kind.Divides →
      ∀ᶠ alike in F, 2 * (alike.cell i).rest.r ≤ (alike.cell i).pressed.l) :
    Tendsto (fun alike => leaveFor draws alike.state i cause) F
      (𝓝 (leaveFor draws start i cause)) := by
  cases cause with
  | inr sort => exact tendsto_chance draws near i decided
  | inl kind =>
    have only (other) (different : other ≠ kind) : marginOf start i other < 0 :=
      only (.inl other) fun same => different (Sum.inl.inj same)
    have roomy (divides : kind.Divides) := room_of_margin divides past
    cases kind with
    | death => exact tendsto_remove near i
    | change | joint | detach => exact tendsto_change draws near i id (by simp)
    | divisionLength | divisionCondition =>
      rw [IsOnEdge, becoming_of_not (i := i) (fun k => only _ (by simp)) (only _ (by simp))
        fun up => only _ (by simp)] at decided
      exact tendsto_divide draws near i trivial (roomy trivial) decided
        (spaces _ rfl trivial)

end Near

/-- **What an event with one cause leaves is continuous in the state**, among the states in range in
which it is due, unless the event is on an edge. -/
theorem tendsto_leave (sound : model.isSound)
    {limits : model.Limits} {reach : ℝ} {start : model.State}
    (inRange : InRange limits reach start) (draws : Draws model.names.Chance) {name : Name}
    (due : IsDueTo draws start name) {cause : model.Condition ⊕ model.names.Chance}
    (one : ∀ other, 0 ≤ excessOf draws start name other → other = cause)
    (decided : ¬ IsOnEdge draws start ⟨name, due.mem⟩ cause) :
    Tendsto (fun state => leave draws state name)
      (𝓝[statesInRange limits ∩ {state | IsDueTo draws state name}] start)
        (𝓝 (leave draws start name)) := by
  let i : start.alive := ⟨name, due.mem⟩
  have past : 0 ≤ excessOf draws start name cause := by
    obtain ⟨other, past⟩ := due
    exact one other past ▸ past
  set F := Alike.nearState limits (reach + 1) start ⊓
    𝓟 (Alike.state ⁻¹' {state | IsDueTo draws state name}) with F_eq
  have le : 𝓝[statesInRange limits ∩ {state | IsDueTo draws state name}] start ≤
      map Alike.state F := by
    rw [nhdsWithin_inter', Filter.map_inf_principal_preimage]
    exact inf_le_inf_right _ (Alike.nhdsWithin_le inRange)
  refine Tendsto.mono_left (tendsto_map'_iff.mpr ?_) le
  have near : F ≤ Alike.nearState limits (reach + 1) start := inf_le_left
  -- near states are due for the same cause
  have states : Tendsto Alike.state F (𝓝[statesInRange limits] start) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_comap.mono_left near,
      .of_forall fun alike => ⟨_, alike.inRange⟩⟩
  have others : ∀ᶠ alike in F, ∀ other, other ≠ cause →
      excessOf draws alike.state name other < 0 := by
    refine eventually_all.mpr fun other => ?_
    by_cases same : other = cause
    · exact .of_forall fun _ different => absurd same different
    · have negative : excessOf draws start name other < 0 :=
        not_le.mp fun past => same (one other past)
      exact (((tendsto_excessOf sound inRange draws name other).comp
        (tendsto_const_nhds.prodMk states)).eventually_lt_const negative).mono fun _ less _ => less
  have dues : ∀ᶠ alike in F, 0 ≤ excessOf draws alike.state name cause := by
    filter_upwards [others, mem_inf_of_right (mem_principal_self _)] with alike others due
    obtain ⟨other, past⟩ := due
    by_cases same : other = cause
    · exact same ▸ past
    · exact absurd past (not_le.mpr (others other same))
  rw [leave_eq_leaveFor (i := i) draws past fun other different =>
    not_le.mp fun past => different (one other past)]
  refine (tendsto_leaveFor draws near i decided past (fun other different =>
    not_le.mp fun past => different (one other past)) fun kind same divides => ?_).congr' ?_
  · subst same
    exact dues.mono fun alike past => room_of_margin (state := alike.state) (i := i) divides past
  · filter_upwards [others, dues] with alike others past
    exact (leave_eq_leaveFor (state := alike.state) (i := i) draws past others).symm

end Model

end MicroSimulator
