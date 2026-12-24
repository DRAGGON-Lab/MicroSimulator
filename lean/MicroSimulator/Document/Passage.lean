module

public import MicroSimulator.Document.Census /- InRange, census -/
public import MicroSimulator.Document.Count /- jump_le -/

/-!
# What an event leaves

An event keeps a colony in range, `Model.InRange.jump`, and takes no time. No cell is longer after
it, and the signals and the reach stay as they are. So of the census only the species can rise, by
the factor that a daughter inherits, and the counts, by what a reaction adds.

`Model.IsDaughter` says all that the bounds of a colony need to know of a daughter, and
`jump_cases` that each cell after an event is a daughter or was there before.
-/

@[expose] public section

namespace MicroSimulator

open Document

/-- The center of a daughter is no farther from its parent's than half of what it is shorter. -/
private theorem norm_shift_le {x p : ℝ³} (unit_p : ‖p‖ = 1) {l l' : ℝ} (shorter : l' ≤ l) :
    ‖x - daughterShift l l' • p‖ ≤ ‖x‖ + (l - l') / 2 ∧
      ‖x + daughterShift l l' • p‖ ≤ ‖x‖ + (l - l') / 2 := by
  have shift : ‖daughterShift l l' • p‖ = (l - l') / 2 := by
    rw [norm_smul, unit_p, mul_one, Real.norm_of_nonneg]
    · rfl
    · unfold daughterShift
      linarith
  exact ⟨(norm_sub_le _ _).trans_eq (by rw [shift]), (norm_add_le _ _).trans_eq (by rw [shift])⟩

namespace Model

variable {model : Model}

/-- **What a daughter is**, of a parent with the name `name` that divides as a cell of the strain
`next`, for the numbers `u`. -/
structure IsDaughter (parent : model.names.Cell)
    (next : Fin model.names.strains) (name : Name) (u : ℕ → unitInterval)
    (daughter : model.names.Cell)
    (second : Bool) (name' : Name) : Prop where
  /-- it is named for its parent -/
  name_eq : name' = Name.daughter name second
  /-- it has had no random events -/
  chances_eq : daughter.chances = 0
  /-- it has waited for none -/
  waited_eq : daughter.waited = 0
  /-- it is of the strain as which its parent divides -/
  strain_eq : daughter.mark.strain = next
  /-- it is dealt its counts and has the other properties of its parent -/
  property_eq : daughter.mark.property = (model.strain next).deals u
    ((model.strain next).biomassShare u parent) parent.mark.property second
  /-- it inherits the species -/
  q_eq : daughter.q = (model.strain next).inherits u parent.q second
  /-- it is as thick as its parent -/
  r_eq : daughter.rest.r = parent.rest.r
  /-- it has its length at rest if its parent does -/
  unpressed : parent.C = 0 → daughter.C = 0
  /-- its compression is in order -/
  pressed : daughter.IsPressed
  /-- the other daughter takes at least the length of two caps -/
  L_le : daughter.rest.L + 2 * parent.rest.r ≤ parent.rest.L
  /-- it lies within its parent -/
  place_le : ‖daughter.rest.x‖ + daughter.rest.L ≤ ‖parent.rest.x‖ + parent.rest.L
  /-- a length is drawn at which it divides -/
  divisionLength_eq : daughter.mark.divisionLength =
    (model.strain next).nextDivision (drawFor u second 3) daughter.pressed.l
  /-- its lineage is attached where it was -/
  anchor_eq : daughter.mark.anchor = parent.mark.anchor

/-- What one daughter is of the parent's length, for its share `α`: it leaves two caps, and lies
within the parent. -/
private theorem daughter_le {parent : model.names.Cell}
    (pressed : parent.IsPressed) {α : ℝ} (α_pos : 0 < α) (α_lt_one : α < 1)
    (room : 2 * parent.rest.r ≤ parent.pressed.l) {rod : Rod}
    (l_eq : rod.l = α * (parent.pressed.l - 2 * parent.rest.r)) (r_eq : rod.r = parent.rest.r)
    (near : ‖rod.x‖ ≤ ‖parent.rest.x‖ + (parent.pressed.l - rod.l) / 2) :
    (rod.lengthened (α * parent.C)).L + 2 * parent.rest.r ≤ parent.rest.L ∧
      ‖rod.x‖ + (rod.lengthened (α * parent.C)).L ≤ ‖parent.rest.x‖ + parent.rest.L := by
  have share_nonneg := mul_nonneg α_pos.le pressed.1
  have share_le : α * parent.C ≤ parent.C := mul_le_of_le_one_left pressed.1 α_lt_one.le
  have shorter : rod.l ≤ parent.pressed.l - 2 * parent.rest.r :=
    l_eq.trans_le (mul_le_of_le_one_left (sub_nonneg.mpr room) α_lt_one.le)
  have length := pressed.l_eq
  have r_pos := parent.rest.r_pos
  have L_eq : (rod.lengthened (α * parent.C)).L = rod.l + α * parent.C + 2 * parent.rest.r := by
    change max (rod.l + α * parent.C) 0 + 2 * rod.r = _
    rw [max_eq_left (add_nonneg rod.l_nonneg share_nonneg), r_eq]
  rw [L_eq]
  unfold Rod.L
  constructor <;> linarith

/-- A rod that is made longer and then shorter by the same has its length. -/
private theorem pressed_l_lengthened (rod : Rod) {C : ℝ} (C_nonneg : 0 ≤ C) :
    ((rod.lengthened C).lengthened (-C)).l = rod.l := by
  change max (max (rod.l + C) 0 + -C) 0 = _
  rw [max_eq_left (add_nonneg rod.l_nonneg C_nonneg), add_neg_cancel_right,
    max_eq_left rod.l_nonneg]

/-- **Each cell after an event** was there before, or is the cell of the event with another mark, or
a daughter. -/
theorem jump_cases {now : model.Posture} {i : now.alive} (pressed : (now.cell i).IsPressed)
    (u : ℕ → unitInterval) (j : (model.jump now i u).alive) :
    (∃ alive : ↑j ∈ now.alive, (model.jump now i u).cell j = now.cell ⟨j, alive⟩) ∨
      ((j : Name) = i ∧ (model.jump now i u).cell j =
        { now.cell i with mark := (model.changed now i).mark }) ∨
      ∃ second, IsDaughter (now.cell i) (model.changed now i).mark.strain i u
        ((model.jump now i u).cell j) second j := by
  revert j
  generalize next_eq : model.jump now i u = next
  unfold jump at next_eq
  dsimp only at next_eq
  split_ifs at next_eq with leaves divides <;> subst next_eq
  · exact fun j => .inl ⟨Finset.mem_of_mem_erase j.2, rfl⟩
  · generalize (model.strain (model.changed now i).mark.strain).division u (now.cell i).pressed
      divides.1 = division
    intro j
    have mem := j.2
    have room := divides.1
    have r_pos := (now.cell i).rest.r_pos
    have α_pos := division.α_pos
    have α_lt_one := division.α_lt_one
    have α_pos' : 0 < 1 - division.α := by linarith
    have α_lt_one' : 1 - division.α < 1 := by linarith
    have caps : 0 ≤ (now.cell i).pressed.l - 2 * (now.cell i).rest.r := sub_nonneg.mpr room
    simp only [State.divide, Finset.mem_insert, Finset.mem_erase] at mem
    by_cases first : (j : Name) = Name.daughter i false
    · refine .inr (.inr ⟨false, ?_⟩)
      simp only [State.divide, ite_eq_left first]
      have share := mul_nonneg α_pos.le pressed.1
      have shorter : division.first.l ≤ (now.cell i).pressed.l - 2 * (now.cell i).rest.r :=
        mul_le_of_le_one_left caps α_lt_one.le
      have near := (norm_shift_le (x := (now.cell i).pressed.x) (now.cell i).pressed.unit_p
        (l := (now.cell i).pressed.l) (l' := division.first.l) (by linarith)).1
      rw [← division.x_first] at near
      obtain ⟨L_le, place_le⟩ := daughter_le pressed α_pos α_lt_one room
        (rod := division.first.towards _) rfl rfl near
      exact ⟨first, rfl, rfl, rfl, rfl, rfl, rfl, mul_eq_zero_of_right _,
        Cell.isPressed_lengthened _ share, L_le, place_le,
        congrArg ((model.strain _).nextDivision _) (pressed_l_lengthened _ share).symm, rfl⟩
    by_cases second : (j : Name) = Name.daughter i true
    · refine .inr (.inr ⟨true, ?_⟩)
      simp only [State.divide, ite_eq_right first, ite_eq_left second]
      have share := mul_nonneg α_pos'.le pressed.1
      have shorter : division.second.l ≤ (now.cell i).pressed.l - 2 * (now.cell i).rest.r :=
        mul_le_of_le_one_left caps α_lt_one'.le
      have near := (norm_shift_le (x := (now.cell i).pressed.x) (now.cell i).pressed.unit_p
        (l := (now.cell i).pressed.l) (l' := division.second.l) (by linarith)).2
      rw [← division.x_second] at near
      obtain ⟨L_le, place_le⟩ := daughter_le pressed α_pos' α_lt_one' room
        (rod := division.second.towards _) rfl rfl near
      exact ⟨second, rfl, rfl, rfl, rfl, rfl, rfl, mul_eq_zero_of_right _,
        Cell.isPressed_lengthened _ share, L_le, place_le,
        congrArg ((model.strain _).nextDivision _) (pressed_l_lengthened _ share).symm, rfl⟩
    have old := (mem.resolve_left first).resolve_left second
    refine .inl ⟨old.2, ?_⟩
    simp only [State.divide, ite_eq_right first, ite_eq_right second, dite_eq_left old.2]
  · intro (j : now.alive)
    rcases State.cell_change (state := now.toState) i (model.changed now i).mark j with
      ⟨eq, same⟩ | eq
    · exact .inr (.inl ⟨congrArg _ same, eq⟩)
    · exact .inl ⟨j.2, eq⟩

/-- An event leaves the signals as they are. -/
theorem jump_c (now : model.Posture) (i : now.alive) (u : ℕ → unitInterval) :
    (model.jump now i u).c = now.c := by
  unfold jump
  dsimp only
  split_ifs <;> rfl

/-- An event adds no biomass. -/
theorem jump_biomass_le {now : model.Posture} {r₀ : ℝ} (orderly : now.IsOrderly r₀)
    (i : now.alive) (u : ℕ → unitInterval) : (model.jump now i u).biomass ≤ now.biomass := by
  unfold jump
  dsimp only
  split_ifs
  · rw [State.biomass_remove]
    refine sub_le_self _ ?_
    have r_pos := (now.cell i).rest.r_pos
    have l_nonneg := (now.cell i).rest.l_nonneg
    unfold Rod.B
    positivity
  · exact (State.biomass_divide _ _ _ _ (orderly.pressed i) (orderly.isFresh i)).le
  · exact (State.biomass_change _ _).le

variable {limits : model.Limits} {reach : ℝ}

/-- A change of strain leaves the place where a lineage is attached. -/
theorem anchor_changed (now : model.Posture) (i : now.alive) :
    (model.changed now i).mark.anchor = (now.cell i).mark.anchor :=
  rfl

/-- **A cell in range is in that of a strain that it may become one of.** -/
theorem InRange.become {state : model.State} (within : InRange limits reach state)
    (i : state.alive) {next : Fin model.names.strains}
    (cases : next = (state.cell i).mark.strain ∨ model.becomes (state.cell i).mark.strain next) :
    ((model.rangeOf next).leastRadius : ℝ) ≤ (state.cell i).rest.r ∧
      (state.cell i).rest.r ≤ (model.rangeOf next).greatestRadius ∧
      (next, (state.cell i).mark.property) ∈ limits.marks ∧
      ((model.rangeOf next).holdsLength → |(state.cell i).mark.divisionLength| ≤ reach) := by
  rcases cases with rfl | becomes
  · exact ⟨within.least_radius i, within.greatest_radius i, within.mark_mem i,
      within.divisionLength_le i⟩
  · have more := (lineal_of_becomes limits.lineal becomes).1
    exact ⟨(Rat.cast_le.mpr more.leastRadius).trans (within.least_radius i),
      (within.greatest_radius i).trans (Rat.cast_le.mpr more.greatestRadius),
      limits.becomes _ (within.mark_mem i) _ becomes,
      fun holds => within.divisionLength_le i (more.holdsLength holds)⟩

/-- **An event keeps a colony in range.** -/
theorem InRange.jump {now : model.Posture} (within : InRange limits reach now.toState)
    {i : now.alive} (due : ∃ kind, 0 ≤ model.margin now i kind) (u : ℕ → unitInterval) :
    InRange limits reach (model.jump now i u) := by
  have cases := jump_cases (within.orderly.pressed i) u
  have thin := limits.thinnest_pos
  obtain ⟨orderly, _⟩ := jump_le limits.lineal thin within.orderly due u
  obtain ⟨least, greatest, mark_mem, length_le⟩ := within.become i (changed_cases now i)
  refine ⟨orderly, fun j => ?_, fun j => ?_, fun none j => ?_, fun j s => ?_, ?_, fun j => ?_,
    fun j => ?_, fun j => ?_, fun j => ?_, ?_⟩
  · rcases cases j with ⟨_, same⟩ | ⟨_, same⟩ | ⟨_, daughter⟩
    · exact same ▸ within.least_radius _
    · rw [same]
      exact least
    · rw [daughter.strain_eq, daughter.r_eq]
      exact least
  · rcases cases j with ⟨_, same⟩ | ⟨_, same⟩ | ⟨_, daughter⟩
    · exact same ▸ within.greatest_radius _
    · rw [same]
      exact greatest
    · rw [daughter.strain_eq, daughter.r_eq]
      exact greatest
  · rcases cases j with ⟨_, same⟩ | ⟨_, same⟩ | ⟨_, daughter⟩
    · exact same ▸ within.unpressed none _
    · rw [same]
      exact within.unpressed none i
    · exact daughter.unpressed (within.unpressed none i)
  · rcases cases j with ⟨_, same⟩ | ⟨_, same⟩ | ⟨_, daughter⟩
    · exact same ▸ within.species_nonneg _ s
    · rw [same]
      exact within.species_nonneg i s
    · rw [daughter.q_eq]
      unfold Strain.inherits
      cases (model.strain (model.changed now i).mark.strain).inheritance s with
      | none => exact within.species_nonneg i s
      | some factor => exact le_max_left _ _
  · rw [jump_c]
    exact within.c_nonneg
  · rcases cases j with ⟨_, same⟩ | ⟨_, same⟩ | ⟨_, daughter⟩
    · exact same ▸ within.mark_mem _
    · rw [same]
      exact mark_mem
    · rw [daughter.strain_eq, daughter.property_eq]
      exact limits.deals _ mark_mem _ _ _
  · rcases cases j with ⟨_, same⟩ | ⟨_, same⟩ | ⟨_, daughter⟩
    · exact same ▸ within.place_le _
    · rw [same]
      exact within.place_le i
    · linarith [within.place_le i, daughter.place_le]
  · rcases cases j with ⟨_, same⟩ | ⟨_, same⟩ | ⟨second, daughter⟩
    · exact same ▸ within.divisionLength_le _
    · rw [same]
      exact length_le
    · rw [daughter.strain_eq, daughter.divisionLength_eq]
      intro bounded
      unfold Strain.nextDivision
      cases length : (model.strain (model.changed now i).mark.strain).divisionLength with
      | none => simpa using within.reach_nonneg
      | some length' =>
        have drawn := limits.sample_le _ _ length bounded (drawFor u second 3)
        have l_nonneg := ((model.jump now i u).cell j).pressed.l_nonneg
        have l_le := daughter.pressed.l_le
        have r_pos := ((model.jump now i u).cell j).rest.r_pos
        have far := within.place_le i
        have inside := daughter.place_le
        have x_nonneg := norm_nonneg ((model.jump now i u).cell j).rest.x
        unfold Rod.L at inside far
        simp only [Option.elim]
        refine (abs_add_le _ _).trans ?_
        split_ifs
        · rw [abs_of_nonneg l_nonneg]
          linarith
        · rw [abs_zero]
          linarith
  · rcases cases j with ⟨_, same⟩ | ⟨_, same⟩ | ⟨_, daughter⟩
    · exact same ▸ within.anchor_le _
    · rw [same]
      exact (congrArg norm (anchor_changed now i)).trans_le (within.anchor_le i)
    · rw [daughter.anchor_eq]
      exact within.anchor_le i
  · exact (jump_biomass_le within.orderly i u).trans within.biomass_le

/-- After a random event a cell is what it was but for its axis, its strain, its counts, and its
wait. -/
theorem InRange.chance {now : model.Posture} (within : InRange limits reach now.toState)
    (i : now.alive) (sort : model.names.Chance) (u : ℕ → unitInterval) :
    InRange limits reach (model.chance now i sort u) := by
  have struck := model.isStruck_struck (now.cell i) sort u
  have mark := model.mark_struck (now.cell i) sort u
  have cases := State.cell_strike (state := now.toState) i (model.struck (now.cell i) sort u)
  have next := strainAfter_cases (now.cell i).mark.strain sort
  obtain ⟨least, greatest, _, length_le⟩ := within.become i next
  have mark_mem : (model.strainAfter (now.cell i).mark.strain sort,
      model.propertyAfter (now.cell i).mark sort) ∈ limits.marks := by
    have own := limits.strikes _ (within.mark_mem i) sort
    rcases next with same | becomes
    · rwa [same]
    · exact limits.becomes _ own _ becomes
  refine ⟨within.orderly.strike struck, fun (j : now.alive) => ?_, fun (j : now.alive) => ?_,
    fun none (j : now.alive) => ?_, fun (j : now.alive) s => ?_, within.c_nonneg,
    fun (j : now.alive) => ?_, fun (j : now.alive) => ?_, fun (j : now.alive) => ?_,
    fun (j : now.alive) => ?_, (State.biomass_strike struck).trans_le within.biomass_le⟩ <;>
  unfold Model.chance <;> rcases cases j with ⟨eq, _⟩ | eq <;> rw [eq] <;>
  try simp only [mark, markAfter, Rod.L, struck.l_eq, struck.r_eq, struck.C_eq, struck.q_eq,
    struck.x_eq]
  exacts [least, within.least_radius j, greatest,
    within.greatest_radius j, within.unpressed none i, within.unpressed none j,
    within.species_nonneg i s, within.species_nonneg j s,
    mark_mem, within.mark_mem j,
    within.place_le i, within.place_le j, length_le,
    within.divisionLength_le j,
    within.anchor_le i, within.anchor_le j]

/-- **An event that is due keeps a colony in range.** -/
theorem InRange.after {draws : Draws model.names.Chance} {now : model.Posture}
    (within : InRange limits reach now.toState) {i : now.alive}
    (due : model.events.IsDue draws now i) :
    InRange limits reach (model.events.after draws now i) := by
  rcases after_cases due with ⟨some, after_eq⟩ | ⟨_, _, _, after_eq⟩ <;> rw [after_eq]
  exacts [within.jump some _, within.chance i _ _]

/-- **What one cell does not carry on its own**: all of the census but the levels of the species and
the counts, which `Lineage` follows along the lines of cells. -/
def _root_.MicroSimulator.Document.Quantity.IsShared {names : Vocabulary} :
    names.Quantity → Prop
  | .species _ | .count _ => False
  | _ => True

/-- **None of these numbers rises at an event on a condition.** -/
theorem census_jump_le {now : model.Posture} {i : now.alive} (pressed : (now.cell i).IsPressed)
    (u : ℕ → unitInterval) {v : model.names.Quantity} (shared : v.IsShared) :
    census (model.jump now i u) reach v ≤ census now.toState reach v := by
  cases v with
  | signal k =>
    exact (congrArg (fun c => model.device.above (model.highest k) (c k)) (jump_c now i u)).le
  | species | count => exact shared.elim
  | length =>
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun j => ?_
    have each (i : now.alive) : (now.cell i).rest.L ≤ ‖fun i => (now.cell i).rest.L‖ :=
      (le_abs_self _).trans (norm_le_pi_norm (fun i => (now.cell i).rest.L) i)
    refine (abs_of_pos ((model.jump now i u).cell j).rest.L_pos).trans_le ?_
    rcases jump_cases pressed u j with ⟨_, same⟩ | ⟨_, same⟩ | ⟨_, daughter⟩
    · exact same ▸ each _
    · rw [same]
      exact each i
    · linarith [daughter.L_le, (now.cell i).rest.r_pos, each i]
  | colony => exact le_rfl

/-- **A random event leaves them as they are.** -/
theorem census_chance (now : model.Posture) (i : now.alive) (sort : model.names.Chance)
    (u : ℕ → unitInterval) {v : model.names.Quantity} (shared : v.IsShared) :
    census (model.chance now i sort u) reach v = census now.toState reach v := by
  have struck := model.isStruck_struck (now.cell i) sort u
  have cases := State.cell_strike (state := now.toState) i (model.struck (now.cell i) sort u)
  cases v with
  | signal | colony => rfl
  | species | count => exact shared.elim
  | length =>
    refine congrArg (fun L : now.alive → ℝ => ‖L‖) (funext fun j => ?_)
    unfold Model.chance
    rcases cases j with ⟨eq, same⟩ | eq <;> rw [eq]
    unfold Rod.L
    rw [struck.l_eq, struck.r_eq, same]

/-- **None of them rises at an event that is due.** -/
theorem census_after_le {draws : Draws model.names.Chance} {now : model.Posture} {i : now.alive}
    (pressed : (now.cell i).IsPressed) (due : model.events.IsDue draws now i)
    {v : model.names.Quantity} (shared : v.IsShared) :
    census (model.events.after draws now i) reach v ≤ census now.toState reach v := by
  rcases after_cases due with ⟨_, after_eq⟩ | ⟨_, _, _, after_eq⟩ <;> rw [after_eq]
  exacts [census_jump_le pressed _ shared, (census_chance now i _ _ shared).le]

end Model

end MicroSimulator
