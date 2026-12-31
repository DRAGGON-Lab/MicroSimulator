module

public import MicroSimulator.WellPosedness.Boundedness.Quantities /- quantities, reachAfter -/
public import MicroSimulator.WellPosedness.Boundedness.Count /- jump_le -/

/-!
# What an event leaves

An event keeps a colony in range, `Model.InRange.jump`, and takes no time. No cell is longer after
it, and the signals and the reach stay as they are. So of the quantities of a
colony only the species can rise, by the factor that a daughter inherits, and the counts, by what a
reaction adds.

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
  /-- it has at most its share of the parent, and half of what is left -/
  shorter : 2 * daughter.rest.L ≤ (1 + if second then 1 - (model.strain next).share u else
    (model.strain next).share u) * parent.rest.L
  /-- it lies within its parent -/
  place_le : ‖daughter.rest.x‖ + daughter.rest.L ≤ ‖parent.rest.x‖ + parent.rest.L
  /-- a length is drawn at which it divides -/
  divisionLength_eq : daughter.mark.divisionLength =
    (model.strain next).nextDivision (drawFor u second 3) daughter.pressed.l
  /-- its lineage is attached where it was -/
  anchor_eq : daughter.mark.anchor = parent.mark.anchor
  /-- she has no links but those of her parent -/
  links_le : ∀ up, daughter.mark.links up ≤ parent.mark.links up
  /-- the parent has room for two caps -/
  room : 2 * parent.rest.r ≤ parent.pressed.l
  /-- the daughters share the length under load that two caps leave -/
  pressed_l_eq : daughter.pressed.l = (if second then 1 - (model.strain next).share u else
    (model.strain next).share u) * (parent.pressed.l - 2 * parent.rest.r)

/-- What one daughter is of the parent's length, for its share `α`: it leaves two caps, is a fixed
share shorter, and lies within the parent. -/
private theorem daughter_le {parent : model.names.Cell}
    (pressed : parent.IsPressed) {α : ℝ} (α_pos : 0 < α) (α_lt_one : α < 1)
    (room : 2 * parent.rest.r ≤ parent.pressed.l) {rod : Rod}
    (l_eq : rod.l = α * (parent.pressed.l - 2 * parent.rest.r)) (r_eq : rod.r = parent.rest.r)
    (near : ‖rod.x‖ ≤ ‖parent.rest.x‖ + (parent.pressed.l - rod.l) / 2) :
    (rod.lengthened (α * parent.C)).L + 2 * parent.rest.r ≤ parent.rest.L ∧
      2 * (rod.lengthened (α * parent.C)).L ≤ (1 + α) * parent.rest.L ∧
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
  refine ⟨by linarith, ?_, by linarith⟩
  rw [l_eq]
  have caps := mul_nonneg (sub_nonneg.mpr α_lt_one.le) (sub_nonneg.mpr room)
  have rest := mul_nonneg (sub_nonneg.mpr α_lt_one.le) pressed.1
  have wide := mul_nonneg α_pos.le r_pos.le
  linear_combination caps + rest + 4 * wide + (1 + α) * length

/-- A rod that is made longer and then shorter by the same has its length. -/
private theorem pressed_l_lengthened (rod : Rod) {C : ℝ} (C_nonneg : 0 ≤ C) :
    ((rod.lengthened C).lengthened (-C)).l = rod.l := by
  change max (max (rod.l + C) 0 + -C) 0 = _
  rw [max_eq_left (add_nonneg rod.l_nonneg C_nonneg), add_neg_cancel_right,
    max_eq_left rod.l_nonneg]

/-- No links bind at an event on a condition. -/
theorem links_changedMark_le (mark : Mark model.names) (due : model.Condition → Prop) (up : Bool) :
    (model.changedMark mark due).links up ≤ mark.links up := by
  unfold changedMark
  dsimp only
  split_ifs
  exacts [Nat.zero_le _, le_rfl]

/-- **Each cell after a division** was there before, or is a daughter. The parent divides with the
mark `mark`, which has its properties, its anchor, and no links but its own. -/
theorem divide_cases {state : model.State} {i : state.alive} (pressed : (state.cell i).IsPressed)
    (u : ℕ → unitInterval) {mark : Mark model.names}
    (property_eq : mark.property = (state.cell i).mark.property)
    (anchor_eq : mark.anchor = (state.cell i).mark.anchor)
    (links_le : ∀ up, mark.links up ≤ (state.cell i).mark.links up)
    (room : 2 * (state.cell i).rest.r ≤ (state.cell i).pressed.l) {next : model.State}
    (next_eq : next =
      let strain := model.strain mark.strain
      let division := strain.division u (state.cell i).pressed room
      state.divide i division (strain.turn u (state.cell i).rest.p)
        (strain.inherits u (state.cell i).q) fun second =>
          { mark with
            property := strain.deals u (strain.biomassShare u (state.cell i)) mark.property second
            divisionLength := strain.nextDivision (drawFor u second 3)
              (if second then division.second.l else division.first.l)
            fixed := strain.keepsHeld u (state.cell i) second
            tips := mark.tips.daughter i strain.growsInChains second
            links := fun up => if up = second then mark.links up else 0 }) (j : next.alive) :
    (∃ alive : ↑j ∈ state.alive, next.cell j = state.cell ⟨j, alive⟩) ∨
      ∃ second, IsDaughter (state.cell i) mark.strain i u (next.cell j) second j := by
  have links_daughter (second up : Bool) : (if up = second then mark.links up else 0) ≤
      (state.cell i).mark.links up := by
    split_ifs
    exacts [links_le up, Nat.zero_le _]
  subst next_eq
  dsimp only at j ⊢
  have α_eq := (model.strain mark.strain).α_division u (state.cell i).pressed room
  generalize (model.strain mark.strain).division u (state.cell i).pressed room = division
    at α_eq j ⊢
  revert j
  intro j
  have mem := j.2
  have r_pos := (state.cell i).rest.r_pos
  have α_pos := division.α_pos
  have α_lt_one := division.α_lt_one
  have α_pos' : 0 < 1 - division.α := by linarith
  have α_lt_one' : 1 - division.α < 1 := by linarith
  have caps : 0 ≤ (state.cell i).pressed.l - 2 * (state.cell i).rest.r := sub_nonneg.mpr room
  simp only [State.divide, Finset.mem_insert, Finset.mem_erase] at mem
  by_cases first : (j : Name) = Name.daughter i false
  · refine .inr ⟨false, ?_⟩
    simp only [State.divide, ite_eq_left first]
    have share := mul_nonneg α_pos.le pressed.1
    have shorter : division.first.l ≤ (state.cell i).pressed.l - 2 * (state.cell i).rest.r :=
      mul_le_of_le_one_left caps α_lt_one.le
    have near := (norm_shift_le (x := (state.cell i).pressed.x) (state.cell i).pressed.unit_p
      (l := (state.cell i).pressed.l) (l' := division.first.l) (by linarith)).1
    rw [← division.x_first] at near
    obtain ⟨L_le, shorter', place_le⟩ := daughter_le pressed α_pos α_lt_one room
      (rod := division.first.towards _) rfl rfl near
    exact ⟨first, rfl, rfl, rfl, by rw [← property_eq], rfl, rfl, mul_eq_zero_of_right _,
      Cell.isPressed_lengthened _ share, L_le, by simpa [← α_eq] using shorter', place_le,
      congrArg ((model.strain _).nextDivision _) (pressed_l_lengthened _ share).symm, anchor_eq,
      links_daughter _, room, (pressed_l_lengthened _ share).trans
        (congrArg (· * ((state.cell i).pressed.l - 2 * (state.cell i).rest.r)) (by simp [α_eq]))⟩
  by_cases second : (j : Name) = Name.daughter i true
  · refine .inr ⟨true, ?_⟩
    simp only [State.divide, ite_eq_right first, ite_eq_left second]
    have share := mul_nonneg α_pos'.le pressed.1
    have shorter : division.second.l ≤ (state.cell i).pressed.l - 2 * (state.cell i).rest.r :=
      mul_le_of_le_one_left caps α_lt_one'.le
    have near := (norm_shift_le (x := (state.cell i).pressed.x) (state.cell i).pressed.unit_p
      (l := (state.cell i).pressed.l) (l' := division.second.l) (by linarith)).2
    rw [← division.x_second] at near
    obtain ⟨L_le, shorter', place_le⟩ := daughter_le pressed α_pos' α_lt_one' room
      (rod := division.second.towards _) rfl rfl near
    exact ⟨second, rfl, rfl, rfl, by rw [← property_eq], rfl, rfl, mul_eq_zero_of_right _,
      Cell.isPressed_lengthened _ share, L_le, by simpa [← α_eq] using shorter', place_le,
      congrArg ((model.strain _).nextDivision _) (pressed_l_lengthened _ share).symm, anchor_eq,
      links_daughter _, room, (pressed_l_lengthened _ share).trans
        (congrArg (· * ((state.cell i).pressed.l - 2 * (state.cell i).rest.r)) (by simp [α_eq]))⟩
  have old := (mem.resolve_left first).resolve_left second
  refine .inl ⟨old.2, ?_⟩
  simp only [State.divide, ite_eq_right first, ite_eq_right second, dite_eq_left old.2]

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
  split_ifs at next_eq with leaves divides
  · subst next_eq
    exact fun j => .inl ⟨Finset.mem_of_mem_erase j.2, rfl⟩
  · intro j
    have links_le := links_changedMark_le (now.cell i).mark fun kind => 0 ≤ model.margin now i kind
    rcases divide_cases (state := now.toState) pressed u (mark := (model.changed now i).mark) rfl
      rfl links_le divides.1 next_eq.symm j with old | daughter
    exacts [.inl old, .inr (.inr daughter)]
  · subst next_eq
    intro (j : now.alive)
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

/-- A pole holds no more links after a random event than it has sites. -/
theorem linksAfter_le {links : Bool → ℕ} {sites : ℕ}
    (sites_eq : sites = model.environment.adhesion.sites) (le : ∀ up, links up ≤ sites)
    (sort : model.names.Chance) (up : Bool) : model.linksAfter links sort up ≤ sites := by
  subst sites_eq
  cases sort with
  | tumble | react | meet | shed => exact le up
  | bind pole | unbind pole =>
    by_cases own : up = pole
    · subst own
      have := le up
      simp only [linksAfter, Function.update_self]
      omega
    · simpa only [linksAfter, Function.update_of_ne own] using le up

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

/-- **A colony stays in range** where each of its cells was there before, or is one of these with
the mark that some conditions `due` leave it, or a daughter of it. -/
theorem InRange.of_cases {state next : model.State} (within : InRange limits reach state)
    (i : state.alive) (u : ℕ → unitInterval) (due : model.Condition → Prop)
    {mark : Mark model.names} (mark_eq : mark = model.changedMark (state.cell i).mark due)
    (orderly : next.IsOrderly limits.thinnest) (c_eq : next.c = state.c)
    (biomass_le : next.biomass ≤ state.biomass)
    (cases : ∀ j : next.alive, (∃ alive : ↑j ∈ state.alive, next.cell j = state.cell ⟨j, alive⟩) ∨
      next.cell j = { state.cell i with mark := mark } ∨
        ∃ second, IsDaughter (state.cell i) mark.strain i u (next.cell j) second j) :
    InRange limits reach next := by
  have thin := limits.thinnest_pos
  subst mark_eq
  obtain ⟨least, greatest, mark_mem, length_le⟩ := within.become i (nextOf_cases _ _)
  set mark := model.changedMark (state.cell i).mark due
  change ((model.rangeOf mark.strain).leastRadius : ℝ) ≤ _ at least
  change _ ≤ ((model.rangeOf mark.strain).greatestRadius : ℝ) at greatest
  change (mark.strain, _) ∈ _ at mark_mem
  change (model.rangeOf mark.strain).holdsLength → _ at length_le
  refine ⟨orderly, fun j => ?_, fun j => ?_, fun none j => ?_, fun j s => ?_, ?_, ?_, fun j => ?_,
    fun j => ?_, fun j => ?_, fun j => ?_, fun j up => ?_, ?_⟩
  · rcases cases j with ⟨_, same⟩ | same | ⟨_, daughter⟩
    · exact same ▸ within.least_radius _
    · rw [same]
      exact least
    · rw [daughter.strain_eq, daughter.r_eq]
      exact least
  · rcases cases j with ⟨_, same⟩ | same | ⟨_, daughter⟩
    · exact same ▸ within.greatest_radius _
    · rw [same]
      exact greatest
    · rw [daughter.strain_eq, daughter.r_eq]
      exact greatest
  · rcases cases j with ⟨_, same⟩ | same | ⟨_, daughter⟩
    · exact same ▸ within.unpressed none _
    · rw [same]
      exact within.unpressed none i
    · exact daughter.unpressed (within.unpressed none i)
  · rcases cases j with ⟨_, same⟩ | same | ⟨_, daughter⟩
    · exact same ▸ within.species_nonneg _ s
    · rw [same]
      exact within.species_nonneg i s
    · rw [daughter.q_eq]
      unfold Strain.inherits
      cases (model.strain mark.strain).inheritance s with
      | none => exact within.species_nonneg i s
      | some factor => exact le_max_left _ _
  · exact c_eq ▸ within.c_nonneg
  · exact c_eq ▸ within.c_bounded
  · rcases cases j with ⟨_, same⟩ | same | ⟨_, daughter⟩
    · exact same ▸ within.mark_mem _
    · rw [same]
      exact mark_mem
    · rw [daughter.strain_eq, daughter.property_eq]
      exact limits.deals _ mark_mem _ _ _
  · rcases cases j with ⟨_, same⟩ | same | ⟨_, daughter⟩
    · exact same ▸ within.place_le _
    · rw [same]
      exact within.place_le i
    · linarith [within.place_le i, daughter.place_le]
  · rcases cases j with ⟨_, same⟩ | same | ⟨second, daughter⟩
    · exact same ▸ within.divisionLength_le _
    · rw [same]
      exact length_le
    · rw [daughter.strain_eq, daughter.divisionLength_eq]
      intro bounded
      unfold Strain.nextDivision
      cases length : (model.strain mark.strain).divisionLength with
      | none => simpa using within.reach_nonneg
      | some length' =>
        have drawn := limits.sample_le _ _ length bounded (drawFor u second 3)
        have l_nonneg := (next.cell j).pressed.l_nonneg
        have l_le := daughter.pressed.l_le
        have r_pos := (next.cell j).rest.r_pos
        have far := within.place_le i
        have inside := daughter.place_le
        have x_nonneg := norm_nonneg (next.cell j).rest.x
        unfold Rod.L at inside far
        simp only [Option.elim]
        refine (abs_add_le _ _).trans ?_
        split_ifs
        · rw [abs_of_nonneg l_nonneg]
          linarith
        · rw [abs_zero]
          linarith
  · rcases cases j with ⟨_, same⟩ | same | ⟨_, daughter⟩
    · exact same ▸ within.anchor_le _
    · rw [same]
      exact within.anchor_le i
    · rw [daughter.anchor_eq]
      exact within.anchor_le i
  · rcases cases j with ⟨_, same⟩ | same | ⟨_, daughter⟩
    · exact same ▸ within.links_le _ up
    · rw [same]
      exact (links_changedMark_le _ due up).trans (within.links_le i up)
    · exact (daughter.links_le up).trans (within.links_le i up)
  · exact biomass_le.trans within.biomass_le

/-- **An event keeps a colony in range.** -/
theorem InRange.jump {now : model.Posture} (within : InRange limits reach now.toState)
    (i : now.alive) (u : ℕ → unitInterval) :
    InRange limits reach (model.jump now i u) :=
  within.of_cases i u _ rfl (isOrderly_jump within.orderly i u) (jump_c now i u)
    (jump_biomass_le within.orderly i u) fun j =>
      (jump_cases (within.orderly.pressed i) u j).imp_right (.imp_left (·.2))

/-- After a random event a cell is what it was but for its axis, its strain, its counts, and its
wait. -/
theorem InRange.strike {now : model.Posture} (within : InRange limits reach now.toState)
    (i : now.alive) (sort : model.names.Chance) (u : ℕ → unitInterval) :
    InRange limits reach (now.toState.strike i (model.struck (now.cell i) sort u)) := by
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
    fun none (j : now.alive) => ?_, fun (j : now.alive) s => ?_, within.c_nonneg, within.c_bounded,
    fun (j : now.alive) => ?_, fun (j : now.alive) => ?_, fun (j : now.alive) => ?_,
    fun (j : now.alive) => ?_, fun (j : now.alive) up => ?_,
    (State.biomass_strike struck).trans_le within.biomass_le⟩ <;>
  rcases cases j with ⟨eq, _⟩ | eq <;> rw [eq] <;>
  try simp only [mark, markAfter, Rod.L, struck.l_eq, struck.r_eq, struck.C_eq, struck.q_eq,
    struck.x_eq]
  exacts [least, within.least_radius j, greatest,
    within.greatest_radius j, within.unpressed none i, within.unpressed none j,
    within.species_nonneg i s, within.species_nonneg j s,
    mark_mem, within.mark_mem j,
    within.place_le i, within.place_le j, length_le,
    within.divisionLength_le j,
    within.anchor_le i, within.anchor_le j,
    linksAfter_le rfl (within.links_le i) sort up, within.links_le j up]

/-- **A random event keeps a colony in range**, of a farther reach where a cell sheds. -/
theorem InRange.chance {now : model.Posture} (within : InRange limits reach now.toState)
    (i : now.alive) (sort : model.names.Chance) (u : ℕ → unitInterval) :
    InRange limits (reachAfter limits reach now.toState (model.chance now i sort u))
      (model.chance now i sort u) := by
  have struck := model.isStruck_struck (now.cell i) sort u
  have strikes := within.strike i sort u
  have thin := limits.thinnest_pos
  rcases model.chance_cases now i sort u with eq | ⟨m, x, sheds, kept, eq⟩ <;> rw [eq]
  · exact strikes.mono (le_reachAfter _ _ _ _)
  have new := within.orderly.shed_notMem i sort
  set name := Name.shed i (Encodable.encode sort) ((now.cell i).chances sort)
  set born := model.particle m x u with born_eq
  have r_eq : born.rest.r = ((model.strain m).radius : ℚ) := model.r_particleRod m x
  have l_eq : born.rest.l = 0 := model.l_particleRod m x
  have thick : limits.thinnest ≤ born.rest.r := (limits.thinnest_le_radius m).trans_eq r_eq.symm
  have mass : 2 * Real.pi * limits.thinnest ^ 3 ≤ born.rest.B := Rod.le_B _ thin.le thick
  have B_pos := born.rest.B_pos
  -- the reach grows enough
  have grows : reachAfter limits reach now.toState (now.toState.shed i
      (model.struck (now.cell i) sort u) name born) = reach + limits.reachPer * born.rest.B := by
    unfold reachAfter
    rw [State.biomass_shed struck new, add_sub_cancel_left, max_eq_left B_pos.le]
  have parts : born.rest.B ≤ Real.pi * limits.thinnest ^ 2 * (limits.reachPer * born.rest.B) ∧
      5 * |limits.thickest| ≤ limits.reachPer * born.rest.B := by
    unfold Limits.reachPer
    have first : 0 < Real.pi * limits.thinnest ^ 2 := by positivity
    have second : 0 < 2 * Real.pi * limits.thinnest ^ 3 := by positivity
    have five : 0 ≤ 5 * |limits.thickest| := by positivity
    have one : 1 ≤ (2 * Real.pi * limits.thinnest ^ 3)⁻¹ * born.rest.B := by
      rw [inv_mul_eq_div, one_le_div₀ second]
      exact mass
    constructor
    · rw [add_mul, mul_add, ← mul_assoc, mul_inv_cancel₀ first.ne', one_mul]
      exact le_add_of_nonneg_right (by positivity)
    · rw [add_mul, mul_assoc]
      exact (le_mul_of_one_le_right five one).trans (le_add_of_nonneg_left (by positivity))
  have farther : reach ≤ reach + limits.reachPer * born.rest.B :=
    le_add_of_nonneg_right (mul_nonneg limits.reachPer_nonneg B_pos.le)
  rw [grows]
  replace strikes := strikes.mono farther
  have cases (j : (now.toState.shed i (model.struck (now.cell i) sort u) name born).alive) :
      (∃ before : ↑j ∈ now.alive,
        (now.toState.shed i (model.struck (now.cell i) sort u) name born).cell j =
          (now.toState.strike i (model.struck (now.cell i) sort u)).cell ⟨j, before⟩) ∨
        (now.toState.shed i (model.struck (now.cell i) sort u) name born).cell j = born := by
    by_cases before : ↑j ∈ now.alive
    exacts [.inl ⟨before, now.toState.cell_shed_of_mem i _ j before⟩,
      .inr (now.toState.cell_shed_of_notMem i _ j before).1]
  have radius_le := limits.radius_le_thickest m
  have longest_le : limits.longest ≤ reach := by
    have := within.place_le i
    linarith [norm_nonneg (now.cell i).rest.x, (now.cell i).rest.L_pos]
  refine ⟨within.orderly.shed struck thick (Cell.isPressed_of_eq rfl) rfl, fun j => ?_,
    fun j => ?_, fun none j => ?_, fun j s => ?_, within.c_nonneg, within.c_bounded, fun j => ?_,
    fun j => ?_, fun j => ?_, fun j => ?_, fun j up => ?_, ?_⟩
  · rcases cases j with ⟨before, eq⟩ | eq <;> rw [eq]
    exacts [strikes.least_radius ⟨j, before⟩, (limits.round m).1.trans_eq r_eq.symm]
  · rcases cases j with ⟨before, eq⟩ | eq <;> rw [eq]
    exacts [strikes.greatest_radius ⟨j, before⟩, r_eq.trans_le (limits.round m).2]
  · rcases cases j with ⟨before, eq⟩ | eq <;> rw [eq]
    exacts [strikes.unpressed none ⟨j, before⟩, rfl]
  · rcases cases j with ⟨before, eq⟩ | eq <;> rw [eq]
    exacts [strikes.species_nonneg ⟨j, before⟩ s, limits.particle_nonneg m x u s]
  · rcases cases j with ⟨before, eq⟩ | eq <;> rw [eq]
    exacts [strikes.mark_mem ⟨j, before⟩, limits.sheds _ m sheds x u]
  · rcases cases j with ⟨before, eq⟩ | eq <;> rw [eq]
    · exact strikes.place_le ⟨j, before⟩
    · have raised := model.norm_x_particleRod_le m x
      obtain ⟨n, rfl⟩ := model.exists_of_keptPlace kept
      have near := norm_shedPlace_le (now.cell i).pressed (ρ := ((model.strain m).radius : ℚ))
        (Rat.cast_pos.mpr (model.strain m).radius.2)
        ((model.strain (now.cell i).mark.strain).jitter = .xy) (u (4 * n))
        fun k => u (4 * n + 1 + k)
      have shorter : (now.cell i).pressed.L ≤ (now.cell i).rest.L :=
        add_le_add (within.orderly.pressed i).l_le le_rfl
      have inside := within.place_le i
      have L_eq : born.rest.L = 2 * ((model.strain m).radius : ℚ) := by
        unfold Rod.L
        rw [l_eq, r_eq, zero_add]
      have x_eq : ‖born.rest.x‖ ≤ _ := raised.trans (add_le_add near le_rfl)
      have own : (now.cell i).pressed.x = (now.cell i).rest.x := rfl
      rw [own] at x_eq
      rw [L_eq]
      linarith [parts.2]
  · rcases cases j with ⟨before, eq⟩ | eq <;> rw [eq]
    · exact strikes.divisionLength_le ⟨j, before⟩
    · intro bounded
      refine le_trans ?_ (longest_le.trans farther)
      change |(model.strain m).nextDivision (u 32) ((0 : ℚ≥0) : ℚ)| ≤ _
      change (model.rangeOf m).holdsLength at bounded
      unfold Strain.nextDivision
      cases length : (model.strain m).divisionLength with
      | none => simpa using limits.longest_nonneg
      | some length' => simpa using limits.sample_le _ _ length bounded (u 32)
  · rcases cases j with ⟨before, eq⟩ | eq <;> rw [eq]
    · exact strikes.anchor_le ⟨j, before⟩
    · exact (norm_zero (E := ℝ³)).trans_le (within.reach_nonneg.trans farther)
  · rcases cases j with ⟨before, eq⟩ | eq <;> rw [eq]
    exacts [strikes.links_le ⟨j, before⟩ up, Nat.zero_le _]
  · rw [State.biomass_shed struck new, mul_add]
    exact add_le_add within.biomass_le parts.1

/-- **An event that is due keeps a colony in range**, of a farther reach where a cell sheds. -/
theorem InRange.after {draws : Draws model.names.Chance} {now : model.Posture}
    (within : InRange limits reach now.toState) {i : now.alive}
    (due : model.events.IsDue draws now i) :
    InRange limits (reachAfter limits reach now.toState (model.events.after draws now i))
      (model.events.after draws now i) := by
  rcases after_cases due with ⟨_, after_eq⟩ | ⟨_, _, _, after_eq⟩ <;> rw [after_eq]
  exacts [(within.jump i _).mono (le_reachAfter _ _ _ _), within.chance i _ _]

/-- **An event leaves the signals as they are**, whichever it is. -/
theorem after_c {draws : Draws model.names.Chance} {now : model.Posture} {i : now.alive}
    (due : model.events.IsDue draws now i) : (model.events.after draws now i).c = now.c := by
  rcases after_cases due with ⟨_, after_eq⟩ | ⟨_, _, _, after_eq⟩ <;> rw [after_eq]
  exacts [jump_c _ _ _, model.chance_c _ _ _ _]

/-- **What one cell does not carry on its own**: all of the quantities but the levels of the species
and the counts, which `Lineage` follows along the lines of cells. -/
def _root_.MicroSimulator.Document.Quantity.IsShared {names : Vocabulary} :
    names.Quantity → Prop
  | .species _ | .count _ => False
  | _ => True

/-- **None of these numbers rises at an event on a condition.** -/
theorem quantities_jump_le {now : model.Posture} {r₀ : ℝ} (orderly : now.IsOrderly r₀)
    (i : now.alive) (u : ℕ → unitInterval) {v : model.names.Quantity} (shared : v.IsShared) :
    quantities (model.jump now i u) reach v ≤ quantities now.toState reach v := by
  cases v with
  | signal k =>
    exact (congrArg (fun c => model.device.above (model.highest k) (c k)) (jump_c now i u)).le
  | species | count => exact shared.elim
  | length =>
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun j => ?_
    have each (i : now.alive) : (now.cell i).rest.L ≤ ‖fun i => (now.cell i).rest.L‖ :=
      (le_abs_self _).trans (norm_le_pi_norm (fun i => (now.cell i).rest.L) i)
    refine (abs_of_pos ((model.jump now i u).cell j).rest.L_pos).trans_le ?_
    rcases jump_cases (orderly.pressed i) u j with ⟨_, same⟩ | ⟨_, same⟩ | ⟨_, daughter⟩
    · exact same ▸ each _
    · rw [same]
      exact each i
    · linarith [daughter.L_le, (now.cell i).rest.r_pos, each i]
  | biomass => exact jump_biomass_le orderly i u
  | colony => exact le_rfl

/-- **What the biomass `B` that is shed adds to a quantity**: to the biomass as much, and to the
reach in proportion. -/
noncomputable def reachedBy (limits : model.Limits) (B : ℝ) : model.names.Quantity → ℝ
  | .biomass => B
  | .colony => limits.reachPer * B
  | _ => 0

/-- It is not nearer. -/
theorem reachedBy_nonneg {B : ℝ} (B_nonneg : 0 ≤ B) (v : model.names.Quantity) :
    0 ≤ reachedBy limits B v := by
  cases v with
  | biomass => exact B_nonneg
  | colony => exact mul_nonneg limits.reachPer_nonneg B_nonneg
  | _ => exact le_rfl

/-- **None of these numbers rises at an event that is due**, but that a particle has a length, and
that a colony has more biomass and reaches farther with what its cells shed. -/
theorem quantities_after_le {draws : Draws model.names.Chance} {now : model.Posture} {r₀ : ℝ}
    (orderly : now.IsOrderly r₀) {i : now.alive} (due : model.events.IsDue draws now i)
    {v : model.names.Quantity} (shared : v.IsShared) :
    quantities (model.events.after draws now i)
        (reachAfter limits reach now.toState (model.events.after draws now i)) v ≤
      max (quantities now.toState reach v) (2 * |limits.thickest|) +
        reachedBy limits
          (max ((model.events.after draws now i).biomass - now.biomass) 0) v := by
  cases v with
  | species | count => exact shared.elim
  | biomass =>
    refine le_trans ?_ (add_le_add (le_max_left _ _) (le_max_left _ _))
    exact (add_sub_cancel _ _).ge
  | colony => exact add_le_add (le_max_left _ _) le_rfl
  | signal k =>
    refine le_trans ?_ (le_add_of_le_of_nonneg (le_max_left _ _) le_rfl)
    rcases after_cases due with ⟨_, after_eq⟩ | ⟨_, sort, _, after_eq⟩ <;> rw [after_eq]
    · exact quantities_jump_le (reach := reach) (v := .signal k) orderly i _ trivial
    · rcases model.chance_cases now i sort (draws.ofChance i (now.cell i) sort) with
        eq | ⟨_, _, _, _, eq⟩ <;> rw [eq] <;> exact le_rfl
  | length =>
    refine le_trans ?_ (le_add_of_le_of_nonneg le_rfl le_rfl)
    rcases after_cases due with ⟨_, after_eq⟩ | ⟨_, sort, _, after_eq⟩ <;> rw [after_eq]
    · exact (quantities_jump_le (reach := reach) (v := .length) orderly i _ trivial).trans
        (le_max_left _ _)
    have each (i : now.alive) : (now.cell i).rest.L ≤ ‖fun i => (now.cell i).rest.L‖ :=
      (le_abs_self _).trans (norm_le_pi_norm (fun i => (now.cell i).rest.L) i)
    set u := draws.ofChance i (now.cell i) sort
    have struck := model.isStruck_struck (now.cell i) sort u
    have strikes (j : now.alive) : ((now.toState.strike i
        (model.struck (now.cell i) sort u)).cell j).rest.L ≤ ‖fun i => (now.cell i).rest.L‖ := by
      rcases State.cell_strike (state := now.toState) i (model.struck (now.cell i) sort u) j with
        ⟨eq, _⟩ | eq <;> rw [eq]
      · unfold Rod.L
        rw [struck.l_eq, struck.r_eq]
        exact each i
      · exact each j
    have most_nonneg : 0 ≤ max (quantities now.toState reach .length) (2 * |limits.thickest|) :=
      (norm_nonneg _).trans (le_max_left _ _)
    refine (pi_norm_le_iff_of_nonneg most_nonneg).mpr fun j => ?_
    refine (abs_of_pos (Rod.L_pos _)).trans_le ?_
    rcases model.chance_cases now i sort u with eq | ⟨m, x, _, _, eq⟩
    · revert j
      rw [eq]
      exact fun j => (strikes j).trans (le_max_left _ _)
    · revert j
      rw [eq]
      intro j
      by_cases before : ↑j ∈ now.alive
      · rw [now.toState.cell_shed_of_mem i _ j before]
        exact (strikes ⟨j, before⟩).trans (le_max_left _ _)
      · rw [(now.toState.cell_shed_of_notMem i _ j before).1]
        refine le_trans ?_ (le_max_right _ _)
        change (model.particleRod m x).l + 2 * (model.particleRod m x).r ≤ _
        rw [model.l_particleRod, model.r_particleRod, zero_add]
        exact mul_le_mul_of_nonneg_left (limits.radius_le_thickest m) zero_le_two

end Model

end MicroSimulator
