module

public import MicroSimulator.Document.Meaning.Basic /- Strain.deals -/
public import MicroSimulator.Document.Check.Valid /- greatestDealt, rangeOf, isLineal -/

/-!
# What the cells of a line can hold

The properties of a cell are those of its parent, but for the counts that a division deals out and
those that reactions change. A cell that changes its strain keeps its properties, and the new strain
may deal out others. `Model.MayHold` says what the descendants of a colony can hold, for a colony
whose cells have the properties `first`: each property is a whole number, or differs from one of the
first by a whole number. There are finitely many such values below any size, `finite_mayHold`.

`Range.Holds` says that the properties of a cell are in the range that the check of a document
reckons with. A daughter keeps to both, `MayHold.deals` and `Range.Holds.deals`, and so does a cell
that changes its strain, `Range.Holds.becomes`, or in which a reaction happens,
`Range.Holds.propertyAfter`.

What a cell holds of a pool of properties, `Model.poolOf`, is no more after a division,
`poolOf_deals_le`, and after a reaction it is more by at most what the reaction adds to the pool,
`poolOf_propertyAfter_le`.

A cell can change its strain on conditions only so often, since these changes have no loop. It can
let go of the joint at its upper tip only once, and of all the links of a pole only once before
others bind there. `eventsLeft_changed_lt` says that each leaves fewer such events.
-/

@[expose] public section

open Set

namespace MicroSimulator

open Document

/-! ### Numbers with a bound that may be missing -/

/-- A bound of a number bounds what is below it. -/
theorem exists_of_isAtMost {a b : Option ℚ} {high : ℚ} (le : isAtMost a b) (b_eq : b = some high) :
    ∃ v, a = some v ∧ v ≤ high := by
  subst b_eq
  obtain ⟨v, v_eq, v_le⟩ := (Option.any_eq_true _ _).mp le
  exact ⟨v, v_eq, of_decide_eq_true v_le⟩

/-- A bound of a number bounds what is above it. -/
theorem exists_of_isAtLeast {a b : Option ℚ} {low : ℚ} (le : isAtLeast a b) (b_eq : b = some low) :
    ∃ v, a = some v ∧ low ≤ v := by
  subst b_eq
  obtain ⟨v, v_eq, v_le⟩ := (Option.any_eq_true _ _).mp le
  exact ⟨v, v_eq, of_decide_eq_true v_le⟩

namespace Document.Strain

variable {names : Vocabulary} {strain : Strain names} {most : Fin names.properties → Option ℚ}

/-! ### The greatest count of a group -/

/-- The greatest count of a group adds up the greatest of its kinds. -/
theorem sum_le_greatestCount {f : Fin names.properties → ℕ}
    (le : ∀ p high, most p = some high → f p ≤ ⌈high⌉₊) {group : List (Fin names.properties)}
    {high : ℕ} (greatest : greatestCount most group = some high) : (group.map f).sum ≤ high := by
  induction group generalizing high with
  | nil => simp
  | cons p rest step =>
    obtain ⟨sum, sum_eq, added⟩ := Option.bind_eq_some_iff.mp greatest
    obtain ⟨one, one_eq, rfl⟩ := Option.map_eq_some_iff.mp added
    simp only [List.map_cons, List.sum_cons]
    exact add_le_add (le p one one_eq) (step sum_eq)

/-- The greatest count of a group is above that of each of its kinds. -/
theorem le_greatestCount {group : List (Fin names.properties)} {high : ℕ}
    (greatest : greatestCount most group = some high) {p : Fin names.properties}
    (mem : p ∈ group) : ∃ one, most p = some one ∧ ⌈one⌉₊ ≤ high := by
  induction group generalizing high with
  | nil => simp at mem
  | cons q rest step =>
    obtain ⟨sum, sum_eq, added⟩ := Option.bind_eq_some_iff.mp greatest
    obtain ⟨one, one_eq, rfl⟩ := Option.map_eq_some_iff.mp added
    rcases List.mem_cons.mp mem with rfl | mem
    · exact ⟨one, one_eq, Nat.le_add_right _ _⟩
    · obtain ⟨other, other_eq, le⟩ := step sum_eq mem
      exact ⟨other, other_eq, le.trans (Nat.le_add_left _ _)⟩

/-! ### What a division deals out -/

section Nodup

variable (nodup : (strain.partitions.flatten ++ strain.shares).Nodup)
include nodup

/-- A group that is dealt out holds no kind twice. -/
theorem nodup_group {group : List (Fin names.properties)} (mem : group ∈ strain.partitions) :
    group.Nodup :=
  (List.nodup_flatten.mp (List.nodup_append.mp nodup).1).1 group mem

/-- A copy is of the one group that has its kind. -/
theorem find_group {group : List (Fin names.properties)} (mem : group ∈ strain.partitions)
    {p : Fin names.properties} (p_mem : p ∈ group) :
    strain.partitions.find? (p ∈ ·) = some group := by
  have apart := (List.nodup_flatten.mp (List.nodup_append.mp nodup).1).2
  cases found : strain.partitions.find? (p ∈ ·) with
  | none => exact absurd p_mem (by simpa using List.find?_eq_none.mp found group mem)
  | some other =>
    have other_mem := List.mem_of_find?_eq_some found
    have p_other : p ∈ other := by simpa using List.find?_some found
    have : Std.Symm (List.Disjoint (α := Fin names.properties)) :=
      ⟨fun _ _ apart => apart.symm⟩
    by_contra differ
    exact apart.forall other_mem mem (fun same => differ (same ▸ rfl)) p_other p_mem

/-- A molecule is of no group. -/
theorem find_shares {p : Fin names.properties} (mem : p ∈ strain.shares) :
    strain.partitions.find? (p ∈ ·) = none := by
  refine List.find?_eq_none.mpr fun group group_mem => ?_
  have apart := (List.nodup_append.mp nodup).2.2
  simpa using fun p_mem => apart p (List.mem_flatten.mpr ⟨group, group_mem, p_mem⟩) p mem
    rfl

variable (u : ℕ → unitInterval) (share : ℝ) (held : Fin names.properties → ℝ) (second : Bool)

/-- **A daughter has as many copies of a group** as her parent. -/
theorem sum_deals {group : List (Fin names.properties)} (mem : group ∈ strain.partitions) :
    (group.map fun p => countOf (strain.deals u share held second p)).sum =
      (group.map fun p => countOf (held p)).sum := by
  rw [← sum_copiesOf (nodup_group nodup mem) (fun q => countOf (held q))
    (dealFor u names (strain.partitions.idxOf group)) second]
  refine congrArg List.sum (List.map_congr_left fun p p_mem => ?_)
  unfold Strain.deals
  rw [find_group nodup mem p_mem]
  exact countOf_natCast _

/-- **A daughter has no more molecules of a kind** than her parent. -/
theorem countOf_deals_le {p : Fin names.properties} (mem : p ∈ strain.shares) :
    countOf (strain.deals u share held second p) ≤ countOf (held p) := by
  unfold Strain.deals
  rw [find_shares nodup mem]
  simp only [ite_eq_left mem, countOf_natCast]
  split_ifs
  · exact Nat.sub_le _ _
  · exact taken_le _ _ _

omit nodup in
/-- What is dealt out is a whole number, and any other property is that of the parent. -/
theorem deals_cases (p : Fin names.properties) :
    ((∃ group ∈ strain.partitions, p ∈ group) ∨ p ∈ strain.shares) ∧
        (∃ n : ℕ, strain.deals u share held second p = n) ∨
      strain.deals u share held second p = held p := by
  unfold Strain.deals
  split
  · next group found =>
    exact .inl ⟨.inl ⟨group, List.mem_of_find?_eq_some found, by
      simpa using List.find?_some found⟩, _, rfl⟩
  · by_cases shared : p ∈ strain.shares
    · simp only [ite_eq_left shared]
      exact .inl ⟨.inr shared, _, rfl⟩
    · exact .inr (ite_eq_right shared)

end Nodup

end Document.Strain

/-! ### The range of a strain -/

section Range

variable {names : Vocabulary} {strain : Strain names} {range : Range names}
  {held : Fin names.properties → ℝ}

/-- **The cells of the one range are in the other**, one fact for each bound. -/
structure Document.Range.IsWithin (range other : Range names) : Prop where
  /-- no cell is thinner than the other says -/
  leastRadius : other.leastRadius ≤ range.leastRadius
  /-- no cell is thicker -/
  greatestRadius : range.greatestRadius ≤ other.greatestRadius
  /-- no cell has less of a property -/
  leastProperty : ∀ p, isAtLeast (range.leastProperty p) (other.leastProperty p)
  /-- no cell brings more of a property -/
  most : ∀ p, isAtMost (range.most p) (other.most p)
  /-- the drawn lengths have bounds where the other says so -/
  holdsLength : other.holdsLength → range.holdsLength

/-- The check of two ranges finds this. -/
theorem Document.Range.IsWithin.of_within {range other : Range names}
    (within : range.within other) : range.IsWithin other := by
  simp only [Range.within, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true,
    Bool.not_eq_true'] at within
  exact ⟨within.1.1.1.1, within.1.1.1.2, within.1.1.2, within.1.2,
    fun holds => within.2.resolve_left (by simp [holds])⟩

/-- **The properties of a cell are in a range** that a strain has. -/
structure Document.Range.Holds (range : Range names) (strain : Strain names)
    (held : Fin names.properties → ℝ) : Prop where
  /-- no property is below it -/
  least : ∀ p, ∀ low ∈ range.leastProperty p, (low : ℝ) ≤ held p
  /-- no property is above it -/
  greatest : ∀ p, ∀ high ∈ range.greatestProperty p, held p ≤ high
  /-- the copies of a group are no more than cells bring to the strain -/
  counts : ∀ group ∈ strain.partitions, ∀ high, Strain.greatestCount range.most group = some high →
    (group.map fun p => countOf (held p)).sum ≤ high

/-- **A cell that comes to a strain is in its range** if it has no more than cells bring. -/
theorem Document.Range.Holds.of_most
    (deals : range.greatestProperty = strain.greatestDealt range.most)
    (least : ∀ p, ∀ low ∈ range.leastProperty p, (low : ℝ) ≤ held p)
    (rounded : ∀ p high, range.most p = some high → held p ≤ (⌈high⌉₊ : ℕ))
    (whole : ∀ p high, range.most p = some high → p ∉ strain.shares → held p ≤ high) :
    range.Holds strain held := by
  refine ⟨least, fun p high greatest => ?_, fun group _ high greatest =>
    Strain.sum_le_greatestCount (fun p most most_eq => countOf_le (rounded p most most_eq))
      greatest⟩
  rw [deals] at greatest
  change strain.greatestDealt range.most p = some high at greatest
  unfold Strain.greatestDealt at greatest
  split at greatest
  · next group found =>
    obtain ⟨sum, sum_eq, rfl⟩ := Option.map_eq_some_iff.mp greatest
    have p_mem : p ∈ group := by simpa using List.find?_some found
    obtain ⟨most, most_eq, most_le⟩ := Strain.le_greatestCount sum_eq p_mem
    exact (rounded p most most_eq).trans (by exact_mod_cast most_le)
  · split_ifs at greatest with shared
    · obtain ⟨most, most_eq, rfl⟩ := Option.map_eq_some_iff.mp greatest
      exact_mod_cast rounded p most most_eq
    · exact whole p high greatest shared

/-- **A daughter is in the range of her parent.** -/
theorem Document.Range.Holds.deals (holds : range.Holds strain held)
    (dealt : range.greatestProperty = strain.greatestDealt range.most)
    (nodup : (strain.partitions.flatten ++ strain.shares).Nodup) (u : ℕ → unitInterval)
    (share : ℝ) (second : Bool) : range.Holds strain (strain.deals u share held second) := by
  refine ⟨fun p low least => ?_, fun p high greatest => ?_, fun group mem high greatest =>
    (Strain.sum_deals nodup u share held second mem).trans_le
      (holds.counts group mem high greatest)⟩
  · rcases strain.deals_cases u share held second p with ⟨_, n, n_eq⟩ | same
    · rw [n_eq]
      exact (Rat.cast_nonpos.mpr (range.leastProperty_nonpos p low least)).trans n.cast_nonneg
    · exact (holds.least p low least).trans_eq same.symm
  · rcases strain.deals_cases u share held second p with
      ⟨⟨group, mem, p_mem⟩ | shared, n, n_eq⟩ | same
    · rw [dealt] at greatest
      change strain.greatestDealt range.most p = some high at greatest
      unfold Strain.greatestDealt at greatest
      rw [Strain.find_group nodup mem p_mem] at greatest
      obtain ⟨sum, sum_eq, rfl⟩ := Option.map_eq_some_iff.mp greatest
      have one : n ≤ (group.map fun p => countOf (strain.deals u share held second p)).sum :=
        List.single_le_sum (by simp) _
          (List.mem_map.mpr ⟨p, p_mem, by rw [n_eq, countOf_natCast]⟩)
      rw [n_eq]
      exact_mod_cast (one.trans_eq (Strain.sum_deals nodup u share held second mem)).trans
        (holds.counts group mem sum sum_eq)
    · have le := holds.greatest p high greatest
      rw [dealt] at greatest
      change strain.greatestDealt range.most p = some high at greatest
      unfold Strain.greatestDealt at greatest
      rw [Strain.find_shares nodup shared] at greatest
      simp only [ite_eq_left shared] at greatest
      obtain ⟨most, _, rfl⟩ := Option.map_eq_some_iff.mp greatest
      have fewer := Strain.countOf_deals_le nodup u share held second shared
      rw [n_eq, countOf_natCast] at fewer
      rw [n_eq]
      exact_mod_cast fewer.trans (countOf_le (by exact_mod_cast le))
    · exact same.trans_le (holds.greatest p high greatest)

end Range

namespace Model

variable {model : Model}

/-- What the check says of a change of strain. -/
theorem lineal_of_becomes (lineal : model.isLineal) {s other : Fin model.names.strains}
    (becomes : model.becomes s other) :
    (model.rangeOf s).IsWithin (model.rangeOf other) ∧
      (∀ p, isAtMost ((model.rangeOf s).greatestProperty p) ((model.rangeOf other).most p)) ∧
      (model.switches s other → model.changesLeft other < model.changesLeft s) ∧
      (∀ q, model.multiplies s q = model.multiplies other q) ∧
      ∀ p, model.raises s p = model.raises other p := by
  simp only [isLineal, Bool.and_eq_true, decide_eq_true_eq] at lineal
  obtain ⟨within, rest⟩ := lineal.1.1.2 s other becomes
  exact ⟨.of_within within, rest⟩

/-- **A cell that changes its strain is in the range of the new one.** -/
theorem _root_.MicroSimulator.Document.Range.Holds.becomes (lineal : model.isLineal)
    {s other : Fin model.names.strains} (becomes : model.becomes s other)
    {held : Fin model.names.properties → ℝ}
    (holds : (model.rangeOf s).Holds (model.strain s) held) :
    (model.rangeOf other).Holds (model.strain other) held := by
  obtain ⟨within, brings, _⟩ := lineal_of_becomes lineal becomes
  have le (p) (high) (most : (model.rangeOf other).most p = some high) : held p ≤ high := by
    obtain ⟨v, v_eq, v_le⟩ := exists_of_isAtMost (brings p) most
    exact (holds.greatest p v v_eq).trans (Rat.cast_le.mpr v_le)
  refine .of_most (model.greatestProperty_rangeOf other) (fun p low least => ?_)
    (fun p high most => (le p high most).trans (by exact_mod_cast Nat.le_ceil high))
    fun p high most _ => le p high most
  obtain ⟨v, v_eq, le_v⟩ := exists_of_isAtLeast (within.leastProperty p) least
  exact (Rat.cast_le.mpr le_v).trans (holds.least p v v_eq)

/-! ### Changes of strain -/

/-- A cell to which no change is due keeps its strain. -/
theorem nextOf_of_not {s : Fin model.names.strains} {due : Fin model.mostChanges → Prop}
    (none : ∀ k, ¬ due k) : model.nextOf s due = s := by
  unfold nextOf
  rw [List.find?_eq_none.mpr fun k _ => by simpa using none k]
  rfl

/-- **A cell keeps its strain or becomes one of another**, by a change that the document lists. -/
theorem nextOf_cases (s : Fin model.names.strains) (due : Fin model.mostChanges → Prop) :
    model.nextOf s due = s ∨ model.becomes s (model.nextOf s due) := by
  unfold nextOf
  rcases (List.finRange _).find? _ with _ | k
  · exact .inl rfl
  simp only [Option.elim]
  cases listed : (model.strain s).transitions[(k : ℕ)]? with
  | none => exact .inl rfl
  | some change =>
    exact .inr (List.any_eq_true.mpr ⟨change, List.mem_of_getElem? listed, by simp⟩)

/-- What a strain may become on a condition it may become. -/
theorem becomes_of_switches {s other : Fin model.names.strains}
    (switches : model.switches s other) : model.becomes s other := by
  obtain ⟨change, mem, holds⟩ := List.any_eq_true.mp switches
  exact List.any_eq_true.mpr ⟨change, mem, (Bool.and_eq_true _ _ ▸ holds).2⟩

/-- **A cell keeps its strain or becomes one of another** at a random event too. -/
theorem strainAfter_cases (s : Fin model.names.strains) (sort : model.names.Chance) :
    model.strainAfter s sort = s ∨ model.becomes s (model.strainAfter s sort) := by
  cases sort with
  | tumble | react | shed | bind | unbind => exact .inl rfl
  | meet target =>
    unfold strainAfter
    simp only
    split_ifs with meets
    · obtain ⟨change, mem, holds⟩ := List.any_eq_true.mp meets
      exact .inr (List.any_eq_true.mpr ⟨change, mem, (Bool.and_eq_true _ _ ▸ holds).2⟩)
    · exact .inl rfl

/-- A cell to which a listed change is due becomes one of another strain on a condition. -/
theorem switches_nextOf {s : Fin model.names.strains} {due : Fin model.mostChanges → Prop}
    (listed : ∀ k, due k → ((model.strain s).changeCondition k).isSome) (some : ∃ k, due k) :
    model.switches s (model.nextOf s due) := by
  classical
  unfold nextOf
  cases first : (List.finRange _).find? fun k => decide (due k) with
  | none =>
    obtain ⟨k, past⟩ := some
    exact absurd past (by simpa using List.find?_eq_none.mp first k (List.mem_finRange k))
  | some k =>
    have states := listed k (by simpa using List.find?_some first)
    unfold Strain.changeCondition at states
    cases change_eq : (model.strain s).transitions[(k : ℕ)]? with
    | none => simp [change_eq] at states
    | some change =>
      obtain ⟨target, trigger⟩ := change
      cases trigger with
      | neighbors => simp [change_eq] at states
      | condition =>
        simp only [Option.elim, change_eq]
        exact List.any_eq_true.mpr ⟨_, List.mem_of_getElem? change_eq, by simp⟩

/-- A change that is due is one that the document lists. -/
theorem listed_of_margin {now : Posture model} {i : now.alive} {k : Fin model.mostChanges}
    (due : 0 ≤ model.margin now i (.change k)) :
    ((model.strain (now.cell i).mark.strain).changeCondition k).isSome := by
  by_contra none
  have unlisted : (model.strainOf now i).changeCondition k = .none :=
    Option.not_isSome_iff_eq_none.mp none
  change 0 ≤ (model.strainOf now i).marginOf _ ((model.strainOf now i).changeCondition k) at due
  rw [unlisted] at due
  unfold Strain.marginOf at due
  norm_num at due

/-- **How many events a cell has left** that change nothing but its mark: at most this many changes
of strain on conditions, one in which it lets go of the joint at its upper tip, and one for each
pole at which it lets go of all links. -/
def eventsLeft (model : Model) (mark : Mark model.names) : ℕ :=
  2 * model.changesLeft mark.strain + mark.tips.upper.isSome.toNat +
    ∑ up, (decide (mark.links up ≠ 0)).toNat

/-- The most such events that any cell can go through. -/
def mostLeft (model : Model) : ℕ :=
  2 * ∑ s, model.changesLeft s + 1 + 2

/-- No cell has more of them left. -/
theorem eventsLeft_le (mark : Mark model.names) : model.eventsLeft mark ≤ model.mostLeft :=
  Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left _ (Finset.single_le_sum
    (f := model.changesLeft) (fun _ _ => Nat.zero_le _) (Finset.mem_univ mark.strain)))
      (Bool.toNat_le _)) (Finset.sum_le_card_nsmul _ _ 1 fun _ _ => Bool.toNat_le _)

/-- **A change of strain leaves fewer, and so does a joint or a pole that lets go.** -/
theorem eventsLeft_changed_lt (lineal : model.isLineal) {now : Posture model} {i : now.alive}
    (due : (∃ k, 0 ≤ model.margin now i (.change k)) ∨ 0 ≤ model.margin now i .joint ∨
      ∃ up, 0 ≤ model.margin now i (.detach up)) :
    model.eventsLeft (model.changed now i).mark < model.eventsLeft (now.cell i).mark := by
  have fewer (changes : ∃ k, 0 ≤ model.margin now i (.change k)) :
      model.changesLeft (model.changed now i).mark.strain <
        model.changesLeft (now.cell i).mark.strain :=
    have switches := switches_nextOf (fun _ => listed_of_margin) changes
    (lineal_of_becomes lineal (becomes_of_switches switches)).2.2.1 switches
  have changes_le : model.changesLeft (model.changed now i).mark.strain ≤
      model.changesLeft (now.cell i).mark.strain := by
    by_cases changes : ∃ k, 0 ≤ model.margin now i (.change k)
    · exact (fewer changes).le
    · exact (congrArg _ (nextOf_of_not fun k past => changes ⟨k, past⟩)).le
  have joints_le : (¬ ∃ k, 0 ≤ model.margin now i (.change k)) →
      (model.changed now i).mark.tips.upper.isSome.toNat ≤
        (now.cell i).mark.tips.upper.isSome.toNat := fun none => by
    have same : (model.changed now i).mark.strain = (now.cell i).mark.strain :=
      nextOf_of_not fun k past => none ⟨k, past⟩
    unfold changed changedMark at same ⊢
    simp only at same ⊢
    simp only [tipsIn, same, true_or, ite_true]
    split_ifs
    exacts [Nat.zero_le _, le_rfl]
  have link_le (up : Bool) : (decide ((model.changed now i).mark.links up ≠ 0)).toNat ≤
      (decide ((now.cell i).mark.links up ≠ 0)).toNat := by
    simp only [changed, changedMark]
    split_ifs
    exacts [Nat.zero_le _, le_rfl]
  have links_le := Finset.sum_le_sum fun up (_ : up ∈ Finset.univ) => link_le up
  unfold eventsLeft
  by_cases changes : ∃ k, 0 ≤ model.margin now i (.change k)
  · have := fewer changes
    have := Bool.toNat_le (model.changed now i).mark.tips.upper.isSome
    omega
  have joints := joints_le changes
  rcases due.resolve_left changes with past | ⟨up, past⟩
  · have held : (now.cell i).mark.tips.upper.isSome :=
      Contacts.upper_isSome_of_past (contacts := model.contacts)
        (who := fun j : now.alive => (now.cell j).mark.who) (x := fun j => (now.rod j).place) past
    have free : (model.changed now i).mark.tips.upper = none := by
      simp only [changed, changedMark, tipsIn, ite_eq_left past]
      split_ifs <;> rfl
    rw [free, held]
    simp only [Option.isSome_none, Bool.toNat_false, Bool.toNat_true]
    omega
  · have held : (now.cell i).mark.links up ≠ 0 := fun none => by
      have margin : model.margin now i (.detach up) = -1 := ite_eq_left none
      linarith
    have free : (model.changed now i).mark.links up = 0 := ite_eq_left past
    have less := Finset.sum_lt_sum (fun up (_ : up ∈ Finset.univ) => link_le up)
      ⟨up, Finset.mem_univ up, by simp [free, held]⟩
    omega

/-- What a cell keeps as it changes its strain, it keeps where it does not. -/
theorem changed_cases (now : Posture model) (i : now.alive) :
    (model.changed now i).mark.strain = (now.cell i).mark.strain ∨
      model.becomes (now.cell i).mark.strain (model.changed now i).mark.strain :=
  nextOf_cases _ _

/-! ### Reactions -/

/-- **A random event changes a property** only where a reaction of the strain changes it, by a whole
number, and leaves it not negative then. -/
theorem propertyAfter_cases (mark : Mark model.names) (sort : model.names.Chance)
    (p : Fin model.names.properties) :
    model.propertyAfter mark sort p = mark.property p ∨
      (model.strain mark.strain).counts p ∧ 0 ≤ model.propertyAfter mark sort p ∧
        ∃ z : ℤ, model.propertyAfter mark sort p = mark.property p + z := by
  cases sort with
  | tumble | meet | shed | bind | unbind => exact .inl rfl
  | react s j =>
    cases stated : (model.strain s).reactions j with
    | none => exact .inl (by simp [propertyAfter, stated])
    | some reaction =>
      simp only [propertyAfter, stated, Option.elim_some]
      split_ifs with allowed
      · obtain ⟨rfl, allowed⟩ := allowed
        by_cases same : reaction.changes p = 0
        · exact .inl (by simp [Reaction.after, same])
        · exact .inr ⟨decide_eq_true ⟨j, by simp [stated, same]⟩, allowed p same, _, rfl⟩
      · exact .inl rfl

/-- What a random event leaves of the properties depends on the strain and on what they were. -/
theorem propertyAfter_congr {mark mark' : Mark model.names} (strain : mark.strain = mark'.strain)
    (property : mark.property = mark'.property) (sort : model.names.Chance) :
    model.propertyAfter mark sort = model.propertyAfter mark' sort := by
  obtain ⟨_, _, _, _⟩ := mark
  obtain ⟨_, _, _, _⟩ := mark'
  simp only at strain property
  subst strain property
  rfl

/-- A property that a reaction changes has no greatest value in the check. -/
theorem greatestProperty_eq_none (pooled : model.isPooled) {s : Fin model.names.strains}
    {p : Fin model.names.properties} (counts : (model.strain s).counts p) :
    (model.rangeOf s).greatestProperty p = none := by
  simp only [isPooled, Bool.and_eq_true, decide_eq_true_eq] at pooled
  exact pooled.2 s p counts

/-- **A cell in which a random event happens** stays in the range of its strain. -/
theorem _root_.MicroSimulator.Document.Range.Holds.propertyAfter (pooled : model.isPooled)
    {mark : Mark model.names}
    (nodup : ((model.strain mark.strain).partitions.flatten ++
      (model.strain mark.strain).shares).Nodup)
    (holds : (model.rangeOf mark.strain).Holds (model.strain mark.strain) mark.property)
    (sort : model.names.Chance) :
    (model.rangeOf mark.strain).Holds (model.strain mark.strain)
      (model.propertyAfter mark sort) := by
  refine ⟨fun p low least => ?_, fun p high greatest => ?_, fun group mem high greatest => ?_⟩
  · rcases model.propertyAfter_cases mark sort p with same | ⟨_, nonneg, _⟩
    · exact (holds.least p low least).trans_eq same.symm
    · exact (Rat.cast_nonpos.mpr (Range.leastProperty_nonpos _ p low least)).trans nonneg
  · rcases model.propertyAfter_cases mark sort p with same | ⟨counts, _⟩
    · exact same.trans_le (holds.greatest p high greatest)
    · rw [greatestProperty_eq_none pooled counts] at greatest
      simp at greatest
  · refine (congrArg List.sum (List.map_congr_left fun p p_mem => ?_)).trans_le
      (holds.counts group mem high greatest)
    rcases model.propertyAfter_cases mark sort p with same | ⟨counts, _⟩
    · rw [same]
    · have none := greatestProperty_eq_none pooled counts
      rw [model.greatestProperty_rangeOf] at none
      unfold Strain.greatestDealt at none
      rw [Strain.find_group nodup mem p_mem] at none
      simp [greatest] at none

/-! ### Pools -/

/-- **How much of a pool a cell holds**, each property at its size rounded up. -/
noncomputable def poolOf (model : Model) (p : Fin model.names.properties)
    (held : Fin model.names.properties → ℝ) : ℕ :=
  ∑ q ∈ model.pool p, ⌈|held q|⌉₊

/-- A property is no larger than what the cell holds of its pool. -/
theorem abs_le_poolOf (pooled : model.isPooled) (p : Fin model.names.properties)
    (held : Fin model.names.properties → ℝ) : |held p| ≤ model.poolOf p held := by
  simp only [isPooled, Bool.and_eq_true, decide_eq_true_eq] at pooled
  exact (Nat.le_ceil _).trans (Nat.cast_le.mpr (Finset.single_le_sum
    (f := fun q => ⌈|held q|⌉₊) (fun _ _ => Nat.zero_le _) (pooled.1 p).1))

/-- A count is no more than a size rounded up. -/
private theorem countOf_le_size (a : ℝ) : countOf a ≤ ⌈|a|⌉₊ :=
  countOf_le ((le_abs_self a).trans (Nat.le_ceil _))

/-- **A daughter holds no more of a pool** than her parent. -/
theorem poolOf_deals_le (pooled : model.isPooled) {s : Fin model.names.strains}
    (nodup : ((model.strain s).partitions.flatten ++ (model.strain s).shares).Nodup)
    (p : Fin model.names.properties) (u : ℕ → unitInterval) (share : ℝ)
    (held : Fin model.names.properties → ℝ) (second : Bool) :
    model.poolOf p ((model.strain s).deals u share held second) ≤ model.poolOf p held := by
  classical
  simp only [isPooled, Bool.and_eq_true, decide_eq_true_eq] at pooled
  have whole := (pooled.1 p).2 s
  set strain := model.strain s
  -- the groups that the pool holds
  let groups := strain.partitions.filter fun group => ∀ q ∈ group, q ∈ model.pool p
  have mem_groups {group} : group ∈ groups ↔
      group ∈ strain.partitions ∧ ∀ q ∈ group, q ∈ model.pool p := by simp [groups]
  have copies : groups.flatten.Nodup :=
    ((List.nodup_append.mp nodup).1).sublist (List.Sublist.flatten List.filter_sublist)
  have inside : groups.flatten.toFinset ⊆ model.pool p := fun q q_mem => by
    obtain ⟨group, group_mem, here⟩ := List.mem_flatten.mp (List.mem_toFinset.mp q_mem)
    exact (mem_groups.mp group_mem).2 q here
  unfold poolOf
  rw [← Finset.sum_sdiff inside, ← Finset.sum_sdiff inside (f := fun q => ⌈|held q|⌉₊)]
  refine add_le_add (Finset.sum_le_sum fun q q_mem => ?_) ?_
  · rcases strain.deals_cases u share held second q with
      ⟨⟨group, mem, here⟩ | shared, n, n_eq⟩ | same
    · obtain ⟨q_pool, q_out⟩ := Finset.mem_sdiff.mp q_mem
      refine absurd (List.mem_toFinset.mpr (List.mem_flatten.mpr
        ⟨group, mem_groups.mpr ⟨mem, ?_⟩, here⟩)) q_out
      exact (whole group mem).resolve_right fun out => out q here q_pool
    · have fewer := Strain.countOf_deals_le nodup u share held second shared
      rw [n_eq, countOf_natCast] at fewer
      rw [n_eq, Nat.abs_cast, Nat.ceil_natCast]
      exact fewer.trans (countOf_le_size _)
    · rw [same]
  · rw [List.sum_toFinset _ copies, List.sum_toFinset _ copies, List.map_flatten,
      List.map_flatten, List.sum_flatten, List.sum_flatten, List.map_map, List.map_map]
    refine List.sum_le_sum fun group group_mem => ?_
    have mem := (mem_groups.mp group_mem).1
    calc (group.map fun q => ⌈|strain.deals u share held second q|⌉₊).sum
        = (group.map fun q => countOf (strain.deals u share held second q)).sum := by
          refine congrArg List.sum (List.map_congr_left fun q q_mem => ?_)
          unfold Strain.deals
          rw [Strain.find_group nodup mem q_mem]
          simp only [Nat.abs_cast, Nat.ceil_natCast, countOf_natCast]
      _ = (group.map fun q => countOf (held q)).sum :=
          Strain.sum_deals nodup u share held second mem
      _ ≤ _ := List.sum_le_sum fun q _ => countOf_le_size _

/-- **What a sort of event adds to a pool** at most. -/
def gainOf (model : Model) (p : Fin model.names.properties) : model.names.Chance → ℕ
  | .tumble | .meet _ | .shed _ | .bind _ | .unbind _ => 0
  | .react s j => ((model.strain s).reactions j).elim 0 fun reaction =>
    (model.gain p reaction).toNat

/-- **After a random event a cell holds at most so much more of a pool.** -/
theorem poolOf_propertyAfter_le (p : Fin model.names.properties) (mark : Mark model.names)
    (sort : model.names.Chance) :
    model.poolOf p (model.propertyAfter mark sort) ≤
      model.poolOf p mark.property + model.gainOf p sort := by
  cases sort with
  | tumble | meet | shed | bind | unbind => exact le_rfl
  | react s j =>
    cases stated : (model.strain s).reactions j with
    | none => simp [propertyAfter, gainOf, stated]
    | some reaction =>
      simp only [propertyAfter, gainOf, stated, Option.elim_some]
      split_ifs with allowed
      · have each (q) : ((⌈|reaction.after mark.property q|⌉₊ : ℕ) : ℤ) ≤
            (⌈|mark.property q|⌉₊ : ℕ) + reaction.changes q := by
          by_cases same : reaction.changes q = 0
          · simp [Reaction.after, same]
          rw [abs_of_nonneg (allowed.2 q same), Int.natCast_ceil_eq_ceil (allowed.2 q same),
            Int.natCast_ceil_eq_ceil (abs_nonneg _)]
          unfold Reaction.after
          rw [Int.ceil_add_intCast]
          exact add_le_add (Int.ceil_mono (le_abs_self _)) le_rfl
        have sum := Finset.sum_le_sum fun q (_ : q ∈ model.pool p) => each q
        rw [Finset.sum_add_distrib] at sum
        have more := Int.self_le_toNat (model.gain p reaction)
        unfold gain at more ⊢
        unfold poolOf
        zify
        linarith
      · exact Nat.le_add_right _ _

/-- **Where no reaction adds to a pool** a random event leaves a cell no more of it. -/
theorem poolOf_propertyAfter_le_of_not_raises (lineal : model.isLineal)
    (p : Fin model.names.properties) (mark : Mark model.names)
    (never : ¬ model.raises mark.strain p) (sort : model.names.Chance) :
    model.poolOf p (model.propertyAfter mark sort) ≤ model.poolOf p mark.property := by
  replace never : ¬ model.raisesNow mark.strain p := fun now => by
    simp only [isLineal, Bool.and_eq_true, decide_eq_true_eq] at lineal
    exact never (lineal.2 _ p now)
  cases sort with
  | tumble | meet | shed | bind | unbind => exact le_rfl
  | react s j =>
    by_cases own : mark.strain = s
    · refine (model.poolOf_propertyAfter_le p mark (.react s j)).trans_eq ?_
      have none : model.gainOf p (.react s j) = 0 := by
        cases stated : (model.strain s).reactions j with
        | none => simp [gainOf, stated]
        | some reaction =>
          simp only [gainOf, stated, Option.elim_some]
          exact Int.toNat_eq_zero.mpr (not_lt.mp fun adds =>
            never (decide_eq_true ⟨j, by simp [own, stated, adds]⟩))
      rw [none, add_zero]
    · refine (congrArg (model.poolOf p) ?_).le
      cases stated : (model.strain s).reactions j with
      | none => simp [propertyAfter, stated]
      | some reaction => simp [propertyAfter, stated, own]

/-! ### Finitely many properties below any size -/

/-- **What a cell may hold** whose line began in a colony with the properties `first`: of each
property a whole number, or what differs from one of the first cells by a whole number. -/
def MayHold {ι : Type*} (first : ι → Fin model.names.properties → ℝ)
    (held : Fin model.names.properties → ℝ) : Prop :=
  ∀ p, ∃ z : ℤ, held p = z ∨ ∃ i, held p = first i p + z

variable {ι : Type*} {first : ι → Fin model.names.properties → ℝ}

/-- A first cell may hold what it holds. -/
theorem mayHold_first (i : ι) : MayHold (model := model) first (first i) :=
  fun _ => ⟨0, .inr ⟨i, by simp⟩⟩

/-- **A daughter holds what a cell may** whose line began in the colony. -/
theorem MayHold.deals {held : Fin model.names.properties → ℝ}
    (may : MayHold (model := model) first held) (strain : Strain model.names)
    (u : ℕ → unitInterval) (share : ℝ) (second : Bool) :
    MayHold (model := model) first (strain.deals u share held second) := by
  intro p
  rcases strain.deals_cases u share held second p with ⟨_, n, whole⟩ | same
  · exact ⟨n, .inl (by simpa using whole)⟩
  · exact same ▸ may p

/-- **A cell in which a random event happens** holds what a cell may. -/
theorem MayHold.propertyAfter {mark : Mark model.names}
    (may : MayHold (model := model) first mark.property) (sort : model.names.Chance) :
    MayHold (model := model) first (model.propertyAfter mark sort) := by
  intro p
  rcases model.propertyAfter_cases mark sort p with same | ⟨_, _, z, eq⟩
  · exact same ▸ may p
  · obtain ⟨n, whole | ⟨i, differs⟩⟩ := may p
    · exact ⟨n + z, .inl (by rw [eq, whole]; push_cast; ring)⟩
    · exact ⟨n + z, .inr ⟨i, by rw [eq, differs]; push_cast; ring⟩⟩

/-- **The cells whose lines began in a colony hold finitely many values** of a property that are
no larger than a number. -/
theorem finite_mayHold [Finite ι] (first : ι → Fin model.names.properties → ℝ)
    (p : Fin model.names.properties) (K : ℝ) :
    {a | ∃ held, MayHold (model := model) first held ∧ |held p| ≤ K ∧ held p = a}.Finite := by
  -- whole numbers that lie close enough to a number
  have near (b : ℝ) : (range fun z : Icc ⌈-K - b⌉ ⌊K - b⌋ => b + (z : ℤ)).Finite :=
    finite_range _
  refine ((near 0).union (finite_iUnion fun i => near (first i p))).subset ?_
  rintro _ ⟨held, may, small, rfl⟩
  obtain ⟨low, high⟩ := abs_le.mp small
  obtain ⟨z, whole | ⟨i, differs⟩⟩ := may p
  · refine .inl ⟨⟨z, Int.ceil_le.mpr (by linarith), Int.le_floor.mpr (by linarith)⟩, ?_⟩
    simp [whole]
  · refine .inr (mem_iUnion.mpr ⟨i, ⟨z, Int.ceil_le.mpr (by linarith),
      Int.le_floor.mpr (by linarith)⟩, differs.symm⟩)

end Model

end MicroSimulator
