module

public import MicroSimulator.Document.Meaning /- Strain.deals -/
public import MicroSimulator.Document.Valid /- greatestDealt, rangeOf, isLineal -/

/-!
# What the cells of a line can hold

The properties of a cell are those of its parent, but for the counts that a division deals out. A
cell that changes its strain keeps its properties, and the new strain may deal out others. So the
properties that the descendants of a colony can have are few, although its divisions draw many
numbers. `Model.MayHold` says which they are, for a colony whose cells have the properties `first`:
each is one of those, or a whole number, and the counts of a cell come to no more in all than those
of the first cells. There are finitely many, `finite_mayHold`.

`Range.Holds` says that the properties of a cell are in the range that the check of a document
reckons with. A daughter keeps to both, `MayHold.deals` and `Range.Holds.deals`, and so does a cell
that changes its strain, `Range.Holds.becomes`.

A cell can change its strain only so often, since the changes have no loop. `changesLeft_nextOf_lt`
says that each leaves fewer.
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

/-- **A division makes no counts**: those of a daughter come to no more in all than her parent's. -/
theorem sum_countOf_deals_le :
    ∑ p, countOf (strain.deals u share held second p) ≤ ∑ p, countOf (held p) := by
  classical
  have copies := (List.nodup_append.mp nodup).1
  rw [← Finset.sum_add_sum_compl strain.partitions.flatten.toFinset,
    ← Finset.sum_add_sum_compl strain.partitions.flatten.toFinset (fun p => countOf (held p))]
  refine add_le_add (le_of_eq ?_) (Finset.sum_le_sum fun p p_mem => ?_)
  · rw [List.sum_toFinset _ copies, List.sum_toFinset _ copies, List.map_flatten,
      List.map_flatten, List.sum_flatten, List.sum_flatten, List.map_map, List.map_map]
    exact congrArg List.sum (List.map_congr_left fun group mem =>
      sum_deals nodup u share held second mem)
  · rcases strain.deals_cases u share held second p with ⟨⟨group, mem, here⟩ | shared, _⟩ | same
    · exact absurd (List.mem_toFinset.mpr (List.mem_flatten.mpr ⟨group, mem, here⟩))
        (Finset.mem_compl.mp p_mem)
    · exact countOf_deals_le nodup u share held second shared
    · exact (congrArg countOf same).le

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
      model.changesLeft other < model.changesLeft s ∧
      ∀ q, model.multiplies s q = model.multiplies other q := by
  simp only [isLineal, Bool.and_eq_true, decide_eq_true_eq] at lineal
  obtain ⟨within, rest⟩ := lineal.1.2 s other becomes
  exact ⟨.of_within within, rest⟩

/-- **A cell that changes its strain is in the range of the new one.** -/
theorem _root_.MicroSimulator.Document.Range.Holds.becomes (lineal : model.isLineal)
    {s other : Fin model.names.strains} (becomes : model.becomes s other)
    {held : Fin model.names.properties → ℝ}
    (holds : (model.rangeOf s).Holds (model.strain s) held) :
    (model.rangeOf other).Holds (model.strain other) held := by
  obtain ⟨within, brings, _, _⟩ := lineal_of_becomes lineal becomes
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

/-- A cell to which a listed change is due becomes one of another strain. -/
theorem becomes_nextOf {s : Fin model.names.strains} {due : Fin model.mostChanges → Prop}
    (listed : ∀ k, due k → ((model.strain s).transitions[(k : ℕ)]?).isSome) (some : ∃ k, due k) :
    model.becomes s (model.nextOf s due) := by
  classical
  unfold nextOf
  cases first : (List.finRange _).find? fun k => decide (due k) with
  | none =>
    obtain ⟨k, past⟩ := some
    exact absurd past (by simpa using List.find?_eq_none.mp first k (List.mem_finRange k))
  | some k =>
    obtain ⟨change, change_eq⟩ := Option.isSome_iff_exists.mp
      (listed k (by simpa using List.find?_some first))
    simp only [Option.elim, change_eq]
    exact List.any_eq_true.mpr ⟨change, List.mem_of_getElem? change_eq, by simp⟩

/-- A change that is due is one that the document lists. -/
theorem listed_of_margin {now : Posture model} {i : now.alive} {k : Fin model.mostChanges}
    (due : 0 ≤ model.margin now i (.change k)) :
    ((model.strain (now.cell i).mark.strain).transitions[(k : ℕ)]?).isSome := by
  by_contra none
  have unlisted : (model.strainOf now i).changeCondition k = .none := by
    unfold Strain.changeCondition strainOf
    rw [Option.not_isSome_iff_eq_none.mp none]
    rfl
  change 0 ≤ (model.strainOf now i).marginOf _ ((model.strainOf now i).changeCondition k) at due
  rw [unlisted] at due
  unfold Strain.marginOf at due
  norm_num at due

/-- The most changes of strain that any cell can go through. -/
def mostLeft (model : Model) : ℕ :=
  ∑ s, model.changesLeft s

/-- No strain has more changes left. -/
theorem changesLeft_le (s : Fin model.names.strains) : model.changesLeft s ≤ model.mostLeft :=
  Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ s)

/-- **A change leaves fewer changes.** -/
theorem changesLeft_nextOf_lt (lineal : model.isLineal) {now : Posture model} {i : now.alive}
    (due : ∃ k, 0 ≤ model.margin now i (.change k)) :
    model.changesLeft (model.changed now i).mark.strain <
      model.changesLeft (now.cell i).mark.strain :=
  (lineal_of_becomes lineal (becomes_nextOf (fun _ => listed_of_margin) due)).2.2.1

/-- What a cell keeps as it changes its strain, it keeps where it does not. -/
theorem changed_cases (now : Posture model) (i : now.alive) :
    (model.changed now i).mark.strain = (now.cell i).mark.strain ∨
      model.becomes (now.cell i).mark.strain (model.changed now i).mark.strain :=
  nextOf_cases _ _

/-! ### Finitely many properties -/

/-- **What a cell may hold** whose line began in a colony with the properties `first`. -/
structure MayHold {ι : Type*} [Fintype ι] (first : ι → Fin model.names.properties → ℝ)
    (held : Fin model.names.properties → ℝ) : Prop where
  /-- a property is one of the first cells, or a whole number -/
  same : ∀ p, (∃ i, held p = first i p) ∨ ∃ n : ℕ, held p = n
  /-- the counts are no more in all than those of the first cells -/
  total : ∑ p, countOf (held p) ≤ ∑ i, ∑ p, countOf (first i p)

variable {ι : Type*} [Fintype ι] {first : ι → Fin model.names.properties → ℝ}

/-- A first cell may hold what it holds. -/
theorem mayHold_first (i : ι) : MayHold (model := model) first (first i) :=
  ⟨fun _ => .inl ⟨i, rfl⟩, Finset.single_le_sum (f := fun i => ∑ p, countOf (first i p))
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)⟩

/-- **A daughter holds what a cell may** whose line began in the colony. -/
theorem MayHold.deals {held : Fin model.names.properties → ℝ}
    (may : MayHold (model := model) first held) {strain : Strain model.names}
    (nodup : (strain.partitions.flatten ++ strain.shares).Nodup) (u : ℕ → unitInterval)
    (share : ℝ) (second : Bool) :
    MayHold (model := model) first (strain.deals u share held second) := by
  refine ⟨fun p => ?_, (Strain.sum_countOf_deals_le nodup u share held second).trans may.total⟩
  rcases strain.deals_cases u share held second p with ⟨_, whole⟩ | same
  · exact .inr whole
  · exact same ▸ may.same p

/-- **The cells whose lines began in a colony hold finitely many things.** -/
theorem finite_mayHold (first : ι → Fin model.names.properties → ℝ) :
    {held | MayHold (model := model) first held}.Finite := by
  refine (Set.Finite.pi' fun p => (finite_range fun i => first i p).union
    ((finite_Iic (∑ i, ∑ p, countOf (first i p))).image ((↑) : ℕ → ℝ))).subset
      fun held may p => ?_
  rcases may.same p with ⟨i, same⟩ | ⟨n, n_eq⟩
  · exact .inl ⟨i, same.symm⟩
  · refine .inr ⟨n, ?_, n_eq.symm⟩
    have one := Finset.single_le_sum (f := fun p => countOf (held p)) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ p)
    rw [n_eq, countOf_natCast] at one
    exact one.trans may.total

end Model

end MicroSimulator
