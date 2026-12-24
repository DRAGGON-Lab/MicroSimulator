module

public import MicroSimulator.Document.Meaning /- Strain.deals -/
public import MicroSimulator.Document.Valid /- greatestProperty, isSound -/

/-!
# The counts of a cell and its descendants

The properties of a cell are those of its parent, but for the counts that a division deals out. So
the properties that the descendants of a cell can have are few, although its divisions draw many
numbers. `Strain.MayHold` says which they are: a count is a whole number, molecules are no more than
the cell had, and copies are no more in all than it had of their group.

A daughter keeps to this, `MayHold.deals`. There are finitely many such properties,
`finite_mayHold`, and all are within the range that the check of a document reckons with,
`MayHold.least_le` and `MayHold.le_greatest`.
-/

@[expose] public section

open Set

namespace MicroSimulator.Document.Strain

variable {names : Vocabulary} (strain : Strain names)

/-- **What a cell may hold** that descends from one with the properties `first`. -/
structure MayHold (first held : Fin names.properties → ℝ) : Prop where
  /-- a property is that of the first cell, or a count that is dealt out -/
  same : ∀ p, held p = first p ∨
    ((∃ group ∈ strain.partitions, p ∈ group) ∨ p ∈ strain.shares) ∧ ∃ n : ℕ, held p = n
  /-- there are no more copies of a group -/
  copies : ∀ group ∈ strain.partitions,
    (group.map fun p => countOf (held p)).sum ≤ (group.map fun p => countOf (first p)).sum
  /-- there are no more molecules of a kind -/
  molecules : ∀ p ∈ strain.shares, countOf (held p) ≤ countOf (first p)

variable {strain} {first held : Fin names.properties → ℝ}

/-- A cell may hold what it holds. -/
theorem MayHold.refl : strain.MayHold first first :=
  ⟨fun _ => .inl rfl, fun _ _ => le_rfl, fun _ _ => le_rfl⟩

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

/-- **A daughter holds what a descendant may.** -/
theorem MayHold.deals (may : strain.MayHold first held) (u : ℕ → unitInterval) (share : ℝ)
    (second : Bool) : strain.MayHold first (strain.deals u share held second) := by
  refine ⟨fun p => ?_, fun group mem => ?_, fun p mem => ?_⟩
  · unfold Strain.deals
    split
    · next group found =>
      exact .inr ⟨.inl ⟨group, List.mem_of_find?_eq_some found, by
        simpa using List.find?_some found⟩, _, rfl⟩
    · by_cases shared : p ∈ strain.shares
      · simp only [ite_eq_left shared]
        exact .inr ⟨.inr shared, _, rfl⟩
      · simp only [ite_eq_right shared]
        exact may.same p
  · refine le_trans (le_of_eq ?_) (may.copies group mem)
    rw [← sum_copiesOf (nodup_group nodup mem) (fun q => countOf (held q))
      (dealFor u names (strain.partitions.idxOf group)) second]
    refine congrArg List.sum (List.map_congr_left fun p p_mem => ?_)
    unfold Strain.deals
    rw [find_group nodup mem p_mem]
    exact countOf_natCast _
  · refine le_trans ?_ (may.molecules p mem)
    unfold Strain.deals
    rw [find_shares nodup mem]
    simp only [ite_eq_left mem, countOf_natCast]
    split_ifs
    · exact Nat.sub_le _ _
    · exact taken_le _ _ _

/-- What a descendant holds is not above the greatest of the strain, if what the first cell held is
not. -/
theorem MayHold.le_greatest (may : strain.MayHold first held)
    (counts : ∀ group ∈ strain.partitions, ∀ high, strain.greatestCount group = some high →
      (group.map fun p => countOf (first p)).sum ≤ high)
    {p : Fin names.properties} {high : ℚ} (greatest : strain.greatestProperty p = some high)
    (le : first p ≤ high) : held p ≤ high := by
  rcases may.same p with same | ⟨⟨group, mem, p_mem⟩ | shared, n, n_eq⟩
  · exact same.trans_le le
  · unfold greatestProperty at greatest
    rw [find_group nodup mem p_mem] at greatest
    obtain ⟨most, most_eq, rfl⟩ := Option.map_eq_some_iff.mp greatest
    have one : n ≤ (group.map fun p => countOf (held p)).sum :=
      (List.single_le_sum (by simp) _ (List.mem_map.mpr ⟨p, p_mem, by rw [n_eq, countOf_natCast]⟩))
    rw [n_eq]
    exact_mod_cast (one.trans (may.copies group mem)).trans (counts group mem most most_eq)
  · unfold greatestProperty at greatest
    rw [find_shares nodup shared] at greatest
    simp only [ite_eq_left shared] at greatest
    obtain ⟨most, _, rfl⟩ := Option.map_eq_some_iff.mp greatest
    have fewer := may.molecules p shared
    rw [n_eq, countOf_natCast] at fewer
    rw [n_eq]
    exact_mod_cast fewer.trans (countOf_le (by exact_mod_cast le))

end Nodup

/-- A list of numbers that are not above zero has a least that is not. -/
private theorem foldl_least_nonpos (list : List (Option ℚ)) {a : Option ℚ} {low : ℚ}
    (nonpos : ∀ v, a = some v → v ≤ 0)
    (least : list.foldl (fun a b => a.bind fun a => b.map (min a)) a = some low) : low ≤ 0 := by
  induction list generalizing a with
  | nil => exact nonpos low least
  | cons c list step =>
    refine step (fun v v_eq => ?_) least
    rcases a with _ | a
    · simp at v_eq
    rcases c with _ | c
    · simp at v_eq
    have eq : min a c = v := Option.some.inj v_eq
    exact (eq.symm.trans_le (min_le_left _ _)).trans (nonpos a rfl)

/-- The least of a property is not above zero. -/
theorem leastProperty_nonpos {p : Fin names.properties} {low : ℚ}
    (least : strain.leastProperty p = some low) : low ≤ 0 :=
  foldl_least_nonpos _ (by simp) least

/-- What a descendant holds is not below the least of the strain, if what the first cell held is
not. -/
theorem MayHold.least_le (may : strain.MayHold first held) {p : Fin names.properties} {low : ℚ}
    (least : strain.leastProperty p = some low) (le : low ≤ first p) : low ≤ held p := by
  rcases may.same p with same | ⟨_, n, n_eq⟩
  · exact le.trans_eq same.symm
  · rw [n_eq]
    exact (Rat.cast_nonpos.mpr (leastProperty_nonpos least)).trans n.cast_nonneg

/-- The greatest count of a group adds up the greatest of its kinds. -/
theorem sum_le_greatestCount {f : Fin names.properties → ℕ}
    (le : ∀ p most, strain.greatestFounder p = some most → f p ≤ ⌈most⌉₊)
    {group : List (Fin names.properties)} {high : ℕ}
    (greatest : strain.greatestCount group = some high) : (group.map f).sum ≤ high := by
  induction group generalizing high with
  | nil => simp
  | cons p rest step =>
    obtain ⟨sum, sum_eq, added⟩ := Option.bind_eq_some_iff.mp greatest
    obtain ⟨most, most_eq, rfl⟩ := Option.map_eq_some_iff.mp added
    simp only [List.map_cons, List.sum_cons]
    exact add_le_add (le p most most_eq) (step sum_eq)

/-- The greatest count of a group is above that of each of its kinds. -/
theorem le_greatestCount {group : List (Fin names.properties)} {high : ℕ}
    (greatest : strain.greatestCount group = some high) {p : Fin names.properties}
    (mem : p ∈ group) : ∃ most, strain.greatestFounder p = some most ∧ ⌈most⌉₊ ≤ high := by
  induction group generalizing high with
  | nil => simp at mem
  | cons q rest step =>
    obtain ⟨sum, sum_eq, added⟩ := Option.bind_eq_some_iff.mp greatest
    obtain ⟨most, most_eq, rfl⟩ := Option.map_eq_some_iff.mp added
    rcases List.mem_cons.mp mem with rfl | mem
    · exact ⟨most, most_eq, Nat.le_add_right _ _⟩
    · obtain ⟨most', most_eq', le⟩ := step sum_eq mem
      exact ⟨most', most_eq', le.trans (Nat.le_add_left _ _)⟩

/-- **The descendants of a cell can hold finitely many things.** -/
theorem finite_mayHold (strain : Strain names) (first : Fin names.properties → ℝ) :
    {held | strain.MayHold first held}.Finite := by
  let most (p : Fin names.properties) : ℕ :=
    (strain.partitions.map fun group => (group.map fun q => countOf (first q)).sum).sum +
      countOf (first p)
  refine (Set.Finite.pi' fun p => ((finite_Iic (most p)).image ((↑) : ℕ → ℝ)).insert
    (first p)).subset fun held may p => ?_
  rcases may.same p with same | ⟨counted, n, n_eq⟩
  · exact .inl same
  refine .inr ⟨n, ?_, n_eq.symm⟩
  change n ≤ most p
  rcases counted with ⟨group, mem, p_mem⟩ | shared
  · have one : n ≤ (group.map fun p => countOf (held p)).sum :=
      (List.single_le_sum (by simp) _ (List.mem_map.mpr ⟨p, p_mem, by rw [n_eq, countOf_natCast]⟩))
    have all := List.single_le_sum (by simp) _ (List.mem_map.mpr ⟨group, mem, rfl⟩ :
      (group.map fun q => countOf (first q)).sum ∈
        strain.partitions.map fun group => (group.map fun q => countOf (first q)).sum)
    exact ((one.trans (may.copies group mem)).trans all).trans (Nat.le_add_right _ _)
  · have fewer := may.molecules p shared
    rw [n_eq, countOf_natCast] at fewer
    exact fewer.trans (Nat.le_add_left _ _)

end MicroSimulator.Document.Strain
