module

public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Algebra.Order.Floor.Semiring /- ⌊⌋₊ -/
public import MicroSimulator.Cells.Reactions /- dealt -/
public import Mathlib.Topology.UnitInterval /- unitInterval -/

/-!
# Counts dealt to daughters

A cell holds some things in whole numbers, such as the copies of a plasmid or the molecules of a
rare protein. A division deals them out, in one of two ways.

*Molecules* go one by one, each to the first daughter with the probability of her share of the
biomass, and to the second otherwise, `taken`. The two then hold what the parent held.

*Copies* are doubled before the division, and the doubled copies are dealt so that each daughter
gets half of them, `copiesOf`. Several kinds that share one mechanism of copying form a *group*,
such as two plasmids that cannot be told apart by it. A daughter then has as many copies of the
group in all as her parent had (`sum_copiesOf`), but perhaps none of one kind. This is how a cell
line loses a plasmid.

The first daughter draws her copies one at a time, each evenly from those that are left, and the
second keeps the rest.

A count is a property of a cell, which is a real number in a model, and the count is the whole
number nearest to it, `countOf`.
-/

@[expose] public section

namespace MicroSimulator

/-! ### Whole numbers -/

/-- **The whole number nearest to a value**, and zero for a negative one. -/
noncomputable def countOf (v : ℝ) : ℕ := ⌊max 0 v + 1 / 2⌋₊

/-- A whole number is nearest to itself. -/
theorem countOf_natCast (n : ℕ) : countOf n = n := by
  unfold countOf
  rw [max_eq_right n.cast_nonneg, Nat.floor_eq_iff (by positivity)]
  constructor <;> linarith

/-- What is at most a whole number has at most that count. -/
theorem countOf_le {v : ℝ} {n : ℕ} (le : v ≤ n) : countOf v ≤ n := by
  refine (Nat.floor_le_floor ?_).trans_eq (countOf_natCast n)
  exact add_le_add (max_le_max le_rfl le) le_rfl

/-! ### Molecules -/

/-- **How many of `n` molecules the first daughter takes**, each with the probability `share`. -/
noncomputable def taken (n : ℕ) (share : ℝ) (u : ℕ → unitInterval) : ℕ :=
  Reactions.dealt share ((List.range n).map fun m => (u m : ℝ))

/-- She takes no more than there are. -/
theorem taken_le (n : ℕ) (share : ℝ) (u : ℕ → unitInterval) : taken n share u ≤ n :=
  List.countP_le_length.trans_eq (by simp)

/-! ### Copies -/

section Copies

variable {π : Type*} [DecidableEq π]

/-- The kind of copy number `k`, when the copies that are left lie in a row, kind by kind. -/
def kindOf (left : π → ℕ) : List π → ℕ → Option π
  | [], _ => none
  | p :: rest, k => if k < left p then some p else kindOf left rest (k - left p)

omit [DecidableEq π] in
/-- Each number below that of all copies is one of a kind of which some are left. -/
theorem exists_kindOf (left : π → ℕ) {group : List π} {k : ℕ} (less : k < (group.map left).sum) :
    ∃ p ∈ group, kindOf left group k = some p ∧ 0 < left p := by
  induction group generalizing k with
  | nil => simp at less
  | cons p rest step =>
    by_cases here : k < left p
    · exact ⟨p, by simp, by simp [kindOf, here], by omega⟩
    · simp only [List.map_cons, List.sum_cons] at less
      obtain ⟨q, mem, eq, pos⟩ := step (k := k - left p) (by omega)
      exact ⟨q, by simp [mem], by simp [kindOf, here, eq], pos⟩

/-- **What is left after one copy is drawn**, evenly from those of a group. -/
noncomputable def drawOne (group : List π) (left : π → ℕ) (u : unitInterval) : π → ℕ :=
  let pool := (group.map left).sum
  (kindOf left group (min ⌊(u : ℝ) * pool⌋₊ (pool - 1))).elim left fun p =>
    Function.update left p (left p - 1)

/-- **What is left after `n` copies are drawn.** -/
noncomputable def drawMany (group : List π) (u : ℕ → unitInterval) (left : π → ℕ) : ℕ → π → ℕ
  | 0 => left
  | n + 1 => drawOne group (drawMany group u left n) (u n)

/-- A draw leaves no more of any kind. -/
theorem drawMany_le (group : List π) (u : ℕ → unitInterval) (left : π → ℕ) (n : ℕ) (p : π) :
    drawMany group u left n p ≤ left p := by
  induction n with
  | zero => exact le_rfl
  | succ n le =>
    refine le_trans ?_ le
    change drawOne group (drawMany group u left n) (u n) p ≤ _
    unfold drawOne
    generalize kindOf (drawMany group u left n) group _ = kind
    cases kind with
    | none => exact le_rfl
    | some q =>
      by_cases same : p = q
      · subst same
        simp
      · simp [Function.update_of_ne same]

/-- One less of one kind is one less of the group. -/
private theorem sum_update {group : List π} (nodup : group.Nodup) (left : π → ℕ) {p : π}
    (mem : p ∈ group) (pos : 0 < left p) :
    (group.map (Function.update left p (left p - 1))).sum + 1 = (group.map left).sum := by
  induction group with
  | nil => simp at mem
  | cons q rest step =>
    obtain ⟨new, nodup⟩ := List.nodup_cons.mp nodup
    simp only [List.map_cons, List.sum_cons]
    by_cases same : q = p
    · subst same
      have others : rest.map (Function.update left q (left q - 1)) = rest.map left :=
        List.map_congr_left fun r r_mem =>
          Function.update_of_ne (fun eq : r = q => new (eq ▸ r_mem)) _ _
      rw [others, Function.update_self]
      omega
    · rw [Function.update_of_ne same]
      have := step nodup ((List.mem_cons.mp mem).resolve_left (Ne.symm same))
      omega

/-- **Each draw takes one copy**, as long as there are any. -/
theorem sum_drawMany {group : List π} (nodup : group.Nodup) (u : ℕ → unitInterval) (left : π → ℕ)
    {n : ℕ} (le : n ≤ (group.map left).sum) :
    (group.map (drawMany group u left n)).sum + n = (group.map left).sum := by
  induction n with
  | zero => rfl
  | succ n step =>
    have before := step (by omega)
    obtain ⟨p, mem, eq, pos⟩ := exists_kindOf (drawMany group u left n) (group := group)
      (k := min ⌊(u n : ℝ) * ((group.map (drawMany group u left n)).sum : ℕ)⌋₊
        ((group.map (drawMany group u left n)).sum - 1)) (by omega)
    have one := sum_update nodup (drawMany group u left n) mem pos
    have drawn : drawMany group u left (n + 1) =
        Function.update (drawMany group u left n) p (drawMany group u left n p - 1) := by
      change drawOne group (drawMany group u left n) (u n) = _
      unfold drawOne
      dsimp only
      rw [eq]
      rfl
    rw [drawn]
    omega

/-- **The copies that a daughter gets** of each kind of a group, of which the parent holds
`held`. -/
noncomputable def copiesOf (group : List π) (held : π → ℕ) (u : ℕ → unitInterval) (second : Bool)
    (p : π) : ℕ :=
  let left := drawMany group u (fun q => 2 * held q) (group.map held).sum
  if second then left p else 2 * held p - left p

/-- **A daughter has as many copies of a group as her parent.** -/
theorem sum_copiesOf {group : List π} (nodup : group.Nodup) (held : π → ℕ) (u : ℕ → unitInterval)
    (second : Bool) : (group.map (copiesOf group held u second)).sum = (group.map held).sum := by
  have doubled : (group.map fun q => 2 * held q).sum = 2 * (group.map held).sum :=
    List.sum_map_mul_left group held 2
  have rest := sum_drawMany nodup u (fun q => 2 * held q) (n := (group.map held).sum) (by omega)
  have second_eq : (group.map (copiesOf group held u true)).sum = (group.map held).sum := by
    change (group.map (drawMany group u _ _)).sum = _
    omega
  cases second with
  | true => exact second_eq
  | false =>
    have both : (group.map (copiesOf group held u false)).sum +
        (group.map (copiesOf group held u true)).sum = (group.map fun q => 2 * held q).sum := by
      rw [← List.sum_map_add]
      refine congrArg List.sum (List.map_congr_left fun q _ => ?_)
      exact Nat.sub_add_cancel (drawMany_le group u _ _ q)
    omega

/-- A daughter has no more copies of a kind than her parent had of the group. -/
theorem copiesOf_le {group : List π} (nodup : group.Nodup) (held : π → ℕ) (u : ℕ → unitInterval)
    (second : Bool) {p : π} (mem : p ∈ group) :
    copiesOf group held u second p ≤ (group.map held).sum :=
  (List.single_le_sum (by simp) _ (List.mem_map_of_mem mem)).trans_eq
    (sum_copiesOf nodup held u second)

end Copies

end MicroSimulator
