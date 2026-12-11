module

public import MicroSimulator.Spec.Flow.PortElimination /- eliminatedAlong, weightAlong -/
public import MicroSimulator.Theory.Flow.Ports /- combinedVelocity_eq, drivenVelocity -/
public import Mathlib.Tactic.LinearCombination /- linear_combination -/

/-!
# The elimination solves the port system, and the speed ports carry their speeds

`Spec.Flow.eliminatedAlong` eliminates the augmented system of the speed ports column by column,
along pivots given as an input; `Ports` chooses each pivot with `pivotRow`. This module proves
three things of it.

*The pivots.* The engine's elimination is the elimination along the pivots it chooses,
`foldl_eliminateColumn_eq`, and along any other pivots that agree with `pivotRow` at every
stage, `eliminated_eq_eliminatedAlong`; then `Ports`'s weights are the weights along those
pivots, `weight_eq_weightAlong`. A pivot is the row that `pivotRow` chooses exactly where its
magnitude is greater than those of the rows above it from the diagonal and no less than those of
the rows below it, `pivotRow_eq_of_greatest`, and `pivotRow` chooses a row from the diagonal to
the last, `pivotRow_mem`.

*The solution.* Over a field, the elimination along any pivots from the diagonal down whose
entries are not zero solves the system: the last entry of each row of the eliminated matrix over
its diagonal entry,

  `x_m = e_mn / e_mm`,   `Σ_{j < n} a_mj x_j = a_mn`   for every `m < n`,

`solves_eliminatedAlong`. The argument is Gauss-Jordan's. After `c` columns every entry of those
columns off the diagonal is zero, `Reduced`; a swap and the subtraction of multiples of the pivot
row from the other rows change no solution of the system, so a solution of the eliminated
system is one of the system; and the eliminated system is diagonal, with each diagonal entry the
pivot of its column. The function leaves the entries left of each column as they are, without
writing the zeros; with those columns reduced, its step is the whole row operation all the same.

*The speed ports.* The weights solve `portSystem` of `Ports`, whose row `m` says that the flux
of the combined velocity through the `m`th speed port is its value times its open area. So every
speed port carries its stated mean speed, `portStateFlux_of_speed`, wherever no pivot the
elimination meets is zero; `portStateFlux_of_single_speed` of `Theory.Flow.Ports` is the case of
one speed port. Where the flux the engine reports through a port is the product with its forcing,
`b ⬝ᵥ v`, of `Ports` of the `Scheme`, the combined flow carries the stated flux `q_m` through each
speed port, which is the system `existsUnique_speed_port_pressures` of `PortSchedule` proves has
exactly one solution: `dotProduct_combinedVelocity_of_speed`.
-/

@[expose] public section

open Matrix

namespace MicroSimulator

namespace Theory.Flow

open Spec Spec.Flow

/-! ## The pivots -/

section Along

variable {K : Type*} [Sub K] [Mul K] [Div K]

/-- The first columns eliminated along one more column. -/
theorem eliminatedAlong_succ (n : ℕ) (pivots : ℕ → ℕ)
    (a : ℕ → ℕ → K) (columns : ℕ) :
    eliminatedAlong n pivots a (columns + 1) =
      eliminateColumnAt n (eliminatedAlong n pivots a columns) columns (pivots columns) := by
  simp only [eliminatedAlong, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]

/-- No column eliminated is the matrix. -/
theorem eliminatedAlong_zero (n : ℕ) (pivots : ℕ → ℕ) (a : ℕ → ℕ → K) :
    eliminatedAlong n pivots a 0 = a := rfl

end Along

section Pivots

variable {K : Type*} [Max K] [Neg K] [LT K] [DecidableRel (α := K) (· < ·)]

/-- The pivot as `pivotRow` folds it over the rows from `start` on, from the row `q`. -/
private theorem foldl_pivot_eq (n column p : ℕ) (a : ℕ → ℕ → K)
    (before : ∀ r, column ≤ r → r < p →
      magnitude (a r column) < magnitude (a p column))
    (after : ∀ r, p < r → r < n → ¬ magnitude (a p column) < magnitude (a r column))
    (p_lt : p < n) :
    ∀ (length start q : ℕ), start + length = n → column < start →
      (start ≤ p → column ≤ q ∧ q < start) → (p < start → q = p) →
      (List.range' start length).foldl
        (fun pivot row =>
          if magnitude (a pivot column) < magnitude (a row column) then row else pivot) q = p := by
  intro length
  induction length with
  | zero =>
    intro start q sum _ _ above
    simp only [List.range'_zero, List.foldl_nil]
    exact above (by omega)
  | succ length step =>
    intro start q sum column_lt below above
    rw [List.range'_succ, List.foldl_cons]
    apply step (start + 1) _ (by omega) (by omega)
    · intro start_le
      have := below (by omega)
      split_ifs <;> omega
    · intro p_lt_succ
      rcases Nat.lt_or_ge p start with p_lt_start | p_ge_start
      · simp [above p_lt_start, after start p_lt_start (by omega)]
      · have p_eq : p = start := by omega
        obtain ⟨q_ge, q_lt⟩ := below p_ge_start
        subst p_eq
        simp [before q q_ge q_lt]

/-- **The row `pivotRow` chooses**: the one whose magnitude is greater than those of the rows
above it from the diagonal, and no less than those of the rows below it. -/
theorem pivotRow_eq_of_greatest (n : ℕ) (a : ℕ → ℕ → K) {column p : ℕ} (p_ge : column ≤ p)
    (p_lt : p < n)
    (before : ∀ r, column ≤ r → r < p →
      magnitude (a r column) < magnitude (a p column))
    (after : ∀ r, p < r → r < n → ¬ magnitude (a p column) < magnitude (a r column)) :
    pivotRow n a column = p := by
  unfold pivotRow
  apply foldl_pivot_eq n column p a before after p_lt _ _ _ (by omega) (by omega)
  · intro _
    omega
  · intro p_lt_succ
    omega

/-- **`pivotRow` chooses a row from the diagonal to the last.** -/
theorem pivotRow_mem (n : ℕ) (a : ℕ → ℕ → K) {column : ℕ} (column_lt : column < n) :
    column ≤ pivotRow n a column ∧ pivotRow n a column < n := by
  have folded : ∀ (length start q : ℕ), start + length = n → column ≤ start → column ≤ q →
      q < n →
      column ≤ (List.range' start length).foldl
          (fun pivot row =>
            if magnitude (a pivot column) < magnitude (a row column) then row else pivot) q ∧
        (List.range' start length).foldl
          (fun pivot row =>
            if magnitude (a pivot column) < magnitude (a row column) then row else pivot) q <
          n := by
    intro length
    induction length with
    | zero => intro start q _ _ q_ge q_lt; exact ⟨q_ge, q_lt⟩
    | succ length step =>
      intro start q sum start_ge q_ge q_lt
      rw [List.range'_succ, List.foldl_cons]
      apply step (start + 1) _ (by omega) (by omega) <;> split_ifs <;> omega
  exact folded _ _ _ (by omega) (by omega) le_rfl column_lt

variable [Sub K] [Mul K] [Div K]

/-- **The engine's elimination is the elimination along the pivots it chooses**: at each
column the row `pivotRow` takes from what the earlier columns left. -/
theorem foldl_eliminateColumn_eq (n : ℕ) (a : ℕ → ℕ → K) (columns : ℕ) :
    (List.range columns).foldl (eliminateColumn n) a =
      eliminatedAlong n
        (fun c => pivotRow n ((List.range c).foldl (eliminateColumn n) a) c) a columns := by
  induction columns with
  | zero => rfl
  | succ c step =>
    rw [eliminatedAlong_succ, ← step, List.range_succ, List.foldl_append, List.foldl_cons,
      List.foldl_nil]
    rfl

/-- **Along pivots that `pivotRow` chooses at every stage**, the engine's elimination is the
elimination along them. -/
theorem eliminated_eq_eliminatedAlong (n : ℕ) (pivots : ℕ → ℕ) (a : ℕ → ℕ → K) (columns : ℕ)
    (chosen : ∀ c < columns, pivotRow n (eliminatedAlong n pivots a c) c = pivots c) :
    (List.range columns).foldl (eliminateColumn n) a = eliminatedAlong n pivots a columns := by
  induction columns with
  | zero => rfl
  | succ c step =>
    have earlier := step fun c' c'_lt => chosen c' (Nat.lt_succ_of_lt c'_lt)
    rw [eliminatedAlong_succ, List.range_succ, List.foldl_append, List.foldl_cons,
      List.foldl_nil, earlier, ← chosen c (Nat.lt_succ_self c)]
    rfl

end Pivots

/-! ## The solution -/

section Solution

variable {K : Type*} [Field K]

/-- **The first `columns` columns are reduced**: each of their entries off the diagonal, in the
`n` rows, is zero. -/
def Reduced (n columns : ℕ) (a : ℕ → ℕ → K) : Prop :=
  ∀ j < columns, ∀ r < n, r ≠ j → a r j = 0

/-- **`x` solves the augmented system** of `n` rows: `Σ_{j < n} a_mj x_j = a_mn` in every row. -/
def Solves (n : ℕ) (a : ℕ → ℕ → K) (x : ℕ → K) : Prop :=
  ∀ m < n, ∑ j ∈ Finset.range n, a m j * x j = a m n

/-- **A swap of two rows below `n` keeps every solution.** -/
private theorem solves_of_swapRows {n c p : ℕ} (c_lt : c < n) (p_lt : p < n) {a : ℕ → ℕ → K}
    {x : ℕ → K} (solves : Solves n (swapRows a c p) x) : Solves n a x := by
  intro m m_lt
  have row : ∀ r', r' = (if m = c then p else if m = p then c else m) →
      swapRows a c p r' = a m := by
    intro r' r'_eq
    unfold swapRows
    by_cases m_c : m = c
    · subst m_c
      by_cases p_m : p = m
      · subst p_m
        simp [r'_eq]
      · simp [r'_eq, p_m]
    · by_cases m_p : m = p
      · subst m_p
        simp [r'_eq, m_c]
      · simp [r'_eq, m_c, m_p]
  have r'_lt : (if m = c then p else if m = p then c else m) < n := by
    split_ifs <;> omega
  have := solves _ r'_lt
  rwa [row _ rfl] at this

/-- **A swap of two rows from the `c`th on keeps the first `c` columns reduced.** -/
private theorem reduced_swapRows {n c p : ℕ} (c_le : c ≤ p) (p_lt : p < n) {a : ℕ → ℕ → K}
    (reduced : Reduced n c a) : Reduced n c (swapRows a c p) := by
  intro j j_lt r r_lt r_ne
  unfold swapRows
  split_ifs with r_c r_p
  · exact reduced j j_lt p p_lt (by omega)
  · exact reduced j j_lt c (by omega) (by omega)
  · exact reduced j j_lt r r_lt r_ne

/-- The entries of one column's step: the pivot row as swapped, the entries left of the column
as swapped, and elsewhere the swapped entry less the multiple of the pivot row. -/
private theorem eliminateColumnAt_apply (n : ℕ) (a : ℕ → ℕ → K) (c p r e : ℕ) :
    eliminateColumnAt n a c p r e =
      if r = c ∨ e < c ∨ n < e then swapRows a c p r e
      else swapRows a c p r e -
        swapRows a c p r c / swapRows a c p c c * swapRows a c p c e := rfl

/-- **One column's step is a whole row operation** on a matrix whose earlier columns are reduced:
every other row less its multiple of the pivot row, at every entry to the last. -/
private theorem eliminateColumnAt_of_ne {n c p : ℕ} (c_le : c ≤ p) (p_lt : p < n)
    {a : ℕ → ℕ → K} (reduced : Reduced n c a) {r : ℕ} (r_ne : r ≠ c) {e : ℕ} (e_le : e ≤ n) :
    eliminateColumnAt n a c p r e =
      swapRows a c p r e - swapRows a c p r c / swapRows a c p c c * swapRows a c p c e := by
  rw [eliminateColumnAt_apply]
  by_cases e_lt : e < c
  · have zero := reduced_swapRows c_le p_lt reduced e e_lt c (by omega) (by omega)
    rw [ite_eq_left (Or.inr (Or.inl e_lt)), zero, mul_zero, sub_zero]
  · rw [ite_eq_right (by omega)]

/-- **One column's step keeps every solution**: a solution of the stepped system solves the
system. -/
private theorem solves_of_eliminateColumnAt {n c p : ℕ} (c_le : c ≤ p) (p_lt : p < n)
    {a : ℕ → ℕ → K} (reduced : Reduced n c a) {x : ℕ → K}
    (solves : Solves n (eliminateColumnAt n a c p) x) : Solves n a x := by
  apply solves_of_swapRows (c := c) (p := p) (by omega) p_lt
  have pivot_row : ∀ e, eliminateColumnAt n a c p c e = swapRows a c p c e := fun e => by
    rw [eliminateColumnAt_apply, ite_eq_left (Or.inl rfl)]
  intro m m_lt
  have pivot := solves c (by omega)
  simp only [pivot_row] at pivot
  by_cases m_c : m = c
  · rw [m_c]
    exact pivot
  · have stepped := solves m m_lt
    rw [Finset.sum_congr rfl fun j j_mem =>
        by rw [eliminateColumnAt_of_ne c_le p_lt reduced m_c
          (le_of_lt (Finset.mem_range.mp j_mem))],
      eliminateColumnAt_of_ne c_le p_lt reduced m_c le_rfl] at stepped
    generalize swapRows a c p = s at stepped pivot ⊢
    generalize s m c / s c c = f at stepped
    have expand : ∑ j ∈ Finset.range n, (s m j - f * s c j) * x j =
        ∑ j ∈ Finset.range n, s m j * x j - f * ∑ j ∈ Finset.range n, s c j * x j := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [expand, pivot] at stepped
    linear_combination stepped

/-- **One column's step reduces its column** where its pivot is not zero. -/
private theorem reduced_eliminateColumnAt {n c p : ℕ} (c_le : c ≤ p) (p_lt : p < n)
    {a : ℕ → ℕ → K} (reduced : Reduced n c a) (pivot_ne : a p c ≠ 0) :
    Reduced n (c + 1) (eliminateColumnAt n a c p) := by
  have swapped_pivot : swapRows a c p c c = a p c := by simp [swapRows]
  intro j j_lt r r_lt r_ne
  rcases Nat.lt_or_ge j c with j_lt_c | j_ge_c
  · rw [eliminateColumnAt_apply]
    by_cases r_c : r = c
    · rw [ite_eq_left (Or.inl r_c), r_c]
      exact reduced_swapRows c_le p_lt reduced j j_lt_c c (by omega) (by omega)
    · rw [ite_eq_left (Or.inr (Or.inl j_lt_c))]
      exact reduced_swapRows c_le p_lt reduced j j_lt_c r r_lt r_ne
  · have j_c : j = c := by omega
    subst j_c
    rw [eliminateColumnAt_of_ne c_le p_lt reduced r_ne (by omega), swapped_pivot]
    field_simp
    ring

/-- **One column's step leaves the diagonal of the earlier rows**, and puts the pivot on the
diagonal of its own. -/
private theorem eliminateColumnAt_diagonal {n c p : ℕ} (c_le : c ≤ p) (a : ℕ → ℕ → K) {j : ℕ}
    (j_le : j ≤ c) :
    eliminateColumnAt n a c p j j = if j = c then a p c else a j j := by
  rw [eliminateColumnAt_apply]
  by_cases j_c : j = c
  · subst j_c
    simp [swapRows]
  · rw [ite_eq_left (Or.inr (Or.inl (by omega))), ite_eq_right j_c]
    simp [swapRows, j_c, show j ≠ p by omega]

/-- **The elimination along pivots reduces its columns** and keeps every solution, with the
pivots of its columns on the diagonal, where each pivot is from the diagonal down and not
zero. -/
private theorem eliminatedAlong_invariant {n : ℕ} {pivots : ℕ → ℕ} {a : ℕ → ℕ → K}
    (valid : ∀ c < n, c ≤ pivots c ∧ pivots c < n)
    (nonzero : ∀ c < n, eliminatedAlong n pivots a c (pivots c) c ≠ 0) :
    ∀ columns ≤ n, Reduced n columns (eliminatedAlong n pivots a columns) ∧
      (∀ x, Solves n (eliminatedAlong n pivots a columns) x → Solves n a x) ∧
      ∀ j < columns, eliminatedAlong n pivots a columns j j ≠ 0 := by
  intro columns
  induction columns with
  | zero =>
    intro _
    exact ⟨fun j j_lt => absurd j_lt (Nat.not_lt_zero j), fun _ solves => solves,
      fun j j_lt => absurd j_lt (Nat.not_lt_zero j)⟩
  | succ c step =>
    intro c_lt
    obtain ⟨reduced, solves, diagonal⟩ := step (by omega)
    obtain ⟨c_le, p_lt⟩ := valid c (by omega)
    rw [eliminatedAlong_succ]
    refine ⟨reduced_eliminateColumnAt c_le p_lt reduced (nonzero c (by omega)),
      fun x stepped => solves x (solves_of_eliminateColumnAt c_le p_lt reduced stepped),
      fun j j_lt => ?_⟩
    rw [eliminateColumnAt_diagonal c_le _ (by omega)]
    split_ifs with j_c
    · exact nonzero c (by omega)
    · exact diagonal j (by omega)

/-- **The elimination solves the system** (Gauss-Jordan elimination): along pivots from the
diagonal down whose entries are not zero, the last entry of each row of the eliminated matrix
over its diagonal entry solves the augmented system. -/
theorem solves_eliminatedAlong {n : ℕ} {pivots : ℕ → ℕ} {a : ℕ → ℕ → K}
    (valid : ∀ c < n, c ≤ pivots c ∧ pivots c < n)
    (nonzero : ∀ c < n, eliminatedAlong n pivots a c (pivots c) c ≠ 0) :
    Solves n a fun m => eliminatedAlong n pivots a n m n / eliminatedAlong n pivots a n m m := by
  obtain ⟨reduced, solves, diagonal⟩ := eliminatedAlong_invariant valid nonzero n le_rfl
  apply solves
  intro m m_lt
  set e := eliminatedAlong n pivots a n
  rw [Finset.sum_eq_single m (fun j j_mem j_ne => by
      rw [reduced j (Finset.mem_range.mp j_mem) m m_lt (Ne.symm j_ne), zero_mul])
    (fun m_not => absurd (Finset.mem_range.mpr m_lt) m_not)]
  field_simp [diagonal m m_lt]

end Solution

/-! ## The speed ports -/

section Weights

variable {K φ ι : Type*} [Add K] [Sub K] [Mul K] [Div K] [Zero K] [NatCast K] [Max K] [Neg K]
  [LT K] [DecidableRel (α := K) (· < ·)] (basis : PortBasis K φ ι) (ports : PortSettings K)

/-- **Along pivots that `pivotRow` chooses at every stage, the weights are `Ports`'s.** -/
theorem weight_eq_weightAlong (pivots : ℕ → ℕ)
    (chosen : ∀ c < (PortBasis.speedPorts ports).length,
      pivotRow (PortBasis.speedPorts ports).length
        (eliminatedAlong (PortBasis.speedPorts ports).length pivots (basis.portSystem ports) c)
        c = pivots c)
    (port : ℕ) : basis.weight ports port = basis.weightAlong ports pivots port := by
  unfold PortBasis.weight PortBasis.weightAlong eliminated
  simp only [eliminated_eq_eliminatedAlong _ _ _ _ chosen]

/-- **Along pivots that `pivotRow` chooses at every stage, each port's pressure is `Ports`'s.** -/
theorem portPressure_eq_portPressureAlong (pivots : ℕ → ℕ)
    (chosen : ∀ c < (PortBasis.speedPorts ports).length,
      pivotRow (PortBasis.speedPorts ports).length
        (eliminatedAlong (PortBasis.speedPorts ports).length pivots (basis.portSystem ports) c)
        c = pivots c)
    (port : ℕ) : basis.portPressure ports port = basis.portPressureAlong ports pivots port := by
  unfold PortBasis.portPressure PortBasis.portPressureAlong
  rw [weight_eq_weightAlong basis ports pivots chosen]

end Weights

section Ports

variable {φ ι : Type*} (basis : PortBasis ℝ φ ι) (ports : PortSettings ℝ)

/-- A sum over `List.range` is the sum over `Finset.range`. -/
private theorem sum_map_range (n : ℕ) (f : ℕ → ℝ) :
    ((List.range n).map f).sum = ∑ k ∈ Finset.range n, f k := by
  induction n with
  | zero => simp
  | succ n step => rw [List.range_succ, List.map_append, List.sum_append, step,
      Finset.sum_range_succ, List.map_singleton, List.sum_singleton]

/-- A sum over a list is the sum over the indices of its entries. -/
private theorem sum_map_eq_sum_range (l : List ℕ) (g : ℕ → ℝ) :
    (l.map g).sum = ∑ j ∈ Finset.range l.length, g l[j]! := by
  induction l with
  | nil => simp
  | cons a l step =>
    rw [List.map_cons, List.sum_cons, step, List.length_cons, Finset.sum_range_succ']
    simp [add_comm]

/-- A sum over the entries a filter keeps is the sum of the terms it keeps. -/
private theorem sum_map_filter (l : List ℕ) (keep : ℕ → Bool) (g : ℕ → ℝ) :
    ((l.filter keep).map g).sum = (l.map fun k => if keep k then g k else 0).sum := by
  induction l with
  | nil => simp
  | cons a l step =>
    by_cases kept : keep a = true
    · simp [kept, step]
    · simp [kept, step]

/-- The flux through a port is the sum of the velocities on its faces times the signed area. -/
private theorem portFlux_eq (faces : List φ) (a : ℝ) (v : φ → ℝ) :
    portFlux faces a v = (faces.map v).sum * a := by
  have folded : ∀ start : ℝ,
      faces.foldl (fun sum face => sum + v face) start = start + (faces.map v).sum := by
    induction faces with
    | nil => simp
    | cons face faces step =>
      intro start
      simp only [List.foldl_cons, List.map_cons, List.sum_cons, step]
      ring
  rw [portFlux, folded, zero_add]

/-- The flux of a superposition is the superposition of the fluxes. -/
private theorem portFlux_superposition (faces : List φ) (a : ℝ) (n : ℕ) (start : φ → ℝ)
    (w : ℕ → ℝ) (u : ℕ → φ → ℝ) :
    portFlux faces a (start + ∑ k : Fin n, w k • u k) =
      portFlux faces a start + ∑ k ∈ Finset.range n, w k * portFlux faces a (u k) := by
  simp only [portFlux_eq]
  have inner : ∀ l : List φ, (l.map (start + ∑ k : Fin n, w k • u k)).sum =
      (l.map start).sum + ∑ k ∈ Finset.range n, w k * (l.map (u k)).sum := by
    intro l
    induction l with
    | nil => simp
    | cons face l step =>
      simp only [List.map_cons, List.sum_cons, step, Pi.add_apply, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib]
      rw [← Finset.sum_range (fun k => w k * u k face)]
      ring
  rw [inner, add_mul, Finset.sum_mul]
  congr 1
  exact Finset.sum_congr rfl fun k _ => by ring

/-- What the cells and the pressure ports carry through a port is the flux of the cells' field
and the weighted fluxes of the pressure ports' unit fields. -/
private theorem heldFlux_eq (s : ℕ) :
    basis.heldFlux ports s =
      portFlux (basis.faces s) (basis.signedArea s) (drivenVelocity basis) +
        ∑ k ∈ Finset.range ports.count, (if ports.speed k then 0
          else basis.weight ports k *
            portFlux (basis.faces s) (basis.signedArea s) (basis.velocity k)) := by
  have folded : ∀ (l : List ℕ) (start : ℝ),
      l.foldl (fun held other =>
          if ports.speed other then held
          else held + ports.value other / basis.pressureScale *
            portFlux (basis.faces s) (basis.signedArea s) (basis.velocity other)) start =
        start + (l.map fun k => if ports.speed k then 0 else basis.weight ports k *
          portFlux (basis.faces s) (basis.signedArea s) (basis.velocity k)).sum := by
    intro l
    induction l with
    | nil => simp
    | cons k l step =>
      intro start
      simp only [List.foldl_cons, List.map_cons, List.sum_cons]
      by_cases k_speed : ports.speed k = true
      · simp only [k_speed, ↓reduceIte, step]
        ring
      · simp only [k_speed, Bool.false_eq_true, ↓reduceIte, step, PortBasis.weight]
        ring
  have unfolded : basis.heldFlux ports s = (List.range ports.count).foldl (fun held other =>
          if ports.speed other then held
          else held + ports.value other / basis.pressureScale *
            portFlux (basis.faces s) (basis.signedArea s) (basis.velocity other))
        (portFlux (basis.faces s) (basis.signedArea s) (drivenVelocity basis)) := by
    unfold PortBasis.heldFlux drivenVelocity
    cases basis.driven with
    | none =>
      have zero : portFlux (basis.faces s) (basis.signedArea s) (0 : φ → ℝ) = 0 := by
        simp [portFlux_eq, Pi.zero_def]
      rw [zero]
    | some driven => rfl
  rw [unfolded, folded, sum_map_range]

/-- **Weights that solve the port system deliver every speed port's stated mean speed.** -/
private theorem portStateFlux_of_solves {x : ℕ → ℝ}
    (solves : Solves (PortBasis.speedPorts ports).length (basis.portSystem ports) x)
    (weights : ∀ j < (PortBasis.speedPorts ports).length,
      basis.weight ports (PortBasis.speedPorts ports)[j]! = x j)
    {s : ℕ} (s_mem : s ∈ PortBasis.speedPorts ports) :
    basis.portStateFlux ports s =
      ports.value s * openArea (basis.faces s) (basis.signedArea s) := by
  set L := PortBasis.speedPorts ports with L_def
  set F := fun k => portFlux (basis.faces s) (basis.signedArea s) (basis.velocity k) with F_def
  set m := L.idxOf s
  have m_lt : m < L.length := List.idxOf_lt_length_of_mem s_mem
  have L_m : L[m]! = s := by
    rw [getElem!_pos L m m_lt]
    exact List.getElem_idxOf m_lt
  -- the row of `s` says what the speed ports' weighted fluxes come to
  have row := solves m m_lt
  have entry : ∀ j ∈ Finset.range L.length,
      basis.portSystem ports m j * x j = basis.weight ports L[j]! * F L[j]! := by
    intro j j_mem
    have j_lt := Finset.mem_range.mp j_mem
    rw [← weights j j_lt]
    simp only [PortBasis.portSystem, ← L_def, j_lt, ↓reduceIte, L_m, F_def]
    ring
  rw [Finset.sum_congr rfl entry] at row
  have last : basis.portSystem ports m L.length =
      ports.value s * openArea (basis.faces s) (basis.signedArea s) - basis.heldFlux ports s := by
    simp only [PortBasis.portSystem, ← L_def, lt_irrefl, ↓reduceIte, L_m]
  rw [last] at row
  -- the speed ports' terms of the superposition are those of the system
  have speed_terms : ∑ k ∈ Finset.range ports.count,
      (if ports.speed k then basis.weight ports k * F k else 0) =
        ∑ j ∈ Finset.range L.length, basis.weight ports L[j]! * F L[j]! := by
    rw [← sum_map_range, ← sum_map_filter, ← PortBasis.speedPorts, ← L_def,
      sum_map_eq_sum_range]
  have split : ∑ k ∈ Finset.range ports.count, basis.weight ports k * F k =
      ∑ k ∈ Finset.range ports.count, (if ports.speed k then 0 else basis.weight ports k * F k) +
        ∑ k ∈ Finset.range ports.count,
          (if ports.speed k then basis.weight ports k * F k else 0) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => by split_ifs <;> ring
  rw [PortBasis.portStateFlux, combinedVelocity_eq, portFlux_superposition]
  change portFlux (basis.faces s) (basis.signedArea s) (drivenVelocity basis) +
    ∑ k ∈ Finset.range ports.count, basis.weight ports k * F k = _
  rw [split, speed_terms, row, heldFlux_eq]
  ring

/-- **Every speed port carries its stated mean speed** along pivots that `pivotRow` chooses at
every stage, each from the diagonal down and not zero: the flux of the combined velocity through
it is its value times its open area. -/
theorem portStateFlux_of_speed_along (pivots : ℕ → ℕ)
    (valid : ∀ c < (PortBasis.speedPorts ports).length,
      c ≤ pivots c ∧ pivots c < (PortBasis.speedPorts ports).length)
    (nonzero : ∀ c < (PortBasis.speedPorts ports).length,
      eliminatedAlong (PortBasis.speedPorts ports).length pivots (basis.portSystem ports) c
        (pivots c) c ≠ 0)
    (chosen : ∀ c < (PortBasis.speedPorts ports).length,
      pivotRow (PortBasis.speedPorts ports).length
        (eliminatedAlong (PortBasis.speedPorts ports).length pivots (basis.portSystem ports) c)
        c = pivots c)
    {s : ℕ} (s_mem : s ∈ PortBasis.speedPorts ports) :
    basis.portStateFlux ports s =
      ports.value s * openArea (basis.faces s) (basis.signedArea s) := by
  set L := PortBasis.speedPorts ports with L_def
  apply portStateFlux_of_solves basis ports (solves_eliminatedAlong valid nonzero) _ s_mem
  intro j j_lt
  have nodup : L.Nodup := List.Nodup.filter _ List.nodup_range
  have speed : ports.speed L[j]! = true := by
    rw [getElem!_pos L j j_lt]
    exact (List.mem_filter.mp (List.getElem_mem j_lt)).2
  rw [weight_eq_weightAlong basis ports pivots chosen]
  simp only [PortBasis.weightAlong, speed, ↓reduceIte, ← L_def]
  rw [getElem!_pos L j j_lt, nodup.idxOf_getElem j j_lt]

/-- **Every speed port carries its stated mean speed** wherever no pivot the elimination meets is
zero: the flux of the combined velocity through it is its value times its open area. -/
theorem portStateFlux_of_speed
    (nonzero : ∀ c < (PortBasis.speedPorts ports).length,
      ((List.range c).foldl (eliminateColumn (PortBasis.speedPorts ports).length)
          (basis.portSystem ports))
        (pivotRow (PortBasis.speedPorts ports).length
          ((List.range c).foldl (eliminateColumn (PortBasis.speedPorts ports).length)
            (basis.portSystem ports)) c) c ≠ 0)
    {s : ℕ} (s_mem : s ∈ PortBasis.speedPorts ports) :
    basis.portStateFlux ports s =
      ports.value s * openArea (basis.faces s) (basis.signedArea s) := by
  set n := (PortBasis.speedPorts ports).length
  set sys := basis.portSystem ports
  set pivots := fun c => pivotRow n ((List.range c).foldl (eliminateColumn n) sys) c
  have stage : ∀ c,
      (List.range c).foldl (eliminateColumn n) sys = eliminatedAlong n pivots sys c :=
    foldl_eliminateColumn_eq n sys
  apply portStateFlux_of_speed_along basis ports pivots
  · intro c c_lt
    exact pivotRow_mem n _ c_lt
  · intro c c_lt
    rw [← stage]
    exact nonzero c c_lt
  · intro c _
    rw [← stage]
  · exact s_mem

/-- **Each speed port carries its stated flux in the `Scheme`'s terms.** Where the flux the
engine reports through a speed port is the product of a field with the port's forcing `b_s`, as
`Ports` of the `Scheme` states fluxes, the combined velocity carries `value_s * open_s` through
it: the equation of `existsUnique_speed_port_pressures`, of which the weights are therefore the
solution where the unit flows are independent. -/
theorem dotProduct_combinedVelocity_of_speed [Fintype φ] (b : ℕ → φ → ℝ)
    (nonzero : ∀ c < (PortBasis.speedPorts ports).length,
      ((List.range c).foldl (eliminateColumn (PortBasis.speedPorts ports).length)
          (basis.portSystem ports))
        (pivotRow (PortBasis.speedPorts ports).length
          ((List.range c).foldl (eliminateColumn (PortBasis.speedPorts ports).length)
            (basis.portSystem ports)) c) c ≠ 0)
    {s : ℕ} (s_mem : s ∈ PortBasis.speedPorts ports)
    (flux_eq : ∀ v, portFlux (basis.faces s) (basis.signedArea s) v = b s ⬝ᵥ v) :
    b s ⬝ᵥ basis.combinedVelocity ports =
      ports.value s * openArea (basis.faces s) (basis.signedArea s) := by
  rw [← flux_eq]
  exact portStateFlux_of_speed basis ports nonzero s_mem

end Ports

end Theory.Flow

end MicroSimulator
