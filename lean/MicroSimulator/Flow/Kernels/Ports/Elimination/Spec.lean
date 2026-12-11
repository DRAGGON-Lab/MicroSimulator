module

public import MicroSimulator.Flow.Kernels.Ports.Combination.Spec /- swapRows, PortBasis.portSystem -/
public import Mathlib.Tactic.SplitIfs /- split_ifs -/

/-!
# The elimination of the speed ports

Where two or more ports carry a stated mean speed, the weights of the speed ports, their
pressures in the units of the solved system, solve the augmented system `portSystem` of `Ports`:
in row `m` and column `j` below the number `n` of speed ports, the flux through the `m`th speed
port of the `j`th one's unit field, and in column `n` what remains to deliver. The function solves
it by Gauss-Jordan elimination with partial pivoting. For each column `c` in turn it takes a pivot
row `p`, at or below the diagonal, swaps rows `c` and `p`, and takes from every other row `r` its
multiple of the pivot row over the entries from the column to the last,

  `a_re ← a_re - a_rc / a_cc * a_ce`,   `c ≤ e ≤ n`,

computing the quotient first and then the product, as the function does. The entries left of the
column are not touched; in exact arithmetic they are zero, and nothing reads them again. Each
weight is then the last entry of its row over its diagonal entry, `a_mn / a_mm`.

The pivot is the first row at or below the diagonal of the largest magnitude in the column,
`pivotRow` of `Ports`, and the function compares the magnitudes of its rounded entries to find
it. This module takes the pivot of each column as an input, `pivots c`, so that the elimination
is a sequence of arithmetic operations with no decision in it. `eliminateColumnAt` is one
column's step with a given pivot; `eliminatedAlong` the first columns eliminated in order with
the given pivots; and `PortBasis.weightAlong` and `PortBasis.portPressureAlong` the weight of a
port and the pressure the function reports for it, in pascal. A pressure port's weight is its
value over the scale of pressure, and takes no part in the elimination.

`Flow.Kernels.Ports.Elimination.Bridge` proves that with the pivots `pivotRow` chooses, these are
the `eliminated` and `weight` of `Ports`, and that with any pivots from the diagonal down whose
entries are not zero the weights solve the system, so that every speed port carries its stated
mean speed. `Flow.Kernels.Ports.Elimination.Contract` bounds the function's rounding along the
pivots and shows that rounding does not change a pivot that a case is clear of.

The engine solves the system in `combine_port_flows`, in `cpp/core/flow_grid.hpp`, on the host in
binary64, for every backend; `superpose_port_flows` holds the same elimination for a solve that
keeps no basis.
-/

@[expose] public section

namespace MicroSimulator

namespace Flow.Kernels

open Engine

variable {K φ ι : Type*}

section Elimination

variable [Sub K] [Mul K] [Div K]

/-- **One column eliminated with a given pivot** from the augmented matrix of `n` rows: rows
`column` and `pivot` swapped, and the multiple `a_rc / a_cc` of the pivot row taken from every
other row over the entries from the column to the last, `n`. -/
def eliminateColumnAt (n : ℕ) (a : ℕ → ℕ → K) (column pivot : ℕ) : ℕ → ℕ → K :=
  let swapped := swapRows a column pivot
  fun row entry =>
    if row = column ∨ entry < column ∨ n < entry then swapped row entry
    else swapped row entry - swapped row column / swapped column column * swapped column entry

/-- **The first `columns` columns eliminated along given pivots**, in order, the pivot of column
`c` being `pivots c`. -/
def eliminatedAlong (n : ℕ) (pivots : ℕ → ℕ) (a : ℕ → ℕ → K) (columns : ℕ) : ℕ → ℕ → K :=
  (List.range columns).foldl (fun a column => eliminateColumnAt n a column (pivots column)) a

end Elimination

namespace PortBasis

variable [Add K] [Sub K] [Mul K] [Div K] [Zero K] [NatCast K] [Max K] [Neg K]
  (basis : PortBasis K φ ι) (ports : PortSettings K)

/-- **The weight of a port along given pivots**: a pressure port's value over the scale of
pressure, and for a speed port the last entry of its row of the system eliminated along the
pivots over its diagonal entry. -/
def weightAlong (pivots : ℕ → ℕ) (port : ℕ) : K :=
  if ports.speed port then
    let n := (speedPorts ports).length
    let row := (speedPorts ports).idxOf port
    let solved := eliminatedAlong n pivots (basis.portSystem ports) n
    solved row n / solved row row
  else ports.value port / basis.pressureScale

/-- **The pressure of a port along given pivots**, its weight in pascal. -/
def portPressureAlong (pivots : ℕ → ℕ) (port : ℕ) : K :=
  basis.weightAlong ports pivots port * basis.pressureScale

end PortBasis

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
  exact folded _ _ _ (by omega) (by omega) (Nat.le_refl column) column_lt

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

end Flow.Kernels

end MicroSimulator
