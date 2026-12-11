module

public import MicroSimulator.Spec.Flow.Ports /- swapRows, PortBasis.portSystem -/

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

`Theory.Flow.PortElimination` proves that with the pivots `pivotRow` chooses, these are the
`eliminated` and `weight` of `Ports`, and that with any pivots from the diagonal down whose
entries are not zero the weights solve the system, so that every speed port carries its stated
mean speed. `Contract.Flow.PortElimination` bounds the function's rounding along the pivots and
shows that rounding does not change a pivot that a case is clear of.

The engine solves the system in `combine_port_flows`, in `cpp/core/flow_grid.hpp`, on the host in
binary64, for every backend; `superpose_port_flows` holds the same elimination for a solve that
keeps no basis.
-/

@[expose] public section

namespace MicroSimulator

namespace Spec.Flow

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

end Spec.Flow

end MicroSimulator
