module

public import Mathlib.Algebra.BigOperators.Fin /- Fin.sum_univ_three -/
public import Mathlib.Data.Fintype.Prod /- Fintype (Fin 3 × Bool) -/
public import Mathlib.Tactic.FinCases /- fin_cases -/

/-!
# The lattice

A grid is a rectangular *lattice* of `nx × ny × nz` points. A *step* goes from a point to the next
along an axis, up or down, where there is a point to step to. A step can be retraced, which is why
the operators built from steps are symmetric.
-/

@[expose] public section

namespace MicroSimulator

/-- **The lattice** of `nx × ny × nz` sites. -/
abbrev Lattice (nx ny nz : ℕ) : Type :=
  Fin nx × Fin ny × Fin nz

/-- **A step along a line** of `n` sites, up or down, where there is a site to step to. -/
def finShift {n : ℕ} (i : Fin n) (up : Bool) : Option (Fin n) :=
  if up then (if h : i.val + 1 < n then some ⟨i.val + 1, h⟩ else none)
  else (if h : 0 < i.val then some ⟨i.val - 1, by omega⟩ else none)

/-- A step up lands one site higher, and a step down one site lower. -/
theorem finShift_eq_some {n : ℕ} {i j : Fin n} {up : Bool} :
    finShift i up = some j ↔ if up then j.val = i.val + 1 else j.val + 1 = i.val := by
  unfold finShift
  cases up
  · simp only [Bool.false_eq_true, ↓reduceIte]
    split_ifs with h
    · simp only [Option.some.injEq, Fin.ext_iff]
      omega
    · simp only [false_iff]
      omega
  · simp only [↓reduceIte]
    split_ifs with h
    · simp only [Option.some.injEq, Fin.ext_iff]
      omega
    · simp only [false_iff]
      have := j.isLt
      omega

/-- A step can be retraced: stepping up from `i` reaches `j` exactly when stepping down from `j`
reaches `i`. -/
theorem finShift_symm {n : ℕ} {i j : Fin n} {up : Bool} :
    finShift i up = some j ↔ finShift j (!up) = some i := by
  rw [finShift_eq_some, finShift_eq_some]
  cases up <;> simp <;> omega

namespace Lattice

variable {nx ny nz : ℕ}

/-- **A step on the lattice** along an axis, up or down, where there is a site to step to. -/
def shift (i : Lattice nx ny nz) (axis : Fin 3) (up : Bool) : Option (Lattice nx ny nz) :=
  match axis with
  | 0 => (finShift i.1 up).map fun k => (k, i.2.1, i.2.2)
  | 1 => (finShift i.2.1 up).map fun k => (i.1, k, i.2.2)
  | 2 => (finShift i.2.2 up).map fun k => (i.1, i.2.1, k)

/-- A step on the lattice can be retraced. -/
theorem shift_symm {i j : Lattice nx ny nz} {axis : Fin 3} {up : Bool} :
    shift i axis up = some j ↔ shift j axis (!up) = some i := by
  obtain ⟨i0, i1, i2⟩ := i
  obtain ⟨j0, j1, j2⟩ := j
  fin_cases axis <;>
    simp only [shift, Option.map_eq_some_iff, Prod.mk.injEq] <;>
    constructor
  all_goals first
    | (rintro ⟨k, moved, rfl, rfl, rfl⟩
       exact ⟨_, finShift_symm.mp moved, rfl, rfl, rfl⟩)
    | (rintro ⟨k, moved, rfl, rfl, rfl⟩
       exact ⟨_, finShift_symm.mpr moved, rfl, rfl, rfl⟩)

/-- **The six directions** of a step: an axis, and up or down. -/
abbrev Direction : Type := Fin 3 × Bool

/-- **The sum over the six directions**, written out for numbers that only have an addition. -/
def sumDirections {K : Type*} [Add K] (f : Direction → K) : K :=
  f (0, false) + f (0, true) + f (1, false) + f (1, true) + f (2, false) + f (2, true)

/-- The sum over the six directions is the sum over them. -/
theorem sumDirections_eq {K : Type*} [AddCommMonoid K] (f : Direction → K) :
    sumDirections f = ∑ d, f d := by
  simp [sumDirections, Fintype.sum_prod_type, Fin.sum_univ_three, add_comm, ← add_assoc]

/-- **The coordinates of a point** of a lattice, along each axis. -/
def coordinate {nx ny nz : ℕ} (i : Lattice nx ny nz) : Fin 3 → ℕ
  | 0 => i.1.val
  | 1 => i.2.1.val
  | 2 => i.2.2.val

end Lattice

end MicroSimulator
