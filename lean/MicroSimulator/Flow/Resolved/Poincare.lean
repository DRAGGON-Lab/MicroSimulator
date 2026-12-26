module

public import MicroSimulator.Flow.Resolved.Momentum /- A, hold -/
public import Mathlib.Algebra.BigOperators.Field /- a sum over a number -/
public import Mathlib.Algebra.Order.Chebyshev /- a square of a sum -/

/-!
# The walls hold the flow, on every grid alike

Between a floor and a ceiling that a fluid clings to, its velocity cannot be large without being
sheared. On the grid this is Poincaré's inequality for the momentum operator,

  `u · u ≤ H² (u · A u)`,

where `H` is what the grid measures from the floor to the ceiling, `sum_sq_le`. The constant is a
length of the device and does not change as the grid is refined. So the flow that a force drives is
no larger on a fine grid than on a coarse one, and a small error in the force makes a small error in
the flow, however fine the grid is.

The proof walks from each face toward the ceiling, one spacing at a time. The velocity of the face
is the sum of the jumps on the way, where the last is that from the last face to the wall. Each jump
over `h` is paid for in `u · A u`, by viscosity between two faces and by the hold of the wall at the
end, and no jump is met by more than the faces of one line.

The walls need not be a floor and a ceiling. All that is asked is an axis that no port lies across,
`IsSheltered`, and solids may stand anywhere between.
-/

@[expose] public section

open Matrix

namespace MicroSimulator.FluidGrid

variable {g : FluidGrid ℝ} {drag u : g.shape.Face → ℝ}

/-- **An axis with walls at both ends**: it is more than one site deep, and no fluid crosses the
edge of the grid along it. -/
structure IsSheltered (g : FluidGrid ℝ) (axis : Fin 3) : Prop where
  /-- viscosity acts along the axis -/
  deep : g.shape.dim axis ≠ 1
  /-- a face that carries flow along the axis is not at the edge of the grid -/
  closed : ∀ x, g.carries x → x.1 = axis → ∀ up, Shape.step x (axis, up) ≠ none

/-- **The energy of the momentum operator**: what viscosity takes between two faces, and what the
walls and the drag take at each. -/
theorem dotProduct_A (u : g.shape.Face → ℝ) : u ⬝ᵥ g.A drag *ᵥ u =
    1 / 2 * ∑ x, ∑ y, g.w x y * (u x - u y) ^ 2 + ∑ x, (g.hold x + g.dragOn drag x) * u x ^ 2 := by
  rw [A, add_mulVec, add_mulVec, dotProduct_add, dotProduct_add,
    WeightedGraph.dotProduct_laplacian w_symm, add_assoc]
  congr 1
  simp only [dotProduct, mulVec_diagonal, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun x _ => by ring

/-- What stands one step away from the faces adds up to no more than what stands on them. -/
private theorem sum_step_le (d : Lattice.Direction) {T : g.shape.Face → ℝ} (nonneg : ∀ x, 0 ≤ T x) :
    ∑ x : g.shape.Face, (Shape.step x d).elim 0 T ≤ ∑ x, T x := by
  have picked (x : g.shape.Face) :
      (Shape.step x d).elim 0 T = ∑ y, if Shape.step x d = some y then T y else 0 := by
    cases Shape.step x d <;> simp
  simp only [picked]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun y _ => ?_
  have back (x : g.shape.Face) :
      Shape.step x d = some y ↔ Shape.step y (d.1, !d.2) = some x := Shape.step_symm
  simp only [back]
  cases Shape.step y (d.1, !d.2) <;> simp [nonneg y]

/-- The face that is `n` steps away in a direction, if there is one. -/
private def walk (d : Lattice.Direction) : ℕ → g.shape.Face → Option g.shape.Face
  | 0, x => some x
  | n + 1, x => (Shape.step x d).bind (walk d n)

/-- The same of what stands `n` steps away. -/
private theorem sum_walk_le (d : Lattice.Direction) {T : g.shape.Face → ℝ}
    (nonneg : ∀ x, 0 ≤ T x) (n : ℕ) : ∑ x, (walk d n x).elim 0 T ≤ ∑ x, T x := by
  induction n generalizing T with
  | zero => simp [walk]
  | succ n previous =>
    have shifted (x : g.shape.Face) : (walk d (n + 1) x).elim 0 T =
        (Shape.step x d).elim 0 fun y => (walk d n y).elim 0 T := by
      rw [walk]
      cases Shape.step x d <;> rfl
    simp only [shifted]
    refine (sum_step_le d fun y => ?_).trans (previous nonneg)
    cases walk d n y <;> simp [nonneg]

/-- The jump of the velocity from a face to the next, or to the wall. -/
private def jump (u : g.shape.Face → ℝ) (d : Lattice.Direction) (x : g.shape.Face) : ℝ :=
  u x - (Shape.step x d).elim 0 u

/-- A velocity is at most the sum of the jumps on the way, and the velocity at its end. -/
private theorem abs_le_sum_jump (d : Lattice.Direction) (n : ℕ) (x : g.shape.Face) :
    |u x| ≤ ∑ j ∈ Finset.range n, (walk d j x).elim 0 (fun y => |jump u d y|) +
      (walk d n x).elim 0 fun y => |u y| := by
  induction n generalizing x with
  | zero => simp [walk]
  | succ n previous =>
    have first : |u x| ≤ |jump u d x| + (Shape.step x d).elim 0 fun y => |u y| := by
      have split : u x = jump u d x + (Shape.step x d).elim 0 u := by
        unfold jump
        ring
      refine (congrArg _ split).le.trans ((abs_add_le _ _).trans (add_le_add_right ?_ _))
      cases Shape.step x d <;> simp
    rw [Finset.sum_range_succ']
    cases moved : Shape.step x d with
    | none =>
      simp only [moved, Option.elim_none, add_zero] at first
      simpa [walk, moved] using first
    | some y =>
      simp only [moved, Option.elim_some] at first
      have rest := previous y
      simp only [walk, moved, Option.bind_some, Option.elim_some]
      linarith

/-- No walk along an axis is as long as the grid. -/
private theorem walk_eq_none {axis : Fin 3} (n : ℕ) (x : g.shape.Face)
    (far : g.shape.faceDim x.1 axis ≤ Lattice.coordinate x.2 axis + n) :
    walk (axis, true) n x = none := by
  induction n generalizing x with
  | zero =>
    obtain ⟨c, ⟨a, a_lt⟩, ⟨b, b_lt⟩, ⟨e, e_lt⟩⟩ := x
    exfalso
    fin_cases axis <;> simp [Lattice.coordinate] at far <;> omega
  | succ n previous =>
    rw [walk]
    cases moved : Shape.step x (axis, true) with
    | none => rfl
    | some y =>
      refine previous y ?_
      obtain ⟨k, shifted, rfl⟩ := Option.map_eq_some_iff.mp moved
      have next : Lattice.coordinate k axis = Lattice.coordinate x.2 axis + 1 := by
        obtain ⟨c, a, b, e⟩ := x
        fin_cases axis <;> simp only [Lattice.shift, Option.map_eq_some_iff] at shifted <;>
          obtain ⟨m, up, rfl⟩ := shifted <;>
          simpa [Lattice.coordinate] using finShift_eq_some.mp up
      simp only [next]
      omega

/-- **What a wall does to a face beside it** along a sheltered axis is at least `1 / h²`. -/
private theorem one_le_holdToward {axis : Fin 3} (sheltered : g.IsSheltered axis) {up : Bool}
    {x : g.shape.Face} (carries : g.carries x)
    (ends : ∀ y, Shape.step x (axis, up) = some y → g.carries y = false) :
    1 ≤ g.holdToward x (axis, up) := by
  unfold holdToward
  rw [ite_eq_right sheltered.deep]
  cases moved : Shape.step x (axis, up) with
  | none =>
    have across : axis ≠ x.1 := fun same => sheltered.closed x carries same.symm up moved
    simp [across]
  | some y =>
    simp only [ends y moved, Bool.false_eq_true, ↓reduceIte]
    split_ifs <;> norm_num

/-- No direction counts for less than nothing. -/
theorem holdToward_nonneg (x : g.shape.Face) (d : Lattice.Direction) : 0 ≤ g.holdToward x d := by
  unfold holdToward
  cases Shape.step x d <;> dsimp only <;> split_ifs <;> norm_num

/-- **The jumps are paid for** by viscosity and the walls. -/
private theorem sum_jump_sq_le {axis : Fin 3} (sheltered : g.IsSheltered axis)
    (idle : ∀ x, g.carries x = false → u x = 0) :
    ∑ x, jump u (axis, true) x ^ 2 / g.h axis ^ 2 ≤
      1 / 2 * ∑ x, ∑ y, g.w x y * (u x - u y) ^ 2 + ∑ x, g.hold x * u x ^ 2 := by
  -- between two faces that carry flow, and at the walls above and below
  let between (up : Bool) (x y : g.shape.Face) : ℝ :=
    if Shape.step x (axis, up) = some y ∧ g.carries x ∧ g.carries y then
      1 / g.h axis ^ 2 * (u x - u y) ^ 2 else 0
  let held (up : Bool) (x : g.shape.Face) : ℝ :=
    if g.carries x then g.holdToward x (axis, up) / g.h axis ^ 2 * u x ^ 2 else 0
  have between_nonneg (up : Bool) (x y : g.shape.Face) : 0 ≤ between up x y := by
    simp only [between]
    split_ifs <;> positivity
  have held_nonneg (up : Bool) (x : g.shape.Face) : 0 ≤ held up x := by
    simp only [held]
    have := holdToward_nonneg x (axis, up)
    split_ifs <;> positivity
  have each (x : g.shape.Face) : jump u (axis, true) x ^ 2 / g.h axis ^ 2 ≤
      ∑ y, between true x y + held true x + (Shape.step x (axis, true)).elim 0 (held false) := by
    have others : 0 ≤ ∑ y, between true x y := Finset.sum_nonneg fun y _ => between_nonneg _ x y
    have here := held_nonneg true x
    have inverse : 0 ≤ 1 / g.h axis ^ 2 := by positivity
    cases moved : Shape.step x (axis, true) with
    | none =>
      simp only [jump, moved, Option.elim_none, sub_zero, add_zero]
      by_cases carries : g.carries x
      · have wall := one_le_holdToward sheltered (up := true) carries (by simp [moved])
        have paid := mul_le_mul_of_nonneg_right wall (mul_nonneg inverse (sq_nonneg (u x)))
        have same : held true x = g.holdToward x (axis, true) * (1 / g.h axis ^ 2 * u x ^ 2) := by
          simp only [held, carries, ↓reduceIte]
          ring
        rw [same]
        refine le_trans (le_of_eq ?_) (paid.trans (le_add_of_nonneg_left others))
        ring
      · rw [idle x (by simpa using carries)]
        simpa using add_nonneg others here
    | some y =>
      have there := held_nonneg false y
      simp only [jump, moved, Option.elim_some]
      by_cases carries : g.carries x <;> by_cases carries' : g.carries y
      · have one : ∑ z, between true x z = 1 / g.h axis ^ 2 * (u x - u y) ^ 2 := by
          rw [Finset.sum_eq_single y (fun z _ other => by simp [between, moved, other.symm])
            (by simp)]
          simp [between, moved, carries, carries']
        rw [one]
        have same : (u x - u y) ^ 2 / g.h axis ^ 2 = 1 / g.h axis ^ 2 * (u x - u y) ^ 2 := by ring
        linarith
      · have wall := one_le_holdToward sheltered (up := true) carries fun z here => by
          obtain rfl := Option.some.inj (moved.symm.trans here)
          simpa using carries'
        have paid := mul_le_mul_of_nonneg_right wall (mul_nonneg inverse (sq_nonneg (u x)))
        have same : held true x = g.holdToward x (axis, true) * (1 / g.h axis ^ 2 * u x ^ 2) := by
          simp only [held, carries, ↓reduceIte]
          ring
        have zero : (u x - u y) ^ 2 / g.h axis ^ 2 = 1 * (1 / g.h axis ^ 2 * u x ^ 2) := by
          rw [idle y (by simpa using carries')]
          ring
        rw [zero]
        linarith
      · have wall := one_le_holdToward sheltered (up := false) carries' fun z here => by
          have back : Shape.step y (axis, false) = some x := Shape.step_symm.mp moved
          obtain rfl := Option.some.inj (back.symm.trans here)
          simpa using carries
        have paid := mul_le_mul_of_nonneg_right wall (mul_nonneg inverse (sq_nonneg (u y)))
        have same : held false y =
            g.holdToward y (axis, false) * (1 / g.h axis ^ 2 * u y ^ 2) := by
          simp only [held, carries', ↓reduceIte]
          ring
        have zero : (u x - u y) ^ 2 / g.h axis ^ 2 = 1 * (1 / g.h axis ^ 2 * u y ^ 2) := by
          rw [idle x (by simpa using carries)]
          ring
        rw [zero]
        linarith
      · rw [idle x (by simpa using carries), idle y (by simpa using carries')]
        simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div]
        positivity
  refine (Finset.sum_le_sum fun x _ => each x).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, add_assoc]
  refine add_le_add ?_ ?_
  · -- each pair is counted from both of its faces
    have mirrored : ∑ x, ∑ y, between false x y = ∑ x, ∑ y, between true x y := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
      have back : Shape.step x (axis, false) = some y ↔ Shape.step y (axis, true) = some x :=
        Shape.step_symm
      simp only [between, back, and_comm (a := g.carries x = true), sub_sq_comm (u x)]
    have pairs (x y : g.shape.Face) :
        between true x y + between false x y ≤ g.w x y * (u x - u y) ^ 2 := by
      have some_of : ∑ up : Bool, (if g.shape.dim axis ≠ 1 ∧ Shape.step x (axis, up) = some y ∧
          g.carries x ∧ g.carries y then 1 / g.h axis ^ 2 else 0) ≤ g.w x y := by
        unfold w
        rw [Fintype.sum_prod_type]
        exact Finset.single_le_sum (f := fun a => ∑ up : Bool, if g.shape.dim a ≠ 1 ∧
          Shape.step x (a, up) = some y ∧ g.carries x ∧ g.carries y then 1 / g.h a ^ 2 else 0)
          (fun a _ => Finset.sum_nonneg fun up _ => by split_ifs <;> positivity)
          (Finset.mem_univ axis)
      refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right some_of (sq_nonneg _))
      simp only [between, sheltered.deep, ne_eq, not_false_eq_true, true_and, Fintype.sum_bool,
        add_mul, ite_mul, zero_mul]
    have total := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) => Finset.sum_le_sum
      fun y (_ : y ∈ Finset.univ) => pairs x y
    simp only [Finset.sum_add_distrib] at total
    linarith
  · refine (add_le_add le_rfl (sum_step_le (axis, true) (held_nonneg false))).trans ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun x _ => ?_
    simp only [held, hold]
    split_ifs with carries
    · rw [← add_mul]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      rw [Fintype.sum_prod_type]
      refine le_trans (le_of_eq ?_) (Finset.single_le_sum
        (f := fun a => ∑ up : Bool, g.holdToward x (a, up) / g.h a ^ 2)
        (fun a _ => Finset.sum_nonneg fun up _ =>
          div_nonneg (holdToward_nonneg x (a, up)) (sq_nonneg _)) (Finset.mem_univ axis))
      simp
    · simp only [add_zero, one_mul]
      positivity

/-- **Poincaré's inequality on the grid.** Along a sheltered axis that the grid measures as `H`, a
velocity that vanishes on the faces without flow has `Σ u² ≤ H² (u · A u)`. -/
theorem sum_sq_le {axis : Fin 3} (sheltered : g.IsSheltered axis) (h_pos : 0 < g.h axis)
    (drag_nonneg : ∀ x, 0 ≤ drag x) (idle : ∀ x, g.carries x = false → u x = 0) :
    ∑ x, u x ^ 2 ≤ ((g.shape.dim axis + 1) * g.h axis) ^ 2 * (u ⬝ᵥ g.A drag *ᵥ u) := by
  set N := g.shape.dim axis + 1 with N_def
  let d : Lattice.Direction := (axis, true)
  have each (x : g.shape.Face) :
      u x ^ 2 ≤ N * ∑ j ∈ Finset.range N, (walk d j x).elim 0 fun y => jump u d y ^ 2 := by
    have way := abs_le_sum_jump (u := u) d N x
    rw [walk_eq_none N x (by unfold Shape.faceDim; split_ifs <;> omega), Option.elim_none,
      add_zero] at way
    rw [← sq_abs]
    refine (pow_le_pow_left₀ (abs_nonneg _) way 2).trans ?_
    have squares := sq_sum_le_card_mul_sum_sq (s := Finset.range N)
      (f := fun j => (walk d j x).elim 0 fun y => |jump u d y|)
    rw [Finset.card_range] at squares
    refine squares.trans (le_of_eq (congrArg _ (Finset.sum_congr rfl fun j _ => ?_)))
    cases walk d j x <;> simp
  have total : ∑ x, u x ^ 2 ≤ N ^ 2 * ∑ x, jump u d x ^ 2 := by
    refine (Finset.sum_le_sum fun x _ => each x).trans ?_
    rw [← Finset.mul_sum, Finset.sum_comm, sq, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    refine (Finset.sum_le_sum fun j _ => sum_walk_le d (fun x => sq_nonneg _) j).trans ?_
    simp
  have paid := sum_jump_sq_le sheltered idle
  have dragged : ∑ x, g.hold x * u x ^ 2 ≤ ∑ x, (g.hold x + g.dragOn drag x) * u x ^ 2 := by
    refine Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    have : 0 ≤ g.dragOn drag x := by
      unfold dragOn
      split_ifs
      exacts [drag_nonneg x, le_rfl]
    linarith
  rw [dotProduct_A]
  rw [← Finset.sum_div] at paid
  have scaled := (div_le_iff₀ (pow_pos h_pos 2)).mp (paid.trans (add_le_add_right dragged _))
  calc ∑ x, u x ^ 2 ≤ (N : ℝ) ^ 2 * ∑ x, jump u d x ^ 2 := total
    _ ≤ (N : ℝ) ^ 2 * _ := mul_le_mul_of_nonneg_left scaled (sq_nonneg _)
    _ = _ := by
      rw [N_def]
      push_cast
      ring

end MicroSimulator.FluidGrid
