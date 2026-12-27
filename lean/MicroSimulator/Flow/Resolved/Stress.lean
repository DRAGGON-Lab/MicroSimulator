module

public import MicroSimulator.Flow.Resolved.Divergence /- D, G -/
public import MicroSimulator.Flow.Resolved.Poincare /- sum_sq_le, dotProduct_A -/
public import MicroSimulator.Flow.Resolved.StaggeredGrid /- G = -Dᵀ -/
public import MicroSimulator.Grid.Differences /- sign -/

/-!
# A small stress makes a small flow

Let `e` be a velocity on the faces that has no divergence and that some force `τ` drives. If `τ` is
small, so is `e`. But `τ` need not be small for that. A stress `s` between neighboring faces pulls
on each of them by `s / h`, which is large on a fine grid, and it pulls the two in opposite
directions. Its work on `e` is `s` times the difference of `e` between the two faces over `h`, and
the square of that difference is what viscosity takes. So a stress adds to `e` no more than its own
size, however fine the grid, `energy_le_of_stress`.

This is what lets the error of a solve be measured by the stress of the flow alone. Nothing is asked
of the derivatives of the stress, which have no bound near an edge where two walls meet.
-/

@[expose] public section

open Matrix
open MicroSimulator.Lattice (Direction)

namespace MicroSimulator.FluidGrid

variable {g : FluidGrid ℝ} {drag : g.shape.Face → ℝ}

/-- **A stress between the faces.** `s x d` is what pulls on the face `x` along the direction `d`,
and on the next face there the other way. At a port nothing pulls along the axis of the face. -/
structure IsStress (g : FluidGrid ℝ) (s : g.shape.Face → Direction → ℝ) : Prop where
  /-- two neighbors share the stress between them -/
  shared : ∀ x d y, g.carries x → g.carries y → Shape.step x d = some y → s y (d.1, !d.2) = s x d
  /-- there is none where nothing holds the face -/
  free : ∀ x d, g.carries x → Shape.step x d = none → g.holdToward x d = 0 → s x d = 0

/-- What stands on the pairs of neighbors that carry flow, by the first face and the direction. -/
private noncomputable def pairs (g : FluidGrid ℝ)
    (f : Direction → g.shape.Face → g.shape.Face → ℝ) : ℝ :=
  ∑ d, ∑ x, ∑ y, if Shape.step x d = some y ∧ g.carries x ∧ g.carries y then f d x y else 0

/-- Each pair can be counted from its other face. -/
private theorem pairs_reverse (f : Direction → g.shape.Face → g.shape.Face → ℝ) :
    pairs g f = pairs g fun d x y => f (d.1, !d.2) y x := by
  let reverse : Direction ≃ Direction :=
    ⟨fun d => (d.1, !d.2), fun d => (d.1, !d.2), fun d => by simp, fun d => by simp⟩
  unfold pairs
  refine (Fintype.sum_equiv reverse _ _ fun d => ?_).symm
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
  have back : Shape.step x d = some y ↔ Shape.step y (d.1, !d.2) = some x := Shape.step_symm
  simp only [reverse, Equiv.coe_fn_mk, back, and_comm (a := g.carries x = true)]

/-- What viscosity takes, by the pairs. -/
private theorem sum_w_eq (deep : ∀ axis, g.shape.dim axis ≠ 1) (e : g.shape.Face → ℝ) :
    ∑ x, ∑ y, g.w x y * (e x - e y) ^ 2 =
      pairs g fun d x y => (e x - e y) ^ 2 / g.h d.1 ^ 2 := by
  unfold pairs
  rw [Finset.sum_comm (s := (Finset.univ : Finset Direction))]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm (s := (Finset.univ : Finset Direction))]
  refine Finset.sum_congr rfl fun y _ => ?_
  unfold w
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun d _ => ?_
  simp only [deep d.1, ne_eq, not_false_eq_true, true_and]
  split_ifs
  · ring
  · ring

/-- **The work of a stress** is paid by viscosity and the walls, but for the squares of the
stress. -/
private theorem work_le (deep : ∀ axis, g.shape.dim axis ≠ 1) (h_pos : ∀ axis, 0 < g.h axis)
    {s : g.shape.Face → Direction → ℝ} (stress : g.IsStress s) {e : g.shape.Face → ℝ}
    (idle : ∀ x, g.carries x = false → e x = 0) :
    ∑ x, e x * ∑ d, Difference.sign d * s x d / g.h d.1 ≤
      (1 / 2 * ∑ x, ∑ y, g.w x y * (e x - e y) ^ 2 + ∑ x, g.hold x * e x ^ 2) / 4 +
        ∑ x, if g.carries x then ∑ d, s x d ^ 2 else 0 := by
  let pull (d : Direction) (x : g.shape.Face) : ℝ := Difference.sign d * s x d / g.h d.1
  let S : ℝ := pairs g fun d x _ => s x d ^ 2
  let walled (d : Direction) (x : g.shape.Face) : Prop :=
    g.carries x ∧ ∀ y, Shape.step x d = some y → g.carries y = false
  -- the pairs of neighbors, and the faces beside walls
  classical
  have split (f : Direction → g.shape.Face → ℝ) : ∑ d, ∑ x, (if g.carries x then f d x else 0) =
      (pairs g fun d x _ => f d x) + ∑ d, ∑ x, if walled d x then f d x else 0 := by
    unfold pairs
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases carries : g.carries x
    swap
    · simp [walled, carries]
    by_cases beside : walled d x
    · have none (y : g.shape.Face) :
          ¬(Shape.step x d = some y ∧ g.carries x ∧ g.carries y) := fun near => by
        simp [beside.2 y near.1] at near
      rw [Finset.sum_eq_zero fun y _ => ite_eq_right (none y)]
      simp [beside, carries]
    · obtain ⟨y, moved, carries'⟩ : ∃ y, Shape.step x d = some y ∧ g.carries y := by
        by_contra none
        push Not at none
        exact beside ⟨carries, fun y moved => by simpa using none y moved⟩
      simp only [moved, beside, carries, Option.some.injEq, true_and, ↓reduceIte, add_zero]
      rw [Finset.sum_eq_single y (fun z _ other => by simp [other.symm]) (by simp)]
      simp [carries']
  have total : ∑ x, e x * ∑ d, Difference.sign d * s x d / g.h d.1 =
      ∑ d, ∑ x, if g.carries x then e x * pull d x else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases carries : g.carries x
    · simp only [carries, ↓reduceIte, Finset.mul_sum, pull]
    · simp [idle x (by simpa using carries), carries]
  -- a pair is pulled apart
  have apart : (pairs g fun d x _ => e x * pull d x) =
      1 / 2 * pairs g fun d x y => (e x - e y) * pull d x := by
    have other : (pairs g fun d x _ => e x * pull d x) =
        pairs g fun d x y => -(e y * pull d x) := by
      rw [pairs_reverse]
      unfold pairs
      refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun x _ =>
        Finset.sum_congr rfl fun y _ => ?_
      split_ifs with near
      · have sign : Difference.sign (d.1, !d.2) = -Difference.sign d := by
          rcases d with ⟨axis, up | up⟩ <;> simp [Difference.sign]
        simp only [pull, stress.shared x d y near.2.1 near.2.2 near.1, sign]
        ring
      · rfl
    have both : (pairs g fun d x y => (e x - e y) * pull d x) =
        (pairs g fun d x _ => e x * pull d x) + pairs g fun d x y => -(e y * pull d x) := by
      unfold pairs
      simp only [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun x _ =>
        Finset.sum_congr rfl fun y _ => ?_
      split_ifs <;> ring
    rw [both, ← other]
    ring
  have sign_sq (d : Direction) : Difference.sign d ^ 2 = 1 := by
    rcases d with ⟨axis, up | up⟩ <;> simp [Difference.sign]
  have young (d : Direction) (x : g.shape.Face) (r : ℝ) :
      r * pull d x ≤ r ^ 2 / g.h d.1 ^ 2 / 4 + s x d ^ 2 := by
    have spacing := h_pos d.1
    have square := sq_nonneg (r / (2 * g.h d.1) - Difference.sign d * s x d)
    have expanded : (r / (2 * g.h d.1) - Difference.sign d * s x d) ^ 2 =
        r ^ 2 / g.h d.1 ^ 2 / 4 - r * pull d x + Difference.sign d ^ 2 * s x d ^ 2 := by
      simp only [pull]
      field_simp
      ring
    rw [expanded, sign_sq, one_mul] at square
    linarith
  have between : (pairs g fun d x _ => e x * pull d x) ≤
      1 / 2 * (∑ x, ∑ y, g.w x y * (e x - e y) ^ 2) / 4 + S / 2 := by
    rw [apart, sum_w_eq deep]
    have each : (pairs g fun d x y => (e x - e y) * pull d x) ≤
        (pairs g fun d x y => (e x - e y) ^ 2 / g.h d.1 ^ 2) / 4 + S := by
      simp only [S, pairs, Finset.sum_div, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun d _ => Finset.sum_le_sum fun x _ =>
        Finset.sum_le_sum fun y _ => ?_
      split_ifs
      · exact young d x _
      · simp
    linarith
  have S_nonneg : 0 ≤ S := Finset.sum_nonneg fun d _ => Finset.sum_nonneg fun x _ =>
    Finset.sum_nonneg fun y _ => by split_ifs <;> positivity
  have beside : (∑ d, ∑ x, if walled d x then e x * pull d x else 0) ≤
      (∑ x, g.hold x * e x ^ 2) / 4 + ∑ d, ∑ x, if walled d x then s x d ^ 2 else 0 := by
    have paid : ∑ x, g.hold x * e x ^ 2 =
        ∑ d, ∑ x, if g.carries x then g.holdToward x d / g.h d.1 ^ 2 * e x ^ 2 else 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases carries : g.carries x
      · simp only [hold, carries, ↓reduceIte, Finset.sum_mul]
      · simp [idle x (by simpa using carries), carries]
    rw [paid]
    simp only [Finset.sum_div, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun d _ => Finset.sum_le_sum fun x _ => ?_
    have held := holdToward_nonneg x d
    by_cases near : walled d x
    swap
    · simp only [near, ↓reduceIte, add_zero]
      split_ifs <;> positivity
    simp only [near, near.1, ↓reduceIte]
    by_cases none : g.holdToward x d = 0
    · -- nothing holds the face, so nothing pulls at it
      have port : Shape.step x d = Option.none := by
        cases moved : Shape.step x d with
        | none => rfl
        | some y =>
          unfold holdToward at none
          simp only [deep d.1, moved, near.2 y moved, Bool.false_eq_true, ↓reduceIte] at none
          split_ifs at none <;> norm_num at none
      simp [pull, stress.free x d near.1 port none, none]
    · have least : 1 ≤ g.holdToward x d := by
        revert none
        unfold holdToward
        cases Shape.step x d <;> dsimp only <;> split_ifs <;> intro none <;>
          first | exact absurd rfl none | norm_num
      refine (young d x (e x)).trans (add_le_add_left ?_ _)
      have := mul_le_mul_of_nonneg_right least
        (div_nonneg (sq_nonneg (e x)) (sq_nonneg (g.h d.1)))
      have same : g.holdToward x d / g.h d.1 ^ 2 * e x ^ 2 =
          g.holdToward x d * (e x ^ 2 / g.h d.1 ^ 2) := by ring
      rw [same]
      linarith
  have whole := split fun d x => s x d ^ 2
  have swapped : ∑ x, (if g.carries x then ∑ d, s x d ^ 2 else 0) =
      ∑ d, ∑ x, if g.carries x then s x d ^ 2 else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    split_ifs <;> simp
  rw [total, split fun d x => e x * pull d x, swapped, whole]
  change _ ≤ _ + (S + _)
  linarith

/-- **A small stress makes a small flow, whatever the grid.** Let the force on `e` be `β`, the pull
of the stress `s`, and a force `lag` besides. Then what viscosity and the walls take of `e`, half of
it, and what the drag takes, all of it, is bounded by the work of `lag`, by that of the pressure `q`
on the divergence of `e`, and by the squares of `β` and of `s`, with constants that do not depend on
the spacing. -/
theorem energy_le_of_stress {axis : Fin 3} (sheltered : g.IsSheltered axis)
    (deep : ∀ axis, g.shape.dim axis ≠ 1) (h_pos : ∀ axis, 0 < g.h axis)
    {e β lag : g.shape.Face → ℝ} {s : g.shape.Face → Direction → ℝ}
    (stress : g.IsStress s) {q : g.shape.Sites → ℝ} {H : ℝ}
    (idle : ∀ x, g.carries x = false → e x = 0)
    (balance : ∀ x, g.carries x →
      (g.A drag *ᵥ e + g.G *ᵥ q) x = β x + ∑ d, Difference.sign d * s x d / g.h d.1 + lag x)
    (H_pos : 0 < H) (height : (g.shape.dim axis + 1) * g.h axis ≤ H) :
    e ⬝ᵥ g.A 0 *ᵥ e / 2 + ∑ x, drag x * e x ^ 2 ≤
      H ^ 2 * (∑ x, if g.carries x then β x ^ 2 else 0) +
        (∑ x, if g.carries x then ∑ d, s x d ^ 2 else 0) + ∑ x, e x * lag x +
          (g.D *ᵥ e) ⬝ᵥ q := by
  -- the pressure works on the divergence alone
  have work : e ⬝ᵥ g.A drag *ᵥ e = ∑ x, e x * β x +
      ∑ x, e x * ∑ d, Difference.sign d * s x d / g.h d.1 + ∑ x, e x * lag x +
        (g.D *ᵥ e) ⬝ᵥ q := by
    have pressed : e ⬝ᵥ g.G *ᵥ q = -((g.D *ᵥ e) ⬝ᵥ q) := by
      unfold G
      rw [neg_mulVec, dotProduct_neg, mulVec_transpose, dotProduct_comm, ← dotProduct_mulVec,
        dotProduct_comm]
    calc e ⬝ᵥ g.A drag *ᵥ e = e ⬝ᵥ (g.A drag *ᵥ e + g.G *ᵥ q) + (g.D *ᵥ e) ⬝ᵥ q := by
          rw [dotProduct_add, pressed, neg_add_cancel_right]
      _ = ∑ x, e x * (g.A drag *ᵥ e + g.G *ᵥ q) x + (g.D *ᵥ e) ⬝ᵥ q := rfl
      _ = _ := by
        congr 1
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun x _ => ?_
        by_cases carries : g.carries x
        · rw [balance x carries, mul_add, mul_add]
        · simp [idle x (by simpa using carries)]
  set E := e ⬝ᵥ g.A 0 *ᵥ e with E_def
  have E_eq : E = 1 / 2 * ∑ x, ∑ y, g.w x y * (e x - e y) ^ 2 + ∑ x, g.hold x * e x ^ 2 := by
    rw [E_def, dotProduct_A]
    simp [dragOn]
  have E_nonneg : 0 ≤ E := by
    rw [E_eq]
    exact add_nonneg (mul_nonneg (by norm_num) (Finset.sum_nonneg fun x _ =>
      Finset.sum_nonneg fun y _ => mul_nonneg (w_nonneg x y) (sq_nonneg _)))
        (Finset.sum_nonneg fun x _ => mul_nonneg (hold_nonneg x) (sq_nonneg _))
  have taken : e ⬝ᵥ g.A drag *ᵥ e = E + ∑ x, drag x * e x ^ 2 := by
    rw [E_eq, dotProduct_A, add_assoc, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases carries : g.carries x
    · simp only [dragOn, carries, ↓reduceIte]
      ring
    · simp [idle x (by simpa using carries)]
  have squares : ∑ x, e x ^ 2 ≤ H ^ 2 * E := by
    refine (sum_sq_le sheltered (h_pos axis) (fun _ => le_rfl) idle).trans
      (mul_le_mul_of_nonneg_right ?_ E_nonneg)
    have := (h_pos axis).le
    exact pow_le_pow_left₀ (by positivity) height 2
  have pulled := work_le deep h_pos stress idle
  rw [← E_eq] at pulled
  have forced : ∑ x, e x * β x ≤
      H ^ 2 * (∑ x, if g.carries x then β x ^ 2 else 0) + (∑ x, e x ^ 2) / (4 * H ^ 2) := by
    rw [Finset.mul_sum, Finset.sum_div, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun x _ => ?_
    by_cases carries : g.carries x
    swap
    · simp [idle x (by simpa using carries), carries]
    simp only [carries, ↓reduceIte]
    have square := sq_nonneg (H * β x - e x / (2 * H))
    have expanded : (H * β x - e x / (2 * H)) ^ 2 =
        H ^ 2 * β x ^ 2 - e x * β x + e x ^ 2 / (4 * H ^ 2) := by
      field_simp
      ring
    rw [expanded] at square
    linarith
  have quarter : (∑ x, e x ^ 2) / (4 * H ^ 2) ≤ E / 4 := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  linarith

end MicroSimulator.FluidGrid
