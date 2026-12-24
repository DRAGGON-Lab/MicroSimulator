module

public import MicroSimulator.Foundations.Calculus /- ℝ³ -/
public import MicroSimulator.Mechanics.Contact.Problem.Complementarity /- ContactProblem, IsSolution -/
public import MicroSimulator.Mechanics.Contact.Problem.ProjectedStep /- contactProjected -/
public import Mathlib.Analysis.InnerProductSpace.PiL2 /- EuclideanSpace -/

/-!
# The forces that contacts and links may carry

A contact pushes without limit. It pulls only where the two cells hold on to each other, and then
at most with their *hold* `H`, so its multiplier is at least `-H`. A wall and two cells that do not
hold on to each other have `H = 0`, and their contact never pulls.

A group of links holds a point with three rows, one along each axis, and what its links can carry
limits the *magnitude* of the force the three make together. The limit is the same in every
direction, which a bound on each row by itself would not be: along a diagonal three rows bounded one
by one would carry `√3` times as much as along an axis.

The *allowed* multipliers of a colony are therefore

  `g_j ≥ -H_j` for every contact `j`,   `|G_l| ≤ S_l` for the force `G_l` of every group `l`,

where `H_j` is the hold of the contact and `S_l` is the capacity of the group of links. They form a
closed convex set that holds the multiplier zero, as `Complementarity` asks.

## The conditions of a solution

The set is a product over contacts and groups, so the single condition of `Complementarity`
splits into one for each. A contact has three conditions: it pulls no harder than its hold, its gap
does not close past zero, and its gap is zero unless it pulls with its whole hold,

  `-H_j ≤ g_j`,   `0 ≤ gap_j`,   `(g_j + H_j) gap_j = 0`.

With no hold they are the classical conditions of a contact. The gap counts what the contact's
spring of compliance `c` stretches by, so two cells whose contact holds are at most `c H_j` apart
(`isSolution_stretch_le`), and two that come further apart are pulled with the whole hold
(`isSolution_pull_eq`). A group has

  `0 ≤ gap_l · (F - G_l)`   for every force `F` with `|F| ≤ S_l`:

its gap is zero unless the force is at the limit, and there the gap points against the force.

## The limited step

A force `v` is *held to the limit* `S` by shortening it and keeping its direction,

  `limited(v) = v` if `|v| ≤ S`,   `(S / |v|) v` if not,

which is the nearest force within the limit. The projected step of a group moves its force against
its gap and holds the result to the limit. Like the step of a contact it rests exactly at the
conditions of a solution, so the projected step of the whole colony, of any positive length, rests
exactly at solutions.
-/

@[expose] public section

open Matrix
open scoped RealInnerProductSpace

namespace MicroSimulator

/-! ## A force held to a limit -/

section Limited

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {S : ℝ} {v w G : E}

/-- **A force held to a limit** `S` on its magnitude, with its direction kept. -/
noncomputable def limited (S : ℝ) (v : E) : E :=
  if ‖v‖ ≤ S then v else (S / ‖v‖) • v

/-- **A limited force is within the limit.** -/
theorem norm_limited_le (S_nonneg : 0 ≤ S) : ‖limited S v‖ ≤ S := by
  unfold limited
  split_ifs with within
  · exact within
  · have v_pos : 0 < ‖v‖ := S_nonneg.trans_lt (not_le.mp within)
    rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ v_pos.ne']

/-- **A limited force is the nearest one within the limit**: what the limit takes off points away
from every force within it. -/
theorem inner_sub_limited_nonpos (S_nonneg : 0 ≤ S) (within_w : ‖w‖ ≤ S) :
    ⟪v - limited S v, w - limited S v⟫ ≤ 0 := by
  unfold limited
  split_ifs with within
  · rw [sub_self, inner_zero_left]
  · have v_pos : 0 < ‖v‖ := S_nonneg.trans_lt (not_le.mp within)
    have share_le : S / ‖v‖ ≤ 1 := (div_le_one v_pos).mpr (not_le.mp within).le
    have along : ⟪v, w⟫ ≤ S * ‖v‖ := by
      have product := real_inner_le_norm v w
      nlinarith [norm_nonneg v]
    have taken : v - (S / ‖v‖) • v = (1 - S / ‖v‖) • v := by module
    have own : S / ‖v‖ * ‖v‖ ^ 2 = S * ‖v‖ := by field_simp
    rw [taken, real_inner_smul_left, inner_sub_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, own]
    exact mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)

/-- **The limited step rests exactly at the conditions of a solution.** For a step of positive
length, moving a force `v` against its gap `G` and holding it to the limit leaves it where it is
exactly when it is within the limit and its gap does no negative work toward any other that is. -/
theorem limited_step_eq_self_iff {length : ℝ} (length_pos : 0 < length) (S_nonneg : 0 ≤ S) :
    limited S (v - length • G) = v ↔ ‖v‖ ≤ S ∧ ∀ F : E, ‖F‖ ≤ S → 0 ≤ ⟪G, F - v⟫ := by
  constructor
  · intro rests
    refine ⟨rests ▸ norm_limited_le S_nonneg, fun F within_F => ?_⟩
    have nearest := inner_sub_limited_nonpos (v := v - length • G) S_nonneg within_F
    rw [rests, sub_sub_cancel_left, inner_neg_left, real_inner_smul_left, neg_nonpos] at nearest
    exact (mul_nonneg_iff_of_pos_left length_pos).mp nearest
  · rintro ⟨within, work⟩
    set moved := limited S (v - length • G) with moved_def
    have nearest := inner_sub_limited_nonpos (v := v - length • G) S_nonneg within
    rw [← moved_def] at nearest
    have toward := work moved (norm_limited_le S_nonneg)
    have split : v - length • G - moved = (v - moved) - length • G := by abel
    have turned : ⟪G, moved - v⟫ = -⟪G, v - moved⟫ := by rw [← inner_neg_right, neg_sub]
    rw [split, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq] at nearest
    have still : ‖v - moved‖ ^ 2 ≤ 0 := by nlinarith
    have same : v - moved = 0 := by
      rw [← norm_eq_zero]
      exact pow_eq_zero_iff two_ne_zero |>.mp (le_antisymm still (sq_nonneg _))
    exact (sub_eq_zero.mp same).symm

end Limited

/-! ## The allowed multipliers -/

variable {ι l : Type*}

/-- **The force of a group of links**, from the multipliers of its three rows. -/
noncomputable def groupForce (g : ι ⊕ l × Fin 3 → ℝ) (group : l) : ℝ³ :=
  WithLp.toLp 2 fun axis => g (.inr (group, axis))

/-- **The multipliers that contacts `ι` and groups of links `l` may have**, for the hold `H` of each
contact and the capacity `S` of each group: no contact pulls harder than its hold, and no group
carries more than its capacity. -/
def allowedForces (H : ι → ℝ) (S : l → ℝ) : Set (ι ⊕ l × Fin 3 → ℝ) :=
  {g | (∀ j, -H j ≤ g (.inl j)) ∧ ∀ group, ‖groupForce g group‖ ≤ S group}

variable {H : ι → ℝ} {S : l → ℝ}

/-- The allowed multipliers form a convex set. -/
theorem convex_allowedForces : Convex ℝ (allowedForces H S) := by
  rintro g ⟨push, carry⟩ g' ⟨push', carry'⟩ a b a_nonneg b_nonneg sum_one
  refine ⟨fun j => ?_, fun group => ?_⟩
  · have mixed := add_le_add (mul_le_mul_of_nonneg_left (push j) a_nonneg)
      (mul_le_mul_of_nonneg_left (push' j) b_nonneg)
    calc -H j = a * -H j + b * -H j := by rw [← add_mul, sum_one, one_mul]
      _ ≤ _ := mixed
  · have mixed : groupForce (a • g + b • g') group =
        a • groupForce g group + b • groupForce g' group := rfl
    have ball := convex_closedBall (0 : ℝ³) (S group)
    rw [mixed, ← mem_closedBall_zero_iff]
    exact ball (mem_closedBall_zero_iff.mpr (carry group))
      (mem_closedBall_zero_iff.mpr (carry' group)) a_nonneg b_nonneg sum_one

/-- The allowed multipliers form a closed set. -/
theorem isClosed_allowedForces : IsClosed (allowedForces H S) := by
  have push : IsClosed {g : ι ⊕ l × Fin 3 → ℝ | ∀ j, -H j ≤ g (.inl j)} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun j => isClosed_le continuous_const (continuous_apply _)
  have carry : IsClosed {g : ι ⊕ l × Fin 3 → ℝ | ∀ group, ‖groupForce g group‖ ≤ S group} := by
    simp only [Set.ofPred_forall]
    refine isClosed_iInter fun group => isClosed_le ?_ continuous_const
    unfold groupForce
    fun_prop
  exact push.inter carry

/-- No force is allowed. -/
theorem zero_mem_allowedForces (H_nonneg : ∀ j, 0 ≤ H j) (S_nonneg : ∀ group, 0 ≤ S group) :
    0 ∈ allowedForces H S := by
  refine ⟨fun j => neg_nonpos.mpr (H_nonneg j), fun group => ?_⟩
  have none : groupForce (0 : ι ⊕ l × Fin 3 → ℝ) group = 0 := rfl
  rw [none, norm_zero]
  exact S_nonneg group

/-! ## The conditions of a solution, contact by contact and group by group -/

namespace ContactProblem

variable {κ : Type*} [Fintype ι] [Fintype l] [Fintype κ]
  {problem : ContactProblem (ι ⊕ l × Fin 3) κ} {g : ι ⊕ l × Fin 3 → ℝ}

/-- Work over the rows is work over the contacts and over the groups. -/
private theorem work_eq (G d : ι ⊕ l × Fin 3 → ℝ) :
    G ⬝ᵥ d = ∑ j, G (.inl j) * d (.inl j) + ∑ group, ⟪groupForce G group, groupForce d group⟫ := by
  simp only [dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type, groupForce,
    PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  simp only [mul_comm]

/-- **The conditions of a solution.** An allowed multiplier solves the problem exactly when every
contact has the conditions of its hold and the gap of every group of links does no negative work
toward any force within the group's capacity. -/
theorem isSolution_iff_limits
    (limits : problem.allowed = allowedForces H S) :
    problem.IsSolution g ↔
      (∀ j, -H j ≤ g (.inl j) ∧ 0 ≤ problem.gap g (.inl j) ∧
        (g (.inl j) + H j) * problem.gap g (.inl j) = 0) ∧
      ∀ group, ‖groupForce g group‖ ≤ S group ∧ ∀ F : ℝ³, ‖F‖ ≤ S group →
        0 ≤ ⟪groupForce (problem.gap g) group, F - groupForce g group⟫ := by
  classical
  constructor
  · rintro ⟨within, work⟩
    rw [limits] at within work
    obtain ⟨push, carry⟩ := within
    have contact : ∀ j x, -H j ≤ g (.inl j) + x → 0 ≤ problem.gap g (.inl j) * x := by
      intro j x pushes
      have along := work (g + Pi.single (.inl j) x) ⟨fun k => ?_, fun group => ?_⟩
      · rwa [add_sub_cancel_left, dotProduct_single] at along
      · by_cases same : k = j
        · subst same
          simpa using pushes
        · simpa [same] using push k
      · have unchanged : groupForce (g + Pi.single (.inl j) x) group = groupForce g group := by
          ext axis
          simp [groupForce]
        rw [unchanged]
        exact carry group
    refine ⟨fun j => ⟨push j, ?_, ?_⟩, fun group => ⟨carry group, fun F within_F => ?_⟩⟩
    · simpa using contact j 1 (by linarith [push j])
    · have up := contact j (g (.inl j) + H j) (by linarith [push j])
      have down := contact j (-(g (.inl j) + H j)) (by linarith)
      linarith
    · let g' : ι ⊕ l × Fin 3 → ℝ := Sum.elim (fun j => g (.inl j))
        fun x => if x.1 = group then F x.2 else g (.inr x)
      have forces : ∀ other, groupForce g' other =
          if other = group then F else groupForce g other := by
        intro other
        ext axis
        by_cases same : other = group <;> simp [groupForce, g', same]
      have along := work g' ⟨push, fun other => ?_⟩
      · have difference : ∀ other, groupForce (g' - g) other =
            if other = group then F - groupForce g group else 0 := by
          intro other
          have apart : groupForce (g' - g) other = groupForce g' other - groupForce g other := rfl
          rw [apart, forces]
          split_ifs with same
          · rw [same]
          · exact sub_self _
        have contacts : ∀ j, (g' - g) (.inl j) = 0 := fun j => sub_self _
        rw [work_eq] at along
        simpa [contacts, difference, apply_ite] using along
      · rw [forces]
        split_ifs with same
        · rw [same]
          exact within_F
        · exact carry other
  · rintro ⟨contact, group⟩
    refine ⟨limits ▸ ⟨fun j => (contact j).1, fun each => (group each).1⟩, fun g' within' => ?_⟩
    rw [limits] at within'
    obtain ⟨push', carry'⟩ := within'
    rw [work_eq]
    refine add_nonneg (Finset.sum_nonneg fun j _ => ?_) (Finset.sum_nonneg fun each _ => ?_)
    · obtain ⟨-, gap_nonneg, complementary⟩ := contact j
      have product := mul_nonneg gap_nonneg (neg_le_iff_add_nonneg.mp (push' j))
      simp only [Pi.sub_apply, mul_sub]
      linarith
    · exact (group each).2 _ (carry' each)

/-- **The projected step rests exactly at solutions.** A multiplier solves the problem exactly when
the projected step, of any positive length, leaves every contact and every group of links where it
is. -/
theorem isSolution_iff_fixedPoint (S_nonneg : ∀ group, 0 ≤ S group)
    (limits : problem.allowed = allowedForces H S) {length : ℝ} (length_pos : 0 < length) :
    problem.IsSolution g ↔
      (∀ j, contactProjected (g (.inl j)) (problem.gap g (.inl j)) length (-H j : ℝ) ⊤ =
        g (.inl j)) ∧
      ∀ group, limited (S group)
        (groupForce g group - length • groupForce (problem.gap g) group) = groupForce g group := by
  rw [isSolution_iff_limits limits]
  refine and_congr (forall_congr' fun j => ?_) (forall_congr' fun group =>
    (limited_step_eq_self_iff length_pos (S_nonneg group)).symm)
  rw [contactProjected_eq_self_iff length_pos le_top]
  constructor
  · rintro ⟨push, gap_nonneg, complementary⟩
    refine ⟨⟨EReal.coe_le_coe_iff.mpr push, le_top⟩, fun _ => gap_nonneg, fun pushing => ?_⟩
    have pushing : 0 < g (.inl j) + H j := neg_lt_iff_pos_add.mp (EReal.coe_lt_coe_iff.mp pushing)
    exact ((mul_eq_zero.mp complementary).resolve_left pushing.ne').le
  · rintro ⟨⟨push, -⟩, gap_nonneg, gap_nonpos⟩
    have push : -H j ≤ g (.inl j) := EReal.coe_le_coe_iff.mp push
    have gap_nonneg := gap_nonneg (EReal.coe_lt_top _)
    refine ⟨push, gap_nonneg, ?_⟩
    rcases push.eq_or_lt with none | pushing
    · rw [← none, neg_add_cancel, zero_mul]
    · rw [le_antisymm (gap_nonpos (EReal.coe_lt_coe_iff.mpr pushing)) gap_nonneg, mul_zero]

/-- **A contact that comes open is pulled with its whole hold.** -/
theorem isSolution_pull_eq (limits : problem.allowed = allowedForces H S)
    (solution : problem.IsSolution g) {j : ι} (opens : 0 < problem.gap g (.inl j)) :
    g (.inl j) = -H j := by
  obtain ⟨-, -, complementary⟩ := ((isSolution_iff_limits limits).mp solution).1 j
  exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp complementary).resolve_right opens.ne')

/-- **A contact that holds stretches by at most what its hold stretches its spring.** The distance
between the cells is the gap less the spring's part `c g` of it. -/
theorem isSolution_stretch_le (limits : problem.allowed = allowedForces H S)
    (solution : problem.IsSolution g) {j : ι} (holds : problem.gap g (.inl j) = 0) :
    problem.gap g (.inl j) - problem.c (.inl j) * g (.inl j) ≤ problem.c (.inl j) * H j := by
  obtain ⟨pull, -, -⟩ := ((isSolution_iff_limits limits).mp solution).1 j
  rw [holds, zero_sub, ← mul_neg]
  exact mul_le_mul_of_nonneg_left (neg_le.mp pull) (problem.c_nonneg _)

end ContactProblem

end MicroSimulator
