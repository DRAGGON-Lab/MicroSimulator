module

public import MicroSimulator.Mechanics.Contact.Problem.ShortStep /- IsSprings, near_springs -/

/-!
# Where a solve of the contact problem stops

A solve is iterated until every row is nearly at rest, and this module says what that is worth. The
test is a length `δ`, one for each part of the problem, `Colony.IsStopped`:

* a contact that pulls less than it can has a gap of at most `δ`, and no gap is closed by more;
* for a group of links the force is moved against its gap and held to what the links can carry, and
  this moves the point that they hold by at most `δ`;
* a *loose* group has no limit in the solve, and its gap is at most `δ`.

A loose group is a joint between two cells. A joint that is pulled past its strength lets go when
the step ends, and until then the solve lets it pull harder than that.

The multipliers at which a solve stops are near the springs of the model,
`Colony.abs_sub_le_of_isStopped`. For the links this takes an argument. Where the force is nearly
what the links can carry, the test may pass though the gap is long, so the multipliers themselves
need not be in balance with their gaps. The force after the test is, and it is near. A loose group
pulls harder than its spring in the model by what it is past its strength, and this enters the bound
as the length `ε`.
-/

@[expose] public section

open Matrix
open scoped RealInnerProductSpace

namespace MicroSimulator

namespace Colony

variable {ι l κ : Type*} [Fintype ι] [Fintype l] [Fintype κ]

/-- **A solve stops** at the multipliers `g`, for a test of the length `δ` and groups that are
`loose`. The test of a group of links moves its force by `a` per unit of the gap, for an `a` that is
no stiffer than the links. -/
structure IsStopped (colony : Colony ι l κ) (loose : l → Prop) (g : ι ⊕ l × Fin 3 → ℝ) (δ : ℝ) :
    Prop where
  /-- no contact pulls harder than it can -/
  pulls : ∀ j, -colony.hold j ≤ g (.inl j)
  /-- none is closed too far -/
  closed : ∀ j, -δ ≤ colony.problem.gap g (.inl j)
  /-- one that could pull harder is not open -/
  shut : ∀ j, -colony.hold j < g (.inl j) → colony.problem.gap g (.inl j) ≤ δ
  /-- links pull no harder than they can, and the test hardly moves their force -/
  rests : ∀ group, ¬ loose group → ‖groupForce g group‖ ≤ colony.capacity group ∧
    ∃ a > 0, (∀ axis, a * (colony.row (.inr (group, axis))).compliance ≤ 1) ∧
      ‖limited (colony.capacity group) (groupForce g group -
        a • groupForce (colony.problem.gap g) group) - groupForce g group‖ ≤ a * δ
  /-- a loose group is shut -/
  meets : ∀ group, loose group → ‖groupForce (colony.problem.gap g) group‖ ≤ δ

variable {colony : Colony ι l κ} {loose : l → Prop} {g g' s : ι ⊕ l × Fin 3 → ℝ}
  {A B D c₀ δ ε : ℝ}

/-- **Near multipliers open a row nearly as fast.** -/
theorem abs_opening_sub_le (bounded : colony.IsBounded s A c₀)
    (pushes : ∀ j b, ‖(colony.row j).force b‖ ≤ B ∧ ‖(colony.row j).torque b‖ ≤ B)
    (near : ∀ j, |g j - g' j| ≤ D) (j : ι ⊕ l × Fin 3) :
    |colony.opening g j - colony.opening g' j| ≤ Fintype.card κ * (2 * (B + A * A) *
      (Fintype.card (ι ⊕ l × Fin 3) * (A * D))) := by
  set n : ℝ := (Fintype.card (ι ⊕ l × Fin 3) : ℝ)
  simp only [opening]
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _
    (2 * (B + A * A) * (n * (A * D))) fun b _ => ?_).trans_eq
      (by rw [nsmul_eq_mul, Finset.card_univ]))
  obtain ⟨v, ω, growth, press⟩ := near_springs bounded near b
  obtain ⟨force, torque⟩ := pushes j b
  have B_nonneg : 0 ≤ B := (norm_nonneg _).trans force
  have A_nonneg : 0 ≤ A := (abs_nonneg _).trans (bounded.lever_le j b)
  have apart : ⟪(colony.row j).force b, colony.velocity g b⟫ +
        ⟪(colony.row j).torque b, colony.angularVelocity g b⟫ -
          (colony.row j).lever b * colony.lengthRate g b -
      (⟪(colony.row j).force b, colony.velocity g' b⟫ +
        ⟪(colony.row j).torque b, colony.angularVelocity g' b⟫ -
          (colony.row j).lever b * colony.lengthRate g' b) =
      ⟪(colony.row j).force b, colony.velocity g b - colony.velocity g' b⟫ +
        ⟪(colony.row j).torque b, colony.angularVelocity g b - colony.angularVelocity g' b⟫ -
          (colony.row j).lever b * (colony.lengthRate g b - colony.lengthRate g' b) := by
    rw [inner_sub_right, inner_sub_right]
    ring
  rw [apart]
  have first := (abs_real_inner_le_norm _ _).trans
    (mul_le_mul force v (norm_nonneg _) B_nonneg)
  have second := (abs_real_inner_le_norm _ _).trans
    (mul_le_mul torque ω (norm_nonneg _) B_nonneg)
  have rate : |colony.lengthRate g b - colony.lengthRate g' b| ≤
      A * (n * (A * D)) + A * (n * (A * D)) := by
    simp only [lengthRate]
    rw [sub_sub_sub_comm]
    exact (abs_sub _ _).trans (add_le_add growth press)
  have third := (abs_mul _ _).trans_le
    (mul_le_mul (bounded.lever_le j b) rate (abs_nonneg _) A_nonneg)
  refine (abs_sub _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add first second))
    third).trans_eq (by ring))

/-- **So they leave nearly the same gaps.** -/
theorem abs_gap_sub_le (bounded : colony.IsBounded s A c₀)
    (pushes : ∀ j b, ‖(colony.row j).force b‖ ≤ B ∧ ‖(colony.row j).torque b‖ ≤ B)
    (near : ∀ j, |g j - g' j| ≤ D) (j : ι ⊕ l × Fin 3) :
    |colony.problem.gap g j - colony.problem.gap g' j| ≤
      colony.h * (Fintype.card κ * (2 * (B + A * A) *
        (Fintype.card (ι ⊕ l × Fin 3) * (A * D)))) + (colony.row j).compliance * |g j - g' j| := by
  have split : colony.problem.gap g j - colony.problem.gap g' j =
      colony.h * (colony.opening g j - colony.opening g' j) +
        (colony.row j).compliance * (g j - g' j) := by
    rw [gap_problem, gap_problem]
    simp only [opening]
    ring
  rw [split]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul, abs_of_pos colony.h_pos]
    exact mul_le_mul_of_nonneg_left (abs_opening_sub_le bounded pushes near j) colony.h_pos.le
  · rw [abs_mul, abs_of_nonneg (colony.row j).compliance_nonneg]

/-- **The force of a loose group is nearly that of its spring** where the solve stops, whatever the
spring of the model is held to: what the row's spring takes up and its offset add to nothing, but
for the test and for what the substep opens. The multipliers are within `D` of the springs `s`. -/
theorem abs_offset_add_le (bounded : colony.IsBounded s A c₀)
    (pushes : ∀ j b, ‖(colony.row j).force b‖ ≤ B ∧ ‖(colony.row j).torque b‖ ≤ B)
    (stopped : colony.IsStopped loose g δ) (near : ∀ j, |g j - s j| ≤ D) {group : l}
    (free : loose group) (axis : Fin 3) :
    |(colony.row (.inr (group, axis))).offset +
      (colony.row (.inr (group, axis))).compliance * g (.inr (group, axis))| ≤
        δ + colony.h * (A + Fintype.card κ * (2 * (B + A * A) *
          (Fintype.card (ι ⊕ l × Fin 3) * (A * D)))) := by
  have gap := (PiLp.norm_apply_le (groupForce (colony.problem.gap g) group) axis).trans
    (stopped.meets group free)
  have opens := mul_le_mul_of_nonneg_left (abs_opening_sub_le bounded pushes near
    (.inr (group, axis))) colony.h_pos.le
  have springs := mul_le_mul_of_nonneg_left (bounded.opening_le (.inr (group, axis)))
    colony.h_pos.le
  rw [← abs_of_pos colony.h_pos, ← abs_mul, abs_of_pos colony.h_pos] at opens springs
  have split : (colony.row (.inr (group, axis))).offset +
      (colony.row (.inr (group, axis))).compliance * g (.inr (group, axis)) =
        colony.problem.gap g (.inr (group, axis)) -
          (colony.h * (colony.opening g (.inr (group, axis)) -
            colony.opening s (.inr (group, axis))) +
              colony.h * colony.opening s (.inr (group, axis))) := by
    rw [gap_problem]
    simp only [opening]
    ring
  rw [split, mul_add]
  refine (abs_sub _ _).trans (add_le_add gap ((abs_add_le _ _).trans ?_))
  linarith

/-- How much an error of the test becomes in the gaps. -/
noncomputable def stoppingFactor (rows cells A B c₀ : ℝ) : ℝ :=
  2 + cells * (2 * (B + A * A) * (rows * (A * c₀⁻¹)))

/-- **Where a solve stops, the multipliers are near the springs**, if each loose group is past its
strength by at most what stretches its spring by `ε`. -/
theorem abs_sub_le_of_isStopped (bounded : colony.IsBounded s A c₀) (c₀_pos : 0 < c₀)
    (pushes : ∀ j b, ‖(colony.row j).force b‖ ≤ B ∧ ‖(colony.row j).torque b‖ ≤ B)
    (h_le : colony.h ≤ 1) (stopped : colony.IsStopped loose g δ) (δ_nonneg : 0 ≤ δ)
    (ε_nonneg : 0 ≤ ε) (springs : colony.problem.IsSprings s fun j => (colony.row j).offset)
    (past : ∀ group, loose group → ∀ axis, |(colony.row (.inr (group, axis))).offset +
      (colony.row (.inr (group, axis))).compliance * s (.inr (group, axis))| ≤ ε)
    (j : ι ⊕ l × Fin 3) :
    |g j - s j| ≤ Fintype.card (ι ⊕ l × Fin 3) * (colony.h * A + ε +
      stoppingFactor (Fintype.card (ι ⊕ l × Fin 3)) (Fintype.card κ) A B c₀ * δ) / c₀ +
        c₀⁻¹ * δ := by
  classical
  have rests (group : l) : ∃ a > 0, (∀ axis, a * (colony.row (.inr (group, axis))).compliance ≤ 1) ∧
      (¬ loose group → ‖limited (colony.capacity group) (groupForce g group -
        a • groupForce (colony.problem.gap g) group) - groupForce g group‖ ≤ a * δ) := by
    by_cases free : loose group
    · refine ⟨(1 + ∑ axis, (colony.row (.inr (group, axis))).compliance)⁻¹, ?_, fun axis => ?_,
        fun held => absurd free held⟩
      · have := Finset.sum_nonneg fun axis (_ : axis ∈ Finset.univ) =>
          (colony.row (.inr (group, axis))).compliance_nonneg
        positivity
      · have some := Finset.sum_nonneg fun axis (_ : axis ∈ Finset.univ) =>
          (colony.row (.inr (group, axis))).compliance_nonneg
        have one := Finset.single_le_sum (fun axis _ =>
          (colony.row (.inr (group, axis))).compliance_nonneg) (Finset.mem_univ axis)
        exact (inv_mul_le_iff₀ (by positivity)).mpr (by linarith)
    · obtain ⟨-, a, a_pos, soft, moved⟩ := stopped.rests group free
      exact ⟨a, a_pos, soft, fun _ => moved⟩
  choose a a_pos soft moved using rests
  -- the multipliers after the test
  let after (group : l) : ℝ³ := if loose group then groupForce g group else
    limited (colony.capacity group) (groupForce g group -
      a group • groupForce (colony.problem.gap g) group)
  let g' : ι ⊕ l × Fin 3 → ℝ := Sum.elim (fun j => g (.inl j)) fun x => after x.1 x.2
  have after_le (group : l) : ‖after group - groupForce g group‖ ≤ a group * δ := by
    simp only [after]
    split_ifs with free
    · rw [sub_self, norm_zero]
      exact mul_nonneg (a_pos group).le δ_nonneg
    · exact moved group free
  have beside_row (group : l) (axis : Fin 3) :
      |g (.inr (group, axis)) - g' (.inr (group, axis))| ≤ a group * δ := by
    rw [abs_sub_comm]
    exact (PiLp.norm_apply_le (after group - groupForce g group) axis).trans (after_le group)
  have beside : ∀ j, |g j - g' j| ≤ c₀⁻¹ * δ
    | .inl j => by
      change |g (.inl j) - g (.inl j)| ≤ _
      rw [sub_self, abs_zero]
      positivity
    | .inr (group, axis) => by
      refine (beside_row group axis).trans (mul_le_mul_of_nonneg_right ?_ δ_nonneg)
      rw [← one_div, le_div_iff₀ c₀_pos]
      exact (mul_le_mul_of_nonneg_left (bounded.stiff _) (a_pos group).le).trans (soft group axis)
  have springy : ∀ j, (colony.row j).compliance * |g j - g' j| ≤ δ
    | .inl j => by
      change _ * |g (.inl j) - g (.inl j)| ≤ _
      rwa [sub_self, abs_zero, mul_zero]
    | .inr (group, axis) => by
      refine (mul_le_mul_of_nonneg_left (beside_row group axis)
        (colony.row _).compliance_nonneg).trans ?_
      rw [← mul_assoc, mul_comm _ (a group)]
      exact mul_le_of_le_one_left δ_nonneg (soft group axis)
  -- the same colony, whose loose groups carry what they do
  let wide : Colony ι l κ := { colony with
    capacity := fun group => if loose group then
      max (colony.capacity group) ‖groupForce g group‖ else colony.capacity group
    capacity_nonneg := fun group => by
      split_ifs
      exacts [le_max_of_le_right (norm_nonneg _), colony.capacity_nonneg group] }
  -- what balances the gaps at `g`
  let r : ι ⊕ l × Fin 3 → ℝ := Sum.elim
    (fun j => if -colony.hold j < g (.inl j) then -colony.problem.gap g (.inl j) else
      max 0 (-colony.problem.gap g (.inl j)))
    fun x => if loose x.1 then -colony.problem.gap g (.inr x) else
      ((a x.1)⁻¹ • (after x.1 - groupForce g x.1)) x.2
  have r_le : ∀ j, |r j| ≤ δ
    | .inl j => by
      simp only [r, Sum.elim_inl]
      split_ifs with pulls
      · rw [abs_neg]
        exact abs_le.mpr ⟨stopped.closed j, stopped.shut j pulls⟩
      · rw [abs_of_nonneg (le_max_left _ _)]
        exact max_le δ_nonneg (by linarith [stopped.closed j])
    | .inr (group, axis) => by
      simp only [r, Sum.elim_inr]
      split_ifs with free
      · rw [abs_neg]
        exact (PiLp.norm_apply_le (groupForce (colony.problem.gap g) group) axis).trans
          (stopped.meets group free)
      · refine (PiLp.norm_apply_le ((a group)⁻¹ • (after group - groupForce g group)) axis).trans ?_
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (a_pos group).le),
          inv_mul_le_iff₀ (a_pos group)]
        exact after_le group
  set P := Fintype.card κ * (2 * (B + A * A) * (Fintype.card (ι ⊕ l × Fin 3) * (A * c₀⁻¹)))
    with P_def
  have solution : wide.problem.IsSolutionWithin g' ((2 + P) * δ) := by
    refine ⟨⟨stopped.pulls, fun group => ?_⟩,
      fun j => colony.problem.gap g j - colony.problem.gap g' j + r j, fun j => ?_,
        fun q allowed => ?_⟩
    · change ‖after group‖ ≤ if loose group then _ else _
      simp only [after]
      split_ifs
      exacts [le_max_right _ _, norm_limited_le (colony.capacity_nonneg group)]
    · have change_le := abs_gap_sub_le bounded pushes beside j
      have shorter : colony.h * (Fintype.card κ * (2 * (B + A * A) *
          (Fintype.card (ι ⊕ l × Fin 3) * (A * (c₀⁻¹ * δ))))) ≤ P * δ := by
        have same : Fintype.card κ * (2 * (B + A * A) *
            (Fintype.card (ι ⊕ l × Fin 3) * (A * (c₀⁻¹ * δ)))) = P * δ := by
          rw [P_def]
          ring
        rw [same]
        refine mul_le_of_le_one_left ?_ h_le
        rw [← same]
        rcases isEmpty_or_nonempty κ with none | ⟨⟨b⟩⟩
        · simp
        have B_nonneg : 0 ≤ B := (norm_nonneg _).trans (pushes j b).1
        have A_nonneg : 0 ≤ A := (abs_nonneg _).trans (bounded.lever_le j b)
        positivity
      refine (abs_add_le _ _).trans ?_
      linarith [r_le j, springy j]
    · obtain ⟨q_pulls, q_carry⟩ := allowed
      have total : wide.problem.gap g' +
          (fun j => colony.problem.gap g j - colony.problem.gap g' j + r j) =
            colony.problem.gap g + r := by
        funext j
        change colony.problem.gap g' j + _ = _
        simp only [Pi.add_apply]
        ring
      rw [total, ContactProblem.work_eq]
      refine add_nonneg (Finset.sum_nonneg fun j _ => ?_) (Finset.sum_nonneg fun group _ => ?_)
      · change 0 ≤ (colony.problem.gap g (.inl j) + r (.inl j)) * (q (.inl j) - g (.inl j))
        simp only [r, Sum.elim_inl]
        split_ifs with pulls
        · rw [add_neg_cancel, zero_mul]
        · have least : g (.inl j) = -colony.hold j :=
            le_antisymm (not_lt.mp pulls) (stopped.pulls j)
          have : -colony.hold j ≤ q (.inl j) := q_pulls j
          refine mul_nonneg ?_ (by linarith)
          linarith [le_max_right 0 (-colony.problem.gap g (.inl j))]
      · have q_carry := q_carry group
        change ‖groupForce q group‖ ≤ if loose group then _ else _ at q_carry
        change 0 ≤ ⟪groupForce (colony.problem.gap g + r) group, groupForce q group - after group⟫
        split_ifs at q_carry with free
        · have none : groupForce (colony.problem.gap g + r) group = 0 := by
            ext axis
            simp [groupForce, r, free]
          rw [none, inner_zero_left]
        · have balance : groupForce (colony.problem.gap g + r) group =
              groupForce (colony.problem.gap g) group +
                (a group)⁻¹ • (after group - groupForce g group) := by
            ext axis
            simp [groupForce, r, free]
          have nearest := inner_sub_limited_nonpos (v := groupForce g group -
            a group • groupForce (colony.problem.gap g) group)
              (colony.capacity_nonneg group) q_carry
          have after_eq : after group = limited (colony.capacity group) (groupForce g group -
              a group • groupForce (colony.problem.gap g) group) := ite_eq_right free
          rw [← after_eq] at nearest
          have turned : groupForce g group - a group • groupForce (colony.problem.gap g) group -
              after group = -(a group • groupForce (colony.problem.gap g + r) group) := by
            rw [balance, smul_add, smul_smul, mul_inv_cancel₀ (a_pos group).ne', one_smul]
            abel
          rw [turned, inner_neg_left, real_inner_smul_left, neg_nonpos] at nearest
          exact (mul_nonneg_iff_of_pos_left (a_pos group)).mp nearest
  -- the springs of the model hold the loose groups nearly where they are
  let φ : ι ⊕ l × Fin 3 → ℝ := Sum.elim (fun j => (colony.row (.inl j)).offset) fun x =>
    if loose x.1 then -((colony.row (.inr x)).compliance * s (.inr x)) else
      (colony.row (.inr x)).offset
  have springs' : wide.problem.IsSprings s φ := by
    obtain ⟨⟨s_pulls, s_carry⟩, work⟩ := springs
    refine ⟨⟨s_pulls, fun group => ?_⟩, fun q allowed => ?_⟩
    · change _ ≤ if loose group then _ else _
      split_ifs
      exacts [(s_carry group).trans (le_max_left _ _), s_carry group]
    · obtain ⟨q_pulls, q_carry⟩ := allowed
      let q' : ι ⊕ l × Fin 3 → ℝ := Sum.elim (fun j => q (.inl j)) fun x =>
        if loose x.1 then s (.inr x) else q (.inr x)
      have along := work q' ⟨q_pulls, fun group => ?_⟩
      · refine along.trans_eq (Finset.sum_congr rfl fun j _ => ?_)
        rcases j with j | x
        · rfl
        · change ((colony.row (.inr x)).offset + (colony.row (.inr x)).compliance * s (.inr x)) *
              ((if loose x.1 then s (.inr x) else q (.inr x)) - s (.inr x)) =
            ((if loose x.1 then _ else _) + (colony.row (.inr x)).compliance * s (.inr x)) *
              (q (.inr x) - s (.inr x))
          split_ifs
          · rw [sub_self, mul_zero, neg_add_cancel, zero_mul]
          · rfl
      · have q_carry := q_carry group
        change _ ≤ if loose group then _ else _ at q_carry
        split_ifs at q_carry with free
        · have same : groupForce q' group = groupForce s group := by
            ext axis
            simp [groupForce, q', free]
          exact same ▸ s_carry group
        · have same : groupForce q' group = groupForce q group := by
            ext axis
            simp [groupForce, q', free]
          exact same ▸ q_carry
  have opens (j : ι ⊕ l × Fin 3) :
      |wide.problem.gap s j - φ j - wide.problem.c j * s j| ≤ colony.h * A + ε := by
    have added : wide.problem.gap s j - φ j - wide.problem.c j * s j =
        colony.h * colony.opening s j + ((colony.row j).offset - φ j) := by
      change colony.problem.gap s j - φ j - (colony.row j).compliance * s j = _
      rw [gap_problem]
      simp only [opening]
      ring
    rw [added]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_of_pos colony.h_pos]
      exact mul_le_mul_of_nonneg_left (bounded.opening_le j) colony.h_pos.le
    · rcases j with j | ⟨group, axis⟩
      · simpa [φ] using ε_nonneg
      · simp only [φ, Sum.elim_inr]
        split_ifs with free
        · rw [sub_neg_eq_add]
          exact past group free axis
        · rwa [sub_self, abs_zero]
  have near := ContactProblem.abs_sub_le solution springs' c₀_pos bounded.stiff opens j
  refine (_root_.abs_sub_le _ (g' j) _).trans ((add_le_add (beside j) near).trans_eq ?_)
  rw [add_comm, stoppingFactor]

end Colony

end MicroSimulator
