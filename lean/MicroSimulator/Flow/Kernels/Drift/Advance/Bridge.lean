module

public import MicroSimulator.Flow.Kernels.Drift.Advance.Spec /- Flow.Kernels.advance -/
public import MicroSimulator.Flow.Kernels.Drift.Rates.Bridge /- Vec.toE, velocityField,
normalized_eq -/

/-!
# The drift advance of the specification is the drift of `Drift`

`Flow.Kernels.advance` specifies the drift advance over any arithmetic, as the kernels evaluate
it, with the kernel's choices of each substep taken as an argument. `Drift` states the pieces of
the drift over `ℝ`, and `Flow.Kernels.Drift.Rates.Bridge` joins the derivative, the normalization,
and the turning rate of the specification to them. This module proves, over `ℝ` with `Real.sqrt` for
the root, what the advance is relied on for.

* *A substep is a midpoint substep.* A substep that succeeds moves the center to the midpoint
  substep `midpointStep` of the sampled velocity, of the length the schedule gives: the first
  length its limit sets, halved as many times as it says. Its axis is the axis plus the length
  times the turning rate at the midpoint, normalized, `driftNormalized`, a unit vector; the
  turning rate is Jeffery's by `turning_eq_jefferyRate`.
* *A kept substep is within its limits.* Where the kernel's test keeps a length `h` with the
  derivative `m` at its midpoint, the substep moves the center by `h |u_m|`, at most `c D`, for
  the tolerance `c`; and where the cell turns, `h |ṗ_m|` is at most `c Θ`.
* *The substeps cover the step.* With the limit the kernel chooses, `limitOf`, a substep's first
  length is at most what remains, so a positive length taken from it, halved or not, is too, and
  what remains falls by exactly that length. A schedule that follows the kernel's limits
  therefore leaves what remained less the sum of its lengths, `elapsed`; where it ends with
  nothing left, the substeps cover the whole step.

The halvings are `halved_eq`: `n` halvings of `h` give `h (1/2)ⁿ`.
-/

@[expose] public section

open scoped RealInnerProductSpace

namespace MicroSimulator

open Numerics

namespace Flow.Kernels

open Engine

open Flow.Kernels Engine

/-- **Halving `n` times** is a product with `(1/2)ⁿ`. -/
theorem halved_eq (step : ℝ) (n : ℕ) : halved step n = step * (1 / 2) ^ n := by
  induction n generalizing step with
  | zero => simp [halved]
  | succ n ih =>
    rw [halved, ih, Engine.half]
    ring

/-- **A halved length that is not negative** is at most the length. -/
theorem halved_le {step : ℝ} (step_nonneg : 0 ≤ step) (n : ℕ) : halved step n ≤ step := by
  rw [halved_eq]
  exact mul_le_of_le_one_right step_nonneg (pow_le_one₀ (by norm_num) (by norm_num))

/-- **The length of a vector** of the specification is the norm of its point. -/
theorem vlength_eq (v : Vec ℝ) : vlength Real.sqrt v = ‖v.toE‖ := by
  rw [vlength, dot_self_eq, Real.sqrt_sq (norm_nonneg _)]

/-- **A vector with a direction** is not zero: its dot product with itself is not zero. -/
theorem toE_ne_zero_of_dot {v : Vec ℝ} (direction : dot v v ≠ 0) : v.toE ≠ 0 := by
  intro zero
  apply direction
  rw [dot_self_eq, zero, norm_zero]
  ring

variable (floor : ℝ → ℕ) (data : DriftData ℝ) (solid : Engine.SiteField data.shape Bool)
  (faces : Engine.FaceField data.shape ℝ) (limits : Limits ℝ) (shape : ℝ)

/-- **The halvings of a length** that succeed give the halved length. -/
theorem shrink_eq_ok {state : Carried ℝ} {begin : Derivative ℝ} :
    ∀ {n : ℕ} {step kept : ℝ},
      shrink floor data solid faces Real.sqrt limits shape state begin n step = .ok kept →
        kept = halved step n
  | 0, step, kept, succeeded => by
    simp only [shrink, Except.ok.injEq] at succeeded
    rw [← succeeded, halved]
  | n + 1, step, kept, succeeded => by
    unfold shrink at succeeded
    split at succeeded
    · cases succeeded
    · dsimp only at succeeded
      split_ifs at succeeded
      rw [shrink_eq_ok succeeded, halved]

/-- **The length a substep takes**: the first length its limit sets, halved as many times as the
schedule says. -/
noncomputable def substepLength (state : Carried ℝ) (choice : Substep) : ℝ :=
  let begin := startOf floor data solid faces limits shape state
  halved (candidate Real.sqrt limits state begin choice.limit) choice.halvings

/-- **What a substep that succeeds is made of**: the derivative at the midpoint of its length,
which is positive, and the new center, axis, and remainder. -/
structure SubstepParts (state : Carried ℝ) (choice : Substep) (next : Carried ℝ) : Prop where
  /-- the trial of the length succeeds -/
  trial_ok : ∃ middle,
    trial floor data solid faces Real.sqrt limits shape state
      (startOf floor data solid faces limits shape state)
      (substepLength floor data solid faces limits shape state choice) = .ok middle ∧
    next.position = vadd state.position
      (vscale middle.velocity (substepLength floor data solid faces limits shape state choice)) ∧
    next.direction = normalized Real.sqrt (vadd state.direction
      (vscale middle.orientation (substepLength floor data solid faces limits shape state choice)))
  /-- the length is positive -/
  length_pos : 0 < substepLength floor data solid faces limits shape state choice
  /-- the new axis has a direction -/
  direction : dot next.direction next.direction ≠ 0
  /-- what remains is the rest where it is positive, and zero otherwise -/
  remaining : next.remaining =
    let rest := state.remaining - substepLength floor data solid faces limits shape state choice
    if 0 < rest then rest else 0

/-- **A substep that succeeds** is made of its parts. -/
theorem substepParts {state : Carried ℝ} {choice : Substep} {next : Carried ℝ}
    (succeeded : substep floor data solid faces Real.sqrt limits shape state choice = .ok next) :
    SubstepParts floor data solid faces limits shape state choice next := by
  unfold substep at succeeded
  dsimp only at succeeded
  split at succeeded
  · cases succeeded
  · rename_i kept shrunk
    have length : kept = substepLength floor data solid faces limits shape state choice :=
      shrink_eq_ok floor data solid faces limits shape shrunk
    subst length
    split at succeeded
    · cases succeeded
    · rename_i middle tried
      split at succeeded
      · cases succeeded
      · rename_i positive
        split at succeeded
        · cases succeeded
        · rename_i direction
          simp only [Except.ok.injEq] at succeeded
          subst succeeded
          exact ⟨⟨middle, tried, rfl, rfl⟩, not_not.mp positive, by simpa using direction,
            rfl⟩

/-- **The midpoint of a trial is half a length** along the velocity at the start. -/
theorem trial_velocity {state : Carried ℝ} {step : ℝ} {middle : Derivative ℝ}
    (tried : trial floor data solid faces Real.sqrt limits shape state
      (startOf floor data solid faces limits shape state) step = .ok middle) :
    middle.velocity.toE = velocityField floor data solid faces
      (state.position.toE +
        (step / 2) • velocityField floor data solid faces state.position.toE) := by
  unfold trial at tried
  dsimp only at tried
  split_ifs at tried
  simp only [Except.ok.injEq] at tried
  subst tried
  have back : ofE state.position.toE = state.position := rfl
  have shift : (vadd state.position (vscale (startOf floor data solid faces limits shape
      state).velocity (step * Engine.half))).toE = state.position.toE + (step / 2) •
      velocityField floor data solid faces state.position.toE := by
    simp only [velocityField, back]
    ext i
    fin_cases i <;> simp [vadd, vscale, Vec.toE, Engine.half, startOf, derivative] <;> ring
  rw [← shift]
  rfl

/-- **A substep is a midpoint substep**: the center it moves to is the midpoint substep of the
sampled velocity, of the substep's length. -/
theorem substep_position {state : Carried ℝ} {choice : Substep} {next : Carried ℝ}
    (succeeded : substep floor data solid faces Real.sqrt limits shape state choice = .ok next) :
    next.position.toE = midpointStep (velocityField floor data solid faces)
      (substepLength floor data solid faces limits shape state choice) state.position.toE := by
  obtain ⟨⟨middle, tried, position, _⟩, _, _, _⟩ :=
    substepParts floor data solid faces limits shape succeeded
  rw [position, midpointStep, ← trial_velocity floor data solid faces limits shape tried]
  ext i
  fin_cases i <;> simp [vadd, vscale, Vec.toE] <;> ring

/-- **The axis after a substep** is the axis plus the length times the turning rate at the
midpoint, normalized, and a unit vector. -/
theorem substep_direction {state : Carried ℝ} {choice : Substep} {next : Carried ℝ}
    (succeeded : substep floor data solid faces Real.sqrt limits shape state choice = .ok next) :
    ∃ middle, trial floor data solid faces Real.sqrt limits shape state
        (startOf floor data solid faces limits shape state)
        (substepLength floor data solid faces limits shape state choice) = .ok middle ∧
      next.direction.toE = driftNormalized (state.direction.toE +
        substepLength floor data solid faces limits shape state choice •
          middle.orientation.toE) ∧
      ‖next.direction.toE‖ = 1 := by
  obtain ⟨⟨middle, tried, _, direction⟩, _, has_direction, _⟩ :=
    substepParts floor data solid faces limits shape succeeded
  have sum : (vadd state.direction (vscale middle.orientation
      (substepLength floor data solid faces limits shape state choice))).toE =
      state.direction.toE +
        substepLength floor data solid faces limits shape state choice •
          middle.orientation.toE := by
    ext i
    fin_cases i <;> simp [vadd, vscale, Vec.toE, mul_comm]
  have normalized_toE : next.direction.toE = driftNormalized (state.direction.toE +
      substepLength floor data solid faces limits shape state choice •
        middle.orientation.toE) := by
    rw [direction, normalized_eq, sum]
  refine ⟨middle, tried, normalized_toE, ?_⟩
  have not_zero : state.direction.toE +
      substepLength floor data solid faces limits shape state choice •
        middle.orientation.toE ≠ 0 := by
    intro zero
    apply toE_ne_zero_of_dot has_direction
    rw [normalized_toE, zero, driftNormalized_zero]
  rw [normalized_toE]
  exact norm_driftNormalized not_zero

/-- **A kept length moves the center by at most `c D`**: the distance a substep of a kept length
moves the center is the length times the speed at the midpoint, which the test bounds. -/
theorem moved_le_of_accepts {tolerance step : ℝ} {position : Vec ℝ} {middle : Derivative ℝ}
    (step_pos : 0 < step) (kept : accepts Real.sqrt limits tolerance step middle = true) :
    ‖(vadd position (vscale middle.velocity step)).toE - position.toE‖ ≤
      limits.distance * tolerance := by
  have moved : (vadd position (vscale middle.velocity step)).toE - position.toE =
      step • middle.velocity.toE := by
    ext i
    fin_cases i <;> simp [vadd, vscale, Vec.toE, mul_comm]
  have test : step * vlength Real.sqrt middle.velocity ≤ limits.distance * tolerance := by
    simp only [accepts, Bool.and_eq_true, decide_eq_true_eq] at kept
    exact kept.1
  rw [moved, norm_smul, Real.norm_eq_abs, abs_of_pos step_pos, ← vlength_eq]
  exact test

/-- **A kept length turns the axis by at most `c Θ`**: where the cell turns, the length times the
turning rate at the midpoint is within the test's bound. -/
theorem turned_le_of_accepts {tolerance step : ℝ} {middle : Derivative ℝ}
    (turns : limits.rotates = true) (kept : accepts Real.sqrt limits tolerance step middle = true) :
    step * ‖middle.orientation.toE‖ ≤ limits.rotation * tolerance := by
  simp only [accepts, turns, Bool.not_true, Bool.false_or, Bool.and_eq_true,
    decide_eq_true_eq] at kept
  rw [← vlength_eq]
  exact kept.2

/-- **The first length the kernel's limit sets is at most what remains.** -/
theorem candidate_limitOf_le (state : Carried ℝ) (begin : Derivative ℝ) :
    candidate Real.sqrt limits state begin (limitOf Real.sqrt limits state begin) ≤
      state.remaining := by
  unfold limitOf
  dsimp only
  by_cases moving : 0 < vlength Real.sqrt begin.velocity ∧
      limits.distance / vlength Real.sqrt begin.velocity < state.remaining
  · simp only [moving, and_self, ↓reduceIte]
    split_ifs with turned
    · exact turned.2.le.trans moving.2.le
    · exact moving.2.le
  · simp only [moving, ↓reduceIte]
    split_ifs with turned
    · exact turned.2.le
    · exact le_rfl

/-- **A substep with the kernel's limit leaves what remained less its length**, which is at most
what remained. -/
theorem substep_remaining {state : Carried ℝ} {choice : Substep} {next : Carried ℝ}
    (succeeded : substep floor data solid faces Real.sqrt limits shape state choice = .ok next)
    (kernel_limit : choice.limit = limitOf Real.sqrt limits state
      (startOf floor data solid faces limits shape state)) :
    next.remaining =
        state.remaining - substepLength floor data solid faces limits shape state choice ∧
      0 ≤ next.remaining := by
  obtain ⟨_, length_pos, _, remaining⟩ :=
    substepParts floor data solid faces limits shape succeeded
  have first_le := candidate_limitOf_le limits state
    (startOf floor data solid faces limits shape state)
  rw [← kernel_limit] at first_le
  have length_le : substepLength floor data solid faces limits shape state choice ≤
      state.remaining := by
    have first_nonneg : 0 ≤ candidate Real.sqrt limits state
        (startOf floor data solid faces limits shape state) choice.limit := by
      by_contra negative
      have halved_neg : substepLength floor data solid faces limits shape state choice < 0 := by
        simp only [substepLength, halved_eq]
        exact mul_neg_of_neg_of_pos (not_le.mp negative) (by positivity)
      linarith
    exact (halved_le first_nonneg choice.halvings).trans first_le
  rw [remaining]
  simp only
  split_ifs with rest_pos
  · exact ⟨rfl, rest_pos.le⟩
  · exact ⟨by linarith, le_rfl⟩

/-- **A schedule follows the kernel's limits**: each substep's limit is the one the kernel
chooses from what the cell carries at its start. -/
def FollowsLimits : List Substep → Carried ℝ → Prop
  | [], _ => True
  | choice :: rest, state =>
    choice.limit = limitOf Real.sqrt limits state
      (startOf floor data solid faces limits shape state) ∧
    match substep floor data solid faces Real.sqrt limits shape state choice with
    | .ok next => FollowsLimits rest next
    | .error _ => True

/-- **The time a schedule covers**: the sum of the lengths of its substeps that succeed. -/
noncomputable def elapsed : List Substep → Carried ℝ → ℝ
  | [], _ => 0
  | choice :: rest, state =>
    match substep floor data solid faces Real.sqrt limits shape state choice with
    | .ok next => substepLength floor data solid faces limits shape state choice + elapsed rest next
    | .error _ => 0

/-- **The substeps cover the step**: a schedule that follows the kernel's limits and succeeds
leaves what remained less the time it covers. -/
theorem carry_remaining :
    ∀ {index : ℕ} {schedule : List Substep} {state last : Carried ℝ},
      carry floor data solid faces Real.sqrt limits shape index schedule state = .ok last →
      FollowsLimits floor data solid faces limits shape schedule state →
      last.remaining = state.remaining - elapsed floor data solid faces limits shape schedule state
  | _, [], state, last, succeeded, _ => by
    simp only [carry, Except.ok.injEq] at succeeded
    subst succeeded
    simp [elapsed]
  | index, choice :: rest, state, last, succeeded, follows => by
    unfold carry at succeeded
    split_ifs at succeeded
    split at succeeded
    · cases succeeded
    · rename_i next stepped
      obtain ⟨kernel_limit, follows_rest⟩ := follows
      rw [stepped] at follows_rest
      have rest_remaining := carry_remaining succeeded follows_rest
      have this_remaining := (substep_remaining floor data solid faces limits shape stepped
        kernel_limit).1
      simp only [elapsed, stepped]
      rw [rest_remaining, this_remaining]
      ring

end Flow.Kernels

end MicroSimulator
