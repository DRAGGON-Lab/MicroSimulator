module

public import Mathlib.Basic.Real.Basic /- ℝ -/
public import Mathlib.Analysis.SpecificLimits.Basic /- pow_unbounded_of_one_lt -/
public import Mathlib.Order.Lattice.Nat /- the least natural number of a set -/

/-!
# The length of a step in time

The flux of momentum is taken from the steps before, so a step may not carry the fluid far. The
*Courant number* `c`, one half unless stated, limits how many spacings `h` the fastest fluid moves,
and a fluid whose greatest speed is `s` may take a step of at most `c h / s`.

The steps have to end on the end of the duration `T`, so the step is `T` halved until it is within
the limit, `T / 2ᵏ` for the least such `k`. Then `2ᵏ` steps cover the duration exactly, the fluid
moves at most `c h` in each, and a step twice as long would break the limit.

The greatest speed is read anew before every step, so the steps of one duration differ, and the last
is cut to what remains. A cut only shortens a step and keeps the limit.
-/

@[expose] public section

namespace MicroSimulator

/-- **The limit on a step**, `c h / s`, or the whole duration for a fluid at rest. -/
noncomputable def stepLimit (c h s T : ℝ) : ℝ := if 0 < s then c * h / s else T

/-- **The halvings of a duration**: the least `k` with `T / 2ᵏ` within the limit. -/
noncomputable def stepHalvings (T limit : ℝ) : ℕ := sInf {k : ℕ | T / 2 ^ k ≤ limit}

/-- **The length of a step**: the duration halved until it is within the limit. -/
noncomputable def stepLength (T limit : ℝ) : ℝ := T / 2 ^ stepHalvings T limit

variable {c h s T limit remaining : ℝ}

/-- **The steps tile the duration.** -/
theorem two_pow_mul_stepLength (T limit : ℝ) :
    2 ^ stepHalvings T limit * stepLength T limit = T := by
  unfold stepLength
  field_simp

/-- **A step is within its limit.** -/
theorem stepLength_le (T : ℝ) (limit_pos : 0 < limit) : stepLength T limit ≤ limit := by
  refine Nat.sInf_mem (s := {k : ℕ | T / 2 ^ k ≤ limit}) ?_
  obtain ⟨k, bound⟩ := pow_unbounded_of_one_lt (T / limit) (one_lt_two : (1 : ℝ) < 2)
  refine ⟨k, ?_⟩
  rw [div_lt_iff₀ limit_pos] at bound
  rw [Set.mem_ofPred_eq, div_le_iff₀ (by positivity)]
  linarith

/-- **A step is the longest of its kind**: where the duration is halved at all, a step twice as long
is over the limit. -/
theorem lt_two_mul_stepLength (halved : 0 < stepHalvings T limit) :
    limit < 2 * stepLength T limit := by
  obtain ⟨m, count⟩ := Nat.exists_eq_succ_of_ne_zero halved.ne'
  have one_fewer : m ∉ {k : ℕ | T / 2 ^ k ≤ limit} :=
    Nat.notMem_of_lt_sInf (by change m < stepHalvings T limit; omega)
  have twice : 2 * stepLength T limit = T / 2 ^ m := by
    rw [stepLength, count, pow_succ]
    field_simp
  rw [twice]
  exact not_le.mp one_fewer

/-- **The fastest fluid moves at most `c h` in a step**, and so in a step cut to what remains. -/
theorem speed_mul_stepLength_le (c_pos : 0 < c) (h_pos : 0 < h) (s_nonneg : 0 ≤ s) (T : ℝ) :
    s * min (stepLength T (stepLimit c h s T)) remaining ≤ c * h := by
  refine (mul_le_mul_of_nonneg_left (min_le_left _ _) s_nonneg).trans ?_
  rcases s_nonneg.eq_or_lt with at_rest | moving
  · rw [← at_rest, zero_mul]
    positivity
  · have within := stepLength_le T (limit := c * h / s) (by positivity)
    rw [stepLimit, ite_eq_left moving]
    rw [le_div_iff₀ moving] at within
    linarith

/-- **A fluid at rest takes the whole duration in one step.** -/
theorem stepLength_at_rest (c h T : ℝ) : stepLength T (stepLimit c h 0 T) = T := by
  have none : stepHalvings T (stepLimit c h 0 T) = 0 :=
    Nat.sInf_eq_zero.mpr (.inl (by simp [stepLimit]))
  simp [stepLength, none]

end MicroSimulator
