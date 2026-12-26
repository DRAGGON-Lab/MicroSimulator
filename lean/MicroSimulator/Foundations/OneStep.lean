module

public import MicroSimulator.Foundations.Integrates /- Integrates -/
public import Mathlib.Analysis.SpecialFunctions.Exp /- Real.exp -/
public import Mathlib.Topology.UniformSpace.HeineCantor /- uniform continuity on compact sets -/

/-!
# Methods that advance one step at a time

A quantity `x` changes at a rate `f` that depends on the time and on the quantity itself. A method
advances it from one time to the next by the length of the step times the rate where the step
begins, up to an error. This module proves that such a run stays close to the quantity,
`IsStepped.norm_sub_le`, and approaches it as the steps become short and the errors small,
`exists_isStepped_near`.

The proof is the usual one. An error of the run grows at most at the rate `K` with which `f` follows
the quantity, and every step adds what the rate changes over a step and the error of the method. A
rate is bounded in how it follows only near the quantity, within a distance `r`, so the bound itself
has to keep the run there, and it does where the errors are small enough.
-/

@[expose] public section

open MeasureTheory Set

namespace MicroSimulator

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **A run of `N` steps** at the times `t`, where a step errs by at most `d` per unit of time as
long as the run is within `r` of the quantity `x`. -/
structure IsStepped (f : ℝ → E → E) (x : ℝ → E) (r d : ℝ) (N : ℕ) (t : ℕ → ℝ) (X : ℕ → E) :
    Prop where
  /-- the run starts at the time zero -/
  t_zero : t 0 = 0
  /-- time passes -/
  t_le : ∀ n < N, t n ≤ t (n + 1)
  /-- a step is short -/
  short : ∀ n < N, t (n + 1) - t n ≤ d
  /-- it starts at the quantity -/
  starts : ‖X 0 - x 0‖ ≤ d
  /-- each step advances it at the rate where the step begins -/
  steps : ∀ n < N, ‖X n - x (t n)‖ ≤ r →
    ‖X (n + 1) - X n - (t (n + 1) - t n) • f (t n) (X n)‖ ≤ (t (n + 1) - t n) * d

/-- **The rate follows the quantity** at most `K` times as fast within the distance `r`. -/
def FollowsWithin (f : ℝ → E → E) (x : ℝ → E) (T r K : ℝ) : Prop :=
  ∀ s ∈ Icc 0 T, ∀ y, ‖y - x s‖ ≤ r → ‖f s y - f s (x s)‖ ≤ K * ‖y - x s‖

/-- **A quantity changes over a short time as its rate says**, up to `ω` per unit of time where the
rate is within `ω` of `v`. -/
theorem Integrates.norm_sub_sub_le [CompleteSpace E] {T ω a b : ℝ} {x rate : ℝ → E} {v : E}
    (law : Integrates T x rate) (a_mem : a ∈ Icc 0 T) (b_mem : b ∈ Icc 0 T) (a_le : a ≤ b)
    (steady : ∀ s ∈ Icc a b, ‖rate s - v‖ ≤ ω) : ‖x b - x a - (b - a) • v‖ ≤ ω * (b - a) := by
  have part {c : ℝ} (c_mem : c ∈ Icc 0 T) : IntervalIntegrable rate volume 0 c :=
    law.integrable.mono_set (by
      rw [uIcc_of_le c_mem.1, uIcc_of_le (c_mem.1.trans c_mem.2)]
      exact Icc_subset_Icc le_rfl c_mem.2)
  rw [law.eq _ b_mem, law.eq _ a_mem, add_sub_add_left_eq_sub,
    intervalIntegral.integral_interval_sub_left (part b_mem) (part a_mem),
    ← intervalIntegral.integral_const, ← intervalIntegral.integral_sub
      ((part a_mem).symm.trans (part b_mem)) intervalIntegrable_const]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const fun s s_mem => ?_).trans_eq
    (by rw [abs_of_nonneg (sub_nonneg.mpr a_le)])
  rw [uIoc_of_le a_le] at s_mem
  exact steady s ⟨s_mem.1.le, s_mem.2⟩

namespace IsStepped

variable {f : ℝ → E → E} {x : ℝ → E} {T r d K ω : ℝ} {N : ℕ} {t : ℕ → ℝ} {X : ℕ → E}

/-- The times of a run are in the time of the quantity. -/
theorem t_mem (run : IsStepped f x r d N t X) (ends : t N ≤ T) {n : ℕ} (n_le : n ≤ N) :
    t n ∈ Icc 0 T := by
  constructor
  · induction n with
    | zero => exact run.t_zero.ge
    | succ n step => exact (step (by omega)).trans (run.t_le n n_le)
  · refine Nat.decreasingInduction (motive := fun n _ => t n ≤ T)
      (fun n n_lt later => (run.t_le n n_lt).trans later) ends n_le

variable [CompleteSpace E]

/-- **The error of a run**, for a rate that changes by at most `ω` along the quantity over a
step. -/
theorem norm_sub_le (run : IsStepped f x r d N t X) (ends : t N ≤ T)
    (law : Integrates T x fun s => f s (x s))
    (follows : FollowsWithin f x T r K) (K_nonneg : 0 ≤ K) (ω_nonneg : 0 ≤ ω) (d_nonneg : 0 ≤ d)
    (steady : ∀ n < N, ∀ s ∈ Icc (t n) (t (n + 1)), ‖f s (x s) - f (t n) (x (t n))‖ ≤ ω)
    (small : (d + T * (d + ω)) * Real.exp (K * T) ≤ r) :
    ∀ n ≤ N, ‖X n - x (t n)‖ ≤ (d + t n * (d + ω)) * Real.exp (K * t n) := by
  intro n
  induction n with
  | zero => simpa [run.t_zero] using run.starts
  | succ n step =>
    intro n_lt
    have before := step (by omega)
    have t_mem := run.t_mem ends (n := n) (by omega)
    have t_mem' := run.t_mem ends n_lt
    have τ_nonneg : 0 ≤ t (n + 1) - t n := sub_nonneg.mpr (run.t_le n n_lt)
    set τ := t (n + 1) - t n with τ_def
    have within : ‖X n - x (t n)‖ ≤ r := by
      refine (before.trans ?_).trans small
      have := t_mem.1
      have := t_mem.2
      have : 0 ≤ T := by linarith
      gcongr
    have advanced := run.steps n n_lt within
    have rate := follows _ t_mem _ within
    -- what the quantity does over the step
    have moved : ‖x (t (n + 1)) - x (t n) - τ • f (t n) (x (t n))‖ ≤ ω * τ :=
      law.norm_sub_sub_le t_mem t_mem' (run.t_le n n_lt) (steady n n_lt)
    have split : X (n + 1) - x (t (n + 1)) =
        (X n - x (t n)) + τ • (f (t n) (X n) - f (t n) (x (t n))) +
          (X (n + 1) - X n - τ • f (t n) (X n)) -
            (x (t (n + 1)) - x (t n) - τ • f (t n) (x (t n))) := by
      module
    have grown : ‖X (n + 1) - x (t (n + 1))‖ ≤
        ‖X n - x (t n)‖ * (1 + K * τ) + τ * (d + ω) := by
      rw [split]
      have followed := (norm_smul τ _).trans_le (mul_le_mul_of_nonneg_left rate (norm_nonneg τ))
      refine (_root_.norm_sub_le _ _).trans ((add_le_add (norm_add_le_of_le
        (norm_add_le_of_le le_rfl followed) advanced) moved).trans_eq ?_)
      rw [Real.norm_of_nonneg τ_nonneg]
      ring
    have factor : 1 + K * τ ≤ Real.exp (K * τ) := by
      rw [add_comm]
      exact Real.add_one_le_exp _
    have more : 1 ≤ Real.exp (K * t (n + 1)) :=
      Real.one_le_exp (mul_nonneg K_nonneg t_mem'.1)
    have product : Real.exp (K * t n) * Real.exp (K * τ) = Real.exp (K * t (n + 1)) := by
      rw [← Real.exp_add, τ_def]
      ring_nf
    have size : 0 ≤ (d + t n * (d + ω)) * Real.exp (K * t n) := (norm_nonneg _).trans before
    calc _ ≤ (d + t n * (d + ω)) * Real.exp (K * t n) * Real.exp (K * τ) +
          τ * (d + ω) * Real.exp (K * t (n + 1)) :=
          grown.trans (add_le_add (mul_le_mul before factor (by positivity) size)
            (le_mul_of_one_le_right (by positivity) more))
      _ = (d + t (n + 1) * (d + ω)) * Real.exp (K * t (n + 1)) := by
          rw [mul_assoc, product, τ_def]
          ring

end IsStepped

/-- **A run approaches the quantity.** For every `ε` there is a `d` such that any run whose steps
and errors are at most `d` is within `ε` of the quantity at every time of the run. -/
theorem exists_isStepped_near [CompleteSpace E] {f : ℝ → E → E} {x : ℝ → E} {T r K : ℝ}
    (law : Integrates T x fun s => f s (x s)) (continuous : ContinuousOn (fun s => f s (x s))
      (Icc 0 T)) (follows : FollowsWithin f x T r K) (T_nonneg : 0 ≤ T) (K_nonneg : 0 ≤ K)
    (r_pos : 0 < r) {ε : ℝ} (ε_pos : 0 < ε) :
    ∃ d > 0, ∀ {N : ℕ} {t : ℕ → ℝ} {X : ℕ → E}, IsStepped f x r d N t X → t N ≤ T →
      ∀ n ≤ N, ‖X n - x (t n)‖ ≤ ε := by
  let e : ℝ := min r ε
  let M : ℝ := (1 + 2 * T) * Real.exp (K * T)
  have M_pos : 0 < M := by positivity
  let ω : ℝ := e / M
  have ω_pos : 0 < ω := by positivity
  obtain ⟨δ, δ_pos, near⟩ := Metric.uniformContinuousOn_iff_le.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous continuous) ω ω_pos
  refine ⟨min ω δ, by positivity, fun {N t X} run ends n n_le => ?_⟩
  set d := min ω δ
  have d_pos : 0 < d := by positivity
  have d_le : d ≤ ω := min_le_left _ _
  have total : (d + T * (d + ω)) * Real.exp (K * T) ≤ e := by
    calc _ ≤ (ω + T * (ω + ω)) * Real.exp (K * T) := by gcongr
      _ = ω * M := by ring
      _ = e := div_mul_cancel₀ _ M_pos.ne'
  have t_mem := run.t_mem ends n_le
  refine (run.norm_sub_le ends law follows K_nonneg ω_pos.le d_pos.le (fun m m_lt s s_mem => ?_)
    (total.trans (min_le_left _ _)) n n_le).trans (le_trans ?_ (total.trans (min_le_right _ _)))
  · have m_mem := run.t_mem ends m_lt.le
    rw [← dist_eq_norm]
    refine near s ⟨m_mem.1.trans s_mem.1, s_mem.2.trans (run.t_mem ends m_lt).2⟩ _ m_mem ?_
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr s_mem.1)]
    exact (sub_le_sub_right s_mem.2 _).trans ((run.short m m_lt).trans (min_le_right _ _))
  · have := t_mem.1
    have := t_mem.2
    gcongr

end MicroSimulator
