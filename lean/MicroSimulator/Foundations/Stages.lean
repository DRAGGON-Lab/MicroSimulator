module

public import MicroSimulator.Foundations.OneStep /- IsStepped, exists_isStepped_near -/

/-!
# Runs that change at events

A quantity changes at a rate until a condition on it is met. Then it jumps, perhaps to a space of
another dimension, as a colony does where a cell divides, and changes at another rate from there. A
method that looks at the condition only where a step begins finds the event late, by up to a step,
and at a quantity that is only near the right one. This module proves that such a run still
approaches the quantity, after any number of events, `History.exists_near`.

The condition is met where a *margin* `φ` reaches zero. Two things are asked of the event.

* The crossing is *clean*: the margin is negative before the event, and it is positive after, along
  the course the quantity would take without the event. Where the margin touches zero and turns
  back, the least error decides whether the event happens at all.
* The jump is continuous where it happens. If two cells reach their conditions together, which goes
  first is a matter of the least error, and the jump has no one limit.

The time of the event is found by the margins alone, `exists_crossing_near`. `Stage.exists_near`
proves that a run finds the event at nearly the right time and place, and
`History.exists_near` puts the stages together. The time counts from the start of each stage. A rate
that depends on the time of day takes it as a part of the quantity.
-/

@[expose] public section

open MeasureTheory Set

namespace MicroSimulator

/-- **A run finds where a margin crosses zero.** The margin `m` of a course is negative before the
time `τ` and positive after. A run whose margins `M` are near it, and which goes on until its own is
not negative, ends near `τ`. -/
theorem exists_crossing_near {m : ℝ → ℝ} {T τ : ℝ} (margin : ContinuousOn m (Icc 0 T))
    (τ_pos : 0 < τ) (τ_lt : τ < T) (before : ∀ s ∈ Ico 0 τ, m s < 0)
    (after : ∀ s ∈ Ioc τ T, 0 < m s) {ε : ℝ} (ε_pos : 0 < ε) :
    ∃ δ > 0, ∀ {N : ℕ} {t M : ℕ → ℝ}, t 0 = 0 → (∀ n < N, t n ≤ t (n + 1)) →
      (∀ n < N, t (n + 1) - t n ≤ δ) → (∀ n ≤ N, t n ≤ T → |M n - m (t n)| ≤ δ) →
        (∀ n < N, M n < 0) → 0 ≤ M N → t N ∈ Icc 0 T ∧ |t N - τ| ≤ ε := by
  let e : ℝ := min ε (min (τ / 2) ((T - τ) / 2))
  have e_pos : 0 < e := by
    have := sub_pos.mpr τ_lt
    positivity
  have e_le : e ≤ ε := min_le_left _ _
  have e_le_τ : e ≤ τ / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have e_le_T : e ≤ (T - τ) / 2 := (min_le_right _ _).trans (min_le_right _ _)
  -- away from the event the margin is away from zero
  obtain ⟨a, a_mem, highest⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := τ - e)).exists_isMaxOn
    ⟨0, le_rfl, by linarith⟩ (margin.mono (Icc_subset_Icc_right (by linarith)))
  obtain ⟨b, b_mem, lowest⟩ := (isCompact_Icc (a := τ + e / 4) (b := T)).exists_isMinOn
    ⟨T, by linarith, le_rfl⟩ (margin.mono (Icc_subset_Icc_left (by linarith)))
  have low := before a ⟨a_mem.1, by linarith [a_mem.2]⟩
  have high := after b ⟨by linarith [b_mem.1], b_mem.2⟩
  let η : ℝ := min (-m a) (m b) / 2
  have η_pos : 0 < η := half_pos (lt_min (neg_pos.mpr low) high)
  have η_low : m a + η < 0 := by
    have : 2 * η ≤ -m a := (mul_div_cancel₀ _ two_ne_zero).trans_le (min_le_left _ _)
    linarith
  have η_high : 0 < m b - η := by
    have : 2 * η ≤ m b := (mul_div_cancel₀ _ two_ne_zero).trans_le (min_le_right _ _)
    linarith
  refine ⟨min η (e / 4), by positivity, fun {N t M} t_zero t_le short near goes stops => ?_⟩
  have near {n : ℕ} (n_le : n ≤ N) (ends : t n ≤ T) : |M n - m (t n)| ≤ η :=
    (near n n_le ends).trans (min_le_left _ _)
  have short {n : ℕ} (n_lt : n < N) : t (n + 1) - t n ≤ e / 4 :=
    (short n n_lt).trans (min_le_right _ _)
  -- a run that has not found the event is not far past it
  have early (n : ℕ) (n_lt : n < N) : t n ≤ τ + e / 2 := by
    induction n with
    | zero => linarith
    | succ n step =>
      have earlier := step (by omega)
      have := short (n := n) (by omega)
      by_contra! late
      have ends : t (n + 1) ≤ T := by linarith
      have above : m b ≤ m (t (n + 1)) :=
        lowest (show t (n + 1) ∈ Icc (τ + e / 4) T from ⟨by linarith, ends⟩)
      linarith [goes (n + 1) n_lt, (abs_le.mp (near n_lt.le ends)).1]
  have latest : t N ≤ τ + e := by
    rcases Nat.eq_zero_or_pos N with rfl | pos
    · linarith
    · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_one.mpr pos
      linarith [early n (by omega), short (n := n) (by omega)]
  have ends : t N ≤ T := by linarith
  have passes (n : ℕ) (n_le : n ≤ N) : 0 ≤ t n := by
    induction n with
    | zero => exact t_zero.ge
    | succ n step => exact (step (by omega)).trans (t_le n n_le)
  have earliest : τ - e ≤ t N := by
    by_contra! soon
    have below : m (t N) ≤ m a := highest (show t N ∈ Icc 0 (τ - e) from ⟨passes N le_rfl, soon.le⟩)
    linarith [(abs_le.mp (near le_rfl ends)).2]
  exact ⟨⟨passes N le_rfl, ends⟩, (abs_le.mpr ⟨by linarith, by linarith⟩).trans e_le⟩

/-- **A stage** of a quantity between two events: its course `x`, for the time `T`, at the rate `f`,
and the margin `φ` whose crossing at the time `τ` ends the stage. -/
structure Stage (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  /-- the rate -/
  f : ℝ → E → E
  /-- the course of the quantity, as it would go on past the event -/
  x : ℝ → E
  /-- for how long the course is known -/
  T : ℝ
  /-- how far around the course the rate follows the quantity -/
  r : ℝ
  /-- how fast it follows -/
  K : ℝ
  /-- the time is not negative -/
  T_nonneg : 0 ≤ T
  /-- the rate follows within some distance -/
  r_pos : 0 < r
  /-- at some speed -/
  K_nonneg : 0 ≤ K
  /-- the quantity changes at the rate -/
  law : Integrates T x fun s => f s (x s)
  /-- the rate has no jump along the course -/
  continuous : ContinuousOn (fun s => f s (x s)) (Icc 0 T)
  /-- the rate follows the quantity -/
  follows : FollowsWithin f x T r K

namespace Stage

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (stage : Stage E)

/-- **A clean crossing** of the margin `φ` at the time `τ`. -/
structure IsCrossed (φ : E → ℝ) (τ : ℝ) : Prop where
  /-- the event comes after the start -/
  τ_pos : 0 < τ
  /-- the course is known for some time past it -/
  τ_lt : τ < stage.T
  /-- the margin has no jump -/
  continuous : Continuous φ
  /-- it is negative before the event -/
  before : ∀ s ∈ Ico 0 τ, φ (stage.x s) < 0
  /-- it is positive after -/
  after : ∀ s ∈ Ioc τ stage.T, 0 < φ (stage.x s)

/-- **A run of a stage**, which steps until it finds the margin past zero where a step begins. -/
structure IsRun (φ : E → ℝ) (d : ℝ) (N : ℕ) (t : ℕ → ℝ) (X : ℕ → E) : Prop where
  /-- it advances one step at a time -/
  steps : IsStepped stage.f stage.x stage.r d N t X
  /-- it goes on where the margin is negative -/
  goes : ∀ n < N, φ (X n) < 0
  /-- it ends where it is not -/
  stops : 0 ≤ φ (X N)

variable {stage} [CompleteSpace E] {φ : E → ℝ} {τ : ℝ}

omit [CompleteSpace E] in
/-- A run that takes fewer steps. -/
theorem _root_.MicroSimulator.IsStepped.take {f : ℝ → E → E} {x : ℝ → E} {r d : ℝ} {N M : ℕ}
    {t : ℕ → ℝ} {X : ℕ → E} (run : IsStepped f x r d N t X) (M_le : M ≤ N) :
    IsStepped f x r d M t X where
  t_zero := run.t_zero
  t_le n n_lt := run.t_le n (n_lt.trans_le M_le)
  short n n_lt := run.short n (n_lt.trans_le M_le)
  starts := run.starts
  steps n n_lt := run.steps n (n_lt.trans_le M_le)

/-- **A run finds the event** at nearly the time and the place where it happens, and is near the
course until then. -/
theorem exists_near (crossed : stage.IsCrossed φ τ) {ε : ℝ} (ε_pos : 0 < ε) :
    ∃ d > 0, ∀ {N : ℕ} {t : ℕ → ℝ} {X : ℕ → E}, stage.IsRun φ d N t X →
      t N ∈ Icc 0 stage.T ∧ |t N - τ| ≤ ε ∧ ‖X N - stage.x τ‖ ≤ ε ∧
        ∀ n ≤ N, ‖X n - stage.x (t n)‖ ≤ ε := by
  have τ_mem : τ ∈ Icc 0 stage.T := ⟨crossed.τ_pos.le, crossed.τ_lt.le⟩
  have course := stage.law.continuousOn stage.T_nonneg
  -- the course moves little in a short time about the event
  obtain ⟨δ₀, δ₀_pos, slow⟩ := Metric.continuousWithinAt_iff.mp (course τ τ_mem) (ε / 2)
    (half_pos ε_pos)
  obtain ⟨η, η_pos, found⟩ := exists_crossing_near (crossed.continuous.comp_continuousOn course)
    crossed.τ_pos crossed.τ_lt crossed.before crossed.after (ε := min ε (δ₀ / 2)) (by positivity)
  -- near the course the margin is near that of the course
  obtain ⟨δ, δ_pos, near⟩ : ∃ δ > 0, ∀ s ∈ Icc 0 stage.T, ∀ y, ‖y - stage.x s‖ ≤ δ →
      |φ y - φ (stage.x s)| ≤ η := by
    obtain ⟨δ, δ_pos, close⟩ := Metric.mem_uniformity_dist.mp
      ((isCompact_Icc.image_of_continuousOn course).uniformContinuousAt_of_continuousAt φ
        (fun y _ => crossed.continuous.continuousAt) (Metric.dist_mem_uniformity η_pos))
    refine ⟨δ / 2, half_pos δ_pos, fun s s_mem y y_near => ?_⟩
    have := close (a := stage.x s) (b := y) (by
      rw [dist_comm, dist_eq_norm]
      linarith) (mem_image_of_mem _ s_mem)
    rw [abs_sub_comm, ← Real.dist_eq]
    exact this.le
  obtain ⟨d₀, d₀_pos, approaches⟩ := exists_isStepped_near stage.law stage.continuous
    stage.follows stage.T_nonneg stage.K_nonneg stage.r_pos
    (ε := min δ (ε / 2)) (by positivity)
  refine ⟨min d₀ η, by positivity, fun {N t X} run => ?_⟩
  have stepped (M : ℕ) (M_le : M ≤ N) (ends : t M ≤ stage.T) (n : ℕ) (n_le : n ≤ M) :
      ‖X n - stage.x (t n)‖ ≤ min δ (ε / 2) :=
    approaches { run.steps.take M_le with
      short := fun n n_lt => (run.steps.short n (n_lt.trans_le M_le)).trans (min_le_left _ _)
      starts := run.steps.starts.trans (min_le_left _ _)
      steps := fun n n_lt within => (run.steps.steps n (n_lt.trans_le M_le) within).trans
        (mul_le_mul_of_nonneg_left (min_le_left _ _)
          (sub_nonneg.mpr (run.steps.t_le n (n_lt.trans_le M_le)))) } ends n n_le
  obtain ⟨mem, time⟩ := found run.steps.t_zero run.steps.t_le
    (fun n n_lt => (run.steps.short n n_lt).trans (min_le_right _ _))
    (fun n n_le ends => near _ (run.steps.take n_le |>.t_mem ends le_rfl) _
      ((stepped n n_le ends n le_rfl).trans (min_le_left _ _))) run.goes run.stops
  have all := stepped N le_rfl mem.2
  refine ⟨mem, time.trans (min_le_left _ _), ?_, fun n n_le =>
    ((all n n_le).trans (min_le_right _ _)).trans (half_le_self ε_pos.le)⟩
  have moved := slow mem (by
    rw [Real.dist_eq]
    exact (time.trans (min_le_right _ _)).trans_lt (half_lt_self δ₀_pos))
  rw [dist_eq_norm] at moved
  have split : X N - stage.x τ = (X N - stage.x (t N)) + (stage.x (t N) - stage.x τ) := by abel
  rw [split]
  exact (norm_add_le_of_le ((all N le_rfl).trans (min_le_right _ _)) moved.le).trans_eq
    (add_halves ε)

end Stage

/-! ### Stage after stage -/

/-- **A history**: stages, each of which ends in an event that starts the next. -/
structure History (E : ℕ → Type*) [∀ k, NormedAddCommGroup (E k)] [∀ k, NormedSpace ℝ (E k)] where
  /-- the stages -/
  stage : ∀ k, Stage (E k)
  /-- the margin whose crossing ends each -/
  φ : ∀ k, E k → ℝ
  /-- when it does -/
  τ : ℕ → ℝ
  /-- what the event makes of the quantity -/
  jump : ∀ k, E k → E (k + 1)
  /-- the next stage starts where the event leaves the quantity -/
  starts : ∀ k, (stage (k + 1)).x 0 = jump k ((stage k).x (τ k))

namespace History

variable {E : ℕ → Type*} [∀ k, NormedAddCommGroup (E k)] [∀ k, NormedSpace ℝ (E k)]
  (history : History E)

/-- **A run through the first `m` events** of a history and on into the next stage. -/
structure IsRun (m : ℕ) (d : ℝ) (N : ℕ → ℕ) (t : ℕ → ℕ → ℝ) (X : ∀ k, ℕ → E k) : Prop where
  /-- it starts where the history does -/
  begins : ‖X 0 0 - (history.stage 0).x 0‖ ≤ d
  /-- it runs through each stage from wherever the stage begins -/
  runs : ∀ k < m, ∀ e, d ≤ e → ‖X k 0 - (history.stage k).x 0‖ ≤ e →
    (history.stage k).IsRun (history.φ k) e (N k) (t k) (X k)
  /-- each event makes of the quantity what it does in the history -/
  jumps : ∀ k < m, ‖X (k + 1) 0 - history.jump k (X k (N k))‖ ≤ d
  /-- it goes on after the last of the events -/
  goes : ∀ e, d ≤ e → ‖X m 0 - (history.stage m).x 0‖ ≤ e →
    IsStepped (history.stage m).f (history.stage m).x (history.stage m).r e (N m) (t m) (X m)
  /-- for no longer than the history is known -/
  ends : t m (N m) ≤ (history.stage m).T

variable {history} [∀ k, CompleteSpace (E k)]

/-- **A run approaches the history** through any number of events, where each crossing is clean and
each jump is continuous where it happens. For every `ε` there is a `d` such that any run whose steps
and errors are at most `d` finds each event within `ε` of its time and its place, and is within `ε`
of the course of each stage after every step. -/
theorem exists_near {m : ℕ}
    (crossed : ∀ k < m, (history.stage k).IsCrossed (history.φ k) (history.τ k))
    (jumps : ∀ k < m, ContinuousAt (history.jump k) ((history.stage k).x (history.τ k)))
    {ε : ℝ} (ε_pos : 0 < ε) :
    ∃ d > 0, ∀ {N : ℕ → ℕ} {t : ℕ → ℕ → ℝ} {X : ∀ k, ℕ → E k}, history.IsRun m d N t X →
      (∀ k < m, |t k (N k) - history.τ k| ≤ ε ∧
        ‖X k (N k) - (history.stage k).x (history.τ k)‖ ≤ ε) ∧
      ∀ k ≤ m, ∀ n ≤ N k, ‖X k n - (history.stage k).x (t k n)‖ ≤ ε := by
  -- the start of each stage, with all that came before it
  have through (k : ℕ) (k_le : k ≤ m) (ε' : ℝ) (ε'_pos : 0 < ε') : ∃ d > 0,
      ∀ {N : ℕ → ℕ} {t : ℕ → ℕ → ℝ} {X : ∀ k, ℕ → E k}, history.IsRun m d N t X →
        ‖X k 0 - (history.stage k).x 0‖ ≤ ε' ∧ ∀ j < k, |t j (N j) - history.τ j| ≤ ε ∧
          ‖X j (N j) - (history.stage j).x (history.τ j)‖ ≤ ε ∧
            ∀ n ≤ N j, ‖X j n - (history.stage j).x (t j n)‖ ≤ ε := by
    induction k generalizing ε' with
    | zero => exact ⟨ε', ε'_pos, fun run => ⟨run.begins, fun j j_lt => absurd j_lt (by omega)⟩⟩
    | succ k step =>
      have k_lt : k < m := k_le
      obtain ⟨δ, δ_pos, steady⟩ := Metric.continuousAt_iff.mp (jumps k k_lt) (ε' / 2)
        (half_pos ε'_pos)
      obtain ⟨d₁, d₁_pos, found⟩ := Stage.exists_near (crossed k k_lt) (ε := min ε (δ / 2))
        (by positivity)
      obtain ⟨d₂, d₂_pos, reached⟩ := step k_lt.le d₁ d₁_pos
      refine ⟨min d₂ (min d₁ (ε' / 2)), by positivity, fun {N t X} run => ?_⟩
      obtain ⟨start, earlier⟩ := reached { run with
        begins := run.begins.trans (min_le_left _ _)
        runs := fun k k_lt e d_le => run.runs k k_lt e ((min_le_left _ _).trans d_le)
        jumps := fun k k_lt => (run.jumps k k_lt).trans (min_le_left _ _)
        goes := fun e d_le => run.goes e ((min_le_left _ _).trans d_le) }
      obtain ⟨-, time, place, along⟩ := found (run.runs k k_lt d₁
        ((min_le_right _ _).trans (min_le_left _ _)) start)
      refine ⟨?_, fun j j_lt => ?_⟩
      · have left := steady (x := X k (N k)) (by
          rw [dist_eq_norm]
          exact (place.trans (min_le_right _ _)).trans_lt (half_lt_self δ_pos))
        rw [dist_eq_norm] at left
        rw [history.starts k]
        have split : X (k + 1) 0 - history.jump k ((history.stage k).x (history.τ k)) =
            (X (k + 1) 0 - history.jump k (X k (N k))) +
              (history.jump k (X k (N k)) -
                history.jump k ((history.stage k).x (history.τ k))) := by abel
        rw [split]
        exact (norm_add_le_of_le ((run.jumps k k_lt).trans ((min_le_right _ _).trans
          (min_le_right _ _))) left.le).trans_eq (add_halves ε')
      · rcases Nat.lt_succ_iff_lt_or_eq.mp j_lt with sooner | rfl
        · exact earlier j sooner
        · exact ⟨time.trans (min_le_left _ _), place.trans (min_le_left _ _),
            fun n n_le => (along n n_le).trans (min_le_left _ _)⟩
  let last := history.stage m
  obtain ⟨d₁, d₁_pos, near⟩ := exists_isStepped_near last.law last.continuous last.follows
    last.T_nonneg last.K_nonneg last.r_pos ε_pos
  obtain ⟨d₂, d₂_pos, reached⟩ := through m le_rfl d₁ d₁_pos
  refine ⟨min d₁ d₂, by positivity, fun {N t X} run => ?_⟩
  obtain ⟨start, earlier⟩ := reached { run with
    begins := run.begins.trans (min_le_right _ _)
    runs := fun k k_lt e d_le => run.runs k k_lt e ((min_le_right _ _).trans d_le)
    jumps := fun k k_lt => (run.jumps k k_lt).trans (min_le_right _ _)
    goes := fun e d_le => run.goes e ((min_le_right _ _).trans d_le) }
  refine ⟨fun k k_lt => ⟨(earlier k k_lt).1, (earlier k k_lt).2.1⟩, fun k k_le n n_le => ?_⟩
  rcases k_le.lt_or_eq with sooner | rfl
  · exact (earlier k sooner).2.2 n n_le
  · exact near (run.goes d₁ (min_le_left _ _) start) run.ends n n_le

end History

end MicroSimulator
