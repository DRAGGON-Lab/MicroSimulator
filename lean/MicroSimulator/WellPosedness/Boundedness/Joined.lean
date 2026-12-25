module

public import MicroSimulator.Document.Check.Growth /- total -/
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic /- integrals over time -/

/-!
# Pieces of time joined into one

A quantity of a run is stated in pieces, one for each stretch, whose times count from the start of
the stretch. `joined` makes one function of time out of them. Where one piece ends and the next
begins it takes the greater value, so nothing that the run goes through is lost, not even in a
stretch that lasts no time.

What has been integrated over the pieces is at most the integral of the whole, `made_le_integral`.
-/

@[expose] public section

open MeasureTheory Set Finset

namespace MicroSimulator

variable (N : ℕ) (length : ℕ → ℝ)

/-- **The time at which a piece begins**, the sum of the lengths before it. -/
def beginning (j : ℕ) : ℝ :=
  ∑ i ∈ range j, length i

/-- **Pieces joined into one function of time**, zero outside of them. -/
noncomputable def joined (piece : ℕ → ℝ → ℝ) (t : ℝ) : ℝ :=
  (range (N + 1)).sup' nonempty_range_add_one fun j =>
    (Icc (beginning length j) (beginning length (j + 1))).indicator
      (fun t => piece j (t - beginning length j)) t

variable {N length} {piece : ℕ → ℝ → ℝ}

/-- A piece ends where the next begins. -/
theorem beginning_succ (j : ℕ) : beginning length (j + 1) = beginning length j + length j :=
  sum_range_succ _ _

/-- Later pieces begin later. -/
theorem beginning_le (length_nonneg : ∀ j ≤ N, 0 ≤ length j) {i j : ℕ} (le : i ≤ j)
    (j_le : j ≤ N + 1) : beginning length i ≤ beginning length j :=
  sum_le_sum_of_subset_of_nonneg (range_subset_range.mpr le) fun k k_mem _ =>
    length_nonneg k (Nat.lt_succ_iff.mp ((mem_range.mp k_mem).trans_le j_le))

/-- The whole is nowhere below a piece. -/
theorem le_joined {j : ℕ} (j_le : j ≤ N) {s : ℝ} (s_mem : s ∈ Icc 0 (length j)) :
    piece j s ≤ joined N length piece (beginning length j + s) := by
  have inside : beginning length j + s ∈ Icc (beginning length j) (beginning length (j + 1)) := by
    rw [beginning_succ]
    exact ⟨by linarith [s_mem.1], by linarith [s_mem.2]⟩
  have same : (Icc (beginning length j) (beginning length (j + 1))).indicator
      (fun t => piece j (t - beginning length j)) (beginning length j + s) = piece j s := by
    simp only [indicator_of_mem inside, add_sub_cancel_left]
  exact (le_sup'_iff _).mpr ⟨j, mem_range.mpr (Nat.lt_add_one_of_le j_le), same.ge⟩

/-- **What the whole is at a time**, some piece is, or it is zero. -/
theorem joined_cases (t : ℝ) : joined N length piece t = 0 ∨
    ∃ j ≤ N, ∃ s ∈ Icc 0 (length j), t = beginning length j + s ∧
      joined N length piece t = piece j s := by
  obtain ⟨j, j_mem, eq⟩ := exists_mem_eq_sup' (s := range (N + 1)) nonempty_range_add_one fun j =>
    (Icc (beginning length j) (beginning length (j + 1))).indicator
      (fun t => piece j (t - beginning length j)) t
  by_cases inside : t ∈ Icc (beginning length j) (beginning length (j + 1))
  · refine .inr ⟨j, Nat.lt_succ_iff.mp (mem_range.mp j_mem), t - beginning length j, ?_,
      by ring, eq.trans (indicator_of_mem inside _)⟩
    rw [beginning_succ] at inside
    exact ⟨by linarith [inside.1], by linarith [inside.2]⟩
  · exact .inl (eq.trans (indicator_of_notMem inside _))

/-- Pieces that vary continuously can be integrated when they are joined. -/
theorem integrable_joined (continuous : ∀ j ≤ N, ContinuousOn (piece j) (Icc 0 (length j))) :
    Integrable (joined N length piece) := by
  have each : ∀ j ∈ range (N + 1),
      Integrable ((Icc (beginning length j) (beginning length (j + 1))).indicator
        fun t => piece j (t - beginning length j)) := by
    intro j j_mem
    refine (integrable_indicator_iff measurableSet_Icc).mpr (ContinuousOn.integrableOn_Icc ?_)
    refine (continuous j (Nat.lt_succ_iff.mp (mem_range.mp j_mem))).comp (by fun_prop) ?_
    intro t t_mem
    rw [beginning_succ] at t_mem
    exact ⟨by linarith [t_mem.1], by linarith [t_mem.2]⟩
  have whole := sup'_induction (s := range (N + 1)) nonempty_range_add_one
    (fun j => (Icc (beginning length j) (beginning length (j + 1))).indicator
      fun t => piece j (t - beginning length j)) (p := Integrable)
    (fun f f_int g g_int => f_int.sup g_int) each
  refine whole.congr (.of_forall fun t => ?_)
  simp only [joined, Finset.sup'_apply]

/-- Pieces that vary continuously have a bound together. -/
theorem exists_joined_le (continuous : ∀ j ≤ N, ContinuousOn (piece j) (Icc 0 (length j))) :
    ∃ M, 0 ≤ M ∧ ∀ t, joined N length piece t ≤ M := by
  choose! M bound using fun j j_le =>
    (isCompact_Icc (a := 0) (b := length j)).exists_bound_of_continuousOn (continuous j j_le)
  refine ⟨∑ j ∈ range (N + 1), |M j|, sum_nonneg fun _ _ => abs_nonneg _, fun t => ?_⟩
  rcases joined_cases (N := N) (length := length) (piece := piece) t with
    zero | ⟨j, j_le, s, s_mem, _, same⟩
  · exact zero.trans_le (sum_nonneg fun _ _ => abs_nonneg _)
  · rw [same]
    exact ((le_abs_self _).trans (bound j j_le s s_mem)).trans ((le_abs_self _).trans
      (single_le_sum (f := fun j => |M j|) (fun _ _ => abs_nonneg _)
        (mem_range.mpr (Nat.lt_succ_of_le j_le))))

/-! ### Integrals -/

/-- **What is integrated over the pieces** before the piece `j`, and over it up to `s`. -/
noncomputable def made (length : ℕ → ℝ) (rate : ℕ → ℝ → ℝ) (j : ℕ) (s : ℝ) : ℝ :=
  ∑ i ∈ range j, (∫ u in 0..length i, rate i u) + ∫ u in 0..s, rate j u

/-- What was made by the end of a piece is what is made when the next begins. -/
theorem made_length (rate : ℕ → ℝ → ℝ) (j : ℕ) :
    made length rate j (length j) = made length rate (j + 1) 0 := by
  simp [made, sum_range_succ]

/-- What is made of rates that are not negative is not negative. -/
theorem made_nonneg {rate : ℕ → ℝ → ℝ} (length_nonneg : ∀ j ≤ N, 0 ≤ length j)
    (rate_nonneg : ∀ j ≤ N, ∀ s ∈ Icc 0 (length j), 0 ≤ rate j s) {j : ℕ} (j_le : j ≤ N) {s : ℝ}
    (s_mem : s ∈ Icc 0 (length j)) : 0 ≤ made length rate j s := by
  refine add_nonneg (sum_nonneg fun i i_mem => ?_) (intervalIntegral.integral_nonneg s_mem.1
    fun u u_mem => rate_nonneg j j_le u ⟨u_mem.1, u_mem.2.trans s_mem.2⟩)
  have i_le := (mem_range.mp i_mem).le.trans j_le
  exact intervalIntegral.integral_nonneg (length_nonneg i i_le) (rate_nonneg i i_le)

/-- What is made at a greater rate is no less. -/
theorem made_mono {rate rate' : ℕ → ℝ → ℝ} (length_nonneg : ∀ j ≤ N, 0 ≤ length j)
    (continuous : ∀ j ≤ N, ContinuousOn (rate j) (Icc 0 (length j)))
    (continuous' : ∀ j ≤ N, ContinuousOn (rate' j) (Icc 0 (length j)))
    (le : ∀ j ≤ N, ∀ s ∈ Icc 0 (length j), rate j s ≤ rate' j s) {j : ℕ} (j_le : j ≤ N) {s : ℝ}
    (s_mem : s ∈ Icc 0 (length j)) : made length rate j s ≤ made length rate' j s := by
  have one : ∀ i ≤ N, ∀ s ∈ Icc 0 (length i), ∫ u in 0..s, rate i u ≤ ∫ u in 0..s, rate' i u := by
    intro i i_le s s_mem
    have part : Icc 0 s ⊆ Icc 0 (length i) := Icc_subset_Icc_right s_mem.2
    exact intervalIntegral.integral_mono_on s_mem.1
      (((continuous i i_le).mono part).intervalIntegrable_of_Icc s_mem.1)
      (((continuous' i i_le).mono part).intervalIntegrable_of_Icc s_mem.1)
      fun u u_mem => le i i_le u (part u_mem)
  refine add_le_add (sum_le_sum fun i i_mem => ?_) (one j j_le s s_mem)
  have i_le := (mem_range.mp i_mem).le.trans j_le
  exact one i i_le _ ⟨length_nonneg i i_le, le_rfl⟩

/-- **What is made in the pieces is at most the integral of the whole**, for a rate of the whole
that is nowhere below those of the pieces. -/
theorem made_le_integral {rate : ℕ → ℝ → ℝ} {whole : ℝ → ℝ}
    (length_nonneg : ∀ j ≤ N, 0 ≤ length j)
    (rate_continuous : ∀ j ≤ N, ContinuousOn (rate j) (Icc 0 (length j)))
    (integrable : ∀ a b, IntervalIntegrable whole volume a b)
    (le : ∀ j ≤ N, ∀ s ∈ Icc 0 (length j), rate j s ≤ whole (beginning length j + s)) {j : ℕ}
    (j_le : j ≤ N) {s : ℝ} (s_mem : s ∈ Icc 0 (length j)) :
    made length rate j s ≤ ∫ t in 0..beginning length j + s, whole t := by
  -- one piece
  have one : ∀ i ≤ N, ∀ s ∈ Icc 0 (length i), ∫ u in 0..s, rate i u ≤
      ∫ t in beginning length i..beginning length i + s, whole t := by
    intro i i_le s s_mem
    have shift := intervalIntegral.integral_comp_add_left (a := 0) (b := s) whole
      (beginning length i)
    rw [add_zero] at shift
    rw [← shift]
    have moved : IntervalIntegrable (fun u => whole (beginning length i + u)) volume 0 s := by
      have := (integrable (beginning length i) (beginning length i + s)).comp_add_left
        (beginning length i)
      rwa [sub_self, add_sub_cancel_left] at this
    exact intervalIntegral.integral_mono_on s_mem.1
      (((rate_continuous i i_le).mono (Icc_subset_Icc_right s_mem.2)).intervalIntegrable_of_Icc
        s_mem.1) moved
      fun u u_mem => le i i_le u ⟨u_mem.1, u_mem.2.trans s_mem.2⟩
  have before : ∀ j ≤ N + 1, ∑ i ∈ range j, (∫ u in 0..length i, rate i u) ≤
      ∫ t in 0..beginning length j, whole t := by
    intro j
    induction j with
    | zero => simp [beginning]
    | succ j ih =>
      intro j_le
      have j_le' := Nat.le_of_succ_le_succ j_le
      rw [sum_range_succ, beginning_succ, ← intervalIntegral.integral_add_adjacent_intervals
        (b := beginning length j) (integrable _ _) (integrable _ _)]
      exact add_le_add (ih (j_le'.trans (Nat.le_succ N)))
        (one j j_le' _ ⟨length_nonneg j j_le', le_rfl⟩)
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := beginning length j)
    (integrable _ _) (integrable _ _)]
  exact add_le_add (before j (j_le.trans (Nat.le_succ N))) (one j j_le s s_mem)

end MicroSimulator
