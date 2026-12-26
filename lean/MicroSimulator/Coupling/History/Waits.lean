module

public import MicroSimulator.Coupling.History.Lines /- IsPast, ae_exists_le, lawOfOne -/
public import Mathlib.Probability.StrongLaw /- strong_law_ae_real -/

/-!
# Waits do not run out

Between two random events of one sort of a cell passes the wait that is drawn for the second. A cell
can only have infinitely many of them within a finite time if these waits have a finite sum. By the
strong law of large numbers the first `n` waits add up to about `n` times their mean. So for almost
all draws, `Draws.ae_isEndless`, there is one `c > 0`, and for each cell and sort a number `E`, with

  `c n ≤ w₁ + ⋯ + wₙ + E` for all `n`.

A cell in which the hazard of a sort of event has added up to `W` has therefore had at most
`(W + E) / c` events of that sort. This is linear in `W`, which matters where the events themselves
raise the hazard, as those of a reaction do that makes more of what it is made of. Such a hazard
grows no faster than an exponential.

Draws are called endless where all of this holds of them, and where only finitely many lines of
descent hurry, as `Lines` proves of almost all draws.

`Draws.most W` is a number of waits that add up to more than `W`, and the draws alone decide it.
-/

@[expose] public section

open Filter Function MeasureTheory ProbabilityTheory Set Topology

namespace MicroSimulator.Draws

variable {η : Type*} (draws : Draws η) (name : Name) (sort : η)

/-- **The sum of the first `n` waits** drawn for the random events of one sort of a cell. -/
noncomputable def waitsBefore (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range n, (draws (name, some (sort, k))).1

/-- **Draws whose waits do not run out**: each takes some time, and those of one cell for events of
one sort add up to at least a multiple of their number, but for a constant. Of the lines from a cell
whose divisions are at most `a + b n` for their `n` random events, only finitely many go through
waits that add up, for each sort, to at most `C` for each event of a lower rank and one more. -/
structure IsEndless [DecidableEq η] : Prop where
  /-- every wait takes some time -/
  wait_pos : ∀ event, 0 < (draws event).1
  /-- the waits of a cell add up as fast as their number, but for a constant -/
  exists_le : ∃ c : ℝ, 0 < c ∧ ∀ name sort, ∃ E, ∀ n : ℕ, c * n ≤ draws.waitsBefore name sort n + E
  /-- few lines of descent hurry -/
  lines : ∀ (sorts : Finset η) (name₀ : Name) (c₀ : η → ℕ) (rank : η → ℕ) (b a : ℕ) (C : ℝ),
    0 ≤ C → ∃ most : ℕ, ∀ {name c m n W}, draws.IsPast sorts name₀ c₀ name c m n W →
      m ≤ a + b * ∑ s ∈ sorts, n s →
      (∀ s ∈ sorts, W s ≤ C * (1 + ∑ t ∈ sorts with rank t < rank s, (n t : ℝ))) →
        ∑ s ∈ sorts, n s ≤ most

/-- **The first number of waits that add up to more than `W`.** -/
noncomputable def most (W : ℝ) : ℕ :=
  sInf {n | W < draws.waitsBefore name sort n}

variable {draws name sort}

/-- Fewer waits add up to no more. -/
theorem waitsBefore_mono (wait_pos : ∀ event, 0 < (draws event).1) :
    Monotone (draws.waitsBefore name sort) := fun _ _ le =>
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.mpr le)
    fun k _ _ => (wait_pos (name, some (sort, k))).le

/-- A cell that has waited as long as was drawn has been through one wait more. -/
theorem waitsBefore_succ_le {ξ M : Type*} {cell : Cell ξ η M}
    (long : draws.wait name cell sort ≤ cell.waited sort) :
    draws.waitsBefore name sort (cell.chances sort + 1) ≤
      draws.waitsBefore name sort (cell.chances sort) + cell.waited sort := by
  unfold waitsBefore
  rw [Finset.sum_range_succ]
  exact add_le_add le_rfl long

/-- The waits of a cell add up to more than any number. -/
theorem IsEndless.exists_lt [DecidableEq η] (endless : draws.IsEndless) (W : ℝ) :
    ∃ n, W < draws.waitsBefore name sort n := by
  obtain ⟨c, c_pos, exists_le⟩ := endless.exists_le
  obtain ⟨E, le⟩ := exists_le name sort
  obtain ⟨n, more⟩ := exists_nat_gt ((W + E) / c)
  exact ⟨n, by linarith [le n, (div_lt_iff₀' c_pos).mp more]⟩

/-- **Waits that add up to at most `W` are fewer** than those that add up to more. -/
theorem IsEndless.lt_most [DecidableEq η] (endless : draws.IsEndless) {W : ℝ} {n : ℕ}
    (le : draws.waitsBefore name sort n ≤ W) : n < draws.most name sort W := by
  by_contra least
  have past : W < draws.waitsBefore name sort (draws.most name sort W) :=
    Nat.sInf_mem (s := {n | W < draws.waitsBefore name sort n}) (endless.exists_lt W)
  exact not_lt.mpr le (past.trans_le (waitsBefore_mono endless.wait_pos (not_lt.mp least)))

section Remaining

variable [Fintype η]

/-- **The most random events that are left** to a cell that has had the numbers `chances` of them
and goes through waits of at most `W` for each sort. -/
noncomputable def remaining (draws : Draws η) (name : Name) (W : ℝ) (chances : η → ℕ) : ℕ :=
  ∑ sort, (draws.most name sort W - chances sort)

/-- **A random event leaves fewer.** -/
theorem remaining_update [DecidableEq η] {W : ℝ} {chances : η → ℕ}
    (fewer : chances sort < draws.most name sort W) :
    draws.remaining name W (Function.update chances sort (chances sort + 1)) + 1 ≤
      draws.remaining name W chances := by
  refine Nat.succ_le_of_lt (Finset.sum_lt_sum (fun other _ => ?_) ⟨sort, Finset.mem_univ _, ?_⟩)
  · by_cases same : other = sort
    · subst same
      rw [Function.update_self]
      omega
    · rw [Function.update_of_ne same]
  · rw [Function.update_self]
    omega

end Remaining

/-! ### Almost all draws are endless -/

/-- What almost all waits do, almost all draws do for each wait. -/
private theorem ae_wait {p : ℝ → Prop} (all : ∀ᵐ x ∂expMeasure 1, p x)
    (event : Name × Option (η × ℕ)) :
    ∀ᵐ draws ∂law, p (draws event).1 := by
  have probability := isProbabilityMeasure_expMeasure one_pos
  exact (measurePreserving_eval_infinitePi (fun _ : Name × Option (η × ℕ) => lawOfOne)
    event).quasiMeasurePreserving.ae (Measure.quasiMeasurePreserving_fst.ae all)

/-- Almost all waits are positive. -/
private theorem ae_pos : ∀ᵐ x ∂expMeasure 1, 0 < x := by
  have positive : ∀ᵐ x : ℝ ∂volume, x ≠ 0 := by simp [ae_iff]
  refine (ae_withDensity_iff (measurable_exponentialPDFReal 1).ennreal_ofReal).mpr ?_
  filter_upwards [positive] with x x_ne some
  by_contra not_pos
  exact some (exponentialPDF_of_neg (lt_of_le_of_ne (not_lt.mp not_pos) x_ne))

/-- **Almost all draws have only positive waits.** -/
theorem ae_wait_pos [Countable η] : ∀ᵐ draws ∂law (η := η), ∀ event, 0 < (draws event).1 :=
  ae_all_iff.mpr (ae_wait ae_pos)

/-- The mean of the lesser of a wait and one. -/
private noncomputable def pace : ℝ :=
  ∫ x, min x.1 1 ∂lawOfOne

/-- The lesser of a wait and one has a mean. -/
private theorem integrable_min : Integrable (fun x => min x.1 1) lawOfOne := by
  have probability := isProbabilityMeasure_expMeasure one_pos
  refine .of_bound (C := 1) (by fun_prop) ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae ae_pos] with x x_pos
  rw [Real.norm_of_nonneg (le_min x_pos.le zero_le_one)]
  exact min_le_right _ _

/-- This mean is not zero, since almost no wait is. -/
private theorem pace_pos : 0 < pace := by
  have probability := isProbabilityMeasure_expMeasure one_pos
  have pos : ∀ᵐ x ∂lawOfOne, 0 < min x.1 1 := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae ae_pos] with x x_pos
    exact lt_min x_pos one_pos
  refine (integral_pos_iff_support_of_nonneg_ae (pos.mono fun _ => le_of_lt)
    integrable_min).mpr ?_
  have whole : lawOfOne (Function.support fun x => min x.1 1) = 1 :=
    prob_compl_eq_zero_iff₀ (by measurability) |>.mp (pos.mono fun _ => ne_of_gt)
  exact whole ▸ one_pos

/-- **The strong law** for the waits of one cell for events of one sort. -/
private theorem ae_waitsBefore [Countable η] (name : Name) (sort : η) : ∀ᵐ draws ∂law, ∃ E, ∀ n : ℕ,
    pace / 2 * n ≤ draws.waitsBefore name sort n + E := by
  classical
  have event_injective : Function.Injective fun k : ℕ => (name, some (sort, k)) :=
    fun _ _ same => (Prod.mk.inj (Option.some.inj (Prod.mk.inj same).2)).2
  let X (k : ℕ) (draws : Draws η) : ℝ := min (draws (name, some (sort, k))).1 1
  have measurable (k) : Measurable (X k) := by fun_prop
  have preserves (k : ℕ) : MeasurePreserving (fun draws : Draws η => draws (name, some (sort, k)))
      law lawOfOne := measurePreserving_eval_infinitePi _ _
  have mean : ∫ draws, X 0 draws ∂law = pace := by
    unfold pace
    rw [← (preserves 0).map_eq, integral_map (preserves 0).measurable.aemeasurable (by fun_prop)]
  have independent : Pairwise ((· ⟂ᵢ[law] ·) on X) := fun j k other =>
    (iIndepFun_infinitePi (P := fun _ : Name × Option (η × ℕ) => lawOfOne)
      (X := fun _ x => min x.1 1) (by fun_prop)).indepFun (event_injective.ne other)
  have same (k) : IdentDistrib (X k) (X 0) law law :=
    ⟨(measurable k).aemeasurable, (measurable 0).aemeasurable, by
      have part (k) : law.map (X k) = lawOfOne.map fun x => min x.1 1 := by
        rw [← (preserves k).map_eq, Measure.map_map (by fun_prop) (preserves k).measurable]
        rfl
      rw [part, part]⟩
  filter_upwards [strong_law_ae_real X ((preserves 0).integrable_comp_of_integrable
    integrable_min) independent same, ae_wait_pos] with draws limit wait_pos
  rw [mean] at limit
  obtain ⟨m, late⟩ := eventually_atTop.mp
    (limit.eventually (lt_mem_nhds (half_lt_self pace_pos)))
  have half_pos := half_pos pace_pos
  have waits_nonneg (n) : 0 ≤ draws.waitsBefore name sort n :=
    Finset.sum_nonneg fun k _ => (wait_pos (name, some (sort, k))).le
  refine ⟨pace / 2 * m, fun n => ?_⟩
  rcases lt_or_ge n m with early | long
  · have := mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℝ).mpr early.le) half_pos.le
    linarith [waits_nonneg n]
  rcases Nat.eq_zero_or_pos n with rfl | n_pos
  · simpa [waitsBefore] using mul_nonneg half_pos.le (Nat.cast_nonneg m)
  have n_pos' : (0 : ℝ) < n := Nat.cast_pos.mpr n_pos
  have enough := (lt_div_iff₀ n_pos').mp (late n long)
  have below : ∑ k ∈ Finset.range n, X k draws ≤ draws.waitsBefore name sort n :=
    Finset.sum_le_sum fun k _ => min_le_left _ _
  have := mul_nonneg half_pos.le (Nat.cast_nonneg (α := ℝ) m)
  linarith

/-- **For almost all draws the waits do not run out.** -/
theorem ae_isEndless [DecidableEq η] [Finite η] : ∀ᵐ draws ∂law (η := η), draws.IsEndless := by
  filter_upwards [ae_wait_pos, ae_all_iff.mpr fun name : Name => ae_all_iff.mpr fun sort : η =>
    ae_waitsBefore name sort, ae_exists_le] with draws wait_pos fast lines
  exact ⟨wait_pos, ⟨_, half_pos pace_pos, fast⟩, lines⟩

end MicroSimulator.Draws
