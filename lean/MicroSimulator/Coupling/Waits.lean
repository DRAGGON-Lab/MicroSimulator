module

public import MicroSimulator.Coupling.History /- Draws, Draws.law, Draws.wait -/

/-!
# Waits do not run out

Between two random events of a cell passes the wait that is drawn for the second. A cell can only
have infinitely many random events within a finite time if its waits have a finite sum. For almost
all draws no sum of waits is finite, `Draws.ae_isEndless`. All `n` first waits of a cell stay below
`W` with the probability

  `(1 - exp (-W))ⁿ`,

which falls to zero as `n` grows, and there are only countably many names.

So while the hazards of a cell add up to at most `W`, it has fewer than `Draws.most W` random
events, a number that the draws alone decide.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set Topology

namespace MicroSimulator.Draws

variable (draws : Draws) (name : Name)

/-- **The sum of the first `n` waits** that are drawn for a cell with a name. -/
noncomputable def waitsBefore (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range n, (draws (name, k)).1

/-- **Draws whose waits do not run out**: each takes some time, and those of one cell add up to more
than any number. -/
structure IsEndless : Prop where
  /-- every wait takes some time -/
  wait_pos : ∀ name, 0 < (draws name).1
  /-- the waits of a cell add up to more than any number -/
  exists_lt : ∀ name W, ∃ n, W < draws.waitsBefore name n

/-- **The first number of waits that add up to more than `W`.** -/
noncomputable def most (W : ℝ) : ℕ :=
  sInf {n | W < draws.waitsBefore name n}

variable {draws name}

/-- Fewer waits add up to no more. -/
theorem waitsBefore_mono (wait_pos : ∀ name, 0 < (draws name).1) :
    Monotone (draws.waitsBefore name) := fun _ _ le =>
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.mpr le)
    fun k _ _ => (wait_pos (name, k)).le

/-- A cell that has waited as long as was drawn has been through one wait more. -/
theorem waitsBefore_succ_le {ξ M : Type*} {cell : Cell ξ M}
    (long : draws.wait name cell ≤ cell.waited) :
    draws.waitsBefore name (cell.chances + 1) ≤
      draws.waitsBefore name cell.chances + cell.waited := by
  unfold waitsBefore
  rw [Finset.sum_range_succ]
  exact add_le_add le_rfl long

/-- **Waits that add up to at most `W` are fewer** than those that add up to more. -/
theorem IsEndless.lt_most (endless : draws.IsEndless) {W : ℝ} {n : ℕ}
    (le : draws.waitsBefore name n ≤ W) : n < draws.most name W := by
  by_contra least
  have past : W < draws.waitsBefore name (draws.most name W) :=
    Nat.sInf_mem (s := {n | W < draws.waitsBefore name n}) (endless.exists_lt name W)
  exact not_lt.mpr le (past.trans_le (waitsBefore_mono endless.wait_pos (not_lt.mp least)))

/-! ### Almost all draws are endless -/

/-- The distribution of the numbers drawn for one event. -/
noncomputable abbrev lawOfOne : Measure (ℝ × (ℕ → unitInterval) × (ℕ → unitInterval)) :=
  (expMeasure 1).prod ((Measure.infinitePi fun _ => (volume : Measure unitInterval)).prod
    (Measure.infinitePi fun _ => (volume : Measure unitInterval)))

/-- It is a probability. -/
instance : IsProbabilityMeasure lawOfOne :=
  have := isProbabilityMeasure_expMeasure one_pos
  inferInstance

/-- What almost all waits do, almost all draws do for each wait. -/
private theorem ae_wait {p : ℝ → Prop} (all : ∀ᵐ x ∂expMeasure 1, p x) (name : Name × ℕ) :
    ∀ᵐ draws ∂law, p (draws name).1 := by
  have probability := isProbabilityMeasure_expMeasure one_pos
  exact (measurePreserving_eval_infinitePi (fun _ : Name × ℕ => lawOfOne)
    name).quasiMeasurePreserving.ae (Measure.quasiMeasurePreserving_fst.ae all)

/-- **Almost all draws have only positive waits.** -/
theorem ae_wait_pos : ∀ᵐ draws ∂law, ∀ name, 0 < (draws name).1 := by
  refine ae_all_iff.mpr (ae_wait ?_)
  have positive : ∀ᵐ x : ℝ ∂volume, x ≠ 0 := by simp [ae_iff]
  refine (ae_withDensity_iff (measurable_exponentialPDFReal 1).ennreal_ofReal).mpr ?_
  filter_upwards [positive] with x x_ne some
  by_contra not_pos
  exact some (exponentialPDF_of_neg (lt_of_le_of_ne (not_lt.mp not_pos) x_ne))

/-- A wait is longer than `W` with some probability. -/
private theorem lawOfOne_le_lt_one {W : ℝ} (W_nonneg : 0 ≤ W) :
    lawOfOne {x | x.1 ≤ W} < 1 := by
  have probability := isProbabilityMeasure_expMeasure one_pos
  have box : {x : ℝ × (ℕ → unitInterval) × (ℕ → unitInterval) | x.1 ≤ W} = Iic W ×ˢ univ := by
    ext x
    simp
  have share : (expMeasure 1).real (Iic W) = 1 - Real.exp (-W) := by
    have := cdf_expMeasure_eq one_pos W
    rw [cdf_eq_real] at this
    simpa [W_nonneg] using this
  rw [box, Measure.prod_prod, measure_univ, mul_one, ← ENNReal.toReal_lt_toReal
    (measure_ne_top _ _) ENNReal.one_ne_top, ENNReal.toReal_one]
  exact share.trans_lt (sub_lt_self _ (Real.exp_pos _))

/-- The waits of one cell do not all stay below a number. -/
private theorem ae_exists_lt_wait (name : Name) {W : ℝ} (W_nonneg : 0 ≤ W) :
    ∀ᵐ draws ∂law, ∃ k, W < (draws (name, k)).1 := by
  have probability := isProbabilityMeasure_expMeasure one_pos
  set r := lawOfOne {x | x.1 ≤ W}
  have small : ∀ n : ℕ, law {draws | ¬ ∃ k, W < (draws (name, k)).1} ≤ r ^ n := by
    intro n
    have inside : {draws : Draws | ¬ ∃ k, W < (draws (name, k)).1} ⊆
        Set.pi ((Finset.range n).image fun k => (name, k) : Finset (Name × ℕ))
          fun _ => {x | x.1 ≤ W} := by
      intro draws below i i_mem
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp i_mem)
      exact not_lt.mp fun more => below ⟨k, more⟩
    refine (measure_mono inside).trans_eq ?_
    refine (Measure.infinitePi_pi _ fun _ _ => measurableSet_le measurable_fst
      measurable_const).trans ?_
    rw [Finset.prod_const, Finset.card_image_of_injective _ fun _ _ same => (Prod.mk.inj same).2,
      Finset.card_range]
  have limit := ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (lawOfOne_le_lt_one W_nonneg)
  exact le_antisymm (ge_of_tendsto' limit small) zero_le

/-- **For almost all draws the waits do not run out.** -/
theorem ae_isEndless : ∀ᵐ draws ∂law, draws.IsEndless := by
  have long : ∀ᵐ draws ∂law, ∀ name, ∀ W : ℕ, ∃ k, (W : ℝ) < (draws (name, k)).1 :=
    ae_all_iff.mpr fun name => ae_all_iff.mpr fun W => ae_exists_lt_wait name W.cast_nonneg
  filter_upwards [ae_wait_pos, long] with draws wait_pos long
  refine ⟨wait_pos, fun name W => ?_⟩
  obtain ⟨W', le⟩ := exists_nat_ge W
  obtain ⟨k, less⟩ := long name W'
  refine ⟨k + 1, le.trans_lt (less.trans_le ?_)⟩
  exact Finset.single_le_sum (f := fun k => (draws (name, k)).1)
    (fun k _ => (wait_pos (name, k)).le) (Finset.self_mem_range_succ k)

end MicroSimulator.Draws
