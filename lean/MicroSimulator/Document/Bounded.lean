module

public import MicroSimulator.Document.Growth /- total, Within -/
public import MicroSimulator.Document.Valid /- production, sources, loop, isTame -/
public import Mathlib.Analysis.ODE.Gronwall /- le_gronwallBound_of_liminf_deriv_right_le -/
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus /- d/dt ∫ -/

/-!
# Nothing runs away

`Model.isTame` is a condition on a list of monomials, and here it does its work. Suppose the
quantities of a colony are at most what is produced of them,

  `y_v(t) ≤ A + C ∫₀ᵗ (t₁(y) + ⋯ + tₙ(y))`,

with the monomials of `Model.production`. If the model is tame, `Model.exists_bound_of_isTame` gives
one number that all quantities stay below for the time `T`. The number depends on `A`, `C`, and `T`,
and not on the colony, so a history can not end because something became infinite.

The proof takes one loop after another. Whatever feeds a loop from outside is fed by less than the
loop is, and is already bounded by some `K`. The constants `A` and `C` may depend on that `K`. Each
monomial then has its other quantities below `K`, and those of the loop to a total power of at most
one, so it is at most a multiple of `1 + S` for the sum `S` of the loop. The sum obeys
`S(t) ≤ a + b ∫₀ᵗ S`, and Grönwall's inequality bounds it by `a exp(b t)`.
-/

@[expose] public section

open MeasureTheory Set

namespace MicroSimulator

/-! ### Grönwall's inequality for integrals -/

/-- **Grönwall's inequality** for a function that need not be continuous. -/
theorem le_mul_exp_of_le_integral {S : ℝ → ℝ} {a b T : ℝ} (b_nonneg : 0 ≤ b)
    (integrable : IntervalIntegrable S volume 0 T)
    (bound : ∀ t ∈ Icc 0 T, S t ≤ a + b * ∫ s in 0..t, S s) :
    ∀ t ∈ Icc 0 T, S t ≤ a * Real.exp (b * t) := by
  intro t₀ t₀_mem
  have T_nonneg : 0 ≤ T := t₀_mem.1.trans t₀_mem.2
  have on : ∀ t ∈ Icc 0 T, IntervalIntegrable S volume 0 t := fun t t_mem =>
    integrable.mono_set (uIcc_subset_uIcc_left (by rwa [uIcc_of_le T_nonneg]))
  -- a continuous bound of `S`
  let M : ℝ → ℝ := fun t => a + b * ∫ s in 0..t, S s
  have M_cont : ContinuousOn M (Icc 0 T) := by
    have := intervalIntegral.continuousOn_primitive_interval (μ := volume)
      ((intervalIntegrable_iff_integrableOn_Icc_of_le T_nonneg).mp integrable |>.mono_set
        (by rw [uIcc_of_le T_nonneg]))
    rw [uIcc_of_le T_nonneg] at this
    exact continuousOn_const.add (continuousOn_const.mul this)
  have M_int : ∀ t ∈ Icc 0 T, IntervalIntegrable M volume 0 t := fun t t_mem =>
    (M_cont.mono (Icc_subset_Icc_right t_mem.2)).intervalIntegrable_of_Icc t_mem.1
  let H : ℝ → ℝ := fun t => a + b * ∫ s in 0..t, M s
  have M_le : ∀ t ∈ Icc 0 T, M t ≤ H t := fun t t_mem =>
    add_le_add_right (mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_on t_mem.1
      (on t t_mem) (M_int t t_mem)
      fun s s_mem => bound s ⟨s_mem.1, s_mem.2.trans t_mem.2⟩) b_nonneg) a
  have H_cont : ContinuousOn H (Icc 0 T) := by
    have := intervalIntegral.continuousOn_primitive_interval (μ := volume) (f := M) (a := 0)
      (b := T) (by rw [uIcc_of_le T_nonneg]; exact M_cont.integrableOn_Icc)
    rw [uIcc_of_le T_nonneg] at this
    exact continuousOn_const.add (continuousOn_const.mul this)
  have derivative : ∀ t ∈ Ico 0 T, HasDerivWithinAt H (b * M t) (Ici t) t := by
    intro t t_mem
    have near : Icc 0 T ∈ nhdsWithin t (Ioi t) :=
      Filter.mem_of_superset (Ioc_mem_nhdsGT t_mem.2)
        fun s s_mem => ⟨t_mem.1.trans s_mem.1.le, s_mem.2⟩
    have right : ContinuousWithinAt M (Ioi t) t :=
      (M_cont t ⟨t_mem.1, t_mem.2.le⟩).mono_of_mem_nhdsWithin near
    have measurable : StronglyMeasurableAtFilter M (nhdsWithin t (Ioi t)) volume :=
      ⟨Icc 0 T, near, (M_cont.aestronglyMeasurable measurableSet_Icc)⟩
    exact ((intervalIntegral.integral_hasDerivWithinAt_right
      (M_int t ⟨t_mem.1, t_mem.2.le⟩) measurable right).const_mul b).const_add a
  have H_le := le_gronwallBound_of_liminf_deriv_right_le (f := H) (f' := fun t => b * M t)
    (δ := a) (K := b) (ε := 0) H_cont
    (fun t t_mem r r_gt => (derivative t t_mem).liminf_right_slope_le r_gt)
    (by simp [H])
    (fun t t_mem => by
      simpa using mul_le_mul_of_nonneg_left (M_le t ⟨t_mem.1, t_mem.2.le⟩) b_nonneg) t₀ t₀_mem
  rw [gronwallBound_ε0, sub_zero] at H_le
  exact ((bound t₀ t₀_mem).trans (M_le t₀ t₀_mem)).trans H_le

namespace Model

open Monomial

variable (model : Model)

/-! ### What feeds what -/

/-- Adding what feeds a set, often enough, gives a set to which nothing is added. -/
private theorem iterate_closed (S : Finset model.names.Quantity) :
    let step := fun found : Finset model.names.Quantity => found ∪ found.biUnion model.feeders
    step (step^[Fintype.card model.names.Quantity] S) =
      step^[Fintype.card model.names.Quantity] S := by
  intro step
  have grows (R : Finset model.names.Quantity) : R ⊆ step R := Finset.subset_union_left
  have count : ∀ n, step (step^[n] S) = step^[n] S ∨ n ≤ (step^[n] S).card := by
    intro n
    induction n with
    | zero => exact .inr (Nat.zero_le _)
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      by_cases closed : step (step^[n] S) = step^[n] S
      · exact .inl (by rw [closed, closed])
      · exact .inr ((Nat.succ_le_succ (ih.resolve_left closed)).trans
          (Finset.card_lt_card ((grows _).ssubset_of_ne (Ne.symm closed))))
  rcases count (Fintype.card model.names.Quantity) with closed | full
  · exact closed
  · have : step^[Fintype.card model.names.Quantity] S = Finset.univ :=
      (Finset.card_eq_iff_eq_univ _).mp (le_antisymm (Finset.card_le_univ _) full)
    rw [this]
    exact Finset.univ_subset_iff.mp (grows _)

/-- What feeds a source of a quantity is a source of it. -/
theorem feeders_subset_sources {v w : model.names.Quantity} (w_mem : w ∈ model.sources v) :
    model.feeders w ⊆ model.sources v := by
  have closed := model.iterate_closed (model.feeders v)
  intro x x_mem
  unfold sources
  rw [← closed]
  exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨w, w_mem, x_mem⟩)

/-- What feeds a quantity directly is a source of it. -/
theorem feeders_subset (v : model.names.Quantity) : model.feeders v ⊆ model.sources v := by
  unfold sources
  generalize Fintype.card model.names.Quantity = n
  induction n with
  | zero => exact Finset.Subset.rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans Finset.subset_union_left

/-- The sources of a source of a quantity are sources of it. -/
theorem sources_subset {v w : model.names.Quantity} (w_mem : w ∈ model.sources v) :
    model.sources w ⊆ model.sources v := by
  have start := model.feeders_subset_sources w_mem
  suffices ∀ n, (fun found => found ∪ found.biUnion model.feeders)^[n] (model.feeders w) ⊆
      model.sources v from this _
  intro n
  induction n with
  | zero => exact start
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact Finset.union_subset ih
      (Finset.biUnion_subset.mpr fun x x_mem => model.feeders_subset_sources (ih x_mem))

/-- A member of a loop is the quantity, or one that feeds it and is fed by it. -/
theorem mem_loop {v w : model.names.Quantity} :
    w ∈ model.loop v ↔ w = v ∨ w ∈ model.sources v ∧ v ∈ model.sources w := by
  simp [loop]

/-- The quantities of a loop have the same loop. -/
theorem loop_eq {v u : model.names.Quantity} (u_mem : u ∈ model.loop v) :
    model.loop u = model.loop v := by
  rcases model.mem_loop.mp u_mem with rfl | ⟨feeds, fed⟩
  · rfl
  ext w
  rw [mem_loop, mem_loop]
  constructor
  · rintro (rfl | ⟨w_feeds, w_fed⟩)
    · exact .inr ⟨feeds, fed⟩
    · exact .inr ⟨model.sources_subset feeds w_feeds, model.sources_subset w_fed fed⟩
  · rintro (rfl | ⟨w_feeds, w_fed⟩)
    · exact .inr ⟨fed, feeds⟩
    · exact .inr ⟨model.sources_subset fed w_feeds, model.sources_subset w_fed feeds⟩

/-- What feeds a loop from outside has fewer sources than the quantities of the loop. -/
private theorem card_lt {v u w : model.names.Quantity} (u_mem : u ∈ model.loop v)
    (w_mem : w ∈ model.feeders u) (outside : w ∉ model.loop v) :
    (insert w (model.sources w)).card < (insert v (model.sources v)).card := by
  have w_source : w ∈ model.sources v := by
    rcases model.mem_loop.mp u_mem with rfl | ⟨feeds, _⟩
    · exact model.feeders_subset _ w_mem
    · exact model.feeders_subset_sources feeds w_mem
  have not_mem : v ∉ insert w (model.sources w) := by
    rw [Finset.mem_insert, not_or]
    refine ⟨fun same => outside (model.mem_loop.mpr (.inl same.symm)), fun fed => ?_⟩
    exact outside (model.mem_loop.mpr (.inr ⟨w_source, fed⟩))
  refine Finset.card_lt_card ⟨?_, fun back => not_mem (back (Finset.mem_insert_self _ _))⟩
  exact Finset.insert_subset (Finset.mem_insert_of_mem w_source)
    ((model.sources_subset w_source).trans (Finset.subset_insert _ _))

/-! ### The bound -/

/-- **Quantities that are at most what is produced of them**, for the time `T`. The constants may
depend on a bound `K` of what feeds the loop of a quantity from outside. -/
structure IsFed (A C : ℝ → ℝ) (T : ℝ) (y : model.names.Quantity → ℝ → ℝ) : Prop where
  /-- no quantity is negative -/
  nonneg : ∀ v, ∀ t ∈ Icc 0 T, 0 ≤ y v t
  /-- the quantities can be integrated -/
  integrable : ∀ v, IntervalIntegrable (y v) volume 0 T
  /-- a quantity is at most a start and its production -/
  fed : ∀ v K, (∀ w ∈ model.feeders v, w ∉ model.loop v → ∀ t ∈ Icc 0 T, y w t ≤ K) →
    ∀ t ∈ Icc 0 T, y v t ≤ A K + C K * ∫ s in 0..t, total (model.production v) fun w => y w s

variable {model}

/-- In a tame model, a monomial of a loop is at most a multiple of one more than the sum of the
loop, where what feeds the loop from outside is at most `K`. -/
private theorem value_le (tame : model.isTame) {v u : model.names.Quantity}
    (u_mem : u ∈ model.loop v)
    {t : Monomial (Fin model.names.signals) (Fin model.names.species)}
    (t_mem : t ∈ model.production u) (K : ℝ) {q : model.names.Quantity → ℝ} (q_nonneg : 0 ≤ q)
    (outside : ∀ w ∈ model.feeders u, w ∉ model.loop v → q w ≤ K) :
    t.value q ≤ (∏ w, max 1 K ^ (((t w).untopD 0 : ℚ≥0) : ℝ)) *
      (1 + ∑ w ∈ model.loop v, q w) := by
  have total_le : ∑ w ∈ model.loop v, t w ≤ 1 := by
    rw [← model.loop_eq u_mem]
    exact of_decide_eq_true tame u t t_mem
  set S := ∑ w ∈ model.loop v, q w with S_eq
  have S_nonneg : 0 ≤ S := Finset.sum_nonneg fun w _ => q_nonneg w
  have one_le (w) : 1 ≤ max 1 K ^ (((t w).untopD 0 : ℚ≥0) : ℝ) :=
    Real.one_le_rpow (le_max_left _ _) (NNRat.cast_nonneg _)
  have finite : ∀ w ∈ model.loop v, t w ≠ ⊤ := fun w w_mem infinite => by
    have := (Finset.single_le_sum (f := t) (fun _ _ => zero_le) w_mem).trans total_le
    rw [infinite] at this
    exact absurd (top_le_iff.mp this) WithTop.one_ne_top
  have exponent : ∑ w ∈ model.loop v, (((t w).untopD 0 : ℚ≥0) : ℝ) ≤ 1 := by
    have lift : ((∑ w ∈ model.loop v, (t w).untopD 0 : ℚ≥0) : WithTop ℚ≥0) ≤ 1 := by
      rw [WithTop.coe_sum]
      refine (Finset.sum_congr rfl fun w w_mem => ?_).trans_le total_le
      obtain ⟨a, a_eq⟩ := WithTop.ne_top_iff_exists.mp (finite w w_mem)
      rw [← a_eq, WithTop.untopD_coe]
    have small : ∑ w ∈ model.loop v, (t w).untopD 0 ≤ 1 := by exact_mod_cast lift
    refine (map_sum (NNRat.castHom ℝ) _ _).symm.trans_le ?_
    exact (NNRat.cast_le.mpr small).trans_eq NNRat.cast_one
  unfold value
  calc ∏ w, q w ^ (((t w).untopD 0 : ℚ≥0) : ℝ)
      ≤ ∏ w, max 1 K ^ (((t w).untopD 0 : ℚ≥0) : ℝ) *
          (if w ∈ model.loop v then (1 + S) ^ (((t w).untopD 0 : ℚ≥0) : ℝ) else 1) := by
        refine Finset.prod_le_prod₀ (fun w _ => Real.rpow_nonneg (q_nonneg w) _) fun w _ => ?_
        split_ifs with inside
        · refine (Real.rpow_le_rpow (q_nonneg w) ?_ (NNRat.cast_nonneg _)).trans
            (le_mul_of_one_le_left (by positivity) (one_le w))
          exact (Finset.single_le_sum (f := q) (fun w _ => q_nonneg w) inside).trans
            (le_add_of_nonneg_left zero_le_one)
        · rw [mul_one]
          by_cases absent : t w = 0
          · simp [absent]
          refine Real.rpow_le_rpow (q_nonneg w) ((outside w ?_ inside).trans (le_max_right _ _))
            (NNRat.cast_nonneg _)
          simpa [feeders] using ⟨t, t_mem, absent⟩
    _ = (∏ w, max 1 K ^ (((t w).untopD 0 : ℚ≥0) : ℝ)) *
          (1 + S) ^ ∑ w ∈ model.loop v, (((t w).untopD 0 : ℚ≥0) : ℝ) := by
        rw [Finset.prod_mul_distrib, Finset.prod_ite_mem, Finset.univ_inter,
          Real.rpow_sum_of_pos (by linarith : 0 < 1 + S)]
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left ?_
          (Finset.prod_nonneg fun w _ => zero_le_one.trans (one_le w))
        simpa using Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ 1 + S) exponent

/-- **Nothing runs away.** The quantities of a tame model stay below one number for the time `T`,
the same for all colonies whose production has the same constants. -/
theorem exists_bound_of_isTame (tame : model.isTame) {A C : ℝ → ℝ} (C_nonneg : ∀ K, 0 ≤ C K)
    (T : ℝ) : ∃ B : ℝ, ∀ y, model.IsFed A C T y → ∀ v, ∀ t ∈ Icc 0 T, y v t ≤ B := by
  suffices each : ∀ v, ∃ B : ℝ, ∀ y, model.IsFed A C T y → ∀ t ∈ Icc 0 T, y v t ≤ B by
    choose B bound using each
    exact ⟨∑ v, |B v|, fun y fed v t t_mem => (bound v y fed t t_mem).trans
      ((le_abs_self _).trans (Finset.single_le_sum (f := fun v => |B v|)
        (fun _ _ => abs_nonneg _) (Finset.mem_univ v)))⟩
  intro v
  induction size : (insert v (model.sources v)).card using Nat.strong_induction_on
    generalizing v with
  | _ n step =>
  subst size
  -- a bound of all that feeds the loop from outside
  have outer : ∃ K : ℝ, ∀ y, model.IsFed A C T y → ∀ u ∈ model.loop v, ∀ w ∈ model.feeders u,
      w ∉ model.loop v → ∀ t ∈ Icc 0 T, y w t ≤ K := by
    have each (w : model.names.Quantity) : ∃ K : ℝ, ∀ y, model.IsFed A C T y →
        (∃ u ∈ model.loop v, w ∈ model.feeders u) → w ∉ model.loop v →
          ∀ t ∈ Icc 0 T, y w t ≤ K := by
      by_cases feeds : (∃ u ∈ model.loop v, w ∈ model.feeders u) ∧ w ∉ model.loop v
      · obtain ⟨⟨u, u_mem, w_mem⟩, outside⟩ := feeds
        obtain ⟨K, bound⟩ := step _ (model.card_lt u_mem w_mem outside) w rfl
        exact ⟨K, fun y fed _ _ => bound y fed⟩
      · exact ⟨0, fun y _ some out => absurd ⟨some, out⟩ feeds⟩
    choose K bound using each
    exact ⟨∑ w, |K w|, fun y fed u u_mem w w_mem outside t t_mem =>
      (bound w y fed ⟨u, u_mem, w_mem⟩ outside t t_mem).trans ((le_abs_self _).trans
        (Finset.single_le_sum (f := fun w => |K w|) (fun _ _ => abs_nonneg _)
          (Finset.mem_univ w)))⟩
  obtain ⟨K, outer⟩ := outer
  -- the constants of the loop
  let weight (t : Monomial (Fin model.names.signals) (Fin model.names.species)) : ℝ :=
    ∏ w, max 1 K ^ (((t w).untopD 0 : ℚ≥0) : ℝ)
  have weight_nonneg t : 0 ≤ weight t := Finset.prod_nonneg fun w _ =>
    Real.rpow_nonneg (zero_le_one.trans (le_max_left _ _)) _
  let D (u : model.names.Quantity) : ℝ := ((model.production u).map weight).sum
  have D_nonneg u : 0 ≤ D u := List.sum_nonneg fun a a_mem => by
    obtain ⟨t, _, rfl⟩ := List.mem_map.mp a_mem
    exact weight_nonneg t
  let a : ℝ := ∑ u ∈ model.loop v, (A K + C K * D u * T)
  let b : ℝ := ∑ u ∈ model.loop v, C K * D u
  have b_nonneg : 0 ≤ b := Finset.sum_nonneg fun u _ => mul_nonneg (C_nonneg K) (D_nonneg u)
  refine ⟨|a| * Real.exp (b * T), fun y fed t₀ t₀_mem => ?_⟩
  have T_nonneg : 0 ≤ T := t₀_mem.1.trans t₀_mem.2
  let S (t : ℝ) : ℝ := ∑ w ∈ model.loop v, y w t
  have S_int : IntervalIntegrable S volume 0 T := by
    have := IntervalIntegrable.sum (model.loop v) fun w _ => fed.integrable w
    rwa [Finset.sum_fn] at this
  have S_nonneg : ∀ t ∈ Icc 0 T, 0 ≤ S t := fun t t_mem =>
    Finset.sum_nonneg fun w _ => fed.nonneg w t t_mem
  have rate : ∀ u ∈ model.loop v, ∀ t ∈ Icc 0 T,
      total (model.production u) (fun w => y w t) ≤ D u * (1 + S t) := by
    intro u u_mem t t_mem
    unfold total
    rw [← List.sum_map_mul_right]
    exact List.sum_le_sum fun s s_mem => value_le tame u_mem s_mem K
      (fun w => fed.nonneg w t t_mem)
      fun w w_mem outside => outer y fed u u_mem w w_mem outside t t_mem
  have one : ∀ u ∈ model.loop v, ∀ t ∈ Icc 0 T,
      y u t ≤ (A K + C K * D u * T) + C K * D u * ∫ s in 0..t, S s := by
    intro u u_mem t t_mem
    have inside : uIcc 0 t ⊆ uIcc 0 T :=
      uIcc_subset_uIcc_left (by rwa [uIcc_of_le T_nonneg])
    have S_int' : IntervalIntegrable S volume 0 t := S_int.mono_set inside
    have produced : ∫ s in 0..t, total (model.production u) (fun w => y w s) ≤
        D u * (T + ∫ s in 0..t, S s) := by
      have above : ∫ s in 0..t, D u * (1 + S s) = D u * (t + ∫ s in 0..t, S s) := by
        rw [intervalIntegral.integral_const_mul,
          intervalIntegral.integral_add intervalIntegrable_const S_int']
        simp
      have integral_nonneg : 0 ≤ ∫ s in 0..t, S s :=
        intervalIntegral.integral_nonneg t_mem.1 fun s s_mem =>
          S_nonneg s ⟨s_mem.1, s_mem.2.trans t_mem.2⟩
      by_cases integrable : IntervalIntegrable
          (fun s => total (model.production u) fun w => y w s) volume 0 t
      · refine (intervalIntegral.integral_mono_on t_mem.1 integrable
          ((intervalIntegrable_const.add S_int').const_mul (D u))
          fun s s_mem => rate u u_mem s ⟨s_mem.1, s_mem.2.trans t_mem.2⟩).trans ?_
        rw [above]
        exact mul_le_mul_of_nonneg_left (add_le_add_left t_mem.2 _) (D_nonneg u)
      · rw [intervalIntegral.integral_undef integrable]
        exact mul_nonneg (D_nonneg u) (add_nonneg T_nonneg integral_nonneg)
    refine (fed.fed u K (fun w w_mem outside => outer y fed u u_mem w w_mem
      (by rwa [← model.loop_eq u_mem])) t t_mem).trans ?_
    calc A K + C K * ∫ s in 0..t, total (model.production u) (fun w => y w s)
        ≤ A K + C K * (D u * (T + ∫ s in 0..t, S s)) :=
          add_le_add_right (mul_le_mul_of_nonneg_left produced (C_nonneg K)) _
      _ = _ := by ring
  have sum : ∀ t ∈ Icc 0 T, S t ≤ a + b * ∫ s in 0..t, S s := by
    intro t t_mem
    refine (Finset.sum_le_sum fun u u_mem => one u u_mem t t_mem).trans_eq ?_
    rw [Finset.sum_add_distrib, Finset.sum_mul]
  calc y v t₀ ≤ S t₀ := Finset.single_le_sum (f := fun w => y w t₀)
        (fun w _ => fed.nonneg w t₀ t₀_mem) (model.mem_loop.mpr (.inl rfl))
    _ ≤ a * Real.exp (b * t₀) := le_mul_exp_of_le_integral b_nonneg S_int sum t₀ t₀_mem
    _ ≤ |a| * Real.exp (b * t₀) :=
        mul_le_mul_of_nonneg_right (le_abs_self a) (Real.exp_pos _).le
    _ ≤ |a| * Real.exp (b * T) := mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left t₀_mem.2 b_nonneg)) (abs_nonneg a)

end Model

end MicroSimulator
