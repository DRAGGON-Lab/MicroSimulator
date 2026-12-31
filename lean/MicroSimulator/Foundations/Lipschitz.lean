module

public import Mathlib.Analysis.Normed.Module.FiniteDimension /- ProperSpace, compact balls -/
public import Mathlib.Analysis.Normed.Operator.Bilinear /- le_opNorm₂ -/
public import Mathlib.Topology.Algebra.MetricSpace.Lipschitz /- exists_lipschitzOnWith_of_compact -/

/-!
# What changes little where its argument does

A rate of a colony, a weight of a cell, or the flow among the cells is seldom Lipschitz everywhere,
since most are products. But the numbers of a colony stay bounded for any stretch of time, and on
each ball all of them are Lipschitz, `IsLipschitzWithin`. That is what a unique motion asks for.
Sums, products, and whatever is linear in each of several arguments keep it.
-/

@[expose] public section

open Set

namespace MicroSimulator

/-- **Lipschitz on the ball** of radius `R`, with some constant. -/
def IsLipschitzWithin {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F] (R : ℝ)
    (f : E → F) : Prop :=
  ∃ K : ℝ, 0 ≤ K ∧ ∀ x y, ‖x‖ ≤ R → ‖y‖ ≤ R → ‖f x - f y‖ ≤ K * ‖x - y‖

namespace IsLipschitzWithin

variable {E F G : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedAddCommGroup G]
  {R : ℝ} {f g : E → F}

/-- A constant. -/
theorem const (a : F) : IsLipschitzWithin R fun _ : E => a :=
  ⟨0, le_rfl, by simp⟩

/-- A sum of two. -/
theorem add (hf : IsLipschitzWithin R f) (hg : IsLipschitzWithin R g) :
    IsLipschitzWithin R fun x => f x + g x := by
  obtain ⟨K, K_nonneg, f_le⟩ := hf
  obtain ⟨L, L_nonneg, g_le⟩ := hg
  refine ⟨K + L, add_nonneg K_nonneg L_nonneg, fun x y x_le y_le => ?_⟩
  rw [add_sub_add_comm, add_mul]
  exact (norm_add_le _ _).trans (add_le_add (f_le x y x_le y_le) (g_le x y x_le y_le))

/-- The opposite. -/
theorem neg (hf : IsLipschitzWithin R f) : IsLipschitzWithin R fun x => -f x := by
  obtain ⟨K, K_nonneg, f_le⟩ := hf
  refine ⟨K, K_nonneg, fun x y x_le y_le => ?_⟩
  rw [neg_sub_neg, norm_sub_rev]
  exact f_le x y x_le y_le

/-- A difference. -/
theorem sub (hf : IsLipschitzWithin R f) (hg : IsLipschitzWithin R g) :
    IsLipschitzWithin R fun x => f x - g x := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

/-- A finite sum. -/
theorem sum {ι : Type*} [Fintype ι] {f : ι → E → F} (hf : ∀ i, IsLipschitzWithin R (f i)) :
    IsLipschitzWithin R fun x => ∑ i, f i x := by
  choose K K_nonneg f_le using hf
  refine ⟨∑ i, K i, Finset.sum_nonneg fun i _ => K_nonneg i, fun x y x_le y_le => ?_⟩
  rw [← Finset.sum_sub_distrib, Finset.sum_mul]
  exact norm_sum_le_of_le _ fun i _ => f_le i x y x_le y_le

/-- Several at once. -/
theorem pi {ι : Type*} [Fintype ι] {F : ι → Type*} [∀ i, NormedAddCommGroup (F i)]
    {f : ∀ i, E → F i} (hf : ∀ i, IsLipschitzWithin R (f i)) :
    IsLipschitzWithin R fun x i => f i x := by
  choose K K_nonneg f_le using hf
  have sum_nonneg : 0 ≤ ∑ i, K i := Finset.sum_nonneg fun i _ => K_nonneg i
  refine ⟨∑ i, K i, sum_nonneg, fun x y x_le y_le => ?_⟩
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => (f_le i x y x_le y_le).trans ?_
  exact mul_le_mul_of_nonneg_right (Finset.single_le_sum (fun i _ => K_nonneg i)
    (Finset.mem_univ i)) (norm_nonneg _)

/-- Two at once. -/
theorem prodMk {g : E → G} (hf : IsLipschitzWithin R f) (hg : IsLipschitzWithin R g) :
    IsLipschitzWithin R fun x => (f x, g x) := by
  obtain ⟨K, K_nonneg, f_le⟩ := hf
  obtain ⟨L, L_nonneg, g_le⟩ := hg
  refine ⟨max K L, K_nonneg.trans (le_max_left _ _), fun x y x_le y_le => ?_⟩
  exact max_le ((f_le x y x_le y_le).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
    (norm_nonneg _))) ((g_le x y x_le y_le).trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
    (norm_nonneg _)))

/-- What is Lipschitz on a ball is bounded there. -/
theorem exists_le (hf : IsLipschitzWithin R f) : ∃ M : ℝ, 0 ≤ M ∧ ∀ x, ‖x‖ ≤ R → ‖f x‖ ≤ M := by
  obtain ⟨K, K_nonneg, f_le⟩ := hf
  refine ⟨K * |R| + ‖f 0‖, by positivity, fun x x_le => ?_⟩
  have R_nonneg := (norm_nonneg x).trans x_le
  have near := f_le x 0 x_le (by simpa using R_nonneg)
  rw [sub_zero] at near
  have moved := norm_sub_norm_le (f x) (f 0)
  rw [abs_of_nonneg R_nonneg]
  nlinarith [mul_le_mul_of_nonneg_left x_le K_nonneg]

/-- A multiple, where the factor varies as well. -/
theorem smul [NormedSpace ℝ F] {a : E → ℝ} (ha : IsLipschitzWithin R a)
    (hf : IsLipschitzWithin R f) : IsLipschitzWithin R fun x => a x • f x := by
  obtain ⟨A, A_nonneg, a_le⟩ := ha.exists_le
  obtain ⟨M, M_nonneg, f_le⟩ := hf.exists_le
  obtain ⟨K, K_nonneg, a_near⟩ := ha
  obtain ⟨L, L_nonneg, f_near⟩ := hf
  refine ⟨A * L + K * M, by positivity, fun x y x_le y_le => ?_⟩
  have split : a x • f x - a y • f y = a x • (f x - f y) + (a x - a y) • f y := by module
  rw [split]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, add_mul]
  refine add_le_add ?_ ?_
  · rw [mul_assoc]
    exact mul_le_mul (a_le x x_le) (f_near x y x_le y_le) (norm_nonneg _) A_nonneg
  · rw [mul_right_comm]
    exact mul_le_mul (a_near x y x_le y_le) (f_le y y_le) (norm_nonneg _) (by positivity)

/-- What a linear map makes of one. -/
theorem map [NormedSpace ℝ F] [NormedSpace ℝ G] (L : F →L[ℝ] G) (hf : IsLipschitzWithin R f) :
    IsLipschitzWithin R fun x => L (f x) := by
  obtain ⟨K, K_nonneg, f_le⟩ := hf
  refine ⟨‖L‖ * K, by positivity, fun x y x_le y_le => ?_⟩
  rw [← map_sub, mul_assoc]
  exact (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left (f_le x y x_le y_le) (norm_nonneg _))

/-- What a map makes of two that is linear in each. -/
theorem map₂ {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ F] [NormedSpace ℝ G]
    [NormedSpace ℝ H] (B : F →L[ℝ] G →L[ℝ] H) {g : E → G} (hf : IsLipschitzWithin R f)
    (hg : IsLipschitzWithin R g) : IsLipschitzWithin R fun x => B (f x) (g x) := by
  obtain ⟨M, M_nonneg, f_le⟩ := hf.exists_le
  obtain ⟨N, N_nonneg, g_le⟩ := hg.exists_le
  obtain ⟨K, K_nonneg, f_near⟩ := hf
  obtain ⟨L, L_nonneg, g_near⟩ := hg
  refine ⟨‖B‖ * M * L + ‖B‖ * K * N, by positivity, fun x y x_le y_le => ?_⟩
  have split : B (f x) (g x) - B (f y) (g y) = B (f x) (g x - g y) + B (f x - f y) (g y) := by
    simp only [map_sub, sub_apply]
    abel
  rw [split, add_mul]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · calc ‖B (f x) (g x - g y)‖ ≤ ‖B‖ * ‖f x‖ * ‖g x - g y‖ := B.le_opNorm₂ _ _
      _ ≤ ‖B‖ * M * (L * ‖x - y‖) := by
        gcongr
        exacts [f_le x x_le, g_near x y x_le y_le]
      _ = _ := by ring
  · calc ‖B (f x - f y) (g y)‖ ≤ ‖B‖ * ‖f x - f y‖ * ‖g y‖ := B.le_opNorm₂ _ _
      _ ≤ ‖B‖ * (K * ‖x - y‖) * N := by
        gcongr
        exacts [f_near x y x_le y_le, g_le y y_le]
      _ = _ := by ring

/-- One linear map after another. -/
theorem clm_comp {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ F] [NormedSpace ℝ G]
    [NormedSpace ℝ H] {T : E → G →L[ℝ] H} {S : E → F →L[ℝ] G} (hT : IsLipschitzWithin R T)
    (hS : IsLipschitzWithin R S) : IsLipschitzWithin R fun x => (T x).comp (S x) :=
  hT.map₂ (.compL ℝ F G H) hS

/-- What a linear map makes of a vector, where both vary. -/
theorem clm_apply [NormedSpace ℝ F] [NormedSpace ℝ G] {T : E → F →L[ℝ] G}
    (hT : IsLipschitzWithin R T) (hf : IsLipschitzWithin R f) :
    IsLipschitzWithin R fun x => T x (f x) :=
  hT.map₂ (.id ℝ (F →L[ℝ] G)) hf

/-- What is Lipschitz with one constant everywhere. -/
theorem of_le {K : ℝ} (K_nonneg : 0 ≤ K) (le : ∀ x y, ‖f x - f y‖ ≤ K * ‖x - y‖) :
    IsLipschitzWithin R f :=
  ⟨K, K_nonneg, fun x y _ _ => le x y⟩

/-- What is locally Lipschitz on a space of finitely many numbers. -/
theorem of_locallyLipschitz [ProperSpace E] (hf : LocallyLipschitz f) : IsLipschitzWithin R f := by
  obtain ⟨K, near⟩ := (hf.locallyLipschitzOn
    (s := Metric.closedBall 0 R)).exists_lipschitzOnWith_of_compact (isCompact_closedBall _ _)
  refine ⟨K, K.2, fun x y x_le y_le => ?_⟩
  simpa only [dist_eq_norm] using near.dist_le_mul x (by simpa using x_le) y (by simpa using y_le)

/-- One after another. -/
theorem comp {S : ℝ} {g : F → G} (hg : IsLipschitzWithin S g) (hf : IsLipschitzWithin R f)
    (within : ∀ x, ‖x‖ ≤ R → ‖f x‖ ≤ S) : IsLipschitzWithin R fun x => g (f x) := by
  obtain ⟨K, K_nonneg, g_le⟩ := hg
  obtain ⟨L, L_nonneg, f_le⟩ := hf
  refine ⟨K * L, mul_nonneg K_nonneg L_nonneg, fun x y x_le y_le => ?_⟩
  refine (g_le _ _ (within x x_le) (within y y_le)).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (f_le x y x_le y_le) K_nonneg

/-- The size of one. -/
theorem norm (hf : IsLipschitzWithin R f) : IsLipschitzWithin R fun x => ‖f x‖ := by
  obtain ⟨K, K_nonneg, le⟩ := hf
  exact ⟨K, K_nonneg, fun x y x_le y_le => (abs_norm_sub_norm_le _ _).trans (le x y x_le y_le)⟩

/-- What is Lipschitz on every ball is continuous. -/
theorem _root_.Continuous.of_isLipschitzWithin (hf : ∀ R, IsLipschitzWithin R f) :
    Continuous f := by
  refine continuous_iff_continuousAt.mpr fun x => ?_
  obtain ⟨K, K_nonneg, le⟩ := hf (‖x‖ + 1)
  have lipschitz : LipschitzOnWith K.toNNReal f (Metric.closedBall 0 (‖x‖ + 1)) :=
    LipschitzOnWith.of_dist_le_mul fun y y_mem z z_mem => by
      rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ K_nonneg]
      exact le y z (by simpa using y_mem) (by simpa using z_mem)
  refine lipschitz.continuousOn.continuousAt ?_
  refine Filter.mem_of_superset (Metric.ball_mem_nhds x one_pos) fun y y_mem => ?_
  rw [Metric.mem_ball, dist_eq_norm] at y_mem
  rw [mem_closedBall_zero_iff]
  linarith [norm_sub_norm_le y x]

end IsLipschitzWithin

/-- **What is linear in one of two things that it follows does so by one constant**, however large
that one is, for the other within a ball. -/
theorem _root_.LocallyLipschitz.exists_le_of_linear {Y V F : Type*} [NormedAddCommGroup Y]
    [ProperSpace Y] [NormedAddCommGroup V] [NormedSpace ℝ V] [ProperSpace V] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f : Y → V → F} (follows : LocallyLipschitz fun p : Y × V => f p.1 p.2)
    (linear : ∀ y (t : ℝ) v v', f y (t • (v - v')) - f y 0 = t • (f y v - f y v')) (R : ℝ) :
    ∃ K ≥ 0, ∀ y y', ‖y‖ ≤ R → ‖y'‖ ≤ R → ∀ v v', ‖v'‖ ≤ R →
      ‖f y v - f y' v'‖ ≤ K * (‖y - y'‖ + ‖v - v'‖) := by
  obtain ⟨K, K_nonneg, near⟩ := IsLipschitzWithin.of_locallyLipschitz (R := max R 1) follows
  refine ⟨K, K_nonneg, fun y y' y_le y'_le v v' v'_le => ?_⟩
  have within {y : Y} (y_le : ‖y‖ ≤ R) {v : V} (v_le : ‖v‖ ≤ max R 1) : ‖(y, v)‖ ≤ max R 1 :=
    max_le (y_le.trans (le_max_left _ _)) v_le
  have first : ‖f y v - f y v'‖ ≤ K * ‖v - v'‖ := by
    rcases eq_or_ne v v' with rfl | ne
    · simp
    have size : 0 < ‖v - v'‖ := norm_pos_iff.mpr (sub_ne_zero.mpr ne)
    have unit : ‖(‖v - v'‖⁻¹ • (v - v'))‖ = 1 := by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ size.ne']
    have one := near (y, ‖v - v'‖⁻¹ • (v - v')) (y, 0)
      (within y_le (unit.trans_le (le_max_right _ _))) (within y_le (by simp))
    rw [linear, Prod.mk_sub_mk, sub_self, sub_zero, norm_smul, Prod.norm_mk, norm_zero, unit,
      max_eq_right zero_le_one, norm_inv, norm_norm, mul_one, inv_mul_le_iff₀ size] at one
    exact one.trans_eq (mul_comm _ _)
  have second : ‖f y v' - f y' v'‖ ≤ K * ‖y - y'‖ := by
    have moved := near (y, v') (y', v') (within y_le (v'_le.trans (le_max_left _ _)))
      (within y'_le (v'_le.trans (le_max_left _ _)))
    simpa [Prod.norm_def] using moved
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add first second).trans ?_)
  exact (by ring : _ = _).le

end MicroSimulator
