module

public import Mathlib.Topology.MetricSpace.Lipschitz /- LipschitzOnWith.extend_pi -/
public import MicroSimulator.Transport.Signals.Lines /- IsPiecewiseLine -/
public import MicroSimulator.Transport.Signals.Stepped /- IsStepped -/

/-!
# Quantities that change at a bounded rate

What stands outside a port may follow a flow that the cells turn around, and then it moves along no
line. But it does not jump either, except at the few times at which a schedule does. `IsGradual`
says so of many courses at once: just before each time, and just after it, one number is above how
fast all of them change and how large they are. What moves along lines is such a course,
`IsPiecewiseLine.isGradual`, and so is what follows such courses by a law that is locally Lipschitz,
`IsGradual.comp`.

A stretch of time is compact, so it has only finitely many times at which such courses jump. The
levels of ports that change so are therefore those that `Device.IsStepped` asks for,
`Device.isStepped_of_isGradual`.
-/

@[expose] public section

open Filter Set Topology
open scoped NNReal

namespace MicroSimulator

variable {ι E E' : Type*} [NormedAddCommGroup E] [NormedAddCommGroup E'] {l : Filter ℝ}

/-- **Courses change gradually** along a filter of times: one number is above their rates and their
sizes. -/
def IsGradualAlong (l : Filter ℝ) (f : ι → ℝ → E) : Prop :=
  ∃ C : ℝ≥0, ∃ s ∈ l, ∀ a, LipschitzOnWith C (f a) s ∧ ∀ t ∈ s, ‖f a t‖ ≤ C

/-- **Courses change gradually** but at some times, at which they may jump: they do so just before
and just after each time. -/
def IsGradual (f : ι → ℝ → E) : Prop :=
  ∀ t, IsGradualAlong (𝓝[<] t) f ∧ IsGradualAlong (𝓝[>] t) f

namespace IsGradualAlong

/-- What is the same along the filter. -/
theorem congr {f g : ι → ℝ → E} (hf : IsGradualAlong l f) (same : ∀ᶠ t in l, ∀ a, g a t = f a t) :
    IsGradualAlong l g := by
  obtain ⟨C, s, s_mem, f_le⟩ := hf
  exact ⟨C, _, inter_mem s_mem same, fun a =>
    ⟨fun t t_mem r r_mem => by
      rw [t_mem.2 a, r_mem.2 a]
      exact (f_le a).1 t_mem.1 r_mem.1, fun t t_mem => by
      rw [t_mem.2 a]
      exact (f_le a).2 t t_mem.1⟩⟩

/-- **Courses that never jump**, with one bound on their rates and on where they start. -/
theorem of_lipschitzWith {t : ℝ} (near : l ≤ 𝓝 t) {f : ι → ℝ → E} {C : ℝ≥0}
    (lipschitz : ∀ a, LipschitzWith C (f a)) {M : ℝ} (start_le : ∀ a, ‖f a 0‖ ≤ M) :
    IsGradualAlong l f := by
  refine ⟨max C (M + C * (|t| + 1)).toNNReal, Metric.ball t 1,
    near (Metric.ball_mem_nhds t one_pos), fun a =>
      ⟨((lipschitz a).weaken (le_max_left _ _)).lipschitzOnWith, fun s s_mem => ?_⟩⟩
  refine le_trans ?_ ((Real.le_coe_toNNReal _).trans (NNReal.coe_le_coe.mpr (le_max_right _ _)))
  have moved := (lipschitz a).dist_le_mul s 0
  rw [dist_eq_norm, dist_zero_right, Real.norm_eq_abs] at moved
  have close : |s| ≤ |t| + 1 := by
    have := Metric.mem_ball.mp s_mem
    rw [Real.dist_eq] at this
    linarith [abs_sub_abs_le_abs_sub s t]
  linarith [norm_le_norm_add_norm_sub' (f a s) (f a 0), start_le a,
    mul_le_mul_of_nonneg_left close C.coe_nonneg]

/-- Two at a time. -/
theorem prodMk {f : ι → ℝ → E} {g : ι → ℝ → E'} (hf : IsGradualAlong l f)
    (hg : IsGradualAlong l g) : IsGradualAlong l fun a t => (f a t, g a t) := by
  obtain ⟨C, s, s_mem, f_le⟩ := hf
  obtain ⟨C', s', s'_mem, g_le⟩ := hg
  exact ⟨max C C', s ∩ s', inter_mem s_mem s'_mem, fun a =>
    ⟨((f_le a).1.mono inter_subset_left).prodMk ((g_le a).1.mono inter_subset_right),
      fun t t_mem => max_le_max ((f_le a).2 t t_mem.1) ((g_le a).2 t t_mem.2)⟩⟩

/-- Finitely many at a time. -/
theorem pi {κ : Type*} [Fintype κ] {f : ι → ℝ → κ → ℝ}
    (each : ∀ k, IsGradualAlong l fun a t => f a t k) : IsGradualAlong l f := by
  choose C s s_mem f_le using each
  have le (k : κ) : C k ≤ ∑ k, C k :=
    Finset.single_le_sum (fun _ _ => bot_le) (Finset.mem_univ k)
  refine ⟨∑ k, C k, ⋂ k, s k, iInter_mem.mpr s_mem, fun a => ⟨?_, fun t t_mem => ?_⟩⟩
  · refine .of_dist_le_mul fun t t_mem r r_mem => (dist_pi_le_iff (by positivity)).mpr fun k => ?_
    exact (((f_le k a).1.weaken (le k)).dist_le_mul t (mem_iInter.mp t_mem k) r
      (mem_iInter.mp r_mem k))
  · refine (pi_norm_le_iff_of_nonneg (NNReal.coe_nonneg _)).mpr fun k => ?_
    exact ((f_le k a).2 t (mem_iInter.mp t_mem k)).trans (NNReal.coe_le_coe.mpr (le k))

/-- **What follows such courses by a law that is locally Lipschitz**, because they stay in a
ball. -/
theorem comp [ProperSpace E] {F : E → E'} (lipschitz : LocallyLipschitz F) {f : ι → ℝ → E}
    (hf : IsGradualAlong l f) : IsGradualAlong l fun a t => F (f a t) := by
  obtain ⟨C, s, s_mem, f_le⟩ := hf
  have ball := isCompact_closedBall (0 : E) C
  obtain ⟨K, near⟩ := (lipschitz.locallyLipschitzOn (s := Metric.closedBall 0 C))
    |>.exists_lipschitzOnWith_of_compact ball
  obtain ⟨M, le⟩ := ball.exists_bound_of_continuousOn lipschitz.continuous.continuousOn
  have inside (a : ι) : MapsTo (f a) s (Metric.closedBall 0 C) := fun t t_mem =>
    mem_closedBall_zero_iff.mpr ((f_le a).2 t t_mem)
  exact ⟨max (K * C) M.toNNReal, s, s_mem, fun a =>
    ⟨(near.comp (f_le a).1 (inside a)).weaken (le_max_left _ _), fun t t_mem =>
      (le _ (inside a t_mem)).trans ((Real.le_coe_toNNReal M).trans
        (NNReal.coe_le_coe.mpr (le_max_right _ _)))⟩⟩

end IsGradualAlong

namespace IsGradual

/-- Two at a time. -/
theorem prodMk {f : ι → ℝ → E} {g : ι → ℝ → E'} (hf : IsGradual f) (hg : IsGradual g) :
    IsGradual fun a t => (f a t, g a t) := fun t =>
  ⟨(hf t).1.prodMk (hg t).1, (hf t).2.prodMk (hg t).2⟩

/-- Some of the courses, or some of them many times. -/
theorem reindex {ι' : Type*} {f : ι → ℝ → E} (hf : IsGradual f) (a : ι' → ι) :
    IsGradual fun i => f (a i) := fun t => by
  obtain ⟨⟨C, s, s_mem, below⟩, C', s', s'_mem, above⟩ := hf t
  exact ⟨⟨C, s, s_mem, fun i => below (a i)⟩, C', s', s'_mem, fun i => above (a i)⟩

/-- Finitely many at a time. -/
theorem pi {κ : Type*} [Fintype κ] {f : ι → ℝ → κ → ℝ} (each : ∀ k, IsGradual fun a t => f a t k) :
    IsGradual f := fun t =>
  ⟨.pi fun k => (each k t).1, .pi fun k => (each k t).2⟩

/-- **What follows such courses by a law that is locally Lipschitz.** -/
theorem comp [ProperSpace E] {F : E → E'} (lipschitz : LocallyLipschitz F) {f : ι → ℝ → E}
    (hf : IsGradual f) : IsGradual fun a t => F (f a t) := fun t =>
  ⟨(hf t).1.comp lipschitz, (hf t).2.comp lipschitz⟩

/-- **Courses that never jump**, with one bound on their rates and on where they start. -/
theorem of_lipschitzWith {f : ι → ℝ → E} {C : ℝ≥0} (lipschitz : ∀ a, LipschitzWith C (f a)) {M : ℝ}
    (start_le : ∀ a, ‖f a 0‖ ≤ M) : IsGradual f :=
  fun _ => ⟨.of_lipschitzWith nhdsWithin_le_nhds lipschitz start_le,
    .of_lipschitzWith nhdsWithin_le_nhds lipschitz start_le⟩

end IsGradual

/-- **What moves along lines changes gradually.** -/
theorem IsPiecewiseLine.isGradual {f : ℝ → ℝ} (lines : IsPiecewiseLine f) :
    IsGradual fun _ : ι => f := by
  have along {l : Filter ℝ} {t : ℝ} (near : l ≤ 𝓝 t) (line : IsLineAlong l f) :
      IsGradualAlong l fun _ : ι => f := by
    obtain ⟨q, m, same⟩ := line
    have lipschitz : LipschitzWith ‖m‖₊ fun t => q + t * m :=
      .of_dist_le_mul fun s t => le_of_eq (by
        rw [Real.dist_eq, Real.dist_eq, coe_nnnorm, Real.norm_eq_abs, ← abs_mul]
        ring_nf)
    exact (IsGradualAlong.of_lipschitzWith near (fun _ => lipschitz) fun _ => le_rfl).congr
      (same.mono fun _ same _ => same)
  exact fun t => ⟨along nhdsWithin_le_nhds (lines t).1, along nhdsWithin_le_nhds (lines t).2⟩

/-- What is Lipschitz on one side of a time is so up to the time, if it has no jump. -/
private theorem lipschitzOnWith_insert {g : ℝ → E} {C : ℝ≥0} {s : Set ℝ} {t T : ℝ}
    (lipschitz : LipschitzOnWith C g s) (continuous : ContinuousOn g (Icc 0 T))
    (inside : s ⊆ Icc 0 T)
    (near : ∀ x ∈ s, t ∈ closure s) : LipschitzOnWith C g (insert t s) := by
  rcases s.eq_empty_or_nonempty with rfl | ⟨x, x_mem⟩
  · rw [insert_empty_eq]
    exact .of_dist_le_mul fun x x_mem y y_mem => by
      rw [mem_singleton_iff.mp x_mem, mem_singleton_iff.mp y_mem, dist_self]
      positivity
  · exact ((lipschitzOnWith_closure_iff (continuous.mono (closure_minimal inside isClosed_Icc))).mpr
      lipschitz).mono (insert_subset (near x x_mem) subset_closure)

/-- **A course that changes gradually and has no jump** does so at a bounded rate. -/
theorem IsGradual.exists_lipschitzOnWith {ι : Type*} {f : ι → ℝ → E} (gradual : IsGradual f)
    (a : ι) {T : ℝ} (continuous : ContinuousOn (f a) (Icc 0 T)) :
    ∃ C : ℝ≥0, LipschitzOnWith C (f a) (Icc 0 T) := by
  refine LocallyLipschitzOn.exists_lipschitzOnWith_of_compact isCompact_Icc fun t t_mem => ?_
  obtain ⟨⟨C, s, s_mem, below⟩, C', s', s'_mem, above⟩ := gradual t
  obtain ⟨l, l_lt, l_sub⟩ := (mem_nhdsLT_iff_exists_Ioo_subset).mp s_mem
  obtain ⟨r, r_gt, r_sub⟩ := (mem_nhdsGT_iff_exists_Ioo_subset).mp s'_mem
  -- on each side of the time, and up to it
  have left : LipschitzOnWith C (f a) (Ioc l t ∩ Icc 0 T) := by
    refine (lipschitzOnWith_insert (t := t) (s := Ioo l t ∩ Icc 0 T)
      ((below a).1.mono fun x x_mem => l_sub x_mem.1) continuous inter_subset_right
      fun x x_mem => ?_).mono fun x x_mem => ?_
    · have between : Ioo x t ⊆ Ioo l t ∩ Icc 0 T := fun y y_mem =>
        ⟨⟨x_mem.1.1.trans y_mem.1, y_mem.2⟩, x_mem.2.1.trans y_mem.1.le, y_mem.2.le.trans t_mem.2⟩
      refine closure_mono between ?_
      rw [closure_Ioo x_mem.1.2.ne]
      exact ⟨x_mem.1.2.le, le_rfl⟩
    · exact x_mem.1.2.eq_or_lt.imp id fun lt =>
        (⟨⟨x_mem.1.1, lt⟩, x_mem.2⟩ : x ∈ Ioo l t ∩ Icc 0 T)
  have right : LipschitzOnWith C' (f a) (Ico t r ∩ Icc 0 T) := by
    refine (lipschitzOnWith_insert (t := t) (s := Ioo t r ∩ Icc 0 T)
      ((above a).1.mono fun x x_mem => r_sub x_mem.1) continuous inter_subset_right
      fun x x_mem => ?_).mono fun x x_mem => ?_
    · have between : Ioo t x ⊆ Ioo t r ∩ Icc 0 T := fun y y_mem =>
        ⟨⟨y_mem.1, y_mem.2.trans x_mem.1.2⟩, t_mem.1.trans y_mem.1.le, y_mem.2.le.trans x_mem.2.2⟩
      refine closure_mono between ?_
      rw [closure_Ioo x_mem.1.1.ne]
      exact ⟨le_rfl, x_mem.1.1.le⟩
    · exact x_mem.1.1.eq_or_lt.imp Eq.symm fun lt =>
        (⟨⟨lt, x_mem.1.2⟩, x_mem.2⟩ : x ∈ Ioo t r ∩ Icc 0 T)
  refine ⟨max C C', Ioo l r ∩ Icc 0 T,
    inter_mem (mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds l_lt r_gt)) self_mem_nhdsWithin, ?_⟩
  have both : ∀ x ∈ Ioo l r ∩ Icc 0 T, ∀ y ∈ Ioo l r ∩ Icc 0 T, x ≤ y →
      dist (f a x) (f a y) ≤ max C C' * dist x y := by
    intro x x_mem y y_mem le
    have first : (C : ℝ) ≤ max C C' := le_max_left _ _
    have second : (C' : ℝ) ≤ max C C' := le_max_right _ _
    rcases le_total y t with y_le | y_ge
    · exact (left.dist_le_mul x ⟨⟨x_mem.1.1, le.trans y_le⟩, x_mem.2⟩ y
        ⟨⟨y_mem.1.1, y_le⟩, y_mem.2⟩).trans (mul_le_mul_of_nonneg_right first dist_nonneg)
    rcases le_total t x with x_ge | x_le
    · exact (right.dist_le_mul x ⟨⟨x_ge, x_mem.1.2⟩, x_mem.2⟩ y
        ⟨⟨y_ge, y_mem.1.2⟩, y_mem.2⟩).trans (mul_le_mul_of_nonneg_right second dist_nonneg)
    have one := left.dist_le_mul x ⟨⟨x_mem.1.1, x_le⟩, x_mem.2⟩ t ⟨⟨l_lt, le_rfl⟩, t_mem⟩
    have two := right.dist_le_mul t ⟨⟨le_rfl, r_gt⟩, t_mem⟩ y ⟨⟨y_ge, y_mem.1.2⟩, y_mem.2⟩
    refine (dist_triangle _ (f a t) _).trans ((add_le_add
      (one.trans (mul_le_mul_of_nonneg_right first dist_nonneg))
      (two.trans (mul_le_mul_of_nonneg_right second dist_nonneg))).trans_eq ?_)
    rw [← mul_add, Real.dist_eq, Real.dist_eq, Real.dist_eq, abs_of_nonpos (by linarith),
      abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
    ring
  refine .of_dist_le_mul fun x x_mem y y_mem => ?_
  push_cast
  rcases le_total x y with le | le
  · exact both x x_mem y y_mem le
  · rw [dist_comm, dist_comm x]
    exact both y y_mem x x_mem le

/-- **Levels that change gradually change in steps**, where a concentration stands at any levels and
all but finitely many ports stand at zero. -/
theorem Device.isStepped_of_isGradual {σ : Type*} {device : Device σ}
    (allowed : ∀ level, (device.solutes level).Nonempty) {level : ι → ℝ → σ → ℝ} (F : Finset σ)
    (few : ∀ a, ∀ i ∉ F, ∀ t, level a t i = 0) (gradual : ∀ i, IsGradual fun a t => level a t i)
    {T : ℝ} (T_nonneg : 0 ≤ T) : device.IsStepped (range level) T := by
  classical
  -- the levels of the ports that count
  let x (a : ι) (t : ℝ) (i : F) : ℝ := level a t i
  have x_gradual : IsGradual x := .pi fun i => gradual i
  -- one more stretch of time in which they do not jump
  have further {s c : ℝ} (known : device.IsStepped (range level) s) (le : s ≤ c) {C : ℝ≥0}
      (slow : ∀ a, LipschitzOnWith C (x a) (Ioo s c) ∧ ∀ t ∈ Ioo s c, ‖x a t‖ ≤ C) :
      device.IsStepped (range level) c := by
    rcases le.eq_or_lt with rfl | lt
    · exact known
    obtain ⟨K, moving⟩ := device.exists_isMoving allowed F C (C + C * (c - s).toNNReal)
    refine .step known le (K := K) ?_
    rintro _ ⟨a, rfl⟩
    obtain ⟨y, y_slow, same⟩ := (slow a).1.extend_pi
    let now (t : ℝ) (i : σ) : ℝ := if i_mem : i ∈ F then y t ⟨i, i_mem⟩ else 0
    obtain ⟨held, rate, moves, held_le⟩ := moving now
      (fun i i_notMem t => dite_eq_right i_notMem) fun i => by
        by_cases i_mem : i ∈ F
        · simp only [now, i_mem, dite_true]
          exact .of_dist_le_mul fun t r => (dist_le_pi_dist _ _ _).trans (y_slow.dist_le_mul t r)
        · simp only [now, i_mem, dite_false]
          exact LipschitzWith.const' 0
    refine ⟨now, held, rate, moves, fun t t_mem => held_le t fun i => ?_, fun t t_mem => ?_⟩
    · by_cases i_mem : i ∈ F
      · simp only [now, i_mem, dite_true]
        have middle : (s + c) / 2 ∈ Ioo s c := ⟨by linarith, by linarith⟩
        have size := (slow a).2 _ middle
        rw [same middle] at size
        have moved := y_slow.dist_le_mul t ((s + c) / 2)
        rw [dist_eq_norm, Real.dist_eq] at moved
        have close : |t - (s + c) / 2| ≤ (c - s).toNNReal := by
          rw [Real.coe_toNNReal _ (by linarith), abs_le]
          constructor <;> linarith [t_mem.1, t_mem.2]
        refine (norm_le_pi_norm (y t) ⟨i, i_mem⟩).trans ?_
        push_cast
        linarith [norm_le_norm_add_norm_sub' (y t) (y ((s + c) / 2)),
          mul_le_mul_of_nonneg_left close C.coe_nonneg]
      · simp only [now, i_mem, dite_false, abs_zero]
        exact NNReal.coe_nonneg _
    · funext i
      by_cases i_mem : i ∈ F
      · simp only [now, i_mem, dite_true]
        exact congrFun (same t_mem) ⟨i, i_mem⟩
      · simp only [now, i_mem, dite_false]
        exact few a i i_mem t
  let known : Set ℝ := {t ∈ Icc 0 T | device.IsStepped (range level) t}
  have start : (0 : ℝ) ∈ known := ⟨⟨le_rfl, T_nonneg⟩, .start⟩
  have bounded : BddAbove known := ⟨T, fun t t_mem => t_mem.1.2⟩
  set c := sSup known
  have c_mem : c ∈ Icc 0 T := ⟨le_csSup bounded start, csSup_le ⟨0, start⟩ fun t t_mem => t_mem.1.2⟩
  -- the last such time is one
  have last : device.IsStepped (range level) c := by
    rcases c_mem.1.eq_or_lt with zero | pos
    · exact zero ▸ .start
    obtain ⟨C, near, near_mem, slow⟩ := (x_gradual c).1
    obtain ⟨s₀, s₀_lt, on⟩ := (mem_nhdsLT_iff_exists_Ioo_subset).mp near_mem
    obtain ⟨s, s_mem, s_gt⟩ := exists_lt_of_lt_csSup ⟨0, start⟩ (show s₀ < c from s₀_lt)
    have sub : Ioo s c ⊆ near := (Ioo_subset_Ioo_left s_gt.le).trans on
    exact further s_mem.2 (le_csSup bounded s_mem) fun a =>
      ⟨(slow a).1.mono sub, fun t t_mem => (slow a).2 t (sub t_mem)⟩
  rcases c_mem.2.eq_or_lt with same | c_lt
  · exact same ▸ last
  -- and there is none before the end
  exfalso
  obtain ⟨C, near, near_mem, slow⟩ := (x_gradual c).2
  obtain ⟨s₀, s₀_gt, on⟩ := (mem_nhdsGT_iff_exists_Ioo_subset).mp near_mem
  obtain ⟨s, s_gt, s_lt⟩ := exists_between (lt_min (show c < s₀ from s₀_gt) c_lt)
  have sub : Ioo c s ⊆ near := (Ioo_subset_Ioo_right (s_lt.le.trans (min_le_left _ _))).trans on
  exact not_lt.mpr (le_csSup bounded ⟨⟨c_mem.1.trans s_gt.le, s_lt.le.trans (min_le_right _ _)⟩,
    further last s_gt.le fun a =>
      ⟨(slow a).1.mono sub, fun t t_mem => (slow a).2 t (sub t_mem)⟩⟩) s_gt

end MicroSimulator
