module

public import Mathlib.Topology.Algebra.Order.LiminfLimsup /- one-sided neighbourhoods -/
public import Mathlib.Topology.Instances.Real.Lemmas /- the real line -/
public import Mathlib.Tactic.LinearCombination /- linear_combination -/

/-!
# Quantities that move along lines

What a schedule states moves along a straight line but at finitely many times, where it may jump or
bend. `IsPiecewiseLine` says so of one time at a time: just before each time the quantity is on a
line, and just after it as well. In this form the property passes to all that is made of such
quantities. The sign of one does not change just before or just after a time, so a quantity that
follows one line or another by that sign is again such a quantity, `IsPiecewiseLine.ite_pos`.
-/

@[expose] public section

open Filter Set Topology

namespace MicroSimulator

/-- **A quantity is on a line** along a filter of times. -/
def IsLineAlong (l : Filter ℝ) (f : ℝ → ℝ) : Prop :=
  ∃ q m : ℝ, ∀ᶠ t in l, f t = q + t * m

/-- **A quantity moves along lines**: just before and just after each time it is on one. -/
def IsPiecewiseLine (f : ℝ → ℝ) : Prop :=
  ∀ t, IsLineAlong (𝓝[<] t) f ∧ IsLineAlong (𝓝[>] t) f

namespace IsLineAlong

variable {l : Filter ℝ} {f g : ℝ → ℝ} {t : ℝ}

/-- The sum of two such quantities. -/
theorem add (hf : IsLineAlong l f) (hg : IsLineAlong l g) : IsLineAlong l fun t => f t + g t := by
  obtain ⟨q, m, f_eq⟩ := hf
  obtain ⟨q', m', g_eq⟩ := hg
  refine ⟨q + q', m + m', ?_⟩
  filter_upwards [f_eq, g_eq] with t f_eq g_eq
  rw [f_eq, g_eq]
  ring

/-- A multiple of such a quantity. -/
theorem const_mul (c : ℝ) (hf : IsLineAlong l f) : IsLineAlong l fun t => c * f t := by
  obtain ⟨q, m, f_eq⟩ := hf
  refine ⟨c * q, c * m, ?_⟩
  filter_upwards [f_eq] with t f_eq
  rw [f_eq]
  ring

/-- What is the same along the filter. -/
theorem congr (hf : IsLineAlong l f) (same : ∀ᶠ t in l, g t = f t) : IsLineAlong l g := by
  obtain ⟨q, m, f_eq⟩ := hf
  exact ⟨q, m, by filter_upwards [f_eq, same] with t f_eq same using same.trans f_eq⟩

/-- **A line keeps its sign** just after a time and just before it. -/
theorem eventually_pos_or (hf : IsLineAlong l f) (side : l = 𝓝[<] t ∨ l = 𝓝[>] t) :
    (∀ᶠ s in l, 0 < f s) ∨ ∀ᶠ s in l, ¬0 < f s := by
  obtain ⟨q, m, f_eq⟩ := hf
  have near : l ≤ 𝓝 t := by
    rcases side with rfl | rfl <;> exact nhdsWithin_le_nhds
  have continuous : Continuous fun s : ℝ => q + s * m := by fun_prop
  rcases lt_trichotomy (q + t * m) 0 with below | zero | above
  · right
    filter_upwards [f_eq, near (continuous.continuousAt.eventually_lt continuousAt_const below)]
      with s f_eq below
    rw [f_eq]
    exact not_lt.mpr (le_of_lt below)
  · have value (s : ℝ) : q + s * m = (s - t) * m := by linear_combination zero
    rcases side with rfl | rfl
    · rcases lt_or_ge m 0 with falls | rises
      · left
        filter_upwards [f_eq, self_mem_nhdsWithin] with s f_eq before
        rw [f_eq, value]
        exact mul_pos_of_neg_of_neg (sub_neg.mpr before) falls
      · right
        filter_upwards [f_eq, self_mem_nhdsWithin] with s f_eq before
        rw [f_eq, value]
        exact not_lt.mpr (mul_nonpos_of_nonpos_of_nonneg (sub_neg.mpr before).le rises)
    · rcases lt_or_ge 0 m with rises | falls
      · left
        filter_upwards [f_eq, self_mem_nhdsWithin] with s f_eq after
        rw [f_eq, value]
        exact mul_pos (sub_pos.mpr after) rises
      · right
        filter_upwards [f_eq, self_mem_nhdsWithin] with s f_eq after
        rw [f_eq, value]
        exact not_lt.mpr (mul_nonpos_of_nonneg_of_nonpos (sub_pos.mpr after).le falls)
  · left
    filter_upwards [f_eq, near (continuousAt_const.eventually_lt continuous.continuousAt above)]
      with s f_eq above
    rwa [f_eq]

end IsLineAlong

namespace IsPiecewiseLine

variable {f g a : ℝ → ℝ}

/-- One line for all times. -/
theorem line (q m : ℝ) : IsPiecewiseLine fun t => q + t * m := fun _ =>
  ⟨⟨q, m, .of_forall fun _ => rfl⟩, ⟨q, m, .of_forall fun _ => rfl⟩⟩

/-- What does not change. -/
theorem const (q : ℝ) : IsPiecewiseLine fun _ => q := by
  simpa using line q 0

/-- The sum of two such quantities. -/
theorem add (hf : IsPiecewiseLine f) (hg : IsPiecewiseLine g) :
    IsPiecewiseLine fun t => f t + g t := fun t =>
  ⟨(hf t).1.add (hg t).1, (hf t).2.add (hg t).2⟩

/-- A multiple of one. -/
theorem const_mul (c : ℝ) (hf : IsPiecewiseLine f) : IsPiecewiseLine fun t => c * f t := fun t =>
  ⟨(hf t).1.const_mul c, (hf t).2.const_mul c⟩

/-- The opposite of one. -/
theorem neg (hf : IsPiecewiseLine f) : IsPiecewiseLine fun t => -f t := by
  simpa using hf.const_mul (-1)

/-- The difference of two. -/
theorem sub (hf : IsPiecewiseLine f) (hg : IsPiecewiseLine g) :
    IsPiecewiseLine fun t => f t - g t := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

/-- **A quantity that follows one of two by the sign of a third.** -/
theorem ite_pos (ha : IsPiecewiseLine a) (hf : IsPiecewiseLine f) (hg : IsPiecewiseLine g) :
    IsPiecewiseLine fun t => if 0 < a t then f t else g t := by
  have along {l : Filter ℝ} (ha : IsLineAlong l a) (hf : IsLineAlong l f) (hg : IsLineAlong l g)
      {t : ℝ} (side : l = 𝓝[<] t ∨ l = 𝓝[>] t) :
      IsLineAlong l fun t => if 0 < a t then f t else g t := by
    rcases ha.eventually_pos_or side with pos | not
    · exact hf.congr (pos.mono fun t pos => ite_eq_left pos)
    · exact hg.congr (not.mono fun t not => ite_eq_right not)
  exact fun t => ⟨along (ha t).1 (hf t).1 (hg t).1 (.inl rfl),
    along (ha t).2 (hf t).2 (hg t).2 (.inr rfl)⟩

/-- The same, where the third is zero as well. -/
theorem ite_nonneg (ha : IsPiecewiseLine a) (hf : IsPiecewiseLine f) (hg : IsPiecewiseLine g) :
    IsPiecewiseLine fun t => if 0 ≤ a t then f t else g t := by
  have same : (fun t => if 0 ≤ a t then f t else g t) =
      fun t => if 0 < -a t then g t else f t := by
    funext t
    by_cases sign : 0 ≤ a t
    · rw [ite_eq_left sign, ite_eq_right (by linarith)]
    · rw [ite_eq_right sign, ite_eq_left (by linarith)]
  rw [same]
  exact ha.neg.ite_pos hg hf

/-- **A quantity that follows one of two before a time** and the other from then on. -/
theorem ite_lt (T : ℝ) (hf : IsPiecewiseLine f) (hg : IsPiecewiseLine g) :
    IsPiecewiseLine fun t => if t < T then f t else g t := by
  have clock : IsPiecewiseLine fun t => T - t := by
    simpa [sub_eq_add_neg] using line T (-1)
  simpa only [sub_pos] using clock.ite_pos hf hg

/-- A quantity by a clock that started at another time. -/
theorem later (hf : IsPiecewiseLine f) (a : ℝ) : IsPiecewiseLine fun t => f (a + t) := by
  have moves (t : ℝ) : Tendsto (fun s => a + s) (𝓝 t) (𝓝 (a + t)) :=
    (continuous_const.add continuous_id).tendsto t
  have along {l l' : Filter ℝ} (moves : Tendsto (fun s => a + s) l l') (hf : IsLineAlong l' f) :
      IsLineAlong l fun t => f (a + t) := by
    obtain ⟨q, m, f_eq⟩ := hf
    refine ⟨q + a * m, m, ?_⟩
    filter_upwards [moves.eventually f_eq] with t f_eq
    rw [f_eq]
    ring
  exact fun t => ⟨along (tendsto_nhdsWithin_iff.mpr ⟨(moves t).mono_left nhdsWithin_le_nhds, by
      filter_upwards [self_mem_nhdsWithin] with s before using add_lt_add_right before a⟩)
        (hf (a + t)).1,
    along (tendsto_nhdsWithin_iff.mpr ⟨(moves t).mono_left nhdsWithin_le_nhds, by
      filter_upwards [self_mem_nhdsWithin] with s after using add_lt_add_right after a⟩)
        (hf (a + t)).2⟩

end IsPiecewiseLine

end MicroSimulator
