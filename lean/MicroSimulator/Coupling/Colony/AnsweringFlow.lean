module

public import Mathlib.Algebra.Order.Chebyshev /- sq_sum_le_card_mul_sum_sq -/
public import MicroSimulator.Coupling.Colony.AboveLevels /- IsCourse.above_le -/
public import MicroSimulator.Coupling.Colony.AnsweringLevels /- CarriesAnswering -/
public import MicroSimulator.Coupling.Colony.MovingCourse /- IsCourse, exists_isCourse -/
public import MicroSimulator.Foundations.Iterated /- exists_fixed_course -/
public import MicroSimulator.Transport.Signals.Steep /- exists_slope_le -/

/-!
# A colony in a flow that answers it

Cells hold the fluid back, so where they are decides how the fluid flows, and the flow carries the
signals that they read. Cells that swim push the fluid as well, as fast as the signals have them
swim. Such a flow is a function `flow t s` of the time and of what the cells sense, which is all of
their numbers and what they read. A course of the colony in it is one in the flow that answers what
its own cells sense, `t ↦ flow t (colony.sensed p z t)`. The rates of the colony may depend on all
that the cells sense, so a cell that the flow moves needs nothing new. What stands outside the ports
may follow the numbers of the cells, as `AnsweringLevels` has it.

What is new is that two courses of one colony stand in two flows.
`IsCourse.norm_contents_sub_le` compares them. The flows differ as the contents do, and what that
does to a signal is told by the gradient of the signal, `IsCarried.norm_toAmount_sub_le_of_flows`.
A gradient may be large for a short time, but its square can be integrated over the time, and that
is enough for Grönwall's inequality.

So a colony has one course from each start, `IsCourse.unique_of_answer`, and it has one for as long
as its contents stay bounded, `exists_isCourse_of_answer`, which is for some time at least,
`exists_isCourse_briefly`. The course is found by iteration. Guess
what the cells sense, let the flow answer it, and take what they sense in that flow as the next
guess. All these flows have a common bound, so the gradients have one as well, and each round
brings two guesses closer by the same rule.

The iteration passes through flows that no colony makes, and of the contents in those nothing need
be known. So the rates of the cells are first cut off, `cut`, where they sense more than they will.
The contents of such a colony are bounded in every flow. Its course is one of the colony itself if
the contents never get as far as the cut, which is what the bound on true courses says.
-/

@[expose] public section

open MeasureTheory Set
open scoped NNReal

namespace MicroSimulator

/-- **Along what varies continuously for a time** a rate that depends on the time can be measured,
and it is bounded. What varies does so from the time `b` of the clock on, and stands still before
and after. -/
theorem IsTimedRate.exists_along {E F : Type*} [NormedAddCommGroup E] [ProperSpace E]
    [NormedAddCommGroup F] {f : ℝ → E → F} (timed : IsTimedRate f) {T : ℝ} (T_nonneg : 0 ≤ T)
    {x : ℝ → E} (continuous : ContinuousOn x (Icc 0 T)) (b : ℝ) :
    ∃ u : ℝ → F, StronglyMeasurable u ∧ (∃ U, ∀ t, ‖u t‖ ≤ U) ∧
      ∀ t, u (b + t) = f (b + t) (x (projIcc 0 T T_nonneg t)) := by
  let known (s : ℝ) : E := IccExtend T_nonneg ((Icc 0 T).domRestrict x) (s - b)
  have known_continuous : Continuous known :=
    (continuousOn_iff_continuous_domRestrict.mp continuous).Icc_extend'.comp (by fun_prop)
  obtain ⟨R, x_le⟩ := isCompact_Icc.exists_bound_of_continuousOn continuous
  have known_le (t : ℝ) : ‖known t‖ ≤ R := x_le _ (projIcc 0 T T_nonneg (t - b)).2
  have R_nonneg : 0 ≤ R := (norm_nonneg _).trans (known_le 0)
  obtain ⟨K, K_nonneg, near⟩ := timed.near R
  obtain ⟨C, zero_le⟩ := timed.zero_le
  refine ⟨fun t => f t (known t), timed.along known_continuous, ⟨C + K * R, fun t => ?_⟩,
    fun t => ?_⟩
  · have moved := near t (known t) 0 (known_le t) (by rwa [norm_zero])
    rw [sub_zero] at moved
    linarith [norm_le_norm_add_norm_sub' (f t (known t)) (f t 0), zero_le t,
      mul_le_mul_of_nonneg_left (known_le t) K_nonneg]
  · simp only [known, add_sub_cancel_left]
    rfl

namespace MovingColony

variable {σ κ ι J : Type*} [Fintype κ] [Fintype ι] [Fintype J] {device : Device σ}
  [IsFiniteMeasure device.volume] {colony colony' : MovingColony device.volume κ ι J}
  {level level' : κ → ℝ → σ → ℝ} {D D' : κ → ℝ → Lp ℝ ⊤ device.volume}
  {u u' : ℝ → device.Flow} {T α β : ℝ}
  {c₀ c₀' : κ → Lp ℝ 2 device.volume} {z₀ z₀' : J → ℝ} {p p' : ℝ → κ → device.SoluteField}
  {z z' : ℝ → J → ℝ} {flow flow' : ℝ → Senses κ ι J → device.Flow}
  {ports : κ → ℝ → (J → ℝ) → σ → ℝ} {slowed : κ → (J → ℝ) → Lp ℝ ⊤ device.volume}

variable (colony) in
/-- **What the cells sense** where the signals and the numbers are those of a course at the time
`t`. -/
noncomputable abbrev sensed (p : ℝ → κ → device.SoluteField) (z : ℝ → J → ℝ) (t : ℝ) :
    Senses κ ι J :=
  colony.senses (contents (fun k => (p t k).fst) (z t))

omit [IsFiniteMeasure device.volume] in
variable (colony) in
/-- **A flow that follows what the cells sense follows the contents.** -/
theorem exists_answer_sub_le (answers : IsTimedRate flow) (R : ℝ) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ t (y y' : Contents device.volume κ J), ‖y‖ ≤ R → ‖y'‖ ≤ R →
      ‖flow t (colony.senses y) - flow t (colony.senses y')‖ ≤ L * ‖y - y'‖ := by
  obtain ⟨m, -, senses_le⟩ := (colony.isLipschitzWithin_senses R).exists_le
  obtain ⟨Q, Q_nonneg, senses_near⟩ := colony.isLipschitzWithin_senses R
  obtain ⟨L, L_nonneg, answer⟩ := answers.near m
  refine ⟨L * Q, by positivity, fun t y y' y_le y'_le => ?_⟩
  rw [mul_assoc]
  exact (answer t _ _ (senses_le y y_le) (senses_le y' y'_le)).trans
    (mul_le_mul_of_nonneg_left (senses_near y y' y_le y'_le) L_nonneg)

/-! ### Courses in two flows -/

omit [IsFiniteMeasure device.volume] in
/-- **How steep the signals are** together at the time `t`. -/
noncomputable def steepness (p : ℝ → κ → device.SoluteField) (t : ℝ) : ℝ := ∑ k, ‖(p t k).snd‖

omit [IsFiniteMeasure device.volume] in
/-- It is not negative. -/
theorem steepness_nonneg (p : ℝ → κ → device.SoluteField) (t : ℝ) : 0 ≤ steepness p t :=
  Finset.sum_nonneg fun _ _ => norm_nonneg _

namespace IsCourse

/-- Along a course its square can be integrated. -/
theorem memLp_steepness (course : colony.IsCourse level D u T c₀ z₀ p z) :
    MemLp (steepness p) 2 (volume.restrict (Icc 0 T)) :=
  memLp_finsetSum _ fun k _ =>
    (device.fieldSlope.comp_memLp' (course.signals k).square_integrable).norm

/-- What is made of a signal along a course is square-integrable in time. -/
theorem memLp_signalRate (course : colony.IsCourse level D u T c₀ z₀ p z) (T_nonneg : 0 ≤ T)
    (k : κ) : MemLp (fun t => colony.signalRate 2
      (colony.senses (contents (fun k => (p t k).fst) (z t))) k (p t k).fst) 2
        (volume.restrict (Icc 0 T)) := by
  have rate : made colony 0 p z k = fun t => colony.signalRate 2
      (colony.senses (contents (fun k => (p t k).fst) (z t))) k (p t k).fst :=
    funext fun t => by rw [made, zero_smul, zero_add]
  exact rate ▸ course.memLp_made T_nonneg le_rfl k

/-- What is made of a signal along a course is bounded at each place. -/
theorem exists_abs_rate_le (course : colony.IsCourse level D u T c₀ z₀ p z) (T_nonneg : 0 ≤ T)
    (k : κ) : ∃ C, ∀ t ∈ Icc 0 T, ∀ᵐ x ∂device.volume, |colony.signalRate 2
      (colony.senses (contents (fun k => (p t k).fst) (z t))) k (p t k).fst x| ≤ C := by
  obtain ⟨R, within⟩ := course.exists_le T_nonneg
  obtain ⟨M, p_le⟩ := (course.signals k).bounded
  obtain ⟨G, L, -, -, made_le⟩ := colony.exists_abs_signalRate_le R k
  exact ⟨G + L * |M|, fun t t_mem => made_le _ (within t t_mem) _ _ (abs_nonneg M)
    ((p_le t t_mem).mono fun _ le => le.trans (le_abs_self M))⟩

/-- **How far two courses get apart** in the time `t`: what their colonies do differently, and
twice what the flows differ by, times how steep the signals of one of them are. -/
theorem intervalIntegrable_parting (course : colony.IsCourse level D u T c₀ z₀ p z)
    (course' : colony'.IsCourse level' D' u' T c₀' z₀' p' z')
    (u_square : MemLp u 2 (volume.restrict (Icc 0 T)))
    (u'_square : MemLp u' 2 (volume.restrict (Icc 0 T))) {t : ℝ} (t_mem : t ∈ Icc 0 T) :
    IntervalIntegrable (fun s => ‖colony'.reaction s (contents (fun k => (p' s k).fst) (z' s)) -
      colony.reaction s (contents (fun k => (p s k).fst) (z s))‖ +
        2 * (‖u' s - u s‖ * steepness p s)) volume 0 t := by
  have T_nonneg : 0 ≤ T := t_mem.1.trans t_mem.2
  have first := course.memLp_reaction T_nonneg 0
  have second := course'.memLp_reaction T_nonneg 0
  simp only [zero_smul, zero_add] at first second
  refine (intervalIntegrable_norm_sub second first t_mem).add
    (IntervalIntegrable.const_mul (IntervalIntegrable.mono_set ?_
      (uIcc_subset_uIcc_left (by rwa [uIcc_of_le T_nonneg]))) 2)
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le T_nonneg]
  exact (u'_square.sub u_square).norm.integrable_mul course.memLp_steepness

/-- The numbers of two courses get no farther apart than that. -/
theorem norm_numbers_sub_le (course : colony.IsCourse level D u T c₀ z₀ p z)
    (course' : colony'.IsCourse level' D' u' T c₀' z₀' p' z')
    (u_square : MemLp u 2 (volume.restrict (Icc 0 T)))
    (u'_square : MemLp u' 2 (volume.restrict (Icc 0 T))) {t : ℝ} (t_mem : t ∈ Icc 0 T) :
    ‖z' t - z t‖ ≤
      ‖contents (fun k => (p' 0 k).fst) (z' 0) - contents (fun k => (p 0 k).fst) (z 0)‖ +
        ∫ s in 0..t, (‖colony'.reaction s (contents (fun k => (p' s k).fst) (z' s)) -
          colony.reaction s (contents (fun k => (p s k).fst) (z s))‖ +
            2 * (‖u' s - u s‖ * steepness p s)) := by
  let y (t : ℝ) := contents (device := device) (fun k => (p t k).fst) (z t)
  let y' (t : ℝ) := contents (device := device) (fun k => (p' t k).fst) (z' t)
  have total := course.intervalIntegrable_parting course' u_square u'_square t_mem
  refine (pi_norm_le_iff_of_nonneg (add_nonneg (norm_nonneg _)
    (intervalIntegral.integral_nonneg t_mem.1 fun s _ => add_nonneg (norm_nonneg _)
      (mul_nonneg zero_le_two (mul_nonneg (norm_nonneg _) (steepness_nonneg p s)))))).mpr
        fun j => ?_
  have apart : z' t j - z t j = (z' 0 j - z 0 j) + ∫ s in 0..t,
      (colony'.change s (colony'.senses (y' s)) j - colony.change s (colony.senses (y s)) j) := by
    rw [intervalIntegral.integral_sub ((course'.numbers j).integrable_of_mem t_mem)
      ((course.numbers j).integrable_of_mem t_mem), (course'.numbers j).eq t t_mem,
      (course.numbers j).eq t t_mem]
    ring
  change ‖z' t j - z t j‖ ≤ _
  rw [apart]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · exact (norm_le_pi_norm (z' 0 - z 0) j).trans (norm_snd_le (y' 0 - y 0))
  · refine intervalIntegral.norm_integral_le_of_norm_le t_mem.1 (.of_forall fun s _ => ?_) total
    refine le_trans ?_ (le_add_of_nonneg_right (mul_nonneg zero_le_two
      (mul_nonneg (norm_nonneg _) (steepness_nonneg p s))))
    exact (norm_le_pi_norm (colony'.change s (colony'.senses (y' s)) -
      colony.change s (colony.senses (y s))) j).trans
        (norm_snd_le (colony'.reaction s (y' s) - colony.reaction s (y s)))

/-- **Courses in two flows** are no farther apart than their starts, what their colonies do
differently, and twice what the flows differ by, times how steep the signals of one of them are.
Where the levels of the ports and the diffusivities differ by at most `m`, a multiple of that is
added, `Device.leverage`. -/
theorem norm_contents_sub_le (course : colony.IsCourse level D u T c₀ z₀ p z)
    (course' : colony'.IsCourse level' D' u' T c₀' z₀' p' z')
    (admits : ∀ k, device.Admits (level k))
    (diffuses : ∀ k, device.Diffuses (Icc 0 T) (D k) α β)
    (diffuses' : ∀ k, device.Diffuses (Icc 0 T) (D' k) α β)
    (u_square : MemLp u 2 (volume.restrict (Icc 0 T)))
    (u'_square : MemLp u' 2 (volume.restrict (Icc 0 T))) {t : ℝ} (t_mem : t ∈ Icc 0 T) {m W G : ℝ}
    (m_nonneg : 0 ≤ m) (level_near : ∀ s ∈ Icc 0 t, ∀ k i, |level' k s i - level k s i| ≤ m)
    (slowed_near : ∀ s ∈ Icc 0 t, ∀ k, ‖D' k s - D k s‖ ≤ m) (W_nonneg : 0 ≤ W)
    (apart : ∫ s in 0..T, ‖u' s - u s‖ ^ 2 ≤ W ^ 2)
    (steep : ∫ s in 0..T, steepness p s ^ 2 ≤ G) :
    ‖contents (fun k => (p' t k).fst) (z' t) - contents (fun k => (p t k).fst) (z t)‖ ≤
      ‖contents (fun k => (p' 0 k).fst) (z' 0) - contents (fun k => (p 0 k).fst) (z 0)‖ +
        (∫ s in 0..t, (‖colony'.reaction s (contents (fun k => (p' s k).fst) (z' s)) -
          colony.reaction s (contents (fun k => (p s k).fst) (z s))‖ +
            2 * (‖u' s - u s‖ * steepness p s))) + m * device.leverage α T W G := by
  have T_nonneg : 0 ≤ T := t_mem.1.trans t_mem.2
  have part : uIcc 0 t ⊆ uIcc 0 T := uIcc_subset_uIcc_left (by rwa [uIcc_of_le T_nonneg])
  let y (t : ℝ) := contents (device := device) (fun k => (p t k).fst) (z t)
  let y' (t : ℝ) := contents (device := device) (fun k => (p' t k).fst) (z' t)
  have total := course.intervalIntegrable_parting course' u_square u'_square t_mem
  have added_nonneg : 0 ≤ m * device.leverage α T W G :=
    mul_nonneg m_nonneg (Device.leverage_nonneg W_nonneg _ _ _)
  have rest_nonneg : 0 ≤ ∫ s in 0..t, (‖colony'.reaction s (y' s) - colony.reaction s (y s)‖ +
      2 * (‖u' s - u s‖ * steepness p s)) :=
    intervalIntegral.integral_nonneg t_mem.1 fun s _ => add_nonneg (norm_nonneg _)
      (mul_nonneg zero_le_two (mul_nonneg (norm_nonneg _) (steepness_nonneg p s)))
  refine max_le ((pi_norm_le_iff_of_nonneg (add_nonneg (add_nonneg (norm_nonneg _) rest_nonneg)
    added_nonneg)).mpr fun k => ?_) ((course.norm_numbers_sub_le course' u_square u'_square
      t_mem).trans (le_add_of_nonneg_right added_nonneg))
  · -- a signal
    have less : volume.restrict (Icc 0 t) ≤ volume.restrict (Icc 0 T) :=
      Measure.restrict_mono (Icc_subset_Icc_right t_mem.2) le_rfl
    have g_square := course.memLp_signalRate T_nonneg k
    have g'_square := course'.memLp_signalRate T_nonneg k
    have sub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right t_mem.2
    have one (s : ℝ) : ‖(p s k).snd‖ ≤ steepness p s :=
      Finset.single_le_sum (f := fun k => ‖(p s k).snd‖) (fun _ _ => norm_nonneg _)
        (Finset.mem_univ k)
    obtain ⟨C, made_le⟩ := course.exists_abs_rate_le T_nonneg k
    have squares {w : ℝ → ℝ} (square : MemLp w 2 (volume.restrict (Icc 0 T))) :
        IntervalIntegrable (fun s => w s ^ 2) volume 0 T :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le T_nonneg).mpr square.integrable_sq
    have apart_part : ∫ s in 0..t, ‖u' s - u s‖ ^ 2 ≤ W ^ 2 :=
      (intervalIntegral.integral_mono_interval le_rfl t_mem.1 t_mem.2
        (.of_forall fun _ => sq_nonneg _) (squares (u'_square.sub u_square).norm)).trans apart
    have steep_part : ∫ s in 0..t, ‖(p s k).snd‖ ^ 2 ≤ G := by
      have slope := squares
        (device.fieldSlope.comp_memLp' (course.signals k).square_integrable).norm
      exact ((intervalIntegral.integral_mono_interval le_rfl t_mem.1 t_mem.2
        (.of_forall fun _ => sq_nonneg _) slope).trans
          (intervalIntegral.integral_mono_on T_nonneg slope (squares course.memLp_steepness)
            fun s _ => pow_le_pow_left₀ (norm_nonneg _) (one s) 2)).trans steep
    refine ((((course'.signals k).mono t_mem).norm_toAmount_sub_le_of_media (admits k)
      ((course.signals k).mono t_mem) ((diffuses' k).mono sub) ((diffuses k).mono sub) le_rfl
      (u'_square.mono_measure less) (u_square.mono_measure less) (g'_square.mono_measure less)
      (g_square.mono_measure less) (.of_forall fun s s_mem => made_le s (sub s_mem)) m_nonneg
      (fun s s_mem => level_near s s_mem k) (fun s s_mem => slowed_near s s_mem k) W_nonneg
      apart_part steep_part ⟨t_mem.1, le_rfl⟩).trans (add_le_add_right (mul_le_mul_of_nonneg_left
        (Device.leverage_mono W_nonneg ((intervalIntegral.integral_nonneg T_nonneg fun _ _ =>
          sq_nonneg _).trans steep) t_mem.2) m_nonneg) _)).trans
        (add_le_add_left (add_le_add (norm_signal_le (y' 0 - y 0) k) ?_) _)
    refine intervalIntegral.integral_mono_on t_mem.1 ((intervalIntegrable_norm_sub
      ((toAmount _).comp_memLp' g'_square) ((toAmount _).comp_memLp' g_square) t_mem).add
        (((Device.intervalIntegrable_diverted T_nonneg u'_square u_square
          (course.signals k).square_integrable).mono_set part).const_mul 2)) total
            fun s _ => add_le_add ?_ ?_
    · rw [toAmount_signalRate, toAmount_signalRate]
      exact norm_signal_le (colony'.reaction s (y' s) - colony.reaction s (y s)) k
    · have := one s
      gcongr

/-- The numbers vary continuously along a course. -/
theorem continuousOn_numbers (course : colony.IsCourse level D u T c₀ z₀ p z) (T_nonneg : 0 ≤ T) :
    ContinuousOn z (Icc 0 T) :=
  continuousOn_pi.mpr fun j => (course.numbers j).continuousOn T_nonneg

/-- What the cells sense varies continuously along a course. -/
theorem continuousOn_sensed (course : colony.IsCourse level D u T c₀ z₀ p z) (T_nonneg : 0 ≤ T) :
    ContinuousOn (colony.sensed p z) (Icc 0 T) :=
  colony.continuous_senses.comp_continuousOn (course.continuousOn_contents T_nonneg)

/-- A flow that answers the cells of a course can be measured, and it is bounded for its time. -/
theorem memLp_answer (course : colony.IsCourse level D u T c₀ z₀ p z)
    (answers : IsTimedRate flow) (T_nonneg : 0 ≤ T) :
    MemLp (fun t => flow t (colony.sensed p z t)) 2 (volume.restrict (Icc 0 T)) := by
  obtain ⟨w, measurable, ⟨U, w_le⟩, same⟩ := answers.exists_along T_nonneg
    (course.continuousOn_sensed T_nonneg) 0
  refine (MemLp.of_bound measurable.aestronglyMeasurable U (.of_forall w_le)).ae_eq
    ((ae_restrict_iff' measurableSet_Icc).mpr (.of_forall fun t t_mem => ?_))
  have now := same t
  rwa [zero_add, projIcc_of_mem T_nonneg t_mem] at now

/-- The colony itself senses the same as from the time `a` on, so this holds of what it senses. -/
theorem continuousOn_sensed_later {a : ℝ}
    (course : (colony.later a).IsCourse level D u T c₀ z₀ p z) (T_nonneg : 0 ≤ T) :
    ContinuousOn (colony.sensed p z) (Icc 0 T) :=
  course.continuousOn_sensed T_nonneg

/-- And this of the flow that answers it. -/
theorem memLp_answer_later {a : ℝ} (course : (colony.later a).IsCourse level D u T c₀ z₀ p z)
    (answers : IsTimedRate flow) (T_nonneg : 0 ≤ T) :
    MemLp (fun t => flow t (colony.sensed p z t)) 2 (volume.restrict (Icc 0 T)) :=
  course.memLp_answer answers T_nonneg

/-- And this of what is made of each signal. -/
theorem memLp_signalRate_later {a : ℝ} (course : (colony.later a).IsCourse level D u T c₀ z₀ p z)
    (T_nonneg : 0 ≤ T) (k : κ) :
    MemLp (fun t => colony.signalRate 2 (colony.sensed p z t) k (p t k).fst) 2
      (volume.restrict (Icc 0 T)) :=
  course.memLp_signalRate T_nonneg k

/-- **Courses whose colonies, flows, and levels follow each other stay near.** The rates of the two
colonies differ by at most `K` times what the courses differ by, and by `δ` more. The flows do so
with the constant `L`, and the levels and the diffusivities with `N`. The signals of the first
course are not too steep over the time. -/
theorem sq_norm_contents_sub_le (course : colony.IsCourse level D u T c₀ z₀ p z)
    (course' : colony'.IsCourse level' D' u' T c₀' z₀' p' z')
    (admits : ∀ k, device.Admits (level k))
    (diffuses : ∀ k, device.Diffuses (Icc 0 T) (D k) α β)
    (diffuses' : ∀ k, device.Diffuses (Icc 0 T) (D' k) α β)
    (u_square : MemLp u 2 (volume.restrict (Icc 0 T)))
    (u'_square : MemLp u' 2 (volume.restrict (Icc 0 T))) {K L N δ H S W G Λ : ℝ} (δ_nonneg : 0 ≤ δ)
    (N_nonneg : 0 ≤ N)
    (react : ∀ t ∈ Icc 0 T, ‖colony'.reaction t (contents (fun k => (p' t k).fst) (z' t)) -
      colony.reaction t (contents (fun k => (p t k).fst) (z t))‖ ≤ δ +
        K * ‖contents (fun k => (p' t k).fst) (z' t) - contents (fun k => (p t k).fst) (z t)‖)
    (answer : ∀ t ∈ Icc 0 T, ‖u' t - u t‖ ≤ δ +
      L * ‖contents (fun k => (p' t k).fst) (z' t) - contents (fun k => (p t k).fst) (z t)‖)
    (level_near : ∀ t ∈ Icc 0 T, ∀ k i, |level' k t i - level k t i| ≤ δ + N * ‖z' t - z t‖)
    (slowed_near : ∀ t ∈ Icc 0 T, ∀ k, ‖D' k t - D k t‖ ≤ δ + N * ‖z' t - z t‖)
    (W_nonneg : 0 ≤ W) (apart : ∫ s in 0..T, ‖u' s - u s‖ ^ 2 ≤ W ^ 2)
    (steep : ∫ s in 0..T, steepness p s ^ 2 ≤ G) (Λ_ge : device.leverage α T W G ≤ Λ)
    (H_le : ∫ s in 0..T, ((1 + N * Λ) * (K + 2 * L * steepness p s)) ^ 2 ≤ H)
    (S_le : ∫ s in 0..T, steepness p s ≤ S) :
    ∀ t ∈ Icc 0 T,
      ‖contents (fun k => (p' t k).fst) (z' t) - contents (fun k => (p t k).fst) (z t)‖ ^ 2 ≤
        2 * ((1 + N * Λ) *
          (‖contents (fun k => (p' 0 k).fst) (z' 0) - contents (fun k => (p 0 k).fst) (z 0)‖ +
            δ * (T + 2 * S + Λ))) ^ 2 * Real.exp (2 * H * t) := by
  intro t₀ t₀_mem
  have T_nonneg : 0 ≤ T := t₀_mem.1.trans t₀_mem.2
  have Λ_nonneg : 0 ≤ Λ := (Device.leverage_nonneg W_nonneg _ _ _).trans Λ_ge
  let P : ℝ := 1 + N * Λ
  have P_ge : 1 ≤ P := le_add_of_nonneg_right (by positivity)
  let y (t : ℝ) := contents (device := device) (fun k => (p t k).fst) (z t)
  let y' (t : ℝ) := contents (device := device) (fun k => (p' t k).fst) (z' t)
  have distance : ContinuousOn (fun t => ‖y' t - y t‖) (Icc 0 T) :=
    ((course'.continuousOn_contents T_nonneg).sub (course.continuousOn_contents T_nonneg)).norm
  have factor : MemLp (fun s => K + 2 * L * steepness p s) 2 (volume.restrict (Icc 0 T)) :=
    (memLp_const K).add (course.memLp_steepness.const_mul (2 * L))
  have steep_line : IntervalIntegrable (steepness p) volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le T_nonneg).mpr
      (course.memLp_steepness.integrable one_le_two)
  obtain ⟨C, C_le⟩ := isCompact_Icc.exists_bound_of_continuousOn distance
  have distance_square : MemLp (fun t => ‖y' t - y t‖) 2 (volume.restrict (Icc 0 T)) :=
    .of_bound (distance.aestronglyMeasurable measurableSet_Icc) C
      ((ae_restrict_iff' measurableSet_Icc).mpr (.of_forall C_le))
  refine sq_le_mul_exp_of_le_integral (S := fun t => ‖y' t - y t‖) (fun _ _ => norm_nonneg _)
    distance (factor.const_mul P) H_le (fun t t_mem => ?_) t₀ t₀_mem
  have part : uIcc 0 t ⊆ uIcc 0 T := uIcc_subset_uIcc_left (by rwa [uIcc_of_le T_nonneg])
  have product : IntervalIntegrable (fun s => (K + 2 * L * steepness p s) * ‖y' s - y s‖)
      volume 0 t := by
    refine IntervalIntegrable.mono_set ?_ part
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le T_nonneg]
    exact factor.integrable_mul distance_square
  have extra : IntervalIntegrable (fun s => δ * (1 + 2 * steepness p s)) volume 0 t :=
    ((intervalIntegrable_const.add (steep_line.const_mul 2)).const_mul δ).mono_set part
  -- how far the numbers get apart, and the levels with them
  let gap (t : ℝ) : ℝ := ‖y' 0 - y 0‖ +
    ∫ s in 0..t, (‖colony'.reaction s (y' s) - colony.reaction s (y s)‖ +
      2 * (‖u' s - u s‖ * steepness p s))
  have parting := course.intervalIntegrable_parting course' u_square u'_square t_mem
  have gap_mono (s : ℝ) (s_mem : s ∈ Icc 0 t) : gap s ≤ gap t :=
    add_le_add_right (intervalIntegral.integral_mono_interval le_rfl s_mem.1 s_mem.2
      (.of_forall fun s => add_nonneg (norm_nonneg _) (mul_nonneg zero_le_two
        (mul_nonneg (norm_nonneg _) (steepness_nonneg p s)))) parting) _
  have gap_nonneg : 0 ≤ gap t := (norm_nonneg _).trans
    (course.norm_numbers_sub_le course' u_square u'_square t_mem)
  have follow (s : ℝ) (s_mem : s ∈ Icc 0 t) : δ + N * ‖z' s - z s‖ ≤ δ + N * gap t :=
    add_le_add_right (mul_le_mul_of_nonneg_left ((course.norm_numbers_sub_le course' u_square
      u'_square ⟨s_mem.1, s_mem.2.trans t_mem.2⟩).trans (gap_mono s s_mem)) N_nonneg) _
  have m_nonneg : 0 ≤ δ + N * gap t := by positivity
  have near := (course.norm_contents_sub_le course' admits diffuses diffuses' u_square u'_square
    t_mem m_nonneg
    (fun s s_mem k i => (level_near s ⟨s_mem.1, s_mem.2.trans t_mem.2⟩ k i).trans (follow s s_mem))
    (fun s s_mem k => (slowed_near s ⟨s_mem.1, s_mem.2.trans t_mem.2⟩ k).trans (follow s s_mem))
    W_nonneg apart steep).trans (add_le_add_right (mul_le_mul_of_nonneg_left Λ_ge m_nonneg) _)
  have rate_le : ∫ s in 0..t, (‖colony'.reaction s (y' s) - colony.reaction s (y s)‖ +
      2 * (‖u' s - u s‖ * steepness p s)) ≤
        ∫ s in 0..t, (δ * (1 + 2 * steepness p s) +
          (K + 2 * L * steepness p s) * ‖y' s - y s‖) := by
    refine intervalIntegral.integral_mono_on t_mem.1 parting (extra.add product)
      fun s s_mem => ?_
    have s_mem' : s ∈ Icc 0 T := ⟨s_mem.1, s_mem.2.trans t_mem.2⟩
    have moved := mul_le_mul_of_nonneg_right (answer s s_mem') (steepness_nonneg p s)
    linarith [react s s_mem']
  have steep_le : ∫ s in 0..t, steepness p s ≤ S := (intervalIntegral.integral_mono_interval le_rfl
    t_mem.1 t_mem.2 (.of_forall (steepness_nonneg p)) steep_line).trans S_le
  have extra_le : ∫ s in 0..t, δ * (1 + 2 * steepness p s) ≤ δ * (T + 2 * S) := by
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add intervalIntegrable_const
      ((steep_line.mono_set part).const_mul 2), intervalIntegral.integral_const,
      intervalIntegral.integral_const_mul, sub_zero, smul_eq_mul, mul_one]
    gcongr
    exact t_mem.2
  rw [intervalIntegral.integral_add extra product] at rate_le
  have gap_le : gap t ≤ ‖y' 0 - y 0‖ + (δ * (T + 2 * S) +
      ∫ s in 0..t, (K + 2 * L * steepness p s) * ‖y' s - y s‖) :=
    add_le_add_right (rate_le.trans (add_le_add_left extra_le _)) _
  have moved := mul_le_mul_of_nonneg_left gap_le (zero_le_one.trans P_ge)
  have added : δ * Λ ≤ P * (δ * Λ) := le_mul_of_one_le_left (by positivity) P_ge
  have scaled : ∫ s in 0..t, P * (K + 2 * L * steepness p s) * ‖y' s - y s‖ =
      P * ∫ s in 0..t, (K + 2 * L * steepness p s) * ‖y' s - y s‖ := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun s _ => mul_assoc _ _ _
  change ‖y' t - y t‖ ≤ gap t + (δ + N * gap t) * Λ at near
  change ‖y' t - y t‖ ≤ P * (‖y' 0 - y 0‖ + δ * (T + 2 * S + Λ)) +
    ∫ s in 0..t, P * (K + 2 * L * steepness p s) * ‖y' s - y s‖
  rw [scaled]
  have split : gap t + (δ + N * gap t) * Λ = P * gap t + δ * Λ := by
    simp only [P]
    ring
  linarith

/-- **The numbers of a course change at a bounded rate**, so they are a gentle course when they
stand still before it and after it. -/
theorem exists_gentle (course : colony.IsCourse level D u T c₀ z₀ p z)
    (T_nonneg : 0 ≤ T) : ∃ S : ℝ≥0, (fun t => z (projIcc 0 T T_nonneg t)) ∈ gentle J S := by
  obtain ⟨R, within⟩ := course.exists_le T_nonneg
  obtain ⟨m, m_nonneg, senses_le⟩ := (colony.isLipschitzWithin_senses R).exists_le
  obtain ⟨K, K_nonneg, change_near⟩ := colony.change_timed.near m
  obtain ⟨C, zero_le⟩ := colony.change_timed.zero_le
  let Z := |C| + K * m
  have rate_le (t) (t_mem : t ∈ Icc 0 T) : ‖colony.change t (colony.sensed p z t)‖ ≤ Z := by
    have size := senses_le _ (within t t_mem)
    have moved := change_near t _ 0 size (by rwa [norm_zero])
    rw [sub_zero] at moved
    simp only [Z]
    linarith [norm_le_norm_add_norm_sub' (colony.change t (colony.sensed p z t))
      (colony.change t 0), zero_le t, le_abs_self C, mul_le_mul_of_nonneg_left size K_nonneg]
  have S_ge : max Z R ≤ (max Z R).toNNReal := Real.le_coe_toNNReal _
  refine ⟨(max Z R).toNNReal, .of_dist_le_mul fun t t' => ?_,
    ((norm_snd_le _).trans (within _ (projIcc 0 T T_nonneg 0).2)).trans
      ((le_max_right _ _).trans S_ge)⟩
  have closer : dist (projIcc 0 T T_nonneg t) (projIcc 0 T T_nonneg t') ≤ dist t t' := by
    simpa using (LipschitzWith.projIcc T_nonneg).dist_le_mul t t'
  change dist (z (projIcc 0 T T_nonneg t)) (z (projIcc 0 T T_nonneg t')) ≤ _
  generalize projIcc 0 T T_nonneg t = s at closer ⊢
  generalize projIcc 0 T T_nonneg t' = s' at closer ⊢
  obtain ⟨s, s_mem⟩ := s
  obtain ⟨s', s'_mem⟩ := s'
  refine (dist_pi_le_iff (by positivity)).mpr fun j => ?_
  rw [Real.dist_eq, (course.numbers j).eq s s_mem, (course.numbers j).eq s' s'_mem,
    add_sub_add_left_eq_sub, intervalIntegral.integral_interval_sub_left
      ((course.numbers j).integrable_of_mem s_mem) ((course.numbers j).integrable_of_mem s'_mem)]
  have moved : ‖∫ r in s'..s, colony.change r (colony.sensed p z r) j‖ ≤ Z * |s - s'| :=
    intervalIntegral.norm_integral_le_of_norm_le_const fun r r_mem =>
      (norm_le_pi_norm _ j).trans
        (rate_le r ((uIcc_subset_Icc s'_mem s_mem) (uIoc_subset_uIcc r_mem)))
  exact moved.trans (mul_le_mul ((le_max_left _ _).trans S_ge) closer (abs_nonneg _)
    (NNReal.coe_nonneg _))

/-- **A colony in a flow that answers it has one course** from each start. -/
theorem unique_of_answer
    (course : colony.IsCourse (fun k t => ports k t (z t)) (fun k t => slowed k (z t))
      (fun t => flow t (colony.sensed p z t)) T c₀ z₀ p z)
    (course' : colony.IsCourse (fun k t => ports k t (z' t)) (fun k t => slowed k (z' t))
      (fun t => flow t (colony.sensed p' z' t)) T c₀ z₀ p' z')
    (carries : ∀ k, device.CarriesAnswering (ports k) (slowed k) α β) (answers : IsTimedRate flow)
    (T_nonneg : 0 ≤ T) :
    ∀ t ∈ Icc 0 T, (∀ k, (p t k).fst = (p' t k).fst) ∧ z t = z' t := by
  intro t t_mem
  obtain ⟨R, within⟩ := course.exists_le T_nonneg
  obtain ⟨R', within'⟩ := course'.exists_le T_nonneg
  obtain ⟨K, -, react⟩ := colony.exists_reaction_sub_le (max R R')
  obtain ⟨L, -, answer⟩ := colony.exists_answer_sub_le answers (max R R')
  have size (t) (t_mem : t ∈ Icc 0 T) := (within t t_mem).trans (le_max_left R R')
  have size' (t) (t_mem : t ∈ Icc 0 T) := (within' t t_mem).trans (le_max_right R R')
  obtain ⟨N, N_nonneg, media_near⟩ := Device.exists_media_sub_le carries (max R R')
  have media (t) (t_mem : t ∈ Icc 0 T) := media_near _ _ ((norm_snd_le _).trans (size' t t_mem))
    ((norm_snd_le _).trans (size t t_mem))
  -- the numbers of the first course, known at all times
  obtain ⟨S, z_gentle⟩ := course.exists_gentle T_nonneg
  have known := course.congr_media T_nonneg
    (level' := fun k t => ports k t (z (projIcc 0 T T_nonneg t)))
    (D' := fun k t => slowed k (z t)) (fun t t_mem k => by rw [projIcc_of_mem T_nonneg t_mem])
    fun _ _ _ => rfl
  have apart_nonneg : 0 ≤ ∫ s in 0..T, ‖flow s (colony.sensed p' z' s) -
      flow s (colony.sensed p z s)‖ ^ 2 :=
    intervalIntegral.integral_nonneg T_nonneg fun _ _ => sq_nonneg _
  have near := known.sq_norm_contents_sub_le course' (fun k => (carries k).admits z_gentle)
    (fun k => (carries k).diffuses.along measurableSet_Icc (course.continuousOn_numbers T_nonneg))
    (fun k => (carries k).diffuses.along measurableSet_Icc (course'.continuousOn_numbers T_nonneg))
    (course.memLp_answer answers T_nonneg)
    (course'.memLp_answer answers T_nonneg) le_rfl N_nonneg
    (fun t t_mem => by
      rw [zero_add]
      exact react t _ _ (size' t t_mem) (size t t_mem))
    (fun t t_mem => by
      rw [zero_add]
      exact answer t _ _ (size' t t_mem) (size t t_mem))
    (fun t t_mem k i => by
      rw [zero_add, projIcc_of_mem T_nonneg t_mem]
      exact (media t t_mem).1 t k i)
    (fun t t_mem k => by
      rw [zero_add]
      exact (media t t_mem).2 k) (Real.sqrt_nonneg _) (Real.sq_sqrt apart_nonneg).ge le_rfl le_rfl
    le_rfl le_rfl t t_mem
  have start : contents (device := device) (fun k => (p' 0 k).fst) (z' 0) =
      contents (fun k => (p 0 k).fst) (z 0) := by
    simp only [course.c_start, course'.c_start, course.z_start, course'.z_start]
  rw [start, sub_self, norm_zero, zero_mul, add_zero, mul_zero, zero_pow two_ne_zero, mul_zero,
    zero_mul] at near
  have same := sub_eq_zero.mp (norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp
    (le_antisymm near (sq_nonneg _))))
  exact ⟨fun k => (toAmount_injective (congrFun (congrArg Prod.fst same) k)).symm,
    (congrArg Prod.snd same).symm⟩

end IsCourse

/-! ### There is a course -/

/-- **How steep the signals of a colony get** over the time has one bound, from every time `r` of
the clock on, for all levels that change in steps alike, all flows whose energy is at most `W`, and
all starts whose size is at most `S`, as long as the contents are at most `R`. -/
theorem exists_steepness_le {levels : κ → Set (ℝ → σ → ℝ)}
    (stepped : ∀ k, device.IsStepped (levels k) T)
    (carries : ∀ k, ∀ level ∈ levels k, device.Carries level (D k) α β u) {N : κ → ℝ}
    (level_le : ∀ k, ∀ level ∈ levels k, ∀ t i, level t i ≤ N k) (W S R : ℝ) :
    ∃ G : ℝ, 0 ≤ G ∧ ∀ {level : κ → ℝ → σ → ℝ} {D : κ → ℝ → Lp ℝ ⊤ device.volume}
      {u : ℝ → device.Flow}
      {c₀ : κ → Lp ℝ 2 device.volume} {z₀ : J → ℝ} {p : ℝ → κ → device.SoluteField}
      {z : ℝ → J → ℝ} {r a T' : ℝ},
      (∀ k, level k ∈ levels k) → 0 ≤ r → 0 ≤ T' → r + T' ≤ T →
      (∀ k, device.Diffuses (Icc 0 T') (D k) α β) →
      MemLp u 2 (volume.restrict (Icc 0 T')) → (∀ t ∈ Icc 0 T', ‖u t‖ ≤ W) → (∀ k, ‖c₀ k‖ ≤ S) →
      (colony.later a).IsCourse (fun k t => level k (r + t)) D u T' c₀ z₀ p z →
      (∀ t ∈ Icc 0 T', ‖contents (fun k => (p t k).fst) (z t)‖ ≤ R) →
        ∫ s in 0..T', steepness p s ^ 2 ≤ G := by
  choose K C K_nonneg made_le using fun k => colony.exists_signalRate_le 2 R k
  choose G slope_le using fun k => (stepped k).exists_slope_le (carries k)
    (level_le k) (W := W) (C := |C k|) (S := S) (K_nonneg k)
  refine ⟨|Fintype.card κ * ∑ k, G k|, abs_nonneg _, ?_⟩
  intro level D u c₀ z₀ p z r a T' level_mem r_nonneg T'_nonneg ends diffuses u_square u_le start_le
    course within
  refine le_trans ?_ (le_abs_self _)
  have square (k : κ) : IntervalIntegrable (fun s => ‖(p s k).snd‖ ^ 2) volume 0 T' :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le T'_nonneg).mpr
      ((device.fieldSlope.comp_memLp' (course.signals k).square_integrable).integrable_norm_pow
        two_ne_zero)
  have each (k : κ) : ∫ s in 0..T', ‖(p s k).snd‖ ^ 2 ≤ G k := by
    refine slope_le k _ (level_mem k) r_nonneg T'_nonneg ends (diffuses k) u_square u_le
      (course.signals k) (course.memLp_signalRate T'_nonneg k) (by
        rw [course.c_start]
        exact start_le k) fun t t_mem => ?_
    obtain ⟨lipschitz, zero_le⟩ := made_le k _ (within t t_mem)
    have moved := lipschitz (p t k).fst 0
    rw [sub_zero] at moved
    change ‖colony.signalRate 2 (colony.senses (contents (fun k => (p t k).fst) (z t))) k
      (p t k).fst‖ ≤ _
    linarith [norm_le_norm_add_norm_sub' (colony.signalRate 2
      (colony.senses (contents (fun k => (p t k).fst) (z t))) k (p t k).fst)
        (colony.signalRate 2 (colony.senses (contents (fun k => (p t k).fst) (z t))) k 0),
      le_abs_self (C k)]
  have whole : ∫ s in 0..T', steepness p s ^ 2 ≤
      ∫ s in 0..T', Fintype.card κ * ∑ k, ‖(p s k).snd‖ ^ 2 := by
    have steep := (intervalIntegrable_iff_integrableOn_Icc_of_le T'_nonneg).mpr
      course.memLp_steepness.integrable_sq
    have total : IntervalIntegrable (fun s => ∑ k, ‖(p s k).snd‖ ^ 2) volume 0 T' := by
      simpa only [Finset.sum_fn] using IntervalIntegrable.sum Finset.univ fun k _ => square k
    exact intervalIntegral.integral_mono_on T'_nonneg steep (total.const_mul _)
      fun s _ => sq_sum_le_card_mul_sum_sq
  refine whole.trans ?_
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum fun k _ => square k]
  gcongr
  exact each _

/-- **A colony in a flow that answers it has a course** if one number is above its contents at the
end of every shorter course, whatever flow carries the signals. -/
theorem exists_isCourse_of_bound (carries : ∀ k, device.CarriesAnswering (ports k) (slowed k) α β)
    (T_nonneg : 0 ≤ T) (answers : IsTimedRate flow) (supplies : ∀ t s, device.Supplies (flow t s).1)
    (c₀_nonneg : ∀ k, 0 ≤ c₀ k)
    (c₀_bounded : ∀ k, ∃ M, ∀ᵐ x ∂device.volume, |c₀ k x| ≤ M)
    (z₀_nonneg : ∀ j, ¬colony.signed j → 0 ≤ z₀ j) {B : ℝ}
    (bound : ∀ t ∈ Icc 0 T, ∀ (x : ℝ → J → ℝ) u p z, Continuous x →
      MemLp u 2 (volume.restrict (Icc 0 t)) →
      colony.IsCourse (fun k t => ports k t (x t)) (fun k t => slowed k (x t)) u t c₀ z₀ p z →
        ‖contents (fun k => (p t k).fst) (z t)‖ ≤ B) :
    ∃ p z, colony.IsCourse (fun k t => ports k t (z t)) (fun k t => slowed k (z t))
      (fun t => flow t (colony.sensed p z t)) T c₀ z₀ p z := by
  classical
  let R : ℝ := |B|
  obtain ⟨m, m_nonneg, senses_le⟩ := (colony.isLipschitzWithin_senses R).exists_le
  obtain ⟨Q, Q_nonneg, senses_near⟩ := colony.isLipschitzWithin_senses R
  obtain ⟨L, L_nonneg, answer⟩ := answers.near m
  obtain ⟨C, zero_le⟩ := answers.zero_le
  obtain ⟨K, K_nonneg, react⟩ := colony.exists_reaction_sub_le R
  let W := |C| + L * m
  have W_nonneg : 0 ≤ W := by positivity
  -- the flow that answers a guess, which is held within the bound
  let held (s : Senses κ ι J) : Senses κ ι J := retract m s
  have held_le (s : Senses κ ι J) : ‖held s‖ ≤ m :=
    (norm_retract m_nonneg s).trans_le (min_le_right _ _)
  have held_near (s s' : Senses κ ι J) : ‖held s - held s'‖ ≤ 2 * ‖s - s'‖ :=
    norm_retract_sub_le m_nonneg s s'
  have held_continuous : Continuous held := (LipschitzWith.of_dist_le_mul (K := 2) fun x y => by
    rw [dist_eq_norm, dist_eq_norm]
    exact held_near x y).continuous
  let there (w : ℝ → Senses κ ι J) (t : ℝ) : device.Flow := flow t (held (w t))
  have there_le (w : ℝ → Senses κ ι J) (t : ℝ) : ‖there w t‖ ≤ W := by
    have moved := answer t (held (w t)) 0 (held_le _) (by rwa [norm_zero])
    rw [sub_zero] at moved
    simp only [W, there]
    linarith [norm_le_norm_add_norm_sub' (flow t (held (w t))) (flow t 0), zero_le t,
      le_abs_self C, mul_le_mul_of_nonneg_left (held_le (w t)) L_nonneg]
  have there_measurable {w : ℝ → Senses κ ι J} (continuous : Continuous w) :
      AEStronglyMeasurable (there w) volume :=
    (answers.along (held_continuous.comp continuous)).aestronglyMeasurable
  have there_square {w : ℝ → Senses κ ι J} (continuous : Continuous w) (t : ℝ) :
      MemLp (there w) 2 (volume.restrict (Icc 0 t)) :=
    .of_bound (there_measurable continuous).restrict W (.of_forall (there_le w))
  -- the numbers that a guess leads to, and the levels that answer them
  obtain ⟨K', K'_nonneg, change_near⟩ := colony.change_timed.near m
  obtain ⟨C', change_zero_le⟩ := colony.change_timed.zero_le
  let Z := |C'| + K' * m
  have Z_nonneg : 0 ≤ Z := by positivity
  let rate (w : ℝ → Senses κ ι J) (t : ℝ) : J → ℝ := colony.change t (held (w t))
  have rate_le (w : ℝ → Senses κ ι J) (t : ℝ) : ‖rate w t‖ ≤ Z := by
    have moved := change_near t (held (w t)) 0 (held_le _) (by rwa [norm_zero])
    rw [sub_zero] at moved
    simp only [Z, rate]
    linarith [norm_le_norm_add_norm_sub' (colony.change t (held (w t))) (colony.change t 0),
      change_zero_le t, le_abs_self C', mul_le_mul_of_nonneg_left (held_le (w t)) K'_nonneg]
  have rate_integrable {w : ℝ → Senses κ ι J} (continuous : Continuous w) (j : J) (a b : ℝ) :
      IntervalIntegrable (fun s => rate w s j) volume a b := by
    refine (intervalIntegrable_const (c := Z)).mono_fun ?_ (.of_forall fun s => ?_)
    · exact ((measurable_pi_apply j).comp (colony.change_timed.along
        (held_continuous.comp continuous)).measurable).aestronglyMeasurable
    · exact ((norm_le_pi_norm _ j).trans (rate_le w s)).trans (le_abs_self Z)
  let read (w : ℝ → Senses κ ι J) (t : ℝ) (j : J) : ℝ := z₀ j + ∫ s in 0..t, rate w s j
  let S : ℝ≥0 := (max Z ‖z₀‖).toNNReal
  have S_eq : (S : ℝ) = max Z ‖z₀‖ := Real.coe_toNNReal _ (Z_nonneg.trans (le_max_left _ _))
  have read_mem {w : ℝ → Senses κ ι J} (continuous : Continuous w) : read w ∈ gentle J S := by
    refine ⟨.of_dist_le_mul fun t t' => (dist_pi_le_iff (by positivity)).mpr fun j => ?_, ?_⟩
    · rw [Real.dist_eq, Real.dist_eq, add_sub_add_left_eq_sub,
        intervalIntegral.integral_interval_sub_left (rate_integrable continuous j _ _)
          (rate_integrable continuous j _ _), S_eq]
      exact (intervalIntegral.norm_integral_le_of_norm_le_const fun s _ =>
        (norm_le_pi_norm _ j).trans (rate_le w s)).trans
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _))
    · simp only [read, intervalIntegral.integral_same, add_zero, S_eq]
      exact le_max_right _ _
  have read_le {w : ℝ → Senses κ ι J} (continuous : Continuous w) (t) (t_mem : t ∈ Icc 0 T) :
      ‖read w t‖ ≤ S + S * T := by
    have moved := (read_mem continuous).1.dist_le_mul t 0
    rw [dist_eq_norm, dist_zero_right, Real.norm_of_nonneg t_mem.1] at moved
    linarith [norm_le_norm_add_norm_sub' (read w t) (read w 0), (read_mem continuous).2,
      mul_le_mul_of_nonneg_left t_mem.2 S.coe_nonneg]
  obtain ⟨N, N_nonneg, media_near⟩ := Device.exists_media_sub_le carries (S + S * T)
  -- the course in that flow and between those levels
  have leads (w : ℝ → Senses κ ι J) (continuous : Continuous w) :
      ∃ q : (ℝ → κ → device.SoluteField) × (ℝ → J → ℝ),
        colony.IsCourse (fun k t => ports k t (read w t)) (fun k t => slowed k (read w t))
          (there w) T c₀ z₀ q.1 q.2 := by
    obtain ⟨p, z, course⟩ := colony.exists_isCourse (u := there w)
      (fun k => (carries k).carries (read_mem continuous) (there_measurable continuous)
        ⟨W, there_le w⟩ fun _ => supplies _ _) T_nonneg
      c₀_nonneg c₀_bounded z₀_nonneg fun t t_mem p z course =>
        bound t t_mem _ _ p z (read_mem continuous).1.continuous (there_square continuous t) course
    exact ⟨(p, z), course⟩
  let next (w : ℝ → Senses κ ι J) : (ℝ → κ → device.SoluteField) × (ℝ → J → ℝ) :=
    if continuous : Continuous w then (leads w continuous).choose else 0
  have next_course {w : ℝ → Senses κ ι J} (continuous : Continuous w) :
      colony.IsCourse (fun k t => ports k t (read w t)) (fun k t => slowed k (read w t))
        (there w) T c₀ z₀
        (next w).1 (next w).2 := by
    simp only [next, dite_eq_left continuous]
    exact (leads w continuous).choose_spec
  have within {w : ℝ → Senses κ ι J} (continuous : Continuous w) (t : ℝ) (t_mem : t ∈ Icc 0 T) :
      ‖contents (device := device) (fun k => ((next w).1 t k).fst) ((next w).2 t)‖ ≤ R :=
    (bound t t_mem _ _ _ _ (read_mem continuous).1.continuous (there_square continuous t)
      ((next_course continuous).mono t_mem)).trans
      (le_abs_self B)
  choose H level_le using fun k => (carries k).level_bounded
  obtain ⟨G, G_nonneg, steep_le⟩ := exists_steepness_le (colony := colony)
    (u := fun t => flow t 0) (levels := fun k => (fun z t => ports k t (z t)) '' gentle J S)
    (D := fun k _ => slowed k 0)
    (fun k => by simpa only [zero_add] using (carries k).stepped S 0 T T_nonneg) (by
      rintro k _ ⟨z, z_mem, rfl⟩
      exact { (carries k).carries z_mem (answers.measurable 0).aestronglyMeasurable ⟨C, zero_le⟩
        fun _ => supplies _ _ with
          diffuses := (carries k).diffuses.along .univ continuousOn_const }) (N := H) (by
      rintro k _ ⟨z, -, rfl⟩
      exact fun t => level_le k t _) W ‖c₀‖ R
  have along {w : ℝ → Senses κ ι J} (continuous : Continuous w) (k : κ) :
      device.Diffuses (Icc 0 T) (fun t => slowed k (read w t)) α β :=
    (carries k).diffuses.along measurableSet_Icc (read_mem continuous).1.continuous.continuousOn
  let Λ : ℝ := device.leverage α T (2 * W * (T + 1)) G
  have Λ_nonneg : 0 ≤ Λ := Device.leverage_nonneg (by positivity) _ _ _
  let A : ℝ := N * (K' * 2) * Λ
  have A_nonneg : 0 ≤ A := by positivity
  -- each round brings two guesses closer
  have closer (w' w : ℝ → Senses κ ι J) (continuous' : Continuous w') (continuous : Continuous w) :
      ∀ t ∈ Icc 0 T, ‖colony.sensed (next w').1 (next w').2 t -
        colony.sensed (next w).1 (next w).2 t‖ ^ 2 ≤
          (Q * Real.exp (K * T)) ^ 2 * (2 * ((4 * L) ^ 2 * G + A ^ 2 * T)) *
            ∫ s in 0..t, ‖w' s - w s‖ ^ 2 := by
    intro t t_mem
    have course := next_course continuous
    have course' := next_course continuous'
    have part : uIcc 0 t ⊆ uIcc 0 T := uIcc_subset_uIcc_left (by rwa [uIcc_of_le T_nonneg])
    let y (t : ℝ) := contents (device := device) (fun k => ((next w).1 t k).fst) ((next w).2 t)
    let y' (t : ℝ) := contents (device := device) (fun k => ((next w').1 t k).fst) ((next w').2 t)
    have distance : ContinuousOn (fun t => ‖y' t - y t‖) (Icc 0 T) :=
      ((course'.continuousOn_contents T_nonneg).sub (course.continuousOn_contents T_nonneg)).norm
    have guesses : Continuous fun s => ‖w' s - w s‖ := (continuous'.sub continuous).norm
    have guesses_square : MemLp (fun s => ‖w' s - w s‖) 2 (volume.restrict (Icc 0 T)) :=
      memLp_course_of_continuous guesses T
    have product : IntervalIntegrable (fun s => ‖w' s - w s‖ * steepness (next w).1 s) volume 0 T :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le T_nonneg).mpr
        (guesses_square.integrable_mul course.memLp_steepness)
    let gap := ∫ s in 0..t, ‖w' s - w s‖ * steepness (next w).1 s
    let lag := ∫ s in 0..t, ‖w' s - w s‖
    have lag_nonneg : 0 ≤ lag := intervalIntegral.integral_nonneg t_mem.1 fun _ _ => norm_nonneg _
    -- how far the numbers are apart, and the levels and the diffusivities with them
    have numbers (s) (s_mem : s ∈ Icc 0 t) :
        N * ‖read w' s - read w s‖ ≤ N * (K' * 2 * lag) := by
      refine mul_le_mul_of_nonneg_left ?_ N_nonneg
      refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun j => ?_
      change ‖read w' s j - read w s j‖ ≤ _
      rw [add_sub_add_left_eq_sub, ← intervalIntegral.integral_sub
        (rate_integrable continuous' j _ _) (rate_integrable continuous j _ _)]
      refine (intervalIntegral.norm_integral_le_of_norm_le s_mem.1 (.of_forall fun r _ => ?_)
        ((guesses.intervalIntegrable 0 s).const_mul (K' * 2))).trans ?_
      · refine (norm_le_pi_norm (rate w' r - rate w r) j).trans
          ((change_near r _ _ (held_le _) (held_le _)).trans ?_)
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (held_near _ _) K'_nonneg
      · rw [intervalIntegral.integral_const_mul]
        exact mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_interval le_rfl s_mem.1
          s_mem.2 (.of_forall fun _ => norm_nonneg _) (guesses.intervalIntegrable 0 t))
            (by positivity)
    have media (s) (s_mem : s ∈ Icc 0 t) := media_near (read w' s) (read w s)
      (read_le continuous' s ⟨s_mem.1, s_mem.2.trans t_mem.2⟩)
      (read_le continuous s ⟨s_mem.1, s_mem.2.trans t_mem.2⟩)
    have steep : ∫ s in 0..T, steepness (next w).1 s ^ 2 ≤ G :=
      steep_le (level := fun k t => ports k t (read w t))
        (r := 0) (a := 0) (fun k => ⟨read w, read_mem continuous, rfl⟩) le_rfl T_nonneg
        (zero_add T).le (along continuous) (there_square continuous T) (fun t _ => there_le w t)
        (norm_le_pi_norm c₀) (by simpa only [later_zero, zero_add] using course) (within continuous)
    have apart : ∫ s in 0..T, ‖there w' s - there w s‖ ^ 2 ≤ (2 * W * (T + 1)) ^ 2 := by
      refine (intervalIntegral.integral_mono_on T_nonneg
        ((intervalIntegrable_iff_integrableOn_Icc_of_le T_nonneg).mpr
          ((there_square continuous' T).sub (there_square continuous T)).norm.integrable_sq)
        (intervalIntegrable_const (c := (2 * W) ^ 2)) fun s _ => pow_le_pow_left₀ (norm_nonneg _)
          ((norm_sub_le _ _).trans (by linarith [there_le w' s, there_le w s])) 2).trans ?_
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_pow (2 * W), mul_comm]
      exact mul_le_mul_of_nonneg_left (by nlinarith) (sq_nonneg _)
    have start : y' 0 = y 0 := by
      simp only [y, y', course.c_start, course'.c_start, course.z_start, course'.z_start]
    have near : ‖y' t - y t‖ ≤ (4 * L * gap + A * lag) * Real.exp (K * t) := by
      refine le_mul_exp_of_le_integral (S := fun t => ‖y' t - y t‖) K_nonneg
        ((distance.mono (Icc_subset_Icc_right t_mem.2)).intervalIntegrable_of_Icc t_mem.1)
        (fun r r_mem => ?_) t ⟨t_mem.1, le_rfl⟩
      have r_mem' : r ∈ Icc 0 T := ⟨r_mem.1, r_mem.2.trans t_mem.2⟩
      have part' : uIcc 0 r ⊆ uIcc 0 T := uIcc_subset_uIcc_left (by rwa [uIcc_of_le T_nonneg])
      have distance_part : IntervalIntegrable (fun s => ‖y' s - y s‖) volume 0 r :=
        (distance.mono (Icc_subset_Icc_right r_mem'.2)).intervalIntegrable_of_Icc r_mem.1
      refine (course.norm_contents_sub_le course'
        (fun k => (carries k).admits (read_mem continuous)) (along continuous) (along continuous')
        (there_square continuous T) (there_square continuous' T) r_mem'
        (m := N * (K' * 2 * lag)) (by positivity)
        (fun s s_mem k i => ((media s ⟨s_mem.1, s_mem.2.trans r_mem.2⟩).1 s k i).trans
          (numbers s ⟨s_mem.1, s_mem.2.trans r_mem.2⟩))
        (fun s s_mem k => ((media s ⟨s_mem.1, s_mem.2.trans r_mem.2⟩).2 k).trans
          (numbers s ⟨s_mem.1, s_mem.2.trans r_mem.2⟩)) (by positivity) apart steep).trans ?_
      have start : contents (device := device) (fun k => ((next w').1 0 k).fst) ((next w').2 0) =
        contents (fun k => ((next w).1 0 k).fst) ((next w).2 0) := start
      rw [start, sub_self, norm_zero, zero_add]
      have rate_le : ∫ s in 0..r, (‖colony.reaction s (y' s) - colony.reaction s (y s)‖ +
          2 * (‖there w' s - there w s‖ * steepness (next w).1 s)) ≤
            ∫ s in 0..r, (K * ‖y' s - y s‖ +
              4 * L * (‖w' s - w s‖ * steepness (next w).1 s)) := by
        refine intervalIntegral.integral_mono_on r_mem.1 ?_ ((distance_part.const_mul K).add
          ((product.mono_set part').const_mul _)) fun s s_mem => ?_
        · exact course.intervalIntegrable_parting course' (there_square continuous T)
            (there_square continuous' T) r_mem'
        have s_mem' : s ∈ Icc 0 T := ⟨s_mem.1, s_mem.2.trans r_mem'.2⟩
        have flows : ‖there w' s - there w s‖ ≤ L * (2 * ‖w' s - w s‖) :=
          (answer s _ _ (held_le _) (held_le _)).trans
            (mul_le_mul_of_nonneg_left (held_near _ _) L_nonneg)
        have moved := mul_le_mul_of_nonneg_right flows (steepness_nonneg (next w).1 s)
        linarith [react s (y' s) (y s) (within continuous' s s_mem') (within continuous s s_mem')]
      rw [intervalIntegral.integral_add (distance_part.const_mul K)
        ((product.mono_set part').const_mul _), intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul] at rate_le
      have gap_le : ∫ s in 0..r, ‖w' s - w s‖ * steepness (next w).1 s ≤ gap :=
        intervalIntegral.integral_mono_interval le_rfl r_mem.1 r_mem.2 (.of_forall fun s =>
          mul_nonneg (norm_nonneg _) (steepness_nonneg _ s)) (product.mono_set part)
      have gap_le := mul_le_mul_of_nonneg_left gap_le (by positivity : 0 ≤ 4 * L)
      have added : N * (K' * 2 * lag) * Λ = A * lag := by
        simp only [A]
        ring
      refine (add_le_add_left rate_le _).trans ?_
      change _ + N * (K' * 2 * lag) * Λ ≤ _
      rw [added]
      linarith
    have less : volume.restrict (Icc 0 t) ≤ volume.restrict (Icc 0 T) :=
      Measure.restrict_mono (Icc_subset_Icc_right t_mem.2) le_rfl
    have square := sq_integral_mul_le t_mem.1 (guesses_square.mono_measure less)
      (course.memLp_steepness.mono_measure less)
    have steep_part : ∫ s in 0..t, steepness (next w).1 s ^ 2 ≤ G :=
      (intervalIntegral.integral_mono_interval le_rfl t_mem.1 t_mem.2
        (.of_forall fun _ => sq_nonneg _) ((intervalIntegrable_iff_integrableOn_Icc_of_le
          T_nonneg).mpr course.memLp_steepness.integrable_sq)).trans steep
    have rest_nonneg : 0 ≤ ∫ s in 0..t, ‖w' s - w s‖ ^ 2 :=
      intervalIntegral.integral_nonneg t_mem.1 fun _ _ => sq_nonneg _
    have gap_nonneg : 0 ≤ gap := intervalIntegral.integral_nonneg t_mem.1 fun s _ =>
      mul_nonneg (norm_nonneg _) (steepness_nonneg _ s)
    have sensed := (senses_near _ _ (within continuous' t t_mem) (within continuous t t_mem)).trans
      (mul_le_mul_of_nonneg_left near Q_nonneg)
    let I := ∫ s in 0..t, ‖w' s - w s‖ ^ 2
    have gap_le : gap ^ 2 ≤ I * G := square.trans (mul_le_mul_of_nonneg_left steep_part rest_nonneg)
    have lag_le : lag ^ 2 ≤ I * T := by
      have bound := sq_integral_mul_le t_mem.1 (guesses_square.mono_measure less) (memLp_const 1)
      simp only [mul_one, one_pow, intervalIntegral.integral_const, sub_zero, smul_eq_mul] at bound
      exact bound.trans (mul_le_mul_of_nonneg_left t_mem.2 rest_nonneg)
    have total : (4 * L * gap + A * lag) ^ 2 ≤ 2 * ((4 * L) ^ 2 * G + A ^ 2 * T) * I := by
      refine add_sq_le.trans ?_
      rw [mul_pow (4 * L), mul_pow A]
      linarith [mul_le_mul_of_nonneg_left gap_le (sq_nonneg (4 * L)),
        mul_le_mul_of_nonneg_left lag_le (sq_nonneg A)]
    calc ‖colony.sensed (next w').1 (next w').2 t - colony.sensed (next w).1 (next w).2 t‖ ^ 2 ≤
        (Q * ((4 * L * gap + A * lag) * Real.exp (K * t))) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) sensed 2
      _ ≤ (Q * ((4 * L * gap + A * lag) * Real.exp (K * T))) ^ 2 := by
          gcongr
          exact t_mem.2
      _ = (Q * Real.exp (K * T)) ^ 2 * (4 * L * gap + A * lag) ^ 2 := by ring
      _ ≤ (Q * Real.exp (K * T)) ^ 2 * (2 * ((4 * L) ^ 2 * G + A ^ 2 * T) * I) :=
          mul_le_mul_of_nonneg_left total (sq_nonneg _)
      _ = _ := by ring
  obtain ⟨w, continuous, fixed⟩ := exists_fixed_course (E := Senses κ ι J) T_nonneg
    (by positivity) (fun w => colony.sensed (next w).1 (next w).2)
    (fun w continuous => (next_course continuous).continuousOn_sensed T_nonneg) closer
  have course := next_course continuous
  have held_eq (t) (t_mem : t ∈ Icc 0 T) :
      held (w t) = colony.sensed (next w).1 (next w).2 t := by
    have same : colony.sensed (next w).1 (next w).2 t = w t := fixed t t_mem
    have w_le : ‖w t‖ ≤ m := by
      rw [← same]
      exact senses_le _ (within continuous t t_mem)
    simp only [held, same, retract_of_le w_le]
  have same (t) (t_mem : t ∈ Icc 0 T) : read w t = (next w).2 t := by
    funext j
    rw [(course.numbers j).eq t t_mem, course.z_start]
    refine congrArg (z₀ j + ·) (intervalIntegral.integral_congr fun s s_mem => ?_)
    rw [uIcc_of_le t_mem.1] at s_mem
    simp only [rate, held_eq s ⟨s_mem.1, s_mem.2.trans t_mem.2⟩]
  refine ⟨(next w).1, (next w).2, (course.congr_flow T_nonneg fun t t_mem => ?_).congr_media
    T_nonneg (fun t t_mem k => ?_) fun t t_mem k => ?_⟩
  · simp only [there, held_eq t t_mem]
  · rw [same t t_mem]
  · rw [same t t_mem]

/-! ### Rates that are cut off -/

/-- **The colony whose cells answer nothing larger than `R`**: what they sense is moved back into
the ball of that radius. This scales it, so what is zero stays zero. -/
noncomputable def cut (colony : MovingColony device.volume κ ι J) (R : ℝ) :
    MovingColony device.volume κ ι J :=
  have lipschitz : LocallyLipschitz (retract (E := Senses κ ι J) |R|) :=
    (LipschitzWith.of_dist_le_mul (K := 2) fun x y => by
      rw [dist_eq_norm, dist_eq_norm]
      exact norm_retract_sub_le (abs_nonneg R) x y).locallyLipschitz
  { colony with
    change := fun t s => colony.change t (retract |R| s)
    gives := fun s => colony.gives (retract |R| s)
    breaks := fun s => colony.breaks (retract |R| s)
    change_timed := IsTimedRate.through (w := fun t s => colony.change t (retract |R| s))
      (f := Prod.fst) LipschitzWith.prod_fst.locallyLipschitz
        ⟨fun S => by
          obtain ⟨K, K_nonneg, near⟩ := colony.change_timed.near |R|
          refine ⟨K * 2, by positivity, fun t x y _ _ => ?_⟩
          rw [mul_assoc]
          exact (near t _ _ ((norm_retract (abs_nonneg R) x).trans_le (min_le_right _ _))
            ((norm_retract (abs_nonneg R) y).trans_le (min_le_right _ _))).trans
              (mul_le_mul_of_nonneg_left (norm_retract_sub_le (abs_nonneg R) x y) K_nonneg),
        by simpa only [retract_of_le (by simp : ‖(0 : Senses κ ι J)‖ ≤ |R|)] using
          colony.change_timed.zero_le, fun s => colony.change_timed.measurable _⟩
    gives_lipschitz := colony.gives_lipschitz.comp lipschitz
    breaks_lipschitz := colony.breaks_lipschitz.comp lipschitz
    change_nonneg := fun t s j unsigned zero => colony.change_nonneg t _ j unsigned (by
      change _ * s.2 j = 0
      rw [zero, mul_zero])
    gives_nonneg := fun s i k zero => colony.gives_nonneg _ i k (by
      change _ * s.1 i k = 0
      rw [zero, mul_zero])
    breaks_nonneg := fun s => colony.breaks_nonneg _ }

/-- **A course of the colony that is cut off** is one of the colony itself, as long as its cells
sense nothing larger. -/
theorem IsCourse.of_cut {R : ℝ} (course : (colony.cut R).IsCourse level D u T c₀ z₀ p z)
    (T_nonneg : 0 ≤ T)
    (small : ∀ t ∈ Icc 0 T, ‖colony.senses (contents (fun k => (p t k).fst) (z t))‖ ≤ R) :
    colony.IsCourse level D u T c₀ z₀ p z where
  c_start := course.c_start
  z_start := course.z_start
  c_nonneg := course.c_nonneg
  z_nonneg := course.z_nonneg
  numbers j := (course.numbers j).congr T_nonneg fun t t_mem => by
    have same := retract_of_le ((small t t_mem).trans (le_abs_self R))
    exact congrFun (congrArg (colony.change t) same) j
  signals k := (course.signals k).congr T_nonneg (fun _ _ => rfl) (.of_forall fun _ _ => rfl)
    (.of_forall fun _ _ => rfl) (.of_forall fun t t_mem => by
      have same := retract_of_le ((small t t_mem).trans (le_abs_self R))
      change (colony.cut R).signalRate 2 (colony.senses _) k _ = _
      simp only [signalRate, releases, takes, cut, same])

/-- **The contents of a colony that is cut off have one bound** in all flows, because its cells
release no more than a given amount and change no faster than at a given rate. What enters through
the ports is counted from their highest level. -/
theorem exists_cut_le (carries : ∀ k, device.CarriesAnswering (ports k) (slowed k) α β) (T : ℝ)
    (R : ℝ) (whole : ∀ z i, ∫ x, (colony.near z i).w x ∂device.volume ≤ 1) :
    ∃ B : ℝ, ∀ t ∈ Icc 0 T, ∀ (x : ℝ → J → ℝ) u p z, Continuous x →
      MemLp u 2 (volume.restrict (Icc 0 t)) →
      (colony.cut R).IsCourse (fun k t => ports k t (x t)) (fun k t => slowed k (x t)) u t
        c₀ z₀ p z →
        ‖contents (fun k => (p t k).fst) (z t)‖ ≤ B := by
  obtain ⟨G, G_nonneg, gives_le⟩ :=
    (IsLipschitzWithin.of_locallyLipschitz (R := |R|) colony.gives_lipschitz).exists_le
  obtain ⟨K, K_nonneg, change_near⟩ := colony.change_timed.near |R|
  obtain ⟨C, zero_le⟩ := colony.change_timed.zero_le
  choose N level_le using fun k => (carries k).level_bounded
  have held (s : Senses κ ι J) : ‖retract |R| s‖ ≤ |R| :=
    (norm_retract (abs_nonneg R) s).trans_le (min_le_right _ _)
  have change_le (t : ℝ) (s : Senses κ ι J) : ‖(colony.cut R).change t s‖ ≤ |C| + K * |R| := by
    have moved := change_near t (retract |R| s) 0 (held s) (by simp)
    rw [sub_zero] at moved
    change ‖colony.change t (retract |R| s)‖ ≤ _
    linarith [norm_le_norm_add_norm_sub' (colony.change t (retract |R| s)) (colony.change t 0),
      zero_le t, le_abs_self C, mul_le_mul_of_nonneg_left (held s) K_nonneg]
  have releases_le (s : Senses κ ι J) (i : ι) (k : κ) : (colony.cut R).releases s i k ≤ G :=
    max_le ((le_abs_self _).trans (((norm_le_pi_norm (colony.gives (retract |R| s) i) k).trans
      (norm_le_pi_norm (colony.gives (retract |R| s)) i)).trans (gives_le _ (held s)))) G_nonneg
  let signals := ∑ k, (|device.above (N k) (c₀ k)| + |T| * colony.surplus k (N k)) +
    Fintype.card ι * G * |T|
  let numbers := ‖z₀‖ + (|C| + K * |R|) * |T|
  refine ⟨max signals numbers, fun t t_mem x u p z x_continuous u_square course => ?_⟩
  have T_nonneg : 0 ≤ T := t_mem.1.trans t_mem.2
  have now : t ∈ Icc 0 t := ⟨t_mem.1, le_rfl⟩
  have each_nonneg (k : κ) : 0 ≤ |device.above (N k) (c₀ k)| + |T| * colony.surplus k (N k) :=
    add_nonneg (abs_nonneg _) (mul_nonneg (abs_nonneg _) (surplus_nonneg k _))
  have signals_nonneg : 0 ≤ signals :=
    add_nonneg (Finset.sum_nonneg fun k _ => each_nonneg k) (by positivity)
  have numbers_nonneg : 0 ≤ numbers := by positivity
  refine max_le_max ((pi_norm_le_iff_of_nonneg signals_nonneg).mpr fun k => ?_)
    ((pi_norm_le_iff_of_nonneg numbers_nonneg).mpr fun j => ?_)
  · have grows := course.above_le t_mem.1 (carries k).inside
      ((carries k).diffuses.along measurableSet_Icc x_continuous.continuousOn) u_square
      (fun t => level_le k t _) whole now
    have amount : ‖toAmount _ (p t k).fst‖ ≤ device.above (N k) (p t k).fst := by
      refine le_of_eq_of_le ?_ (Device.integral_le_above _ _)
      rw [norm_toAmount]
      refine integral_congr_ae ?_
      filter_upwards [(Lp.coeFn_nonneg _).mpr (course.c_nonneg t now k)] with x x_nonneg
      exact abs_of_nonneg x_nonneg
    have released : ∫ s in 0..t, ∑ i, (colony.cut R).releases ((colony.cut R).senses
        (contents (fun k => (p s k).fst) (z s))) i k ≤ Fintype.card ι * G * |T| := by
      refine (intervalIntegral.integral_mono_on t_mem.1
        (((course.continuousOn_releases t_mem.1 k)).intervalIntegrable_of_Icc t_mem.1)
        (intervalIntegrable_const (c := Fintype.card ι * G)) fun s _ => ?_).trans ?_
      · refine (Finset.sum_le_sum fun i _ => releases_le _ i k).trans_eq ?_
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      · rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm]
        exact mul_le_mul_of_nonneg_left (t_mem.2.trans (le_abs_self T)) (by positivity)
    have fed : t * (colony.cut R).surplus k (N k) ≤ |T| * colony.surplus k (N k) :=
      mul_le_mul_of_nonneg_right (t_mem.2.trans (le_abs_self T)) (surplus_nonneg k _)
    have one := Finset.single_le_sum (fun k _ => each_nonneg k) (Finset.mem_univ k)
    refine (amount.trans grows).trans ?_
    simp only [signals]
    linarith [le_abs_self (device.above (N k) (c₀ k))]
  · change ‖z t j‖ ≤ _
    rw [(course.numbers j).eq t now, course.z_start]
    refine (norm_add_le _ _).trans (add_le_add (norm_le_pi_norm z₀ j) ?_)
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := |C| + K * |R|)
      fun s _ => (norm_le_pi_norm _ j).trans (change_le s _)).trans ?_
    rw [sub_zero, abs_of_nonneg t_mem.1]
    exact mul_le_mul_of_nonneg_left (t_mem.2.trans (le_abs_self T)) (by positivity)

/-- A colony in a flow that answers it has a course for as long as its contents are at most `most`.
Its rates are cut off beyond what the cells sense of such contents. -/
private theorem exists_isCourse_while
    (carries : ∀ k, device.CarriesAnswering (ports k) (slowed k) α β)
    (T_nonneg : 0 ≤ T) (answers : IsTimedRate flow) (supplies : ∀ t s, device.Supplies (flow t s).1)
    (c₀_nonneg : ∀ k, 0 ≤ c₀ k)
    (c₀_bounded : ∀ k, ∃ M, ∀ᵐ x ∂device.volume, |c₀ k x| ≤ M)
    (z₀_nonneg : ∀ j, ¬colony.signed j → 0 ≤ z₀ j)
    (whole : ∀ z i, ∫ x, (colony.near z i).w x ∂device.volume ≤ 1) (most : ℝ) :
    ∃ p z, ContinuousOn (fun t => ‖contents (fun k => (p t k).fst) (z t)‖) (Icc 0 T) ∧
      ‖contents (device := device) (fun k => (p 0 k).fst) (z 0)‖ = ‖contents c₀ z₀‖ ∧
      ∀ t ∈ Icc 0 T, (∀ s ∈ Icc 0 t, ‖contents (fun k => (p s k).fst) (z s)‖ ≤ most) →
        colony.IsCourse (fun k t => ports k t (z t)) (fun k t => slowed k (z t))
          (fun t => flow t (colony.sensed p z t)) t c₀ z₀ p z := by
  obtain ⟨R, -, senses_le⟩ := (colony.isLipschitzWithin_senses most).exists_le
  obtain ⟨B', cut_le⟩ := exists_cut_le (colony := colony) (c₀ := c₀) (z₀ := z₀) carries T R whole
  obtain ⟨p, z, course⟩ := exists_isCourse_of_bound (colony := colony.cut R) carries T_nonneg
    answers supplies c₀_nonneg c₀_bounded z₀_nonneg cut_le
  exact ⟨p, z, (course.continuousOn_contents T_nonneg).norm,
    by simp only [course.c_start, course.z_start], fun t t_mem small =>
      (course.mono t_mem).of_cut t_mem.1 fun s s_mem => senses_le _ (small s s_mem)⟩

/-- **A colony in a flow that answers it has a course for as long as its contents stay bounded**:
for the time `T`, where one number is above the contents at the end of every shorter course. -/
theorem exists_isCourse_of_answer (carries : ∀ k, device.CarriesAnswering (ports k) (slowed k) α β)
    (T_nonneg : 0 ≤ T) (answers : IsTimedRate flow) (supplies : ∀ t s, device.Supplies (flow t s).1)
    (c₀_nonneg : ∀ k, 0 ≤ c₀ k)
    (c₀_bounded : ∀ k, ∃ M, ∀ᵐ x ∂device.volume, |c₀ k x| ≤ M)
    (z₀_nonneg : ∀ j, ¬colony.signed j → 0 ≤ z₀ j)
    (whole : ∀ z i, ∫ x, (colony.near z i).w x ∂device.volume ≤ 1) {B : ℝ}
    (bound : ∀ t ∈ Icc 0 T, ∀ p z,
      colony.IsCourse (fun k t => ports k t (z t)) (fun k t => slowed k (z t))
        (fun t => flow t (colony.sensed p z t)) t c₀ z₀ p z →
          ‖contents (fun k => (p t k).fst) (z t)‖ ≤ B) :
    ∃ p z, colony.IsCourse (fun k t => ports k t (z t)) (fun k t => slowed k (z t))
      (fun t => flow t (colony.sensed p z t)) T c₀ z₀ p z := by
  obtain ⟨p, z, continuous, start, true_of⟩ := exists_isCourse_while (colony := colony) carries
    T_nonneg answers supplies c₀_nonneg c₀_bounded z₀_nonneg whole (max B ‖contents c₀ z₀‖ + 1)
  -- the contents never get there, so the cut does nothing
  have below := lt_of_continuousOn continuous
    (start.trans_le ((le_max_right _ _).trans (le_add_of_nonneg_right zero_le_one)))
      fun t t_mem small =>
        ((bound t t_mem p z (true_of t t_mem small)).trans (le_max_left _ _)).trans_lt
          (lt_add_one _)
  exact ⟨p, z, true_of T ⟨T_nonneg, le_rfl⟩ fun s s_mem => (below s s_mem).le⟩

/-- **From each start it has one for a while**, whatever its contents do later. -/
theorem exists_isCourse_briefly
    (carries : ∀ k, device.CarriesAnswering (ports k) (slowed k) α β)
    (answers : IsTimedRate flow) (supplies : ∀ t s, device.Supplies (flow t s).1)
    (c₀_nonneg : ∀ k, 0 ≤ c₀ k)
    (c₀_bounded : ∀ k, ∃ M, ∀ᵐ x ∂device.volume, |c₀ k x| ≤ M)
    (z₀_nonneg : ∀ j, ¬colony.signed j → 0 ≤ z₀ j)
    (whole : ∀ z i, ∫ x, (colony.near z i).w x ∂device.volume ≤ 1) :
    ∃ S > 0, ∃ p z, colony.IsCourse (fun k t => ports k t (z t)) (fun k t => slowed k (z t))
      (fun t => flow t (colony.sensed p z t)) S c₀ z₀ p z := by
  obtain ⟨p, z, continuous, start, true_of⟩ := exists_isCourse_while (colony := colony) carries
    zero_le_one answers supplies c₀_nonneg c₀_bounded z₀_nonneg whole (‖contents c₀ z₀‖ + 1)
  obtain ⟨S, S_pos, near⟩ := Metric.continuousOn_iff.mp continuous 0 ⟨le_rfl, zero_le_one⟩ 1 one_pos
  refine ⟨min (S / 2) 1, by positivity, p, z, true_of _ ⟨by positivity, min_le_right _ _⟩
    fun s s_mem => ?_⟩
  have close := near s ⟨s_mem.1, s_mem.2.trans (min_le_right _ _)⟩ (by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg s_mem.1]
    linarith [s_mem.2.trans (min_le_left _ _)])
  rw [Real.dist_eq, start] at close
  linarith [(abs_lt.mp close).2]

end MovingColony

end MicroSimulator
