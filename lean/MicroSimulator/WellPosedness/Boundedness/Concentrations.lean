module

public import MicroSimulator.Coupling.Colony.BelowBound /- IsCourse.le_later -/
public import MicroSimulator.WellPosedness.Boundedness.Readings /- exists_exchangeKernel_le -/
public import MicroSimulator.WellPosedness.Boundedness.Run /- piece, inRange_run -/

/-!
# One bound for the concentrations of all runs

A signal in a colony whose quantities are bounded rises nowhere faster than some rate: between
events by what the cells release, `Model.exists_rise_le`, and at an event not at all. So in a run of
at most the time `T` no concentration is ever above one number, the same for all runs. That is
`Model.exists_concentration_le`.
-/

@[expose] public section

open MeasureTheory Set

namespace MicroSimulator.Model

open Document Monomial

variable {model : Model}

/-- **A concentration rises at a bounded speed** while the quantities of its colony are at most
`K`. -/
theorem exists_rise_le (limits : model.Limits) (sound : model.isSound) (covered : model.isCovered)
    (k : Fin model.names.signals) (K : ℝ) :
    ∃ G : ℝ, 0 ≤ G ∧ ∀ (T reach : ℝ) (start : model.State) (motion : MotionFrom start),
      model.coupled.IsSolution T start motion → InRange limits reach start →
      (∀ t ∈ Icc 0 T, ∀ v, quantitiesAt limits reach motion t v ≤ K) →
      ∀ M, model.highest k ≤ M → (∀ᵐ x ∂model.device.volume, start.c k x ≤ M) →
      ∀ t ∈ Icc 0 T, ∀ᵐ x ∂model.device.volume, (motion.c t k).fst x ≤ M + G * t := by
  have bounded := isBounded_device sound k
  have finite : IsFiniteMeasure model.device.volume := model.device.isFiniteMeasure_volume bounded
  obtain ⟨C, C_nonneg, release⟩ := exists_release_le limits sound k K
  obtain ⟨S, S_nonneg, small⟩ := exists_total_le_of_le (model.production (.signal k)) K
  obtain ⟨W, W_nonneg, W_le⟩ :=
    exists_exchangeKernel_le (model := model) bounded limits.thickest limits.thinnest_pos
  obtain ⟨α, β, diffuses⟩ := model.exists_diffusesAmong bounded
  set F := (model.device.fed (model.feed k)).most
  have F_nonneg : 0 ≤ F := (model.device.fed (model.feed k)).most_nonneg
  refine ⟨C * S * W + F, by positivity,
    fun T reach start motion solves inRange le M high start_le t t_mem => ?_⟩
  have T_nonneg := t_mem.1.trans t_mem.2
  obtain ⟨weights, tents⟩ := exists_weights bounded start
  have course := isCourse_isSolution inRange sound tents covered bounded T_nonneg solves
  have numbers := course.continuousOn_numbers T_nonneg
  refine course.le_later T_nonneg bounded ((diffuses inRange k).along measurableSet_Icc numbers)
    (course.memLp_answer_later
      ((isTimedRate_flowOf sound isProgram_statement inRange).later start.t) T_nonneg)
    ((highest_nonneg k).trans high) (by positivity)
    (fun t side => (level_le_highest k (isStated_statement _) _ side).trans high) start_le
    (W := W) (F := F) (fun t t_mem i x => ?_) (fun x => ?_) (fun t t_mem => ?_) t_mem
  · change (weights.near _ i).w x ≤ W
    rw [tents.near_eq]
    have same : (cellOf (numbersOf (motion.cell t)) i).rest.r = (start.cell i).rest.r := rfl
    exact W_le _ (same ▸ inRange.orderly.thick i)
      (same ▸ (inRange.greatest_radius i).trans (limits.le_thickest _)) x
  · change (weights.feed k).w x ≤ F
    rw [tents.feed_eq k]
    exact (model.device.fed (model.feed k)).le_most x
  · have range := inRange_postureAt solves sound inRange t_mem
    rw [Finset.sum_congr rfl fun i _ => releases_eq solves sound inRange tents t_mem i k]
    refine add_le_add_left (mul_le_mul_of_nonneg_right ((release _ _ range (bears solves t_mem)
      fun _ _ v _ => le t t_mem v).trans (mul_le_mul_of_nonneg_left
        (small _ range.quantities_nonneg fun _ _ v _ => le t t_mem v) C_nonneg)) W_nonneg) _

/-- **One bound for the concentrations of all runs** up to the time `T` whose quantities are at most
`K`. -/
theorem exists_concentration_le {limits : model.Limits} (sound : model.isSound)
    (covered : model.isCovered) {draws : Draws model.names.Chance} {start : model.State}
    {reach : ℝ} (inRange : InRange limits reach start) (T K : ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (N : ℕ) (stretch : ℕ → model.Stretch),
      model.coupled.IsJoined draws start N stretch →
      beginning (fun j => (stretch j).length) (N + 1) ≤ T →
      (∀ j ≤ N, ∀ t ∈ Icc 0 (stretch j).length, ∀ v, piece limits reach stretch j t v ≤ K) →
      ∀ j ≤ N, ∀ t ∈ Icc 0 (stretch j).length, ∀ k,
        ∀ᵐ x ∂model.device.volume, |((stretch j).motion.c t k).fst x| ≤ M := by
  suffices each : ∀ k, ∃ M : ℝ, 0 ≤ M ∧ ∀ (N : ℕ) (stretch : ℕ → model.Stretch),
      model.coupled.IsJoined draws start N stretch →
      beginning (fun j => (stretch j).length) (N + 1) ≤ T →
      (∀ j ≤ N, ∀ t ∈ Icc 0 (stretch j).length, ∀ v, piece limits reach stretch j t v ≤ K) →
      ∀ j ≤ N, ∀ t ∈ Icc 0 (stretch j).length,
        ∀ᵐ x ∂model.device.volume, |((stretch j).motion.c t k).fst x| ≤ M by
    choose M M_nonneg le using each
    refine ⟨∑ k, M k, Finset.sum_nonneg fun k _ => M_nonneg k,
      fun N stretch run short small j j_le t t_mem k => ?_⟩
    exact (le k N stretch run short small j j_le t t_mem).mono fun x x_le =>
      x_le.trans (Finset.single_le_sum (fun k _ => M_nonneg k) (Finset.mem_univ k))
  intro k
  obtain ⟨G, G_nonneg, rise⟩ := exists_rise_le limits sound covered k K
  obtain ⟨A, A_le⟩ := inRange.c_bounded k
  have high := highest_nonneg (model := model) k
  refine ⟨|A| + model.highest k + G * |T|, by positivity,
    fun N stretch run short small j j_le t t_mem => ?_⟩
  set length := fun j => (stretch j).length
  have before : ∀ j ≤ N, ∀ᵐ x ∂model.device.volume,
      (stretch j).start.c k x ≤ |A| + model.highest k + G * beginning length j := by
    intro j
    induction j with
    | zero =>
      intro _
      rw [run.starts]
      filter_upwards [A_le] with x x_le
      have none : beginning length 0 = 0 := Finset.sum_range_zero _
      rw [none]
      linarith [le_abs_self (start.c k x), le_abs_self A, x_le]
    | succ j ih =>
      intro j_lt
      have j_le := (Nat.lt_of_succ_le j_lt).le
      obtain ⟨i, next, start_eq⟩ := run.jumps j (Nat.lt_of_succ_le j_lt)
      have same : (stretch (j + 1)).start.c = (stretch j).stop.c := by
        rw [start_eq]
        exact after_c next.1
      have begun : 0 ≤ beginning length j := Finset.sum_nonneg fun i i_mem =>
        run.length_nonneg i (by have := Finset.mem_range.mp i_mem; omega)
      have later := rise _ _ _ _ (run.solves j j_le) (inRange_run sound run inRange j j_le)
        (small j j_le) (|A| + model.highest k + G * beginning length j)
        (by have := mul_nonneg G_nonneg begun; linarith [abs_nonneg A]) (ih j_le) _
        ⟨run.length_nonneg j j_le, le_rfl⟩
      rw [same]
      filter_upwards [later] with x x_le
      refine x_le.trans_eq ?_
      rw [beginning_succ]
      ring
  have begun : 0 ≤ beginning length j := Finset.sum_nonneg fun i i_mem =>
    run.length_nonneg i (by have := Finset.mem_range.mp i_mem; omega)
  have later := rise _ _ _ _ (run.solves j j_le) (inRange_run sound run inRange j j_le)
    (small j j_le) (|A| + model.highest k + G * beginning length j)
    (by have := mul_nonneg G_nonneg begun; linarith [abs_nonneg A]) (before j j_le) t t_mem
  have ends : beginning length j + t ≤ |T| := by
    have last := beginning_le (N := N) (length := length) run.length_nonneg
      (Nat.succ_le_succ j_le) le_rfl
    rw [Nat.succ_eq_add_one, beginning_succ] at last
    exact ((add_le_add le_rfl t_mem.2).trans (last.trans short)).trans (le_abs_self T)
  filter_upwards [later, (Lp.coeFn_nonneg _).mpr ((run.solves j j_le).c_nonneg k t t_mem)]
    with x x_le x_nonneg
  rw [abs_of_nonneg x_nonneg]
  have := mul_le_mul_of_nonneg_left ends G_nonneg
  linarith

end MicroSimulator.Model
