module

public import MicroSimulator.WellPosedness.Boundedness.Balance /- exists_quantity_le -/
public import MicroSimulator.WellPosedness.Boundedness.Joined /- made -/
public import MicroSimulator.WellPosedness.Boundedness.Passage /- InRange.after, quantities_after_le -/

/-!
# A colony over many events

A run goes from stretch to stretch, and `Evolution` and `Passage` say what a colony does in each and
between them. Here the two are put together: every quantity that no cell carries on its
own is at most its start and a multiple of what the run has made of it,
`Model.exists_made_le_of_isShared`. That is a sum over the stretches, since such a number does not
rise at an event. The one that does is the reach of the colony, which grows with the biomass that
its cells shed, `Model.shedOver`.
-/

@[expose] public section

open MeasureTheory Set

namespace MicroSimulator

open Document Monomial

namespace Model

variable {model : Model} {limits : model.Limits}

/-- The stretches of a run of a document. -/
abbrev Stretch (model : Model) :=
  MicroSimulator.Stretch model.device (Fin model.names.signals) (Fin model.names.species)
    model.names.Chance (Mark model.names)

/-- **The reach of a colony** at the start of each stretch. -/
noncomputable def reaches (limits : model.Limits) (reach : ℝ) (stretch : ℕ → model.Stretch) :
    ℕ → ℝ
  | 0 => reach
  | j + 1 => reachAfter limits
      (reachAt limits (reaches limits reach stretch j) (stretch j).motion (stretch j).length)
        (stretch j).stop (stretch (j + 1)).start

/-- **The quantities of a run**, a piece for each stretch. -/
noncomputable def piece (limits : model.Limits) (reach : ℝ) (stretch : ℕ → model.Stretch) (j : ℕ)
    (t : ℝ) : model.names.Quantity → ℝ :=
  quantitiesAt limits (reaches limits reach stretch j) (stretch j).motion t

/-- **What a run has made** of a quantity, up to the time `t` of the stretch `j`. -/
noncomputable def madeOf (limits : model.Limits) (reach : ℝ) (stretch : ℕ → model.Stretch)
    (v : model.names.Quantity) (j : ℕ) (t : ℝ) : ℝ :=
  made (fun j => (stretch j).length)
    (fun j u => total (model.production v) (piece limits reach stretch j u)) j t

variable {draws : Draws model.names.Chance} {start : model.State} {N : ℕ}
  {stretch : ℕ → model.Stretch} {reach : ℝ}

/-- **A colony stays in range for all of a run.** -/
theorem inRange_run (sound : model.isSound)
    (run : model.coupled.IsJoined draws start N stretch) (inRange : InRange limits reach start) :
    ∀ j ≤ N, InRange limits (reaches limits reach stretch j) (stretch j).start := by
  intro j
  induction j with
  | zero => exact fun _ => run.starts ▸ inRange
  | succ j ih =>
    intro j_lt
    have j_le := (Nat.lt_of_succ_le j_lt).le
    obtain ⟨i, next, start_eq⟩ := run.jumps j (Nat.lt_of_succ_le j_lt)
    have within := inRange_postureAt (run.solves j j_le) sound (ih j_le)
      ⟨run.length_nonneg j j_le, le_rfl⟩
    have after := within.after next.1
    unfold reaches
    rw [start_eq]
    exact after

/-- At every time of a run the colony is in range. -/
theorem inRange_run_at (sound : model.isSound)
    (run : model.coupled.IsJoined draws start N stretch) (inRange : InRange limits reach start)
    {j : ℕ} (j_le : j ≤ N) {t : ℝ} (t_mem : t ∈ Icc 0 (stretch j).length) :
    InRange limits (reachAt limits (reaches limits reach stretch j) (stretch j).motion t)
      (postureAt (stretch j).motion t).toState :=
  inRange_postureAt (run.solves j j_le) sound (inRange_run sound run inRange j j_le) t_mem

/-- What a run has made is not negative. -/
theorem madeOf_nonneg (sound : model.isSound)
    (run : model.coupled.IsJoined draws start N stretch) (inRange : InRange limits reach start)
    (v : model.names.Quantity) {j : ℕ} (j_le : j ≤ N) {t : ℝ}
    (t_mem : t ∈ Icc 0 (stretch j).length) : 0 ≤ madeOf limits reach stretch v j t :=
  made_nonneg (N := N) (length := fun j => (stretch j).length) run.length_nonneg
    (fun _ j_le _ t_mem =>
      total_nonneg (inRange_run_at sound run inRange j_le t_mem).quantities_nonneg) j_le t_mem

/-- What a run has made is what it had made before the stretch, and what it makes in it. -/
theorem madeOf_eq (v : model.names.Quantity) (j : ℕ) (t : ℝ) :
    madeOf limits reach stretch v j t = madeOf limits reach stretch v j 0 +
      ∫ u in 0..t, total (model.production v)
        (quantitiesAt limits (reaches limits reach stretch j) (stretch j).motion u) := by
  simp [madeOf, made, piece]

/-- What is hidden in the production of a quantity, in a tame model, feeds it from outside. -/
theorem within_of_outside (tame : model.isTame) {v : model.names.Quantity}
    {q : model.names.Quantity → ℝ} {K : ℝ}
    (outside : ∀ w ∈ model.feeders v, w ∉ model.loop v → q w ≤ K) :
    Within (model.production v) q K := by
  intro t t_mem w hidden
  refine outside w (by simpa [feeders] using ⟨t, t_mem, by simp [hidden]⟩) fun inside => ?_
  have := (Finset.single_le_sum (f := t) (fun _ _ => zero_le) inside).trans
    (of_decide_eq_true tame v t t_mem)
  rw [hidden] at this
  exact absurd (top_le_iff.mp this) WithTop.one_ne_top

/-- Later stretches have made no less. -/
theorem madeOf_mono (sound : model.isSound)
    (run : model.coupled.IsJoined draws start N stretch) (inRange : InRange limits reach start)
    (v : model.names.Quantity) {j k : ℕ} (le : j ≤ k) (k_le : k ≤ N) :
    madeOf limits reach stretch v j 0 ≤ madeOf limits reach stretch v k 0 := by
  induction k, le using Nat.le_induction with
  | base => exact le_rfl
  | succ k le ih =>
    have k_le' := (Nat.lt_of_succ_le k_le).le
    refine (ih k_le').trans ?_
    have last : (stretch k).length ∈ Icc 0 (stretch k).length :=
      ⟨run.length_nonneg k k_le', le_rfl⟩
    have made_eq : madeOf limits reach stretch v k (stretch k).length =
      madeOf limits reach stretch v (k + 1) 0 := made_length _ k
    rw [← made_eq, madeOf_eq v k (stretch k).length]
    exact le_add_of_nonneg_right (intervalIntegral.integral_nonneg last.1 fun u u_mem =>
      total_nonneg (inRange_run_at sound run inRange k_le' u_mem).quantities_nonneg)

/-- A stretch has made no less at its end than at its start. -/
theorem madeOf_le (sound : model.isSound)
    (run : model.coupled.IsJoined draws start N stretch) (inRange : InRange limits reach start)
    (v : model.names.Quantity) {j : ℕ} (j_le : j ≤ N) {t : ℝ}
    (t_mem : t ∈ Icc 0 (stretch j).length) :
    madeOf limits reach stretch v j 0 ≤ madeOf limits reach stretch v j t := by
  rw [madeOf_eq v j t]
  exact le_add_of_nonneg_right (intervalIntegral.integral_nonneg t_mem.1 fun u u_mem =>
    total_nonneg (inRange_run_at sound run inRange j_le
      ⟨u_mem.1, u_mem.2.trans t_mem.2⟩).quantities_nonneg)

/-! ### What no cell carries on its own -/

/-- **The quantities that no cell carries on its own** are at most their start and a
multiple of what the run has made of them, and the reach grows with what is shed besides. -/
theorem exists_made_le_of_isShared (limits : model.Limits) (sound : model.isSound)
    (covered : model.coversDevice) {v : model.names.Quantity} (shared : v.IsShared)
    (K : ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (draws : Draws model.names.Chance) (start : model.State) (N : ℕ)
      (stretch : ℕ → model.Stretch) (reach : ℝ),
      model.coupled.IsJoined draws start N stretch → InRange limits reach start →
      (∀ j ≤ N, ∀ t ∈ Icc 0 (stretch j).length,
        Within (model.production v) (piece limits reach stretch j t) K) →
      ∀ j ≤ N, ∀ t ∈ Icc 0 (stretch j).length,
        piece limits reach stretch j t v ≤
          max (quantities start reach v) (2 * |limits.thickest|) +
            reachedBy limits (shedOver stretch j) v + C * madeOf limits reach stretch v j t := by
  obtain ⟨C, C_nonneg, bound⟩ := exists_quantity_le limits sound covered v K
  refine ⟨C, C_nonneg, fun draws start N stretch reach run inRange within => ?_⟩
  -- in one stretch
  have one : ∀ j ≤ N, ∀ t ∈ Icc 0 (stretch j).length, piece limits reach stretch j t v ≤
      quantities (stretch j).start (reaches limits reach stretch j) v +
        C * ∫ u in 0..t, total (model.production v)
          (quantitiesAt limits (reaches limits reach stretch j) (stretch j).motion u) := by
    intro j j_le t t_mem
    have := bound _ _ _ _ (run.solves j j_le) (inRange_run sound run inRange j j_le)
      (within j j_le) t t_mem
    cases v with
    | species | count => exact shared.elim
    | signal | length | colony => exact this
  have starts : ∀ j ≤ N, quantities (stretch j).start (reaches limits reach stretch j) v ≤
      max (quantities start reach v) (2 * |limits.thickest|) +
        reachedBy limits (shedOver stretch j) v + C * madeOf limits reach stretch v j 0 := by
    intro j
    induction j with
    | zero =>
      intro _
      rw [run.starts]
      have none : reachedBy limits (shedOver stretch 0) v = 0 := by
        cases v <;> simp [reachedBy, shedOver]
      rw [none]
      simp [madeOf, made, reaches]
    | succ j ih =>
      intro j_lt
      have j_le := (Nat.lt_of_succ_le j_lt).le
      have last : (stretch j).length ∈ Icc 0 (stretch j).length :=
        ⟨run.length_nonneg j j_le, le_rfl⟩
      obtain ⟨i, next, start_eq⟩ := run.jumps j (Nat.lt_of_succ_le j_lt)
      have orderly := (inRange_run_at sound run inRange j_le last).orderly
      have fall : quantities (stretch (j + 1)).start (reaches limits reach stretch (j + 1)) v ≤
          max (piece limits reach stretch j (stretch j).length v) (2 * |limits.thickest|) +
            reachedBy limits
              (max ((stretch (j + 1)).start.biomass - (stretch j).stop.biomass) 0) v := by
        have after := quantities_after_le (limits := limits)
          (reach := reachAt limits (reaches limits reach stretch j) (stretch j).motion
            (stretch j).length) (orderly.pressed i) next.1 shared
        unfold reaches
        rw [start_eq]
        exact after
      have made_eq : madeOf limits reach stretch v (j + 1) 0 =
        madeOf limits reach stretch v j (stretch j).length := (made_length _ j).symm
      have more : reachedBy limits (shedOver stretch (j + 1)) v =
          reachedBy limits (shedOver stretch j) v + reachedBy limits
            (max ((stretch (j + 1)).start.biomass - (stretch j).stop.biomass) 0) v := by
        rw [shedOver_succ]
        cases v <;> simp [reachedBy, mul_add]
      have before := ih j_le
      have during := one j j_le _ last
      have made_nonneg := madeOf_nonneg sound run inRange v j_le last
      have shed_nonneg : 0 ≤ reachedBy limits (shedOver stretch j) v :=
        reachedBy_nonneg (shedOver_nonneg stretch j) v
      refine fall.trans ?_
      have low := le_max_right (quantities start reach v) (2 * |limits.thickest|)
      have made_nonneg' := mul_nonneg C_nonneg made_nonneg
      rw [madeOf_eq, mul_add] at made_nonneg'
      rw [more, made_eq, ← add_assoc, madeOf_eq v j (stretch j).length, mul_add]
      have all : max (piece limits reach stretch j (stretch j).length v)
          (2 * |limits.thickest|) ≤
          max (quantities start reach v) (2 * |limits.thickest|) +
            reachedBy limits (shedOver stretch j) v +
              (C * madeOf limits reach stretch v j 0 + C * ∫ u in 0..(stretch j).length,
                total (model.production v)
                  (quantitiesAt limits (reaches limits reach stretch j) (stretch j).motion u)) :=
        max_le (during.trans (by linarith)) (by linarith)
      linarith
  intro j j_le t t_mem
  have first := starts j j_le
  have during := one j j_le t t_mem
  rw [madeOf_eq, mul_add]
  linarith

end Model

end MicroSimulator
