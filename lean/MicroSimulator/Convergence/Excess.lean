module

public import MicroSimulator.Convergence.Hearing /- heardOf -/
public import MicroSimulator.WellPosedness.Continuity.Crossing /- eq_of_settled -/

/-!
# How far the cells of a run are past a cause

An event is due to a cell once its margin for a condition, or its wait for a random event, is no
longer negative. A run computes these from the numbers of its cells and from what they hear on the
grid. Where the numbers and what is heard are near those of a solution, so is how far each cell is
past each cause, at all times at once, `exists_excess_near`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology

namespace MicroSimulator.Model

open Document

variable {model : Model} {limits : model.Limits} {reach T : ℝ} {start : model.State}

/-- **How far each cell is past each cause is near that in a solution** at all times, for a colony
alike that is near, if its numbers and what its cells hear are. -/
theorem exists_excess_near (sound : model.isSound) (covered : model.isCovered)
    (bounded : Bornology.IsBounded model.device.Ω) (inRange : InRange limits reach start)
    (T_nonneg : 0 ≤ T) {motion : MotionFrom start}
    (solves : model.coupled.IsSolution T start motion) (draws : Draws model.names.Chance) {γ : ℝ}
    (γ_pos : 0 < γ) :
    ∃ ε > 0, ∀ᶠ alike in 𝓝 (Alike.self inRange),
      (∀ i sort, (alike.cell i).chances sort = (start.cell i).chances sort) →
        ∀ t ∈ Icc 0 T, ∀ (h : start.alive → Fin model.names.signals → ℝ) (z : Number start → ℝ),
          ‖h - heardOf motion t‖ ≤ ε → ‖z - numbersOf (motion.cell t)‖ ≤ ε →
            ∀ (i : start.alive) cause, |excessAt (start := alike.state) draws (h, z) i cause -
              excessOf draws (advance start t) i cause| ≤ γ := by
  let σ (t : ℝ) : Sensed start := (heardOf motion t, numbersOf (motion.cell t))
  have course : ContinuousOn σ (Icc 0 T) :=
    (continuousOn_heardOf sound covered bounded inRange T_nonneg solves).prodMk
      (continuousOn_solution inRange T_nonneg solves).2
  have compact := isCompact_Icc.image_of_continuousOn course
  -- along the solution the margins are those of its states
  have own (t) (t_mem : t ∈ Icc 0 T) (i : start.alive) (kind : model.Condition) :
      marginOf (advance start t) i kind = marginAt (σ t) i kind := by
    have senses := senses_isSolution (ρ := heardOf motion) solves inRange.unpressed t_mem
      (fun _ _ => rfl) fun i k => read_nonneg (solves.c_nonneg k t t_mem) (motion.cell t i).rest
    have along := margin_eq senses i kind
    have here := eq_of_settled (fun now i => model.margin now i kind)
      (postureAt_eq_advance sound covered inRange solves t_mem) i i.2
    exact (marginOf_eq (state := advance start t) i kind).trans (here.symm.trans along)
  have each (i : start.alive) (kind : model.Condition) :
      ∀ᶠ p : Alike limits reach start × Sensed start in 𝓝 (Alike.self inRange, 0),
        ∀ s ∈ σ '' Icc 0 T, |marginAt (start := p.1.state) (s + p.2) i kind - marginAt s i kind| <
          γ := by
    refine compact.eventually_forall_of_forall_eventually fun s _ => ?_
    have margins := continuous_marginAt_alike (limits := limits) (reach := reach) (start := start)
      sound i kind
    have moved : Continuous fun q : (Alike limits reach start × Sensed start) × Sensed start =>
        marginAt (start := q.1.1.state) (q.2 + q.1.2) i kind :=
      margins.comp (continuous_fst.fst.prodMk (continuous_snd.add continuous_fst.snd))
    have still : Continuous fun q : (Alike limits reach start × Sensed start) × Sensed start =>
        marginAt q.2 i kind := (continuous_marginAt sound inRange i kind).comp continuous_snd
    have gap := ((moved.sub still).abs.tendsto ((Alike.self inRange, 0), s))
    refine gap.eventually_lt_const ?_
    change |marginAt (start := start) (s + 0) i kind - marginAt s i kind| < γ
    simpa using γ_pos
  have all := eventually_all.mpr fun i => eventually_all.mpr (each i)
  rw [nhds_prod_eq] at all
  obtain ⟨P, near, Q, close, both⟩ := eventually_prod_iff.mp all
  obtain ⟨ε, ε_pos, inside⟩ := Metric.eventually_nhds_iff.mp close
  refine ⟨min (ε / 2) γ, by positivity, near.mono fun alike here chances t t_mem h z h_near z_near
    i cause => ?_⟩
  cases cause with
  | inr sort =>
    obtain ⟨cells, -⟩ := advance_parts sound covered inRange solves t_mem
    obtain ⟨-, -, chances'⟩ := advance_cell sound covered inRange t_mem.1 i
    have there : excessOf draws (advance start t) i (.inr sort) =
        numbersOf (motion.cell t) (i, .waited sort) - draws.wait i (start.cell i) sort := by
      refine (dite_eq_left i.2).trans ?_
      have same : ((advance start t).cell i).waited sort =
          numbersOf (motion.cell t) (i, .waited sort) :=
        congrArg (fun cell : start.alive → model.names.Cell => (cell i).waited sort) cells
      have wait : draws.wait i ((advance start t).cell i) sort =
          draws.wait i (start.cell i) sort := by
        unfold Draws.wait
        rw [chances']
      exact congrArg₂ (· - ·) same wait
    have here : excessAt (start := alike.state) draws (h, z) i (.inr sort) =
        z (i, .waited sort) - draws.wait i (start.cell i) sort := by
      change z (i, .waited sort) - draws.wait i (alike.cell i) sort = _
      unfold Draws.wait
      rw [chances i sort]
    rw [there, here, sub_sub_sub_cancel_right]
    exact (norm_le_pi_norm (z - numbersOf (motion.cell t)) (i, .waited sort)).trans
      (z_near.trans (min_le_right _ _))
  | inl kind =>
    have small : dist ((h, z) - σ t) 0 < ε := by
      rw [dist_zero_right]
      exact (max_le (h_near.trans (min_le_left _ _)) (z_near.trans (min_le_left _ _))).trans_lt
        (half_lt_self ε_pos)
    have := both here (inside small) i kind (σ t) (mem_image_of_mem σ t_mem)
    rw [add_sub_cancel] at this
    change |marginAt (start := alike.state) (h, z) i kind - marginOf (advance start t) i kind| ≤ γ
    rw [own t t_mem i kind]
    exact this.le

end MicroSimulator.Model
