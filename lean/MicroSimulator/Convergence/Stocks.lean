module

public import MicroSimulator.Convergence.Hearing /- continuousOn_heardOf -/
public import MicroSimulator.Convergence.Record /- Record -/
public import MicroSimulator.Coupling.Colony.SharedBound /- exists_le_mul_read -/

/-!
# What the cells of a run have in stock

A step adds to the amount of a species what the cell expresses in it. The rate may be negative, but
the check of a document asks that a cell without the species does not use it up. So what a cell uses
up is at most a multiple of what it has, `Model.Alike.exists_spends_le`, and in a short step it uses
up no more than half. The amounts of a run then stay nonnegative as long as the run is near the
course of its document, `Model.Record.KeepsStock.nonneg`.
-/

@[expose] public section

open Filter Topology

namespace MicroSimulator.Model

open Document

variable {model : Model} {limits : model.Limits} {reach : ℝ} {start : model.State}

/-- **How fast a cell comes to more of a species**, by amount. -/
noncomputable def expressedOf (s : Sensed start) (i : start.alive) (q : Fin model.names.species) :
    ℝ :=
  rateOf s i ((strainAt i).expression q) * (cellOf s.2 i).rest.B

/-- **The amounts of a run follow what its cells express.** Each step adds what a cell expresses
with the amount that it has, and with numbers and readings that are near those where the step
begins. So where the cell uses up no more than half of what it has, something is left. -/
structure Record.KeepsStock {g : FluidGrid ℝ} (record : Record start g) (d Δt : ℝ) : Prop where
  /-- no amount is negative at first -/
  begins : ∀ i q, 0 ≤ record.Z 0 (i, .species q)
  /-- nor does it become so where the cell leaves half of it -/
  leaves : ∀ n < record.N, ∀ i q, ∃ s : Sensed start, ‖s - (record.hear n, record.Z n)‖ ≤ d ∧
    s.2 (i, .species q) = record.Z n (i, .species q) ∧
      (-(Δt * expressedOf s i q) ≤ record.Z n (i, .species q) / 2 →
        0 ≤ record.Z (n + 1) (i, .species q))

/-- **Near colonies use up at most one multiple of what they have.** -/
theorem Alike.exists_spends_le (sound : model.isSound) (inRange : InRange limits reach start)
    (M : ℝ) :
    ∃ L ≥ 0, ∀ᶠ alike in 𝓝 (Alike.self inRange), ∀ s : Sensed start, ‖s‖ ≤ M → ∀ i q,
      0 ≤ s.2 (i, .species q) →
        -expressedOf (start := alike.state) s i q ≤ L * s.2 (i, .species q) := by
  classical
  -- what holds of a reading holds of a number, since both are numbers that a cell senses
  let S := _root_.MicroSimulator.Senses Unit (Number start) (start.alive × Fin model.names.signals)
  let turned (s : S) : Sensed start := (fun i k => s.2 (i, k), fun j => s.1 j ())
  have turned_lipschitz : LipschitzWith 1 turned := by
    refine (LipschitzWith.prodMk (Kf := 1) (Kg := 1) ?_ ?_).weaken (max_self _).le
    · exact LipschitzWith.of_dist_le_mul (K := 1) fun s s' => by
        rw [NNReal.coe_one, one_mul]
        refine (dist_pi_le_iff dist_nonneg).mpr fun i =>
          (dist_pi_le_iff dist_nonneg).mpr fun k => ?_
        exact (dist_le_pi_dist s.2 s'.2 (i, k)).trans (le_max_right _ _)
    · exact LipschitzWith.of_dist_le_mul (K := 1) fun s s' => by
        rw [NNReal.coe_one, one_mul]
        refine (dist_pi_le_iff dist_nonneg).mpr fun j => ?_
        exact ((dist_le_pi_dist (s.1 j) (s'.1 j) ()).trans (dist_le_pi_dist s.1 s'.1 j)).trans
          (le_max_left _ _)
  have one (i : start.alive) (q : Fin model.names.species) :
      LocallyLipschitz fun p : Alike limits reach start × Sensed start =>
        -expressedOf (start := p.1.state) p.2 i q :=
    LipschitzWith.id.neg.locallyLipschitz.comp (locallyLipschitz_mul
      (locallyLipschitz_rateOf sound (rule := fun strain => strain.expression q)
        (keeps_expression sound _ q)) (locallyLipschitz_B i))
  have each (i : start.alive) (q : Fin model.names.species) := exists_le_mul_read
    (i := ((i, .species q) : Number start)) (k := ())
    ((one i q).comp (LipschitzWith.prod_fst.prodMk
      (turned_lipschitz.comp LipschitzWith.prod_snd)).locallyLipschitz)
    (fun alike s gone => neg_nonpos.mpr (mul_nonneg (rateOf_nonneg (start := alike.state) sound
      alike.inRange (keeps_expression sound _ q) fun _ => by
        change max (s.1 (i, .species q) ()) 0 / _ = 0
        rw [gone, max_self, zero_div]) (Rod.B_pos _).le)) (Alike.self inRange) M
  choose L L_nonneg le using each
  refine ⟨∑ i, ∑ q, L i q, Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun q _ => L_nonneg i q,
    ?_⟩
  filter_upwards [eventually_all.mpr fun i => eventually_all.mpr (le i)]
    with alike le s s_le i q some
  have size : ‖((fun j _ => s.2 j, fun p => s.1 p.1 p.2) : S)‖ ≤ M := by
    refine max_le ?_ ?_ |>.trans s_le
    · exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun j =>
        (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun _ =>
          (norm_le_pi_norm s.2 j).trans (norm_snd_le s)
    · exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun p =>
        ((norm_le_pi_norm (s.1 p.1) p.2).trans (norm_le_pi_norm s.1 p.1)).trans (norm_fst_le s)
  refine (le i q _ size some).trans (mul_le_mul_of_nonneg_right ?_ some)
  exact (Finset.single_le_sum (f := L i) (fun q _ => L_nonneg i q) (Finset.mem_univ q)).trans
    (Finset.single_le_sum (f := fun i => ∑ q, L i q)
      (fun i _ => Finset.sum_nonneg fun q _ => L_nonneg i q) (Finset.mem_univ i))

/-- **No amount of a run becomes negative** in steps that are short enough, as long as its numbers
and what its cells hear are of a size of at most `M`. -/
theorem Record.KeepsStock.nonneg {g : FluidGrid ℝ} {record : Record start g} {d Δt M L : ℝ}
    (keeps : record.KeepsStock d Δt)
    (spends : ∀ s : Sensed start, ‖s‖ ≤ M + 1 → ∀ i q, 0 ≤ s.2 (i, .species q) →
      -expressedOf s i q ≤ L * s.2 (i, .species q)) (d_le : d ≤ 1) (Δt_nonneg : 0 ≤ Δt)
    (short : Δt * L ≤ 1 / 2) {n : ℕ} (n_le : n ≤ record.N)
    (sofar : ∀ i < n, ‖record.Z i‖ ≤ M ∧ ‖record.hear i‖ ≤ M) (i : start.alive)
    (q : Fin model.names.species) : 0 ≤ record.Z n (i, .species q) := by
  induction n with
  | zero => exact keeps.begins i q
  | succ n before =>
    have some := before (n.le_succ.trans n_le) fun i i_lt => sofar i (i_lt.trans n.lt_succ_self)
    obtain ⟨s, near, same, leaves⟩ := keeps.leaves n n_le i q
    obtain ⟨Z_le, hear_le⟩ := sofar n n.lt_succ_self
    have own : ‖((record.hear n, record.Z n) : Sensed start)‖ ≤ M := max_le hear_le Z_le
    have size : ‖s‖ ≤ M + 1 :=
      (norm_le_norm_add_norm_sub' s _).trans (add_le_add own (near.trans d_le))
    have rate := mul_le_mul_of_nonneg_left (spends s size i q (by rwa [same])) Δt_nonneg
    have half := mul_le_mul_of_nonneg_right short some
    rw [same] at rate
    exact leaves (by linarith)

end MicroSimulator.Model
