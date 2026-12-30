module

public import MicroSimulator.Coupling.Colony.StirredFlow /- exists_solve_errors -/

/-!
# What enters through the ports, among cells

The level of a signal at a port that holds a pressure follows what enters there, and a run takes
this from its solves. `Stirring.exists_inflow_near` compares it with the flow of the model, at all
ports alike. The two differ by a part that comes from what the first solve was fed and falls by a
factor `q < 1` with every solve, by the errors that the cells have had so far, and by as little as
desired besides.

This is so where what the cells give the fluid does not follow what they hear. If it does, a wrong
level makes a wrong flow and this a wrong level again, all within a step, so that no error need be
less than the one before. Where all ports but one state how much enters, what enters through the
last follows from the others in every solve, `Stirring.exists_inflow_near_of_alone`.
-/

@[expose] public section

open MeasureTheory Set Matrix

namespace MicroSimulator.Stirring

open FluidGrid

variable {J E F σ : Type*} [Fintype J] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [SeminormedAddCommGroup F] [DecidableEq σ] {device : Device σ} {kernel : J → Kernel device}
  {T : ℝ} {cells : Stirring J E F device kernel T} {axis : σ → Fin 3}

/-- Errors of which each keeps a share of the one before stay below what the first leaves and what
is added. -/
private theorem le_of_forgets {q A x : ℝ} {a : ℕ → ℝ} {n : ℕ} (q_nonneg : 0 ≤ q) (q_lt : q < 1)
    (first : a 0 ≤ A) (x_nonneg : 0 ≤ x)
    (next : ∀ j < n, a (j + 1) ≤ q * a j + x) :
    ∀ j ≤ n, a j ≤ q ^ j * A + x / (1 - q) := by
  have rest : 0 < 1 - q := by linarith
  have whole : x / (1 - q) = q * (x / (1 - q)) + x := by
    field_simp
    ring
  intro j
  induction j with
  | zero =>
    intro _
    have : 0 ≤ x / (1 - q) := by positivity
    simpa using by linarith
  | succ j before =>
    intro j_lt
    have own := before (by omega)
    have := mul_le_mul_of_nonneg_left own q_nonneg
    rw [pow_succ']
    linarith [next j j_lt]

/-- The size of velocities is no more than their mean square. -/
private theorem size_le {g : FluidGrid ℝ} (h_pos : ∀ a, 0 < g.h a) {E : g.shape.Face → ℝ} {Y : ℝ}
    (le : (∏ a, g.h a) * ∑ x, E x ^ 2 ≤ Y) : g.size E ≤ √Y := by
  refine Real.sqrt_le_sqrt ((mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => ?_)
    (Finset.prod_nonneg fun a _ => (h_pos a).le)).trans le)
  refine mul_le_of_le_one_left (sq_nonneg _) ?_
  have each (side : Option g.shape.Sites) :
      (side.filter g.fluid).elim (0 : ℝ) (1 : g.shape.Sites → ℝ) ≤ 1 := by
    cases side.filter g.fluid <;> simp
  have low := each (g.shape.lowerSite x.1 x.2)
  have high := each (g.shape.upperSite x.1 x.2)
  unfold halvesBeside
  linarith

/-- **What the solves of a run bring in through the ports** is near what the flow of the model does,
among cells whose push does not follow what they hear. It is off by a part that falls by the factor
`q` with every solve, and in proportion to the errors that the cells have had so far. -/
theorem exists_inflow_near (cells : Stirring J E F device kernel T)
    (suits : cells.grip.Suits device axis) (bounded : Bornology.IsBounded device.Ω)
    (few : {i | (device.port i).Nonempty}.Finite)
    (closed : ∀ i, IsCompact (device.port i))
    (apart : ∀ i k, i ≠ k → Disjoint (device.port i) (device.port k))
    (lies : device.LiesAcross axis) (T_nonneg : 0 ≤ T) (lag : ℕ) {F' : Finset σ}
    (none : ∀ i ∉ F', device.port i = ∅) {H G : ℝ} (H_pos : 0 < H)
    (deaf : ∀ c y φ h h', cells.give c y φ h = cells.give c y φ h') :
    ∃ q ≥ 0, q < 1 ∧ ∃ K ≥ 0, ∃ R₀, ∃ r' > 0, r' ≤ cells.r ∧ ∀ η > 0, ∃ d₀ > 0,
      ∀ {g : FluidGrid ℝ} {o : ℝ³} {held : ℕ → g.shape.Face → ℝ} {p : ℕ → J → g.FluidSite → ℝ}
        {d Δt : ℝ} {N : ℕ} {fed : ℕ → J → ℝ³} {U : ℕ → g.shape.Face → ℝ}
        {Q : ℕ → g.shape.Sites → ℝ} {Z : ℕ → E} {hear : ℕ → F}, d ≤ d₀ →
          cells.IsSolvedFor axis g o held p lag H G R₀ d Δt N fed U Q Z hear → ∀ n < N,
            (∀ i ≤ n, ‖Z i - cells.z (i * Δt)‖ ≤ r' ∧
              ‖hear i - cells.heard (i * Δt)‖ ≤ cells.r) → ∀ i ∈ F',
              |g.inflow o device i (U n) - device.entering i (cells.u (n * Δt)).fst| ≤
                K * (q ^ n + partialSups (fun i : ℕ => ‖Z i - cells.z (i * Δt)‖) n) + η := by
  have some (i : σ) : ∃ χ, device.untied.IsTestSolute (Pi.single i 1) χ :=
    (device.untied.exists_isTestSolute F' none (fun i => subset_rfl) closed
      (fun i _ k _ ne => apart i k ne) (Pi.single i 1)).imp fun _ found => found.1
  obtain ⟨C, C_nonneg, reaches⟩ := exists_abs_inflow_le apart none bounded some
  obtain ⟨S₀, S₀_le⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (continuousOn_seen (cells := cells) bounded T_nonneg)
  obtain ⟨q, q_nonneg, q_lt, K, K_nonneg, A, A_nonneg, r', r'_pos, r'_le, errors⟩ :=
    cells.exists_solve_errors suits bounded few closed apart lies T_nonneg lag (G := G) H_pos
  have rest_pos : 0 < 1 - q := by linarith
  let W : ℝ := ∑ i ∈ F', ‖device.entering i‖
  have W_nonneg : 0 ≤ W := Finset.sum_nonneg fun _ _ => norm_nonneg _
  let A₁ : ℝ := A + (2 * K * r' + 1) / (1 - q)
  refine ⟨q, q_nonneg, q_lt, C * √K * (A + 2 * K / (1 - q)), by positivity,
    S₀ + K * (A₁ + r') + 1, r', r'_pos, r'_le, fun η η_pos => ?_⟩
  let B : ℝ := C * √K / (1 - q) + C + W + 1
  obtain ⟨η', η'_pos, η'_le, small⟩ : ∃ η' > 0, η' ≤ 1 ∧ B * η' ≤ η :=
    ⟨min 1 (η / B), by positivity, min_le_left _ _,
      (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)).trans_eq
        (mul_div_cancel₀ _ (by positivity : B ≠ 0))⟩
  obtain ⟨d₁, d₁_pos, Φ, family, errors⟩ := errors η' η'_pos
  obtain ⟨d₂, d₂_pos, stills⟩ := family.exists_isStillBeside
  let d₀ : ℝ := min d₁ d₂
  refine ⟨min d₀ η', by positivity, fun {g o held p d Δt N fed U Q Z hear} d_le run n n_lt near
    i i_mem => ?_⟩
  have h_pos := run.h_pos
  have Δt_pos := run.Δt_pos
  -- the solves up to this one do not tell what the cells hear
  have solved : cells.IsSolvedFor axis g o held p lag H G (S₀ + K * (A₁ + r') + 1) d Δt (n + 1) fed
      U Q Z fun n => cells.heard (n * Δt) :=
    { run with
      ends := (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr n_lt) Δt_pos.le).trans run.ends
      laid := fun j j_le => by
        obtain ⟨P', laid, w, w_mem, close, driven⟩ := run.laid j (j_le.trans n_lt)
        exact ⟨P', laid, w, w_mem, close, fun j_lt => driven (j_lt.trans_le n_lt)⟩
      weighs := fun j j_lt => run.weighs j (j_lt.trans_le n_lt)
      p_nonneg := fun j j_lt => run.p_nonneg j (j_lt.trans_le n_lt)
      p_sum_le := fun j j_lt => run.p_sum_le j (j_lt.trans_le n_lt)
      gives := fun j j_lt close _ small c => by
        rw [deaf c _ _ _ (hear j)]
        exact run.gives j (j_lt.trans_le n_lt) close (near j (by omega)).2 small c
      idle := fun j j_lt => run.idle j (j_lt.trans_le n_lt)
      balance := fun j j_lt => run.balance j (j_lt.trans_le n_lt)
      leaks := fun j j_lt => run.leaks j (j_lt.trans_le n_lt) }
  obtain ⟨a, a_nonneg, a_zero, forgets, solves⟩ :=
    errors (d_le.trans ((min_le_left _ _).trans (min_le_left _ _))) solved
  set b : ℕ → ℝ := fun i => ‖Z i - cells.z (i * Δt)‖
  set S := partialSups b n
  have b_le {j : ℕ} (j_le : j ≤ n) : b j ≤ S := le_partialSups_of_le b j_le
  have S_le : S ≤ r' := partialSups_le _ _ _ fun j j_le => (near j j_le).1
  have S_nonneg : 0 ≤ S := (norm_nonneg _).trans (b_le le_rfl)
  have first : ∀ j ≤ n, a j ≤ q ^ j * A + (2 * K * S + η') / (1 - q) := by
    refine le_of_forgets q_nonneg q_lt a_zero (by positivity) fun j j_lt => ?_
    have next := forgets j
    rw [sub_self, norm_zero, add_zero] at next
    have := mul_le_mul_of_nonneg_left (add_le_add (b_le j_lt.le) (b_le j_lt)) K_nonneg
    linarith
  have falls := first n le_rfl
  have x_le : (2 * K * S + η') / (1 - q) ≤ (2 * K * r' + 1) / (1 - q) := by
    have := mul_le_mul_of_nonneg_left S_le K_nonneg
    exact div_le_div_of_nonneg_right (by linarith) rest_pos.le
  -- the cells read nothing greater than what a step answers to
  have reads_le : ∀ j ≤ n, ‖fun c => g.siteRead (p j c) (U j)‖ ≤ S₀ + K * (A₁ + r') + 1 := by
    intro j
    induction j using Nat.strong_induction_on with
    | _ j earlier =>
      intro j_le
      have a_le : a j ≤ A₁ := (first j j_le).trans (add_le_add
        (mul_le_of_le_one_left A_nonneg (pow_le_one₀ q_nonneg q_lt.le)) x_le)
      have t_mem : (j : ℝ) * Δt ∈ Icc 0 T := ⟨by positivity, (mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr (j_le.trans n_lt.le)) Δt_pos.le).trans run.ends⟩
      have := mul_le_mul_of_nonneg_left (add_le_add a_le (near j j_le).1) K_nonneg
      linarith [(solves j (by omega) (fun i i_le => (near i (i_le.trans j_le)).1) fun i i_lt =>
          ⟨by simpa using r'_pos.le, earlier i i_lt (i_lt.le.trans j_le)⟩).1, S₀_le _ t_mem,
        norm_le_norm_sub_add (fun c => g.siteRead (p j c) (U j)) (cells.seen (j * Δt))]
  -- this one is near a smooth flow
  obtain ⟨ψ, ψ_mem, test, test_near, pace⟩ := (solves n (Nat.lt_succ_self n)
    (fun i i_le => (near i i_le).1) fun i i_lt => ⟨by simpa using r'_pos.le, reads_le i i_lt.le⟩).2
  have still := stills ψ ψ_mem g
    (run.h_le.trans (d_le.trans ((min_le_left _ _).trans (min_le_right _ _))))
  obtain ⟨P', laid, -⟩ := run.laid n n_lt.le
  have fills := laid.toFills
  obtain ⟨χ, one⟩ := some i
  set v := g.faceMean o fun a x => ψ x a
  have brought : g.inflow o device i (U n - v) =
      g.inflow o device i (U n) - device.entering i test.toMotion.fst := by
    have split : U n - v = U n + (-1 : ℝ) • v := by rw [neg_one_smul, ← sub_eq_add_neg]
    rw [split, inflow_add, inflow_smul, fills.inflow_faceMean h_pos one test still,
      test.entering_toMotion one]
    ring
  have lost : (∏ a, g.h a) * ∑ t, |(g.D *ᵥ (U n - v)) t| ≤ d := by
    refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t _ => ?_)
      (Finset.prod_nonneg fun a _ => (h_pos a).le)).trans (run.leaks n n_lt)
    rw [mulVec_sub, fills.D_mulVec_faceMean h_pos test still, sub_zero]
    exact le_mul_of_one_le_right (abs_nonneg _) (by linarith [abs_nonneg (Q n t)])
  have sized : √(∫ x in device.Ω, ‖g.extend o (U n - v) x‖ ^ 2) ≤ √K * a n := by
    refine (fills.sqrt_extend_le h_pos _).trans ((size_le h_pos pace).trans_eq ?_)
    rw [Real.sqrt_mul K_nonneg, Real.sqrt_sq (a_nonneg n)]
  have reached := (reaches i i_mem fills h_pos (E := U n - v) fun x still => by
    simp [v, run.idle n n_lt x still, faceMean, still]).trans
      (mul_le_mul_of_nonneg_left (add_le_add sized lost) C_nonneg)
  rw [brought] at reached
  have moved : |device.entering i test.toMotion.fst - device.entering i (cells.u (n * Δt)).fst| ≤
      W * η' := by
    rw [← Device.entering_inFluid i (cells.u (n * Δt)).fst, ← map_sub, ← Real.norm_eq_abs]
    exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul (Finset.single_le_sum
      (f := fun i => ‖device.entering i‖) (fun _ _ => norm_nonneg _) i_mem) test_near
        (norm_nonneg _) W_nonneg)
  have whole := (abs_sub_le _ (device.entering i test.toMotion.fst) _).trans
    (add_le_add reached moved)
  have scaled := mul_le_mul_of_nonneg_left falls (by positivity : 0 ≤ C * √K)
  have d_small := mul_le_mul_of_nonneg_left (d_le.trans (min_le_right _ _)) C_nonneg
  have parts : (2 * K * S + η') / (1 - q) = 2 * K / (1 - q) * S + η' / (1 - q) := by ring
  rw [parts] at scaled
  have B_eq : B * η' = C * √K * (η' / (1 - q)) + C * η' + W * η' + η' := by
    simp only [B]
    ring
  have one_more : 0 ≤ C * √K * A * S := by positivity
  have two_more : 0 ≤ C * √K * (2 * K / (1 - q)) * q ^ n := by positivity
  linarith

/-- The flow of the model lets as much fluid out as in. -/
private theorem sum_entering {F' : Finset σ} (closed : ∀ i ∉ F', device.port i = ∅)
    (stands : ∀ level, (device.untied.solutes level).Nonempty)
    (bounded : Bornology.IsBounded device.Ω) {t : ℝ} (t_mem : t ∈ Icc 0 T) :
    ∑ i ∈ F', device.entering i (cells.u t).fst = 0 := by
  have flows : (cells.u t).fst ∈ device.boundedFlows.topologicalClosure := by
    have flow := cells.flow t t_mem
    unfold Grip.IsFlow at flow
    split at flow
    · exact Device.fst_mem_flow_of_mem_clinging flow.clings
    · exact flow.flows
  exact Device.sum_intake closed stands bounded ⟨_, flows⟩

/-- **What enters through a port follows from what enters through the others.** Where all of these
state how much enters through them, every solve of a run finds what the flow of the model brings in
through the last one, whatever the cells do. -/
theorem exists_inflow_near_of_alone (cells : Stirring J E F device kernel T)
    (bounded : Bornology.IsBounded device.Ω)
    (apart : ∀ i k, i ≠ k → Disjoint (device.port i) (device.port k)) {F' : Finset σ}
    (closed : ∀ i ∉ F', device.port i = ∅)
    (stands : ∀ level, (device.untied.solutes level).Nonempty) :
    ∃ C ≥ 0, ∀ {g : FluidGrid ℝ} {o : ℝ³} {held : ℕ → g.shape.Face → ℝ}
      {p : ℕ → J → g.FluidSite → ℝ} {lag : ℕ} {H G R d Δt : ℝ} {N : ℕ} {fed : ℕ → J → ℝ³}
      {U : ℕ → g.shape.Face → ℝ} {Q : ℕ → g.shape.Sites → ℝ} {Z : ℕ → E} {hear : ℕ → F},
        cells.IsSolvedFor axis g o held p lag H G R d Δt N fed U Q Z hear → ∀ n < N, ∀ i ∈ F',
          (∀ k ∈ F', k ≠ i → k ∈ cells.stating) →
            |g.inflow o device i (U n) - device.entering i (cells.u (n * Δt)).fst| ≤ C * d := by
  refine ⟨1 + ∑ k ∈ F', (1 + ‖device.entering k‖), add_nonneg zero_le_one
    (Finset.sum_nonneg fun _ _ => by positivity),
    fun {g o held p lag H G R d Δt N fed U Q Z hear} run n n_lt i i_mem alone => ?_⟩
  have d_nonneg : 0 ≤ d := run.Δt_pos.le.trans run.Δt_le
  have t_mem : (n : ℝ) * Δt ∈ Icc 0 T := ⟨mul_nonneg n.cast_nonneg run.Δt_pos.le,
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr n_lt.le) run.Δt_pos.le).trans run.ends⟩
  obtain ⟨P', laid, w, -, w_near, driven⟩ := run.laid n n_lt.le
  let off (k : σ) : ℝ := g.inflow o device k (U n) - device.entering k (cells.u (n * Δt)).fst
  have lost : |∑ k ∈ F', off k| ≤ d := by
    rw [Finset.sum_sub_distrib, sum_entering closed stands bounded t_mem, sub_zero,
      laid.toFills.sum_inflow apart closed, abs_neg, abs_mul,
      abs_of_nonneg (Finset.prod_nonneg fun a _ => (run.h_pos a).le)]
    refine (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun t _ => ?_)) (Finset.prod_nonneg fun a _ => (run.h_pos a).le)).trans
        (run.leaks n n_lt)
    exact le_mul_of_one_le_right (abs_nonneg _) (by linarith [abs_nonneg (Q n t)])
  have others (k) (k_mem : k ∈ F'.erase i) : |off k| ≤ (1 + ‖device.entering k‖) * d := by
    have brings := (driven n_lt).brings k
      (alone k (Finset.mem_of_mem_erase k_mem) (Finset.ne_of_mem_erase k_mem))
    have one : |g.inflow o device k (U n) - device.entering k w.fst| ≤ d :=
      (le_mul_of_one_le_right (abs_nonneg _) (by linarith [abs_nonneg (P' k)])).trans brings
    have two : |device.entering k w.fst - device.entering k (cells.u (n * Δt)).fst| ≤
        ‖device.entering k‖ * d := by
      rw [← map_sub, ← Real.norm_eq_abs]
      refine (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_left ?_
        (norm_nonneg _))
      exact (WithLp.norm_fst_le _ (w - cells.u (n * Δt))).trans w_near
    refine (abs_sub_le _ (device.entering k w.fst) _).trans ((add_le_add one two).trans_eq ?_)
    ring
  have rest := (Finset.abs_sum_le_sum_abs off (F'.erase i)).trans (Finset.sum_le_sum others)
  have all := Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset i F')
    fun k _ _ => (by positivity : 0 ≤ (1 + ‖device.entering k‖) * d)
  have own : off i = ∑ k ∈ F', off k - ∑ k ∈ F'.erase i, off k := by
    rw [← Finset.add_sum_erase F' off i_mem]
    ring
  change |off i| ≤ _
  rw [own, add_mul, one_mul, Finset.sum_mul]
  exact (abs_sub _ _).trans (add_le_add lost (rest.trans all))

end MicroSimulator.Stirring
