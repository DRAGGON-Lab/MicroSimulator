module

public import MicroSimulator.Coupling.Colony.HeardConvergence /- Hearing.converges -/
public import MicroSimulator.Coupling.Corners.Burst /- exists_burst_le -/

/-!
# A run up to a jump of the levels

A run gives the ports the levels that hold at the end of a step. If the schedule of a port jumps
within the step, these are the levels after the jump, and those of the model up to it are others.
The run converges all the same, `Hearing.converges_to_jump`. All steps before are those of a run at
the right levels. Beside the last step stands the one that has the right levels and is the same
otherwise. The two differ by what the ports send into the grid in one step, which is little by
amount, `FluidGrid.exists_burst_le`.
-/

@[expose] public section

open MeasureTheory Set
open MicroSimulator.Lattice (Direction)
open MicroSimulator.FluidGrid

namespace MicroSimulator

variable {J E C κ σ : Type*} [Fintype J] [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype C]
  [Fintype κ] [DecidableEq σ] {device : Device σ} {kernel : J → Kernel device} {T : ℝ}
  {cells : Stirring J E (C → κ → ℝ) device kernel T} {axis : σ → Fin 3}

namespace Hearing

variable {hearing : Hearing cells} {g : FluidGrid ℝ} {o : ℝ³}
  {behind : g.FluidSite → Direction → Behind g.FluidSite σ}
  {α D₁ d Λ Δt : ℝ} {N : ℕ} {U : ℕ → g.shape.Face → ℝ} {Z : ℕ → E} {hear : ℕ → C → κ → ℝ}
  {q : ℕ → C → g.FluidSite → ℝ} {m lam c : ℕ → κ → g.FluidSite → ℝ}
  {grid : ℕ → κ → TransportGrid g.FluidSite} {D : ℕ → κ → g.FluidSite → Direction → ℝ}
  {ℓ : ℕ → κ → σ → ℝ}

open Classical in
/-- **All steps but the last** have the right levels, and there is a last step that has them too. It
begins where that of the run does and is solved exactly. -/
private theorem IsRun.exists_leveled
    (run : hearing.IsRun g o behind α D₁ d Λ Δt (N + 1) U Z hear q m lam c grid D ℓ)
    (Δt_pos : 0 < Δt) (d_nonneg : 0 ≤ d) :
    ∃ (y : κ → g.FluidSite → ℝ), (∀ k, (grid N k).IsBackwardEuler Δt (c N k) (fun i =>
        hearing.madeAt g k (Z N) (hear N) (m N k) (q N) (c N k) i + ∑ s, sideFeed (D N k i) g.h
          (g.sideVelocity (U N) i) (hearing.level k ((N + 1 : ℕ) * Δt)) (behind i) s) (y k)) ∧
      hearing.IsRun g o behind α D₁ d 0 Δt (N + 1) U Z
        (Function.update hear (N + 1) fun j k => ∑ i, q (N + 1) j i * y k i) q m lam
        (Function.update c (N + 1) y) grid D
        (Function.update ℓ N fun k => hearing.level k ((N + 1 : ℕ) * Δt)) := by
  choose y y_step using fun k => ((grid N k).existsUnique_isBackwardEuler Δt_pos.le (c N k)
    (fun i => hearing.madeAt g k (Z N) (hear N) (m N k) (q N) (c N k) i +
      ∑ s, sideFeed (D N k i) g.h (g.sideVelocity (U N) i)
        (hearing.level k ((N + 1 : ℕ) * Δt)) (behind i) s)).exists
  refine ⟨y, y_step, { run with
    begins := fun k => by
      rw [Function.update_of_ne N.succ_pos.ne]
      exact run.begins k
    c_nonneg := fun n n_lt k i => by
      rw [Function.update_of_ne n_lt.ne]
      exact run.c_nonneg n n_lt k i
    hears := fun n n_le j k => ?_
    releases := fun n n_lt near hears => by
      rw [Function.update_of_ne n_lt.ne] at hears ⊢
      exact run.releases n n_lt near hears
    loses := fun n n_lt near hears => by
      rw [Function.update_of_ne n_lt.ne] at hears ⊢
      exact run.loses n n_lt near hears
    levels := fun n n_lt near k p => ?_
    steps := fun n n_lt near hears k => ?_ }⟩
  · rcases n_le.eq_or_lt with rfl | n_lt
    · simp
    · rw [Function.update_of_ne n_lt.ne, Function.update_of_ne n_lt.ne]
      exact run.hears n n_le j k
  · have rate := mul_nonneg hearing.rate_nonneg (norm_nonneg (Z n - cells.z (n * Δt)))
    rw [ite_self, add_zero]
    rcases (Nat.lt_succ_iff.mp n_lt).eq_or_lt with rfl | n_lt'
    · simp only [Function.update_self, sub_self, abs_zero]
      positivity
    · rw [Function.update_of_ne n_lt'.ne]
      have := run.levels n n_lt near k p
      rwa [ite_eq_right (by omega), add_zero] at this
  · rw [Function.update_of_ne n_lt.ne] at hears ⊢
    rw [Function.update_of_ne n_lt.ne]
    rcases (Nat.lt_succ_iff.mp n_lt).eq_or_lt with rfl | n_lt'
    · simp only [Function.update_self]
      refine le_trans (le_of_eq ?_) (mul_nonneg Δt_pos.le d_nonneg)
      refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun i _ => ?_)
      have solved := y_step k i
      dsimp only at solved
      rw [abs_eq_zero, solved, sub_self]
    · rw [Function.update_of_ne (by omega), Function.update_of_ne n_lt'.ne]
      exact run.steps n n_lt near hears k

/-- **The step at other levels ends near by amount.** -/
private theorem IsRun.last_le
    (run : hearing.IsRun g o behind α D₁ d Λ Δt (N + 1) U Z hear q m lam c grid D ℓ)
    (h_pos : ∀ a, 0 < g.h a) (Δt_nonneg : 0 ≤ Δt)
    (near : ‖Z N - cells.z (N * Δt)‖ ≤ cells.r)
    (hears : ‖hear N - cells.heard (N * Δt)‖ ≤ cells.r) {k : κ} {y : g.FluidSite → ℝ}
    (step : (grid N k).IsBackwardEuler Δt (c N k) (fun i =>
      hearing.madeAt g k (Z N) (hear N) (m N k) (q N) (c N k) i + ∑ s, sideFeed (D N k i) g.h
        (g.sideVelocity (U N) i) (hearing.level k ((N + 1 : ℕ) * Δt)) (behind i) s) y) {ν : ℝ}
    (burst : ∀ x, (grid N k).IsBackwardEuler Δt 0 (fun i => ∑ s, sideFeed (D N k i) g.h
      (g.sideVelocity (U N) i) (fun p => ℓ N k p - hearing.level k ((N + 1 : ℕ) * Δt) p)
        (behind i) s) x → (∏ a, g.h a) * ∑ i, |x i| ≤ ν) :
    (∏ a, g.h a) * ∑ i, |c (N + 1) k i - y i| ≤ ν + Δt * d := by
  have V_nonneg : 0 ≤ ∏ a, g.h a := Finset.prod_nonneg fun a _ => (h_pos a).le
  obtain ⟨x, x_step⟩ := ((grid N k).existsUnique_isBackwardEuler Δt_nonneg 0
    (fun i => ∑ s, sideFeed (D N k i) g.h (g.sideVelocity (U N) i)
      (fun p => ℓ N k p - hearing.level k ((N + 1 : ℕ) * Δt) p) (behind i) s)).exists
  let e (i : g.FluidSite) : ℝ := c (N + 1) k i - y i - x i
  have feeds (i : g.FluidSite) : ∑ s, sideFeed (D N k i) g.h (g.sideVelocity (U N) i)
      (fun p => ℓ N k p - hearing.level k ((N + 1 : ℕ) * Δt) p) (behind i) s =
      ∑ s, sideFeed (D N k i) g.h (g.sideVelocity (U N) i) (ℓ N k) (behind i) s -
        ∑ s, sideFeed (D N k i) g.h (g.sideVelocity (U N) i)
          (hearing.level k ((N + 1 : ℕ) * Δt)) (behind i) s := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun d _ => ?_
    unfold sideFeed
    cases behind i d <;> simp [mul_sub]
  have rest := mul_le_mul_of_nonneg_left ((grid N k).sum_abs_le_of_step (e := e)
    Δt_nonneg fun _ => rfl) V_nonneg
  have same (i : g.FluidSite) : e i - Δt * (grid N k).rate e 0 i = c (N + 1) k i -
      Δt * (grid N k).rate (c (N + 1) k) 0 i - (c N k i + Δt * (hearing.madeAt g k (Z N) (hear N)
        (m N k) (q N) (c N k) i + ∑ s, sideFeed (D N k i) g.h (g.sideVelocity (U N) i)
          (ℓ N k) (behind i) s)) := by
    have linear : (grid N k).rate e 0 i = (grid N k).rate (c (N + 1) k) 0 i -
        (grid N k).rate y 0 i - (grid N k).rate x 0 i := by
      simp only [e, TransportGrid.rate_eq, Pi.zero_apply, mul_sub, Finset.sum_sub_distrib]
      ring
    have one := step i
    have two := x_step i
    dsimp only at one two
    rw [feeds] at two
    rw [linear]
    simp only [e, Pi.zero_apply] at two ⊢
    linear_combination -one - two
  simp only [same] at rest
  have small := rest.trans (run.steps N (Nat.lt_succ_self N) near hears k)
  have parts := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) =>
    (by simpa [e] using abs_add_le (x i) (e i) : |c (N + 1) k i - y i| ≤ |x i| + |e i|)) V_nonneg
  rw [Finset.sum_add_distrib, mul_add] at parts
  linarith [burst x x_step]

/-- **A colony, its flow, and its signals converge up to a jump of the levels.** This is
`Hearing.converges` for a run whose ports have other levels at the end of its last step, where they
may be off by `Λ`. -/
theorem converges_to_jump [CompleteSpace E] (hearing : Hearing cells)
    (suits : cells.grip.Suits device axis) (tight : device.IsTight)
    (alone : device.reservoirs = .none device.port)
    (allowed : ∀ level, (device.solutes level).Nonempty)
    (bounded : Bornology.IsBounded device.Ω) (few : {i | (device.port i).Nonempty}.Finite)
    (closed : ∀ i, IsCompact (device.port i))
    (apart : ∀ i k, i ≠ k → Disjoint (device.port i) (device.port k))
    (lies : device.LiesAcross axis) (T_pos : 0 < T) {H G α D₁ Λ : ℝ} (H_pos : 0 < H)
    (α_pos : 0 < α) (Λ_nonneg : 0 ≤ Λ) :
    ∃ q ≥ 0, q < 1 ∧ ∃ B ≥ 0, ∃ R₀, ∀ ε > 0, ∃ d₀ > 0, ∀ {g : FluidGrid ℝ} {o : ℝ³}
      {held : ℕ → g.shape.Face → ℝ} {p : ℕ → J → g.FluidSite → ℝ}
      {behind : g.FluidSite → Direction → Behind g.FluidSite σ} {d Δt : ℝ} {N : ℕ}
      {fed : ℕ → J → ℝ³} {U : ℕ → g.shape.Face → ℝ} {Q : ℕ → g.shape.Sites → ℝ} {Z : ℕ → E}
      {hear : ℕ → C → κ → ℝ} {w : ℕ → C → g.FluidSite → ℝ} {m lam c : ℕ → κ → g.FluidSite → ℝ}
      {grid : ℕ → κ → TransportGrid g.FluidSite} {D : ℕ → κ → g.FluidSite → Direction → ℝ}
      {ℓ : ℕ → κ → σ → ℝ},
        d ≤ d₀ → cells.IsRun axis g o held p H G R₀ d Δt N fed U Q Z hear →
          hearing.IsRun g o behind α D₁ d Λ Δt N U Z hear w m lam c grid D ℓ → ∀ n ≤ N,
            ‖Z n - cells.z (n * Δt)‖ ≤ ε ∧
              (n < N →
                ‖(fun c => g.siteRead (p n c) (U n)) - cells.seen (n * Δt)‖ ≤ ε + B * q ^ n) ∧
                (∀ k, (∏ a, g.h a) * ∑ i,
                  |c n k i - g.siteMean o (hearing.p k (n * Δt)).fst i| ≤ ε) ∧
                  ‖hear n - cells.heard (n * Δt)‖ ≤ ε := by
  classical
  obtain ⟨q, q_nonneg, q_lt, B, B_nonneg, R₀, near⟩ := hearing.converges suits tight alone allowed
    bounded few closed apart lies T_pos (G := G) (D₁ := D₁) H_pos α_pos
  refine ⟨q, q_nonneg, q_lt, B, B_nonneg, R₀, fun ε ε_pos => ?_⟩
  have rate_nonneg := hearing.rate_nonneg
  have r_pos := cells.r_pos
  obtain ⟨Y, Y_nonneg, d₁, d₁_pos, near⟩ := near (min (ε / 2) cells.r) (by positivity)
  let ν : ℝ := ε / (4 * (hearing.rate + 2))
  have ν_pos : 0 < ν := by positivity
  have ν_eq : (hearing.rate + 1) * (2 * ν) ≤ ε / 2 := by
    have : (hearing.rate + 2) * (2 * ν) = ε / 2 := by
      simp only [ν]
      field_simp
      ring
    linarith
  obtain ⟨d₂, d₂_pos, burst⟩ := exists_burst_le bounded few closed (D₁ := D₁) α_pos
    (by positivity : 0 ≤ Λ + (1 + hearing.rate * cells.r)) Y_nonneg ν_pos
  refine ⟨min (min d₁ d₂) (min 1 ν), by positivity, fun {g o held p behind d Δt N fed U Q Z hear
    w m lam c grid D ℓ} d_le run sound => ?_⟩
  have ⟨d_le_d₁, d_le_d₂⟩ := le_min_iff.mp (d_le.trans (min_le_left _ _))
  have ⟨d_le_one, d_le_ν⟩ := le_min_iff.mp (d_le.trans (min_le_right _ _))
  have Δt_pos := run.Δt_pos
  have d_nonneg : 0 ≤ d := Δt_pos.le.trans run.Δt_le
  have looser {n : ℕ} {x : ℝ} (le : x ≤ min (ε / 2) cells.r + B * q ^ n) : x ≤ ε + B * q ^ n :=
    le.trans (add_le_add_left ((min_le_left _ _).trans (by linarith)) _)
  have to_ε : min (ε / 2) cells.r ≤ ε := (min_le_left _ _).trans (by linarith)
  rcases N with _ | N
  · have all := near d_le_d₁ run (hear := hear) (c := c) (ℓ := ℓ) (w := w) (m := m) (lam := lam)
      (grid := grid) (D := D) { sound with levels := fun n n_lt => absurd n_lt (Nat.not_lt_zero n) }
    intro n n_le
    obtain ⟨cells_le, reads, signals, hears, -⟩ := all n n_le
    exact ⟨cells_le.trans to_ε, fun n_lt => looser (reads n_lt), fun k => (signals k).trans to_ε,
      hears.trans to_ε⟩
  obtain ⟨y, y_step, leveled⟩ := sound.exists_leveled Δt_pos d_nonneg
  have all := near d_le_d₁ { run with
    gives := fun n n_lt close hears => by
      rw [Function.update_of_ne n_lt.ne] at hears ⊢
      exact run.gives n n_lt close hears
    moves := fun n n_lt close hears => by
      rw [Function.update_of_ne n_lt.ne] at hears ⊢
      exact run.moves n n_lt close hears } leveled
  have h_pos := run.h_pos
  have inside : ∀ t, g.fluid t → g.tile o t ⊆ device.Ω := by
    obtain ⟨_, laid, _⟩ := run.laid 0 (Nat.zero_le _)
    exact laid.inside
  have V_pos : 0 < ∏ a, g.h a := Finset.prod_pos fun a _ => h_pos a
  -- the last step at the levels of the run
  have last (k : κ) : (∏ a, g.h a) * ∑ i, |c (N + 1) k i - y k i| ≤ 2 * ν := by
    obtain ⟨close, -, -, hears, pace⟩ := all N N.le_succ
    rw [Function.update_of_ne N.lt_succ_self.ne] at hears
    have close := close.trans (min_le_right _ _)
    refine (sound.last_le h_pos Δt_pos.le close (hears.trans (min_le_right _ _)) (y_step k)
      fun x x_step => burst h_pos (run.h_le.trans d_le_d₂) inside sound.backs Δt_pos.le
        (run.Δt_le.trans d_le_d₂) (sound.carries N N.lt_succ_self close k) (pace N.lt_succ_self)
          (fun p => ?_) x_step).trans ?_
    · refine (sound.levels N N.lt_succ_self close k p).trans ?_
      rw [ite_eq_left rfl]
      have := mul_le_mul_of_nonneg_left close rate_nonneg
      linarith
    · have := mul_le_mul (run.Δt_le.trans d_le_one) d_le_ν d_nonneg zero_le_one
      linarith
  have small : 2 * ν ≤ ε / 2 := by
    have := mul_nonneg rate_nonneg ν_pos.le
    linarith
  intro n n_le
  obtain ⟨close, reads, signals, hears, -⟩ := all n n_le
  refine ⟨close.trans to_ε, fun n_lt => looser (reads n_lt), ?_⟩
  rcases n_le.eq_or_lt with rfl | n_lt
  swap
  · rw [Function.update_of_ne n_lt.ne] at signals hears
    exact ⟨fun k => (signals k).trans to_ε, hears.trans to_ε⟩
  rw [Function.update_self] at signals hears
  constructor
  · intro k
    have parts := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) =>
      abs_sub_le (c (N + 1) k i) (y k i) (g.siteMean o (hearing.p k ((N + 1 : ℕ) * Δt)).fst i))
        V_pos.le
    rw [Finset.sum_add_distrib, mul_add] at parts
    linarith [last k, (signals k).trans (min_le_left _ _)]
  · have weight (j : C) (i : g.FluidSite) : w (N + 1) j i ≤ (∏ a, g.h a) * (hearing.rate + 1) := by
      have weighs := sound.weighs (N + 1) le_rfl (close.trans (min_le_right _ _)) j
      obtain ⟨x, x_mem⟩ : (g.tile o i.1).Nonempty :=
        nonempty_of_measureReal_ne_zero (μ := volume) (by rw [volume_tile h_pos]; exact V_pos.ne')
      have here := weighs.near i _ x_mem
      have there := (hearing.near_mem _ ⟨by positivity, run.ends⟩ _
        (close.trans (min_le_right _ _)) j _ (inside i i.2 x_mem)).2
      have := mul_le_mul_of_nonneg_left there V_pos.le
      have := mul_le_mul_of_nonneg_left d_le_one V_pos.le
      linarith [(abs_le.mp here).2]
    have moved : ‖hear (N + 1) - fun j k => ∑ i, w (N + 1) j i * y k i‖ ≤ ε / 2 := by
      refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun j =>
        (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun k => ?_
      change |hear (N + 1) j k - ∑ i, w (N + 1) j i * y k i| ≤ _
      rw [sound.hears (N + 1) le_rfl j k, ← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine (Finset.sum_le_sum fun i _ => ?_ : _ ≤ ∑ i, (∏ a, g.h a) * (hearing.rate + 1) *
        |c (N + 1) k i - y k i|).trans ?_
      · rw [← mul_sub, abs_mul, abs_of_nonneg (sound.q_nonneg (N + 1) le_rfl j i)]
        exact mul_le_mul_of_nonneg_right (weight j i) (abs_nonneg _)
      · rw [← Finset.mul_sum, mul_comm (∏ a, g.h a), mul_assoc]
        exact (mul_le_mul_of_nonneg_left (last k) (by positivity)).trans ν_eq
    have := hears.trans (min_le_left _ _)
    exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add moved this).trans
      (by linarith))

end Hearing

end MicroSimulator
