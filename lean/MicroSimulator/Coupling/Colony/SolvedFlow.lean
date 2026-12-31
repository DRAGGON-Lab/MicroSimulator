module

public import MicroSimulator.Coupling.Colony.Convergence /- Attendance.converges -/
public import MicroSimulator.Coupling.Exchange.SideVelocity /- exists_sideVelocity_near -/

/-!
# A colony, its signals, and its flow converge together

Cells hold back the fluid and push it, the flow carries the cells and the signals, and the signals
decide what the cells do. In a step a run solves for the flow around its cells, for the signals that
this flow carries, and for the motion of the cells. Each of the three uses the errors of the others.

`converges_in_solved_flow` bounds them all. The error of the flow follows that of the drag and the
force, which follow the cells, at a rate that does not depend on the grid
(`FluidGrid.exists_sideVelocity_near`). So the flow needs no error of its own in the recursion, and
`Attendance.converges` applies.

The errors of the signals and of the flow are measured in the mean square over the fluid sites, and
that of the cells in the norm of their state.
-/

@[expose] public section

open MeasureTheory Set
open MicroSimulator.Lattice (Direction)

namespace MicroSimulator.Attendance

variable {J κ E F : Type*} [Fintype J] [Fintype κ] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] {K : Set ℝ³} {T : ℝ} {exchange : Exchange J κ K T}
  {flow : ℝ → SmoothFlow K} {signals : κ → SmoothSignal K T fun a t => (flow t).u a}

/-- **The solves of a run**, one in each step. The drag, the force, and the balance of a solve are
off by at most `M` times the error of the cells, and by `d` besides. What the cells see of the flow
is off by at most `M` times their error and that of the velocities. -/
structure IsSolved (cells : Attendance J κ E F K T exchange fun k => (signals k).c)
    (g : FluidGrid ℝ) (o : ℝ³) (drag held : ℕ → g.shape.Face → ℝ)
    (pushes : ℕ → Fin 3 → g.shape.Sites → ℝ) (H V M d Δt : ℝ) (N : ℕ) (U : ℕ → g.shape.Face → ℝ)
    (P : ℕ → g.shape.Sites → ℝ) (φ : ℕ → F) (Z : ℕ → E) : Prop where
  /-- the flow of each step is solved for -/
  solves : ∀ n < N, ‖Z n - cells.z (n * Δt)‖ ≤ cells.r →
    g.IsSolve o (flow ((n + 1 : ℕ) * Δt)) (drag n) (held n) (pushes n) H V d
      (M * ‖Z n - cells.z (n * Δt)‖ + d) (U n) (P n)
  /-- the cells see it -/
  sees : ∀ n < N, ‖Z n - cells.z (n * Δt)‖ ≤ cells.r → ‖φ n - cells.seen (n * Δt)‖ ≤
    M * (‖Z n - cells.z (n * Δt)‖ + g.meanSquare.size (fun i => ∑ a, |g.sideVelocity (U n) i a -
      Difference.sign a * (flow ((n + 1 : ℕ) * Δt)).u a.1 (g.centerOf o i)|)) + d

/-- **A colony, its signals, and its flow converge together**, between events. For every `ε` there
is a `d` such that a run on any grid whose sites tile the region, with a spacing, a step, and errors
of at most `d`, has every signal and the velocities on the sides of the sites within `ε`, in the
mean square, in every step, and the state of its cells within `ε` of that of the model. -/
theorem converges_in_solved_flow [CompleteSpace E]
    (cells : Attendance J κ E F K T exchange fun k => (signals k).c) (compact : IsCompact K)
    (T_nonneg : 0 ≤ T) (continuous : SmoothFlow.IsContinuous flow T)
    (made : ∀ k, ∀ t ∈ Icc 0 T, ∀ y ∈ K, (signals k).made t y = exchange.madeOf k t
      (fun j => exchange.w j t y) (exchange.reading (fun k => (signals k).c) t) ((signals k).c t y))
    {H V R M ε : ℝ} (H_pos : 0 < H) (V_nonneg : 0 ≤ V) (R_nonneg : 0 ≤ R) (M_nonneg : 0 ≤ M)
    (ε_pos : 0 < ε) :
    ∃ d > 0, ∀ {σ : Type*} {g : FluidGrid ℝ} {o : ℝ³} {drag held : ℕ → g.shape.Face → ℝ}
      {pushes : ℕ → Fin 3 → g.shape.Sites → ℝ} {U : ℕ → g.shape.Face → ℝ}
      {P : ℕ → g.shape.Sites → ℝ} {behind : g.FluidSite → Direction → Behind g.FluidSite σ}
      {levels : κ → ℝ → σ → ℝ} {grids : ℕ → κ → TransportGrid g.FluidSite}
      {lams : ℕ → κ → g.FluidSite → ℝ} {tile : g.FluidSite → Set ℝ³}
      {W : ℕ → J → g.FluidSite → ℝ} {Δt : ℝ} {N : ℕ} {c : ℕ → κ → g.FluidSite → ℝ} {φ : ℕ → F}
      {Z : ℕ → E},
      SmoothSignal.IsRun g.meanSquare R signals levels (fun i : g.FluidSite => g.centerOf o i) g.h
        behind grids (fun n => g.sideVelocity (U n)) lams
        (fun n => exchange.madeAt (fun i => volume.real (tile i)) (W n) (n * Δt) (c n)) d Δt N c →
      Exchange.IsTiled K (fun i : g.FluidSite => g.centerOf o i) d tile →
      Exchange.Sums g.meanSquare (fun i => volume.real (tile i)) R →
      cells.IsRun (fun i : g.FluidSite => g.centerOf o i) (fun i => volume.real (tile i)) W d Δt N c
        φ Z →
      cells.IsSolved g o drag held pushes H V M d Δt N U P φ Z →
        (∀ n ≤ N, ‖Z n - cells.z (n * Δt)‖ ≤ ε ∧
          ∀ k, g.meanSquare.size (fun i => c n k i - (signals k).c (n * Δt) (g.centerOf o i)) ≤
            ε) ∧
        ∀ n < N, g.meanSquare.size (fun i => ∑ a, |g.sideVelocity (U n) i a -
          Difference.sign a * (flow ((n + 1 : ℕ) * Δt)).u a.1 (g.centerOf o i)|) ≤ ε := by
  obtain ⟨S, S_nonneg, flows_near⟩ :=
    FluidGrid.exists_sideVelocity_near continuous compact H_pos V_nonneg R_nonneg
  -- how fast the flow, and what the cells see of it, follow the cells
  let M' : ℝ := S * M + M * (1 + S * M)
  have M'_nonneg : 0 ≤ M' := by positivity
  let ε' : ℝ := min (ε / (2 * (1 + S * M))) cells.r
  have r_pos := cells.r_pos
  have ε'_pos : 0 < ε' := by positivity
  have ε'_le : S * M * ε' ≤ ε / 2 := by
    have most := mul_le_mul_of_nonneg_left (min_le_left (ε / (2 * (1 + S * M))) cells.r)
      (by positivity : 0 ≤ 1 + S * M)
    have same : (1 + S * M) * (ε / (2 * (1 + S * M))) = ε / 2 := by field_simp
    have : (1 + S * M) * ε' ≤ ε / 2 := most.trans_eq same
    linarith
  have ε'_le' : ε' ≤ ε := by
    refine (min_le_left _ _).trans (div_le_self ε_pos.le ?_)
    have : 0 ≤ S * M := by positivity
    linarith
  obtain ⟨d₀, d₀_pos, close⟩ := cells.converges compact T_nonneg continuous.u made R_nonneg
    M'_nonneg ε'_pos
  let η : ℝ := min d₀ (ε / 2) / (2 * (1 + M))
  have η_pos : 0 < η := by positivity
  obtain ⟨d₁, d₁_pos, near⟩ := flows_near η η_pos
  let d : ℝ := min (min d₀ d₁) (η / (1 + S))
  have d_pos : 0 < d := by positivity
  have d_le₀ : d ≤ d₀ := (min_le_left _ _).trans (min_le_left _ _)
  have d_le₁ : d ≤ d₁ := (min_le_left _ _).trans (min_le_right _ _)
  have d_le : (1 + S) * d ≤ η :=
    (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)).trans_eq
      (mul_div_cancel₀ _ (by positivity))
  have η_le : 2 * (1 + M) * η = min d₀ (ε / 2) := mul_div_cancel₀ _ (by positivity)
  have η_le₀ : 2 * (1 + M) * η ≤ d₀ := η_le.trans_le (min_le_left _ _)
  have η_le_half : 2 * (1 + M) * η ≤ ε / 2 := η_le.trans_le (min_le_right _ _)
  have Mη_nonneg : 0 ≤ M * η := by positivity
  have Sd_nonneg : 0 ≤ S * d := by positivity
  refine ⟨d, d_pos, fun {σ g o drag held pushes U P behind levels grids lams tile W Δt N c φ Z} run
    tiled sums moved solved => ?_⟩
  have Δt_pos := run.Δt_pos
  have flows (n : ℕ) (n_lt : n < N) (within : ‖Z n - cells.z (n * Δt)‖ ≤ cells.r) :
      g.meanSquare.size (fun i => ∑ a, |g.sideVelocity (U n) i a -
        Difference.sign a * (flow ((n + 1 : ℕ) * Δt)).u a.1 (g.centerOf o i)|) ≤
          S * M * ‖Z n - cells.z (n * Δt)‖ + 2 * η := by
    have mem : ((n + 1 : ℕ) : ℝ) * Δt ∈ Icc 0 T := ⟨by positivity,
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr n_lt) Δt_pos.le).trans run.ends⟩
    have solve := solved.solves n n_lt within
    refine (near _ mem (by positivity) { solve with
      h_le := solve.h_le.trans d_le₁
      layer_le := solve.layer_le.trans d_le₁ } run.one_le).trans ?_
    linarith
  have all := close (run.mono d_le₀)
    { tiled with near := fun i y y_mem => (tiled.near i y y_mem).trans d_le₀ } sums
    { moved with
      begins := moved.begins.trans d_le₀
      weighs := fun n n_lt within j i => (moved.weighs n n_lt within j i).trans d_le₀
      moves := fun n n_lt within => (moved.moves n n_lt within).trans
        (mul_le_mul_of_nonneg_left d_le₀ Δt_pos.le) }
    { sees := fun n n_lt within => by
        refine (solved.sees n n_lt within).trans ?_
        have := mul_le_mul_of_nonneg_left (flows n n_lt within) M_nonneg
        have : 0 ≤ S * M * ‖Z n - cells.z (n * Δt)‖ := by positivity
        simp only [M']
        linarith
      flows := fun n n_lt within => by
        refine (flows n n_lt within).trans ?_
        have : 0 ≤ M * (1 + S * M) * ‖Z n - cells.z (n * Δt)‖ := by positivity
        simp only [M']
        linarith }
  refine ⟨fun n n_le => ⟨(all n n_le).1.trans ε'_le', fun k => ((all n n_le).2 k).trans ε'_le'⟩,
    fun n n_lt => ?_⟩
  have beside := (all n n_lt.le).1
  refine (flows n n_lt (beside.trans (min_le_right _ _))).trans ?_
  have := mul_le_mul_of_nonneg_left beside (by positivity : 0 ≤ S * M)
  linarith

end MicroSimulator.Attendance
