module

public import MicroSimulator.Coupling.Exchange.Convergence /- Exchange.converges -/
public import MicroSimulator.Foundations.OneStep /- Integrates -/

/-!
# A colony and its signals converge together

Cells move, grow, and make species at rates that the places and the contents of all of them decide,
and also what each reads of the signals around it. What a cell releases and takes up changes the
signals where the cell is. So the error of the cells and that of the signals feed each other, and
neither can be bounded before the other.

This module bounds the two together, `Attendance.converges`. The state of the cells is a point `z`
of a space `E`, which changes at the rate `f(t, z, ρ)` for what the cells read, `ρ`. Between events
that is one space, and the rate has no jump as long as the forces of contact have none. In a step a
run advances the cells at the rate that its own signals and its own places give, up to an error, and
then solves for the signals with what its cells make of the signals before the step.

The flow is given. The velocities on the sides of the sites have to approach those of the flow at
every side.
-/

@[expose] public section

open MeasureTheory Set
open MicroSimulator.Lattice (Direction)

namespace MicroSimulator

/-- **Cells that attend to signals**: the course `z` of the state of the cells `j`, the weight of a
cell by that state, and the rate `f` at which it changes by what the cells read. Within the distance
`r` of the course, the rate and the weights follow the state. -/
structure Attendance (J κ E : Type*) [Fintype J] [Fintype κ] [NormedAddCommGroup E]
    [NormedSpace ℝ E] (K : Set ℝ³) (T : ℝ) (exchange : Exchange J κ K T)
    (c : κ → ℝ → ℝ³ → ℝ) where
  /-- the course of the state -/
  z : ℝ → E
  /-- the weight of a cell at a place -/
  weight : J → E → ℝ³ → ℝ
  /-- the rate of the state -/
  f : ℝ → E → (J → κ → ℝ) → E
  /-- how far around the course the rate and the weights follow the state -/
  r : ℝ
  /-- how fast the rate follows the state and what the cells read -/
  L : ℝ
  /-- how fast the weights follow the state -/
  Λ : ℝ
  /-- they do so within some distance -/
  r_pos : 0 < r
  /-- the rate follows at some speed -/
  L_nonneg : 0 ≤ L
  /-- so do the weights -/
  Λ_nonneg : 0 ≤ Λ
  /-- the weights of the exchange are those of the cells on their course -/
  w_eq : ∀ j t y, exchange.w j t y = weight j (z t) y
  /-- the state changes at the rate -/
  law : Integrates T z fun t => f t (z t) (exchange.reading c t)
  /-- the rate has no jump along the course -/
  continuous : ContinuousOn (fun t => f t (z t) (exchange.reading c t)) (Icc 0 T)
  /-- the rate follows the state and what the cells read -/
  follows : ∀ t ∈ Icc 0 T, ∀ y ρ B e, B ≤ r → ‖y - z t‖ ≤ B →
    (∀ j k, |ρ j k - exchange.reading c t j k| ≤ e) →
      ‖f t y ρ - f t (z t) (exchange.reading c t)‖ ≤ L * (B + e)
  /-- the weights follow the state -/
  weighs : ∀ t ∈ Icc 0 T, ∀ y, ‖y - z t‖ ≤ r → ∀ j, ∀ p ∈ K,
    |weight j y p - weight j (z t) p| ≤ Λ * ‖y - z t‖

namespace Attendance

variable {J κ E ι σ : Type*} [Fintype J] [Fintype κ] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {K : Set ℝ³} {T : ℝ} {u : Fin 3 → ℝ → ℝ³ → ℝ} {exchange : Exchange J κ K T}
  {signals : κ → SmoothSignal K T u}

/-- **A run of the cells** `Z` over `N` steps of length `Δt`, with errors of at most `d`, for the
volumes `V` around the sites, the weights `W` that the run gives its cells, and its concentrations
`c`. -/
structure IsRun [Fintype ι] (cells : Attendance J κ E K T exchange fun k => (signals k).c)
    (x : ι → ℝ³) (V : ι → ℝ) (W : ℕ → J → ι → ℝ) (d Δt : ℝ) (N : ℕ) (c : ℕ → κ → ι → ℝ)
    (Z : ℕ → E) : Prop where
  /-- it starts near the cells of the model -/
  begins : ‖Z 0 - cells.z 0‖ ≤ d
  /-- the sites are in the region -/
  inside : ∀ i, x i ∈ K
  /-- the weights are those of the cells -/
  weighs : ∀ n < N, ‖Z n - cells.z (n * Δt)‖ ≤ cells.r →
    ∀ j i, |W n j i - cells.weight j (Z n) (x i)| ≤ d
  /-- a step advances the cells at the rate by its own signals -/
  moves : ∀ n < N, ‖Z n - cells.z (n * Δt)‖ ≤ cells.r →
    ‖Z (n + 1) - Z n - Δt • cells.f (n * Δt) (Z n) (Exchange.readingAt V (W n) (c n))‖ ≤ Δt * d

/-- **A colony and its signals converge together**, between events and in a given flow. For every
`ε` there is a `d` such that a run on any grid whose sites tile the region, with a spacing, a step,
and errors of at most `d`, has every signal within `ε` at every site after every step, and the state
of its cells within `ε` of that of the model. -/
theorem converges [CompleteSpace E]
    (cells : Attendance J κ E K T exchange fun k => (signals k).c) (compact : IsCompact K)
    (T_nonneg : 0 ≤ T)
    (continuous_u : ∀ axis, ContinuousOn (fun p : ℝ × ℝ³ => u axis p.1 p.2) (Icc 0 T ×ˢ K))
    (made : ∀ k, ∀ t ∈ Icc 0 T, ∀ y ∈ K, (signals k).made t y = exchange.madeOf k t
      (fun j => exchange.w j t y) (exchange.reading (fun k => (signals k).c) t) ((signals k).c t y))
    {ε : ℝ} (ε_pos : 0 < ε) :
    ∃ d > 0, ∀ {ι σ : Type*} [Fintype ι] {x : ι → ℝ³} {h : Fin 3 → ℝ}
      {behind : ι → Direction → Behind ι σ} {levels : κ → ℝ → σ → ℝ}
      {grids : ℕ → κ → TransportGrid ι} {ws : ℕ → ι → Direction → ℝ} {lams : ℕ → κ → ι → ℝ}
      {tile : ι → Set ℝ³} {W : ℕ → J → ι → ℝ} {Δt : ℝ} {N : ℕ} {c : ℕ → κ → ι → ℝ} {Z : ℕ → E},
      SmoothSignal.IsRun signals levels x h behind grids ws lams
        (fun n => exchange.madeAt (fun i => volume.real (tile i)) (W n) (n * Δt) (c n)) d Δt N c →
      Exchange.IsTiled K x d tile →
      cells.IsRun x (fun i => volume.real (tile i)) W d Δt N c Z →
        ∀ n ≤ N, ‖Z n - cells.z (n * Δt)‖ ≤ ε ∧
          ∀ k i, |c n k i - (signals k).c (n * Δt) (x i)| ≤ ε := by
  obtain ⟨d₀, d₀_pos, close⟩ := exchange.converges signals compact T_nonneg continuous_u made
    cells.r_pos cells.L_nonneg cells.Λ_nonneg ε_pos
  obtain ⟨δ, δ_pos, steady⟩ := Metric.uniformContinuousOn_iff_le.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous cells.continuous) (d₀ / 2) (half_pos d₀_pos)
  refine ⟨min (d₀ / 2) δ, by positivity,
    fun {ι σ _ x h behind levels grids ws lams tile W Δt N c Z} run tiled moved => ?_⟩
  set d := min (d₀ / 2) δ
  have d_le_half : d ≤ d₀ / 2 := min_le_left _ _
  have d_le : d ≤ d₀ := by linarith
  have Δt_pos := run.Δt_pos
  have time_mem {n : ℕ} (n_le : n ≤ N) : (n : ℝ) * Δt ∈ Icc 0 T :=
    ⟨by positivity, (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr n_le) Δt_pos.le).trans run.ends⟩
  refine close (a := fun n => ‖Z n - cells.z (n * Δt)‖) (run.mono d_le)
    { tiled with near := fun i y y_mem => (tiled.near i y y_mem).trans d_le }
    { nonneg := fun n => norm_nonneg _
      begins := by simpa using moved.begins.trans d_le
      follows := fun n n_lt B B_le beside e reads => ?_
      weighs := fun n n_lt B B_le beside j i => ?_ }
  · have mem := time_mem n_lt.le
    have mem' := time_mem n_lt
    have later : ((n + 1 : ℕ) : ℝ) * Δt = n * Δt + Δt := by
      push_cast
      ring
    have advanced := moved.moves n n_lt (beside.trans B_le)
    have rate := cells.follows _ mem _ _ B e B_le beside reads
    -- what the cells of the model do over the step
    have course := cells.law.norm_sub_sub_le mem mem' (by linarith) fun s s_mem => by
      have near := steady s ⟨mem.1.trans s_mem.1, s_mem.2.trans mem'.2⟩ _ mem (by
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr s_mem.1)]
        have := run.Δt_le.trans (min_le_right _ _)
        linarith [s_mem.2])
      rwa [dist_eq_norm] at near
    rw [later, add_sub_cancel_left, ← later] at course
    set F := cells.f (n * Δt) (Z n) (Exchange.readingAt (fun i => volume.real (tile i)) (W n) (c n))
    set F₀ := cells.f (n * Δt) (cells.z (n * Δt))
      (exchange.reading (fun k => (signals k).c) (n * Δt))
    have split : Z (n + 1) - cells.z ((n + 1 : ℕ) * Δt) =
        (Z n - cells.z (n * Δt)) + Δt • (F - F₀) + (Z (n + 1) - Z n - Δt • F) -
          (cells.z ((n + 1 : ℕ) * Δt) - cells.z (n * Δt) - Δt • F₀) := by
      module
    have followed := (norm_smul Δt _).trans_le (mul_le_mul_of_nonneg_left rate (norm_nonneg Δt))
    rw [Real.norm_of_nonneg Δt_pos.le] at followed
    rw [split]
    refine (norm_sub_le _ _).trans ((add_le_add (norm_add_le_of_le
      (norm_add_le_of_le beside followed) advanced) course).trans ?_)
    have : Δt * d + d₀ / 2 * Δt ≤ Δt * d₀ := by nlinarith
    linarith
  · have mem := time_mem n_lt.le
    have within := beside.trans B_le
    have near := moved.weighs n n_lt within j i
    have followed := cells.weighs _ mem _ within j _ (moved.inside i)
    have bounded := mul_le_mul_of_nonneg_left beside cells.Λ_nonneg
    rw [cells.w_eq]
    exact (abs_sub_le _ _ _).trans (by linarith)

end Attendance

end MicroSimulator
