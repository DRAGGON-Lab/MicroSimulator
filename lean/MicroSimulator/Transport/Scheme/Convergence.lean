module

public import MicroSimulator.Foundations.Compact /- exists_forall_abs_sub_le -/
public import MicroSimulator.Transport.Scheme.Laid /- IsLaid -/
public import Mathlib.Topology.MetricSpace.ProperSpace.Real /- closed intervals are compact -/

/-!
# The scheme converges to a smooth signal

A run of the transport scheme approaches the solution of the transport equation as the grid and the
step are refined, where that solution is smooth up to the walls and the ports.

A `SmoothSignal` is such a solution on a region `K`, which holds its walls and ports: a
concentration `c` whose rate of change, slopes, and second derivatives along the axes are continuous
in space and time, with

  `∂c/∂t = D Σ_a ∂²c/∂x_a² - Σ_a u_a ∂c/∂x_a - λ c + m`,

where `m` is what cells make of it. The derivatives at the edge of `K` are those from within.

A grid is laid over `K` so that every wall of `K` lies halfway between a site in the fluid and the
next site, and every port a whole spacing from the last site, `SmoothSignal.Fits`. At a wall the
slope of `c` across it is zero, and at a port `c` stands at the level of the port.

At each site the scheme then fails to hold for `c` by no more than
`SmoothSignal.abs_defect_le` says. The bound is a sum of what `c` and its derivatives change over a
spacing or a step, the error `η` of the velocities on the sides, the volume `θ` that the flow
creates in a site, and the error in what is lost. With the stability of `Stability`, the
error of a whole run is at most a constant times that bound, `SmoothSignal.size_sub_le`, and so it
goes to zero with the spacing, the step, and the other errors: `SmoothSignal.converges`. The
constant does not depend on the grid.

The velocities, the solve of each step, and what cells make are allowed errors, since a run takes
them from other computations. They are measured by a `SiteNorm`, either at every site or in the mean
square. The theorem holds for any number of signals that cells turn into each
other, as long as what they make follows a change of the signals at a bounded rate `L`. The cells
themselves may be a companion of the signals, `IsMade`, whose error the theorem bounds as well.

The hypothesis that `c` is smooth up to the walls is a real one. At an edge where two walls meet at
an angle greater than a half turn inside the fluid, and where a port meets a wall, a solution has in
general no continuous second derivatives, and this theorem says nothing there.
-/

@[expose] public section

open Set
open MicroSimulator.Lattice (Direction)

namespace MicroSimulator

/-- **A signal that is smooth up to the edge** of the region `K`, over the times from zero to `T`,
in the flow `u`. -/
structure SmoothSignal (K : Set ℝ³) (T : ℝ) (u : Fin 3 → ℝ → ℝ³ → ℝ) where
  /-- `D`, the diffusivity -/
  D : ℝ
  /-- `c`, the concentration -/
  c : ℝ → ℝ³ → ℝ
  /-- its rate of change -/
  rate : ℝ → ℝ³ → ℝ
  /-- its slope along each axis -/
  slope : Fin 3 → ℝ → ℝ³ → ℝ
  /-- its second derivative along each axis -/
  curve : Fin 3 → ℝ → ℝ³ → ℝ
  /-- `λ`, the loss rate -/
  loss : ℝ → ℝ³ → ℝ
  /-- `m`, what cells make -/
  made : ℝ → ℝ³ → ℝ
  /-- the signal spreads and never gathers -/
  D_nonneg : 0 ≤ D
  /-- the concentration changes at its rate -/
  hasDeriv_time : ∀ x ∈ K, ∀ t ∈ Icc 0 T,
    HasDerivWithinAt (fun τ => c τ x) (rate t x) (Icc 0 T) t
  /-- its slope is its derivative along the axis, within the region -/
  hasDeriv_slope : ∀ axis, ∀ t ∈ Icc 0 T, HasSlopeOn K axis (c t) (slope axis t)
  /-- so is the second derivative that of the slope -/
  hasDeriv_curve : ∀ axis, ∀ t ∈ Icc 0 T, HasSlopeOn K axis (slope axis t) (curve axis t)
  /-- the concentration is continuous -/
  continuous_c : ContinuousOn (fun p : ℝ × ℝ³ => c p.1 p.2) (Icc 0 T ×ˢ K)
  /-- the rate is continuous -/
  continuous_rate : ContinuousOn (fun p : ℝ × ℝ³ => rate p.1 p.2) (Icc 0 T ×ˢ K)
  /-- the slopes are continuous -/
  continuous_slope : ∀ axis, ContinuousOn (fun p : ℝ × ℝ³ => slope axis p.1 p.2) (Icc 0 T ×ˢ K)
  /-- the second derivatives are continuous -/
  continuous_curve : ∀ axis, ContinuousOn (fun p : ℝ × ℝ³ => curve axis p.1 p.2) (Icc 0 T ×ˢ K)
  /-- the transport equation -/
  equation : ∀ t ∈ Icc 0 T, ∀ x ∈ K,
    rate t x = D * ∑ axis, curve axis t x - ∑ axis, u axis t x * slope axis t x -
      loss t x * c t x + made t x

namespace SmoothSignal

variable {ι σ : Type*} [Fintype ι] {K : Set ℝ³} {T : ℝ} {u : Fin 3 → ℝ → ℝ³ → ℝ}
  (signal : SmoothSignal K T u)

/-- **A signal fits a grid** whose sites are at the places `x`: every side leads through the region
to what lies behind it, and the signal meets the conditions at walls and ports there. -/
structure Fits (x : ι → ℝ³) (h : Fin 3 → ℝ) (behind : ι → Direction → Behind ι σ)
    (level : ℝ → σ → ℝ) : Prop where
  /-- a site is in the region -/
  mem : ∀ i, x i ∈ K
  /-- a neighbor is a spacing away, across the region -/
  site : ∀ i d j, behind i d = .site j →
    x j = along (x i) d (h d.1) ∧ ∀ s ∈ Icc 0 (h d.1), along (x i) d s ∈ K
  /-- a port is a spacing away, and the signal stands at its level there -/
  port : ∀ i d p, behind i d = .port p →
    (∀ t ∈ Icc 0 T, signal.c t (along (x i) d (h d.1)) = level t p) ∧
      ∀ s ∈ Icc 0 (h d.1), along (x i) d s ∈ K
  /-- a wall is half a spacing away, and the signal has no slope across it -/
  wall : ∀ i d, behind i d = .wall →
    (∀ t ∈ Icc 0 T, signal.slope d.1 t (along (x i) d (h d.1 / 2)) = 0) ∧
      ∀ s ∈ Icc 0 (h d.1 / 2), along (x i) d s ∈ K

/-- **How little a signal changes** over a spacing or a step, and how large it is. -/
structure Steady (t t' H ω A₀ A₁ A₂ : ℝ) : Prop where
  /-- its rate over the step -/
  rate : ∀ r ∈ Icc t t', ∀ x ∈ K, |signal.rate r x - signal.rate t' x| ≤ ω
  /-- its second derivatives over a spacing -/
  curve : ∀ axis, ∀ x ∈ K, ∀ y ∈ K, dist y x ≤ H →
    |signal.curve axis t' y - signal.curve axis t' x| ≤ ω
  /-- the signal -/
  c_le : ∀ x ∈ K, |signal.c t' x| ≤ A₀
  /-- its slopes -/
  slope_le : ∀ axis, ∀ x ∈ K, |signal.slope axis t' x| ≤ A₁
  /-- its second derivatives -/
  curve_le : ∀ axis, ∀ x ∈ K, |signal.curve axis t' x| ≤ A₂

omit [Fintype ι]

variable {signal} {x : ι → ℝ³} {h : Fin 3 → ℝ} {behind : ι → Direction → Behind ι σ}
  {level : ℝ → σ → ℝ} {t t' H ω A₀ A₁ A₂ W η θ ε : ℝ}

/-- **What enters through a side**, against what the derivatives of the signal at the site say. -/
private theorem abs_side_sub_le (fits : signal.Fits x h behind level)
    (steady : signal.Steady t t' H ω A₀ A₁ A₂) (t'_mem : t' ∈ Icc 0 T) (h_pos : ∀ axis, 0 < h axis)
    (h_le : ∀ axis, h axis ≤ H) {w : ι → Direction → ℝ}
    (still : ∀ i d, behind i d = .wall → w i d = 0) (i : ι) (w_le : ∀ d, |w i d| ≤ W)
    (w_near : ∀ d, |w i d - Difference.sign d * u d.1 t' (x i)| ≤ η) (d : Direction) :
    |sideRate signal.D (h d.1) (w i d) (signal.c t' (x i))
        ((behind i d).value (fun j => signal.c t' (x j)) (level t') (signal.c t' (x i))) +
      w i d / h d.1 * signal.c t' (x i) -
      (signal.D * (Difference.sign d * signal.slope d.1 t' (x i) / h d.1 +
          signal.curve d.1 t' (x i) / 2) +
        max (-(Difference.sign d * u d.1 t' (x i))) 0 *
          (Difference.sign d * signal.slope d.1 t' (x i)))| ≤
      signal.D * ω + (η * A₁ + W * (A₂ * H)) := by
  have x_mem := fits.mem i
  have spacing := h_pos d.1
  have sign_sq : Difference.sign d * Difference.sign d = 1 := by
    rcases d with ⟨axis, up | up⟩ <;> simp [Difference.sign]
  have sign_abs : |Difference.sign d| = 1 := by
    rcases d with ⟨axis, up | up⟩ <;> simp [Difference.sign]
  have A₁_nonneg : 0 ≤ A₁ := (abs_nonneg _).trans (steady.slope_le d.1 _ x_mem)
  have A₂_nonneg : 0 ≤ A₂ := (abs_nonneg _).trans (steady.curve_le d.1 _ x_mem)
  have η_nonneg : 0 ≤ η := (abs_nonneg _).trans (w_near d)
  have W_nonneg : 0 ≤ W := (abs_nonneg _).trans (w_le d)
  -- the signal along the line out of the site, with its derivatives
  let g (s : ℝ) : ℝ := signal.c t' (along (x i) d s)
  let g₁ (s : ℝ) : ℝ := Difference.sign d * signal.slope d.1 t' (along (x i) d s)
  let g₂ (s : ℝ) : ℝ := signal.curve d.1 t' (along (x i) d s)
  have g_zero : g 0 = signal.c t' (x i) := by simp only [g, along_zero]
  have g₁_zero : g₁ 0 = Difference.sign d * signal.slope d.1 t' (x i) := by
    simp only [g₁, along_zero]
  have g₂_zero : g₂ 0 = signal.curve d.1 t' (x i) := by simp only [g₂, along_zero]
  have first {l : ℝ} (inside : ∀ s ∈ Icc 0 l, along (x i) d s ∈ K) (s : ℝ) (s_mem : s ∈ Icc 0 l) :
      HasDerivWithinAt g (g₁ s) (Icc 0 l) s :=
    (signal.hasDeriv_slope d.1 t' t'_mem).hasDerivWithinAt inside s s_mem
  have second {l : ℝ} (inside : ∀ s ∈ Icc 0 l, along (x i) d s ∈ K) (s : ℝ)
      (s_mem : s ∈ Icc 0 l) : HasDerivWithinAt g₁ (g₂ s) (Icc 0 l) s := by
    have := ((signal.hasDeriv_curve d.1 t' t'_mem).hasDerivWithinAt inside s
      s_mem).const_mul (Difference.sign d)
    rwa [← mul_assoc, sign_sq, one_mul] at this
  have flat {l : ℝ} (l_le : l ≤ H) (inside : ∀ s ∈ Icc 0 l, along (x i) d s ∈ K) (s : ℝ)
      (s_mem : s ∈ Icc 0 l) : |g₂ s - g₂ 0| ≤ ω := by
    rw [g₂_zero]
    refine steady.curve d.1 _ x_mem _ (inside s s_mem) ?_
    rw [dist_along, abs_of_nonneg s_mem.1]
    exact s_mem.2.trans l_le
  have slope_le : |g₁ 0| ≤ A₁ := by
    rw [g₁_zero, abs_mul, sign_abs, one_mul]
    exact steady.slope_le d.1 _ x_mem
  rw [← g_zero, ← g₁_zero, ← g₂_zero]
  -- a side with a concentration behind it
  have opened (inside : ∀ s ∈ Icc 0 (h d.1), along (x i) d s ∈ K) :
      |sideRate signal.D (h d.1) (w i d) (g 0) (g (h d.1)) + w i d / h d.1 * g 0 -
        (signal.D * (g₁ 0 / h d.1 + g₂ 0 / 2) +
          max (-(Difference.sign d * u d.1 t' (x i))) 0 * g₁ 0)| ≤
        signal.D * ω + (η * A₁ + W * (A₂ * H)) := by
    have diffused := Difference.abs_diffusion_sub_le spacing (first inside) (second inside)
      (flat (h_le d.1) inside)
    have carried := Consistency.abs_inflow_sub_le spacing (w := w i d)
      (U := Difference.sign d * u d.1 t' (x i)) (first inside) (second inside) slope_le
      fun s s_mem => steady.curve_le d.1 _ (inside s s_mem)
    have parts : max (w i d) 0 = w i d + max (-w i d) 0 := by
      rcases le_total (w i d) 0 with negative | positive
      · rw [max_eq_right negative, max_eq_left (neg_nonneg.mpr negative)]
        ring
      · rw [max_eq_left positive, max_eq_right (neg_nonpos.mpr positive)]
        ring
    have split : sideRate signal.D (h d.1) (w i d) (g 0) (g (h d.1)) + w i d / h d.1 * g 0 -
        (signal.D * (g₁ 0 / h d.1 + g₂ 0 / 2) +
          max (-(Difference.sign d * u d.1 t' (x i))) 0 * g₁ 0) =
        signal.D * ((g (h d.1) - g 0) / h d.1 ^ 2 - (g₁ 0 / h d.1 + g₂ 0 / 2)) +
          (max (-w i d) 0 * ((g (h d.1) - g 0) / h d.1) -
            max (-(Difference.sign d * u d.1 t' (x i))) 0 * g₁ 0) := by
      rw [sideRate, parts]
      ring
    rw [split]
    refine (abs_add_le _ _).trans (add_le_add ?_ (carried.trans (add_le_add ?_ ?_)))
    · rw [abs_mul, abs_of_nonneg signal.D_nonneg]
      exact mul_le_mul_of_nonneg_left diffused signal.D_nonneg
    · exact mul_le_mul_of_nonneg_right (w_near d) A₁_nonneg
    · exact mul_le_mul (w_le d) (mul_le_mul_of_nonneg_left (h_le d.1) A₂_nonneg)
        (by positivity) W_nonneg
  rcases here : behind i d with j | p | _
  · obtain ⟨place, inside⟩ := fits.site i d j here
    have value : (Behind.site j : Behind ι σ).value (fun j => signal.c t' (x j)) (level t')
        (g 0) = g (h d.1) := by simp only [Behind.value, place, g]
    rw [value]
    exact opened inside
  · obtain ⟨held, inside⟩ := fits.port i d p here
    have value : (Behind.port p : Behind ι σ).value (fun j => signal.c t' (x j)) (level t')
        (g 0) = g (h d.1) := (held t' t'_mem).symm
    rw [value]
    exact opened inside
  · obtain ⟨closed, inside⟩ := fits.wall i d here
    have diffused := Difference.abs_wall_sub_le spacing (second inside)
      (flat ((half_le_self spacing.le).trans (h_le d.1)) inside) (by
        simp only [g₁, closed t' t'_mem, mul_zero])
    have near := w_near d
    rw [still i d here, zero_sub, abs_neg] at near
    have split : sideRate signal.D (h d.1) (w i d) (g 0)
        ((Behind.wall : Behind ι σ).value (fun j => signal.c t' (x j)) (level t') (g 0)) +
          w i d / h d.1 * g 0 - (signal.D * (g₁ 0 / h d.1 + g₂ 0 / 2) +
            max (-(Difference.sign d * u d.1 t' (x i))) 0 * g₁ 0) =
        signal.D * (0 - (g₁ 0 / h d.1 + g₂ 0 / 2)) -
          max (-(Difference.sign d * u d.1 t' (x i))) 0 * g₁ 0 := by
      simp only [Behind.value, sideRate, still i d here]
      ring_nf
    rw [split]
    refine (abs_sub _ _).trans (add_le_add ?_ (le_add_of_le_of_nonneg ?_ (by
      have := (h_pos d.1).le.trans (h_le d.1)
      positivity)))
    · rw [abs_mul, abs_of_nonneg signal.D_nonneg]
      exact mul_le_mul_of_nonneg_left diffused signal.D_nonneg
    · rw [abs_mul]
      refine mul_le_mul (le_trans ?_ near) slope_le (abs_nonneg _) η_nonneg
      rw [abs_of_nonneg (le_max_right _ _)]
      exact max_le (neg_le_abs _) (abs_nonneg _)

variable [Fintype ι] {grid : TransportGrid ι} {w : ι → Direction → ℝ} {lam : ι → ℝ}

/-- **The defect of the scheme** at a smooth signal, over a step from `t` to `t'`: by how much its
value at a site fails to satisfy the equation of the step, per unit of time. -/
theorem abs_defect_le (laid : IsLaid grid behind (fun _ _ => signal.D) h w lam)
    (fits : signal.Fits x h behind level) (steady : signal.Steady t t' H ω A₀ A₁ A₂)
    (t_lt : t < t') (t_mem : t ∈ Icc 0 T) (t'_mem : t' ∈ Icc 0 T) (h_le : ∀ axis, h axis ≤ H)
    (i : ι) (w_le : ∀ d, |w i d| ≤ W)
    (w_near : ∀ d, |w i d - Difference.sign d * u d.1 t' (x i)| ≤ η)
    (conserves : |∑ d, w i d / h d.1| ≤ θ) (lam_near : |lam i - signal.loss t' (x i)| ≤ ε) :
    |(signal.c t' (x i) - signal.c t (x i)) / (t' - t) -
        grid.rate (fun j => signal.c t' (x j))
          (fun j => signal.made t' (x j) +
            ∑ d, sideFeed (fun _ => signal.D) h (w j) (level t') (behind j) d) i| ≤
      ω + 6 * (signal.D * ω + (η * A₁ + W * (A₂ * H))) + (θ + ε) * A₀ := by
  have x_mem := fits.mem i
  have step_pos : 0 < t' - t := sub_pos.mpr t_lt
  -- the difference quotient in time
  have during : Icc t t' ⊆ Icc 0 T := Icc_subset_Icc t_mem.1 t'_mem.2
  have quotient : |(signal.c t' (x i) - signal.c t (x i)) / (t' - t) - signal.rate t' (x i)| ≤
      ω := by
    have line (r : ℝ) (r_mem : r ∈ Icc t t') :
        HasDerivWithinAt (fun r => signal.c r (x i) - signal.rate t' (x i) * r)
          (signal.rate r (x i) - signal.rate t' (x i)) (Icc t t') r :=
      Difference.hasDerivWithinAt_sub_line _
        ((signal.hasDeriv_time _ x_mem r (during r_mem)).mono during)
    have bound := (convex_Icc t t').norm_image_sub_le_of_norm_hasDerivWithin_le line
      (fun r r_mem => steady.rate r r_mem _ x_mem) (left_mem_Icc.mpr t_lt.le)
      (right_mem_Icc.mpr t_lt.le)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos step_pos] at bound
    have same : (signal.c t' (x i) - signal.c t (x i)) / (t' - t) - signal.rate t' (x i) =
        (signal.c t' (x i) - signal.rate t' (x i) * t' -
          (signal.c t (x i) - signal.rate t' (x i) * t)) / (t' - t) := by
      field_simp
      ring
    rwa [same, abs_div, abs_of_pos step_pos, div_le_iff₀ step_pos]
  -- the six sides together
  have sides := (Finset.abs_sum_le_sum_abs _ Finset.univ).trans (Finset.sum_le_sum
    fun d (_ : d ∈ (Finset.univ : Finset Direction)) =>
      abs_side_sub_le fits steady t'_mem laid.h_pos h_le laid.still i w_le w_near d)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at sides
  have six : ((Fintype.card Direction : ℕ) : ℝ) = 6 := by
    simp [Direction, Fintype.card_prod]
  rw [six] at sides
  have cancelled : ∑ d : Direction, (signal.D * (Difference.sign d *
      signal.slope d.1 t' (x i) / h d.1 + signal.curve d.1 t' (x i) / 2) +
        max (-(Difference.sign d * u d.1 t' (x i))) 0 *
          (Difference.sign d * signal.slope d.1 t' (x i))) =
      signal.D * ∑ axis, signal.curve axis t' (x i) -
        ∑ axis, u axis t' (x i) * signal.slope axis t' (x i) := by
    rw [Finset.sum_add_distrib, Consistency.sum_inflow_mul_slope (fun axis => u axis t' (x i))
      fun axis => signal.slope axis t' (x i), ← Finset.mul_sum, Finset.sum_add_distrib,
      Finset.sum_congr rfl fun d _ => mul_div_assoc (Difference.sign d) _ _,
      Difference.sum_sign_mul fun axis => signal.slope axis t' (x i) / h axis, zero_add,
      Fintype.sum_prod_type, ← sub_eq_add_neg]
    congr 2
    refine Finset.sum_congr rfl fun axis _ => ?_
    simp only [Fintype.sum_bool]
    ring
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, cancelled, ← Finset.sum_mul] at sides
  have A₀_nonneg : 0 ≤ A₀ := (abs_nonneg _).trans (steady.c_le _ x_mem)
  have emptied := mul_le_mul conserves (steady.c_le _ x_mem) (abs_nonneg _)
    ((abs_nonneg _).trans conserves)
  have lost := mul_le_mul lam_near (steady.c_le _ x_mem) (abs_nonneg _)
    ((abs_nonneg _).trans lam_near)
  rw [← abs_mul] at emptied lost
  have law := signal.equation t' t'_mem _ x_mem
  rw [laid.rate_eq]
  simp only [abs_le] at quotient sides emptied lost ⊢
  constructor <;> nlinarith [quotient.1, quotient.2, sides.1, sides.2, emptied.1, emptied.2,
    lost.1, lost.2]

/-! ### A run -/

/-- **The conditions on a run** of `N` steps of length `Δt` on a grid with sites at `x`, for signals
`k`, each with its levels in the ports: `d` bounds the spacing, the step, and every error that the
run takes from elsewhere, by the norm that measures them, and `R` the size of the region in that
norm. In step `n`, cells make `m n` of the signals. -/
structure IsRun {κ : Type*} (norm : SiteNorm ι) (R : ℝ)
    (signals : κ → SmoothSignal K T u) (level : κ → ℝ → σ → ℝ)
    (x : ι → ℝ³) (h : Fin 3 → ℝ) (behind : ι → Direction → Behind ι σ)
    (grid : ℕ → κ → TransportGrid ι) (w : ℕ → ι → Direction → ℝ) (lam : ℕ → κ → ι → ℝ)
    (m : ℕ → κ → ι → ℝ) (d Δt : ℝ) (N : ℕ) (c : ℕ → κ → ι → ℝ) : Prop where
  /-- time passes -/
  Δt_pos : 0 < Δt
  /-- the step is short -/
  Δt_le : Δt ≤ d
  /-- the run ends in the time of the signals -/
  ends : N * Δt ≤ T
  /-- the grid is laid over the region -/
  laid : ∀ n k, IsLaid (grid n k) behind (fun _ _ => (signals k).D) h (w n) (lam n k)
  /-- it is fine -/
  h_le : ∀ axis, h axis ≤ d
  /-- the signals meet its walls and ports -/
  fits : ∀ k, (signals k).Fits x h behind (level k)
  /-- the region has a size -/
  one_le : norm.size 1 ≤ R
  /-- as much flows into a site as out of it -/
  conserves : ∀ n < N, ∀ i, |∑ e, w n i e / h e.1| ≤ d
  /-- a loss removes -/
  lam_nonneg : ∀ n k i, 0 ≤ lam n k i
  /-- as much is lost as the signals lose -/
  loses : ∀ n < N, ∀ k,
    norm.size (fun i => lam n k i - (signals k).loss ((n + 1 : ℕ) * Δt) (x i)) ≤ d
  /-- the concentrations solve the equations of each step but for a small residual -/
  steps : ∀ n < N, ∀ k, norm.size (fun i => (c (n + 1) k i - c n k i) / Δt -
    (grid n k).rate (c (n + 1) k) (fun j => m n k j +
      ∑ e, sideFeed (fun _ => (signals k).D) h (w n j) (level k ((n + 1 : ℕ) * Δt))
        (behind j) e) i) ≤ d
  /-- the run starts at the signals -/
  starts : ∀ k, norm.size (fun i => c 0 k i - (signals k).c 0 (x i)) ≤ d

/-- A run that is within `d` is within more. -/
theorem IsRun.mono {κ : Type*} {norm : SiteNorm ι} {R : ℝ}
    {signals : κ → SmoothSignal K T u} {level : κ → ℝ → σ → ℝ}
    {x : ι → ℝ³} {h : Fin 3 → ℝ} {behind : ι → Direction → Behind ι σ}
    {grid : ℕ → κ → TransportGrid ι} {w : ℕ → ι → Direction → ℝ} {lam : ℕ → κ → ι → ℝ}
    {m : ℕ → κ → ι → ℝ} {d d' Δt : ℝ} {N : ℕ} {c : ℕ → κ → ι → ℝ}
    (run : IsRun norm R signals level x h behind grid w lam m d Δt N c) (d_le : d ≤ d') :
    IsRun norm R signals level x h behind grid w lam m d' Δt N c :=
  { run with
    Δt_le := run.Δt_le.trans d_le
    h_le := fun axis => (run.h_le axis).trans d_le
    conserves := fun n n_lt i => (run.conserves n n_lt i).trans d_le
    loses := fun n n_lt k => (run.loses n n_lt k).trans d_le
    steps := fun n n_lt k => (run.steps n n_lt k).trans d_le
    starts := fun k => (run.starts k).trans d_le }

/-- **What a run makes of the signals** is near what cells make, and so is a companion of the
signals near its own course, such as the places of the cells, with the error `a`. As long as the
errors before a step are at most `B`, which is at most `r`, the run makes what cells make of the
signals but for `L B + d`, and the error of the companion grows by at most as much per unit of
time. The velocities on the sides may follow the companion too, as they do where cells hold back
the flow. -/
structure IsMade {κ : Type*} (norm : SiteNorm ι) (signals : κ → SmoothSignal K T u) (x : ι → ℝ³)
    (w : ℕ → ι → Direction → ℝ) (m : ℕ → κ → ι → ℝ) (a : ℕ → ℝ) (r L d Δt : ℝ) (N : ℕ)
    (c : ℕ → κ → ι → ℝ) : Prop where
  /-- an error is not negative -/
  nonneg : ∀ n, 0 ≤ a n
  /-- the companion starts near its course -/
  begins : a 0 ≤ d
  /-- it goes on near it -/
  follows : ∀ n < N, ∀ B ≤ r, a n ≤ B →
    (∀ k, norm.size (fun i => c n k i - (signals k).c (n * Δt) (x i)) ≤ B) →
      a (n + 1) ≤ B + Δt * (L * B + d)
  /-- the velocities on the sides are near those of the flow -/
  flows : ∀ n < N, ∀ B ≤ r, a n ≤ B → norm.size (fun i =>
    ∑ e, |w n i e - Difference.sign e * u e.1 ((n + 1 : ℕ) * Δt) (x i)|) ≤ L * B + d
  /-- as much is made of the signals before the step as cells make of them after it -/
  makes : ∀ n < N, ∀ B ≤ r, a n ≤ B →
    (∀ k, norm.size (fun i => c n k i - (signals k).c (n * Δt) (x i)) ≤ B) →
      ∀ k, norm.size (fun i => m n k i - (signals k).made ((n + 1 : ℕ) * Δt) (x i)) ≤ L * B + d

variable {κ : Type*} {norm : SiteNorm ι} {R : ℝ}
  {signals : κ → SmoothSignal K T u} {levels : κ → ℝ → σ → ℝ}
  {grids : ℕ → κ → TransportGrid ι} {ws : ℕ → ι → Direction → ℝ} {lams : ℕ → κ → ι → ℝ}
  {ms : ℕ → κ → ι → ℝ} {a : ℕ → ℝ} {r L M d Δt τ : ℝ} {N : ℕ} {c : ℕ → κ → ι → ℝ}

/-- The rate of change is linear in the concentrations and what is made. -/
private theorem rate_sub (grid : TransportGrid ι) (a b s s' : ι → ℝ) (i : ι) :
    grid.rate a s i - grid.rate b s' i = grid.rate (fun j => a j - b j) 0 i + (s i - s' i) := by
  simp only [TransportGrid.rate, TransportGrid.upwindFlux, Pi.zero_apply]
  rw [show ∀ p q r p' q' r' : ℝ, p - q + r - (p' - q' + r') = p - p' - (q - q') + (r - r') by
    intros; ring, ← Finset.sum_sub_distrib]
  simp only [add_zero]
  congr 2
  · exact Finset.sum_congr rfl fun j _ => by ring
  · ring

/-- **The error of a run**, where the signals fail the equations of a step by at most `M B + τ` for
errors of at most `B` before it. -/
theorem size_sub_le
    (run : IsRun norm R signals levels x h behind grids ws lams ms d Δt N c)
    (made : IsMade norm signals x ws ms a r L d Δt N c) (L_nonneg : 0 ≤ L)
    (M_nonneg : 0 ≤ M)
    (small : Δt * d ≤ 1 / 2) (τ_nonneg : 0 ≤ τ)
    (defect : ∀ n < N, ∀ B ≤ r, a n ≤ B → 0 ≤ B → ∀ k,
      norm.size (fun i => ((signals k).c ((n + 1 : ℕ) * Δt) (x i) - (signals k).c (n * Δt) (x i)) /
        Δt - (grids n k).rate (fun j => (signals k).c ((n + 1 : ℕ) * Δt) (x j))
          (fun j => (signals k).made ((n + 1 : ℕ) * Δt) (x j) +
            ∑ e, sideFeed (fun _ => (signals k).D) h (ws n j) (levels k ((n + 1 : ℕ) * Δt))
              (behind j) e) i) ≤
        M * B + τ)
    (stays : Real.exp ((L + M + 2 * d) * T) * (d + T * (2 * d + τ)) ≤ r) :
    ∀ n ≤ N, a n ≤ Real.exp ((L + M + 2 * d) * T) * (d + T * (2 * d + τ)) ∧
      ∀ k, norm.size (fun i => c n k i - (signals k).c (n * Δt) (x i)) ≤
        Real.exp ((L + M + 2 * d) * T) * (d + T * (2 * d + τ)) := by
  have Δt_pos := run.Δt_pos
  have d_pos : 0 < d := Δt_pos.trans_le run.Δt_le
  have T_nonneg : 0 ≤ T := le_trans (by positivity) run.ends
  have grown {n : ℕ} (n_le : n ≤ N) : Real.exp ((L + M + 2 * d) * (n * Δt)) *
      (d + n * Δt * (2 * d + τ)) ≤ Real.exp ((L + M + 2 * d) * T) * (d + T * (2 * d + τ)) := by
    have : n * Δt ≤ T :=
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr n_le) Δt_pos.le).trans run.ends
    gcongr
  -- by how much the run and the signals fail the equations of a step
  let p (n : ℕ) (k : κ) (i : ι) : ℝ := (c (n + 1) k i - c n k i) / Δt - (grids n k).rate
    (c (n + 1) k) (fun j => ms n k j +
      ∑ e, sideFeed (fun _ => (signals k).D) h (ws n j) (levels k ((n + 1 : ℕ) * Δt))
        (behind j) e) i
  let q (n : ℕ) (k : κ) (i : ι) : ℝ := ((signals k).c ((n + 1 : ℕ) * Δt) (x i) -
      (signals k).c (n * Δt) (x i)) / Δt - (grids n k).rate
        (fun j => (signals k).c ((n + 1 : ℕ) * Δt) (x j))
        (fun j => (signals k).made ((n + 1 : ℕ) * Δt) (x j) +
          ∑ e, sideFeed (fun _ => (signals k).D) h (ws n j) (levels k ((n + 1 : ℕ) * Δt))
            (behind j) e) i
  have apart := SiteNorm.sub_le_of_steps (norm := norm) (N := N) (grids := grids) (c := c) (a := a)
    (C := fun n k i => (signals k).c (n * Δt) (x i))
    (ρ := fun n k i => ms n k i - (signals k).made ((n + 1 : ℕ) * Δt) (x i) +
      (p n k i - q n k i))
    (δ := d) (E := d) (τ := 2 * d + τ) (r := r)
    (L := L + M) Δt_pos.le (by positivity) d_pos.le
    small
    (fun n n_lt k i => ((abs_le.mp (run.conserves n n_lt i)).1).trans
      ((run.laid n k).sum_le_outflow (run.lam_nonneg n k) i))
    (fun n n_lt B B_le beside near => by
      rcases lt_or_ge B 0 with negative | B_nonneg
      · have := (made.nonneg n).trans beside
        linarith
      refine ⟨(made.follows n n_lt B B_le beside near).trans ?_, fun k => ?_⟩
      · have := mul_nonneg M_nonneg B_nonneg
        refine add_le_add_right (mul_le_mul_of_nonneg_left ?_ Δt_pos.le) _
        linarith
      · refine (norm.size_add_le (fun i => ms n k i - (signals k).made ((n + 1 : ℕ) * Δt) (x i))
          (p n k - q n k)).trans ((add_le_add (made.makes n n_lt B B_le beside near k)
            ((map_sub_le_add norm.toSeminorm _ _).trans
              (add_le_add (run.steps n n_lt k) (defect n n_lt B B_le beside B_nonneg k)))).trans_eq
                ?_)
        ring)
    (fun n _ k i => by
      have linear := rate_sub (grids n k) (c (n + 1) k)
        (fun j => (signals k).c ((n + 1 : ℕ) * Δt) (x j))
        (fun j => ms n k j +
          ∑ e, sideFeed (fun _ => (signals k).D) h (ws n j) (levels k ((n + 1 : ℕ) * Δt))
            (behind j) e)
        (fun j => (signals k).made ((n + 1 : ℕ) * Δt) (x j) +
          ∑ e, sideFeed (fun _ => (signals k).D) h (ws n j) (levels k ((n + 1 : ℕ) * Δt))
            (behind j) e) i
      have first : Δt * ((c (n + 1) k i - c n k i) / Δt) = c (n + 1) k i - c n k i :=
        mul_div_cancel₀ _ Δt_pos.ne'
      have second : Δt * (((signals k).c ((n + 1 : ℕ) * Δt) (x i) -
          (signals k).c (n * Δt) (x i)) / Δt) =
          (signals k).c ((n + 1 : ℕ) * Δt) (x i) - (signals k).c (n * Δt) (x i) :=
        mul_div_cancel₀ _ Δt_pos.ne'
      simp only [p, q]
      linear_combination Δt * linear - first + second)
    (by positivity) d_pos.le made.begins
    (fun k => by simpa [Pi.sub_def] using run.starts k)
    ((grown le_rfl).trans stays)
  exact fun n n_le => ⟨(apart n n_le).1.trans (grown n_le),
    fun k => ((apart n n_le).2 k).trans (grown n_le)⟩

/-- **The scheme converges to smooth signals.** Let finitely many signals be smooth up to the edge
of a compact region, in a continuous flow. For every `ε` there is a `d` such that a run on any
grid, with a spacing, a step, and errors of at most `d`, is within `ε` of the signals after every
step, and so is its companion of its own course. The errors are measured by any norm in which the
region has a size of at most `R`. -/
theorem converges [Finite κ] (signals : κ → SmoothSignal K T u) (compact : IsCompact K)
    (T_nonneg : 0 ≤ T) (L_nonneg : 0 ≤ L)
    (continuous_u : ∀ axis, ContinuousOn (fun p : ℝ × ℝ³ => u axis p.1 p.2) (Icc 0 T ×ˢ K))
    (R_nonneg : 0 ≤ R) (r_pos : 0 < r) (ε_pos : 0 < ε) :
    ∃ d > 0, ∀ {ι σ : Type*} [Fintype ι] {norm : SiteNorm ι} {x : ι → ℝ³} {h : Fin 3 → ℝ}
      {behind : ι → Direction → Behind ι σ} {levels : κ → ℝ → σ → ℝ}
      {grids : ℕ → κ → TransportGrid ι} {ws : ℕ → ι → Direction → ℝ} {lams : ℕ → κ → ι → ℝ}
      {ms : ℕ → κ → ι → ℝ} {a : ℕ → ℝ} {Δt : ℝ} {N : ℕ} {c : ℕ → κ → ι → ℝ},
      IsRun norm R signals levels x h behind grids ws lams ms d Δt N c →
        IsMade norm signals x ws ms a r L d Δt N c → ∀ n ≤ N, a n ≤ ε ∧
          ∀ k, norm.size (fun i => c n k i - (signals k).c (n * Δt) (x i)) ≤ ε := by
  cases nonempty_fintype κ
  have whole : IsCompact (Icc 0 T ×ˢ K) := isCompact_Icc.prod compact
  -- one bound for everything that has to be bounded
  obtain ⟨B₀, B₀_nonneg, c_le⟩ := exists_forall_abs_le whole fun k => (signals k).continuous_c
  obtain ⟨B₁, B₁_nonneg, slope_le⟩ := exists_forall_abs_le whole
    (f := fun (k : κ × Fin 3) p => (signals k.1).slope k.2 p.1 p.2)
    fun k => (signals k.1).continuous_slope k.2
  obtain ⟨B₂, B₂_nonneg, curve_le⟩ := exists_forall_abs_le whole
    (f := fun (k : κ × Fin 3) p => (signals k.1).curve k.2 p.1 p.2)
    fun k => (signals k.1).continuous_curve k.2
  obtain ⟨B₃, B₃_nonneg, u_le⟩ := exists_forall_abs_le whole continuous_u
  let D : ℝ := ∑ k, (signals k).D
  have D_nonneg : 0 ≤ D := Finset.sum_nonneg fun k _ => (signals k).D_nonneg
  have D_le (k : κ) : (signals k).D ≤ D :=
    Finset.single_le_sum (fun k _ => (signals k).D_nonneg) (Finset.mem_univ k)
  -- what a run multiplies its errors by
  let M : ℝ := 6 * (B₁ + B₂) * L
  have M_nonneg : 0 ≤ M := by positivity
  let G : ℝ := Real.exp ((L + M + 2) * T) * (1 + T)
  have G_pos : 0 < G := by positivity
  let P : ℝ := R * (6 * (B₃ * B₂) + B₀) + 6 * (B₁ + B₂) + B₀ + 2
  have P_pos : 0 < P := by positivity
  let e : ℝ := min ε r
  have e_pos : 0 < e := lt_min ε_pos r_pos
  let ω : ℝ := e / G / (2 * (R * (1 + 6 * D) + 1))
  have ω_pos : 0 < ω := by positivity
  obtain ⟨d₁, d₁_pos, rate_near⟩ := exists_forall_abs_sub_le whole
    (fun k => (signals k).continuous_rate) ω_pos
  obtain ⟨d₂, d₂_pos, curve_near⟩ := exists_forall_abs_sub_le whole
    (f := fun (k : κ × Fin 3) p => (signals k.1).curve k.2 p.1 p.2)
    (fun k => (signals k.1).continuous_curve k.2) ω_pos
  let d : ℝ := min (min d₁ d₂) (min (1 / 2) (e / G / (2 * P)))
  have d_pos : 0 < d := by positivity
  have d_le₁ : d ≤ d₁ := (min_le_left _ _).trans (min_le_left _ _)
  have d_le₂ : d ≤ d₂ := (min_le_left _ _).trans (min_le_right _ _)
  have d_le_half : d ≤ 1 / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have d_le : d ≤ e / G / (2 * P) := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨d, d_pos, fun {ι σ _ norm x h behind levels grids ws lams ms a Δt N c} run made => ?_⟩
  have Δt_pos := run.Δt_pos
  let S : ℝ := ω + 6 * (D * ω + B₃ * (B₂ * d)) + d * B₀
  have S_nonneg : 0 ≤ S := by positivity
  let τ : ℝ := 6 * (B₁ + B₂) * d + B₀ * d + S * R
  have τ_nonneg : 0 ≤ τ := by positivity
  -- the errors add up to at most `ε` and `r`
  have most : Real.exp ((L + M + 2 * d) * T) * (d + T * (2 * d + τ)) ≤ e := by
    have total : 2 * d + τ ≤ e / G := by
      have first : (R * (1 + 6 * D) + 1) * ω = e / G / 2 := by
        simp only [ω]
        field_simp
      have second : P * d ≤ e / G / 2 := by
        have := mul_le_mul_of_nonneg_left d_le P_pos.le
        refine this.trans_eq ?_
        field_simp
      have same : 2 * d + τ = R * (1 + 6 * D) * ω + P * d := by
        simp only [τ, S, P]
        ring
      rw [same]
      linarith
    have sum_nonneg : 0 ≤ 2 * d + τ := by positivity
    calc Real.exp ((L + M + 2 * d) * T) * (d + T * (2 * d + τ))
        ≤ Real.exp ((L + M + 2) * T) * ((1 + T) * (2 * d + τ)) := by
          refine mul_le_mul (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right ?_ T_nonneg)) ?_
            (by positivity) (Real.exp_nonneg _)
          · linarith
          · linarith
      _ = G * (2 * d + τ) := by ring
      _ ≤ G * (e / G) := mul_le_mul_of_nonneg_left total G_pos.le
      _ = e := mul_div_cancel₀ _ G_pos.ne'
  have bound := size_sub_le (τ := τ) run made L_nonneg M_nonneg (by
    have := mul_le_mul run.Δt_le d_le_half d_pos.le d_pos.le
    linarith) τ_nonneg (fun n n_lt B B_le beside B_nonneg k => ?_) (most.trans (min_le_right _ _))
  · have close := most.trans (min_le_left ε r)
    exact fun n n_le => ⟨(bound n n_le).1.trans close,
      fun k => ((bound n n_le).2 k).trans close⟩
  · -- the defect of one step
    have later : ((n + 1 : ℕ) : ℝ) * Δt = n * Δt + Δt := by
      push_cast
      ring
    have n_le : ((n + 1 : ℕ) : ℝ) * Δt ≤ T :=
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr n_lt) Δt_pos.le).trans run.ends
    have t_mem : (n : ℝ) * Δt ∈ Icc 0 T := ⟨by positivity, by linarith⟩
    have t'_mem : ((n + 1 : ℕ) : ℝ) * Δt ∈ Icc 0 T := ⟨by positivity, n_le⟩
    have steady : (signals k).Steady (n * Δt) ((n + 1 : ℕ) * Δt) d ω B₀ B₁ B₂ :=
      { rate := fun r r_mem y y_mem => rate_near k (r, y)
          ⟨⟨t_mem.1.trans r_mem.1, r_mem.2.trans n_le⟩, y_mem⟩ (_, y) ⟨t'_mem, y_mem⟩ (by
            rw [dist_prod_same_right, Real.dist_eq, abs_sub_comm,
              abs_of_nonneg (sub_nonneg.mpr r_mem.2)]
            linarith [r_mem.1, run.Δt_le])
        curve := fun axis y y_mem z z_mem close => curve_near (k, axis) (_, z) ⟨t'_mem, z_mem⟩
          (_, y) ⟨t'_mem, y_mem⟩ (by
            rw [dist_prod_same_left]
            exact close.trans d_le₂)
        c_le := fun y y_mem => c_le k (_, y) ⟨t'_mem, y_mem⟩
        slope_le := fun axis y y_mem => slope_le (k, axis) (_, y) ⟨t'_mem, y_mem⟩
        curve_le := fun axis y y_mem => curve_le (k, axis) (_, y) ⟨t'_mem, y_mem⟩ }
    have sign_abs (e : Direction) : |Difference.sign e| = 1 := by
      rcases e with ⟨axis, up | up⟩ <;> simp [Difference.sign]
    -- at each site by the errors there
    let η (i : ι) : ℝ :=
      ∑ e, |ws n i e - Difference.sign e * u e.1 ((n + 1 : ℕ) * Δt) (x i)|
    have η_nonneg (i : ι) : 0 ≤ η i := Finset.sum_nonneg fun e _ => abs_nonneg _
    have near (i : ι) (e : Direction) :
        |ws n i e - Difference.sign e * u e.1 ((n + 1 : ℕ) * Δt) (x i)| ≤ η i :=
      Finset.single_le_sum
        (f := fun e => |ws n i e - Difference.sign e * u e.1 ((n + 1 : ℕ) * Δt) (x i)|)
        (fun e _ => abs_nonneg _) (Finset.mem_univ e)
    have ws_le (i : ι) (e : Direction) : |ws n i e| ≤ B₃ + η i := by
      have speed := u_le e.1 (_, x i) ⟨t'_mem, (run.fits k).mem i⟩
      have := abs_sub_abs_le_abs_sub (ws n i e)
        (Difference.sign e * u e.1 ((n + 1 : ℕ) * Δt) (x i))
      rw [abs_mul, sign_abs, one_mul] at this
      linarith [near i e]
    have slower := mul_le_mul_of_nonneg_right (D_le k) ω_pos.le
    refine (norm.size_le_add (g := η)
      (g' := fun i => lams n k i - (signals k).loss ((n + 1 : ℕ) * Δt) (x i))
      (A := 6 * (B₁ + B₂)) (A' := B₀) (B := S) (by positivity) B₀_nonneg S_nonneg
        fun i => ?_).trans ?_
    · have defect := abs_defect_le (run.laid n k) (run.fits k) steady (by linarith) t_mem t'_mem
        run.h_le i (ws_le i) (near i) (run.conserves n n_lt i) le_rfl
      rw [later, add_sub_cancel_left, ← later] at defect
      refine defect.trans ?_
      have small := mul_le_mul_of_nonneg_left (show d ≤ 1 by linarith)
        (mul_nonneg (η_nonneg i) B₂_nonneg)
      rw [abs_of_nonneg (η_nonneg i)]
      simp only [S]
      linarith
    · have := mul_le_mul_of_nonneg_left (made.flows n n_lt B B_le beside)
        (by positivity : 0 ≤ 6 * (B₁ + B₂))
      have := mul_le_mul_of_nonneg_left (run.loses n n_lt k) B₀_nonneg
      have := mul_le_mul_of_nonneg_left run.one_le S_nonneg
      simp only [τ, M]
      linarith

end SmoothSignal

end MicroSimulator
