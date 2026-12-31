module

public import MicroSimulator.Transport.Scheme.Jacobi /- existsUnique_isBackwardEuler -/
public import MicroSimulator.Transport.Scheme.Exchanged /- IsSpared, takenFrom, portLevel -/

/-!
# What the levels at the ports do to a run

A run may give its ports levels that are a little off, because it takes them from a flow that is a
little off, or at a time that is. What a port feeds the site beside it is in proportion to its level
over the square of the spacing, so on a fine grid a small change of a level feeds a large amount.
The site gives nearly all of it back through the same side. A step with levels of at most `M` keeps
concentrations below `M`, but for what the flow gathers, `IsLaid.abs_le_of_levels`. So two runs that
are fed the same, but for the levels, stay as near as the levels do, `IsLaid.exists_releveled`.
This holds beside reservoirs too, whose levels are part of the run. After a step a reservoir holds a
mean of what it held and of what is at its ports, but for what the flow draws from it,
`IsSpared.abs_kept_le`.
-/

@[expose] public section

open MicroSimulator.Lattice (Direction)

namespace MicroSimulator.IsLaid

variable {ι σ : Type*} [Fintype ι] {grid : TransportGrid ι}
  {behind : ι → Direction → Behind ι σ} {D w : ι → Direction → ℝ} {h : Fin 3 → ℝ} {lam : ι → ℝ}

/-- **Levels of at most `M` keep a step below `M`**, but for what the flow gathers in it. -/
theorem abs_le_of_levels (laid : IsLaid grid behind D h w lam) (lam_nonneg : ∀ i, 0 ≤ lam i)
    (conserves : ∀ i, -1 ≤ ∑ d, w i d / h d.1) {Δt M : ℝ} (Δt_nonneg : 0 ≤ Δt) (Δt_lt : Δt < 1)
    {ℓ : σ → ℝ} (ℓ_le : ∀ p, |ℓ p| ≤ M) {c c' : ι → ℝ} (c_le : ∀ i, |c i| ≤ M)
    (step : grid.IsBackwardEuler Δt c (fun i => ∑ d, sideFeed (D i) h (w i) ℓ (behind i) d) c')
    (i : ι) : |c' i| ≤ M / (1 - Δt) := by
  have M_nonneg : 0 ≤ M := (abs_nonneg _).trans (c_le i)
  have rest_pos : 0 < 1 - Δt := by linarith
  have M'_nonneg : 0 ≤ M / (1 - Δt) := by positivity
  have M_le : M ≤ M / (1 - Δt) := le_div_self M_nonneg rest_pos (by linarith)
  -- a constant stays above what is given in either sign
  have above (s : ℝ) (sign : |s| = 1) : ∀ i, 0 ≤ M / (1 - Δt) - s * c' i := by
    let feed (ℓ : σ → ℝ) (i : ι) : ℝ := ∑ d, sideFeed (D i) h (w i) ℓ (behind i) d
    have linear (i : ι) : grid.rate (fun i => M / (1 - Δt) - s * c' i) 0 i =
        grid.rate (fun _ => M / (1 - Δt)) 0 i - s * grid.rate c' 0 i := by
      simp only [TransportGrid.rate_eq, Pi.zero_apply, mul_sub, Finset.sum_sub_distrib,
        mul_left_comm _ s, ← Finset.mul_sum]
      ring
    have split (c s : ι → ℝ) (i : ι) : grid.rate c s i = grid.rate c 0 i + s i := by
      simp [TransportGrid.rate]
    have flat (i : ι) : grid.rate (fun _ => M / (1 - Δt)) 0 i =
        -(M / (1 - Δt)) * (∑ d, w i d / h d.1) - lam i * (M / (1 - Δt)) -
          feed (fun _ => M / (1 - Δt)) i := by
      have whole := laid.rate_eq (fun _ => M / (1 - Δt)) 0 (fun _ => M / (1 - Δt)) i
      have same (d : Direction) : (behind i d).value (fun _ => M / (1 - Δt))
          (fun _ => M / (1 - Δt)) (M / (1 - Δt)) = M / (1 - Δt) := by
        cases behind i d <;> rfl
      have through (d : Direction) : sideRate (D i d) (h d.1) (w i d) (M / (1 - Δt))
          (M / (1 - Δt)) = -(M / (1 - Δt)) * (w i d / h d.1) := by
        have parts := max_zero_sub_max_neg_zero_eq_self (w i d)
        unfold sideRate
        linear_combination (-(M / (1 - Δt)) / h d.1) * parts
      rw [split] at whole
      simp only [same, through, ← Finset.mul_sum, Pi.zero_apply, zero_add, add_zero] at whole
      linarith
    have fed (i : ι) : 0 ≤ feed (fun _ => M / (1 - Δt)) i - s * feed ℓ i := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_nonneg fun d _ => ?_
      have pos := laid.h_pos d.1
      have diffuses := laid.D_nonneg i d
      unfold sideFeed
      cases behind i d with
      | port p =>
        have le : s * ℓ p ≤ M / (1 - Δt) := (le_abs_self _).trans
          (by rw [abs_mul, sign, one_mul]; exact (ℓ_le p).trans M_le)
        have : 0 ≤ D i d / h d.1 ^ 2 + max (-w i d) 0 / h d.1 := by positivity
        have := mul_le_mul_of_nonneg_left le this
        dsimp only
        linarith
      | site j => simp
      | wall => simp
    refine TransportGrid.IsBackwardEuler.nonneg (grid := grid) (Δt := Δt)
      (c := fun i => M - s * c i) (s := fun i => M / (1 - Δt) * (1 + ∑ d, w i d / h d.1) +
        lam i * (M / (1 - Δt)) + (feed (fun _ => M / (1 - Δt)) i - s * feed ℓ i))
      (fun i => ?_) Δt_nonneg (fun i => ?_) fun i => ?_
    · have solved := step i
      rw [linear i, flat i]
      have whole : M / (1 - Δt) * (1 - Δt) = M := div_mul_cancel₀ _ rest_pos.ne'
      change c' i - Δt * grid.rate c' 0 i = c i + Δt * feed ℓ i at solved
      linear_combination -s * solved + whole
    · have : s * c i ≤ M := (le_abs_self _).trans (by rw [abs_mul, sign, one_mul]; exact c_le i)
      linarith
    · have := mul_nonneg M'_nonneg (by linarith [conserves i] : 0 ≤ 1 + ∑ d, w i d / h d.1)
      have := mul_nonneg (lam_nonneg i) M'_nonneg
      linarith [fed i]
  refine abs_le.mpr ⟨?_, ?_⟩
  · linarith [above (-1) (by simp) i]
  · linarith [above 1 (by simp) i]

/-- **The amount of a step at the sites and in the reservoirs** is at most that of what the step was
given, `r` at the sites and `b` and `x` in the reservoirs. What the sites take from a reservoir it
loses. -/
theorem sum_abs_le_of_exchange (laid : IsLaid grid behind D h w lam) (lam_nonneg : ∀ i, 0 ≤ lam i)
    {onto : σ → Option ℕ} {held : Finset ℕ} (onto_mem : ∀ p j, onto p = some j → j ∈ held)
    {size kept : ℕ → ℝ} {V C₀ Δt : ℝ}
    (spared : IsSpared onto behind held size V C₀ D h w Δt kept) (V_nonneg : 0 ≤ V)
    (Δt_nonneg : 0 ≤ Δt) {c r : ι → ℝ} {b b' x : ℕ → ℝ}
    (step : ∀ i, c i - Δt * (grid.rate c 0 i +
      ∑ d, sideFeed (D i) h (w i) (portLevel onto 0 b) (behind i) d) = r i)
    (exchange : ∀ j ∈ held, b' j =
      kept j * (b j - Δt * takenFrom onto behind size V D h w c b j) + x j) :
    V * ∑ i, |c i| + ∑ j ∈ held, size j * |b' j| ≤
      V * ∑ i, |r i| + ∑ j ∈ held, size j * (|b j| + |x j|) := by
  let inward (t : ι × Direction) : ℝ := D t.1 t.2 / h t.2.1 ^ 2 + max (-w t.1 t.2) 0 / h t.2.1
  let outward (t : ι × Direction) : ℝ := D t.1 t.2 / h t.2.1 ^ 2 + max (w t.1 t.2) 0 / h t.2.1
  have both_nonneg (t) : 0 ≤ inward t ∧ 0 ≤ outward t := by
    have := laid.D_nonneg t.1 t.2
    have := laid.h_pos t.2.1
    constructor <;> positivity
  -- what the sites are fed, and what they lose
  have fed : ∑ i, |∑ d, sideFeed (D i) h (w i) (portLevel onto 0 b) (behind i) d| ≤
      ∑ j ∈ held, ∑ t ∈ sidesOnto onto behind j, inward t * |b j| := by
    rw [sum_sidesOnto onto_mem fun t j => inward t * |b j|]
    refine Finset.sum_le_sum fun i _ => (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun d _ => ?_)
    unfold sideFeed ofReservoir portLevel
    rcases behind i d with k | p | _
    · simp
    · rcases opens : onto p with _ | j
      · simp [opens]
      · simp only [opens, Option.elim_some]
        rw [abs_mul]
        exact (congrArg (· * _) (abs_of_nonneg (both_nonneg (i, d)).1)).le
    · simp
  have lost : ∑ j ∈ held, ∑ t ∈ sidesOnto onto behind j, outward t * |c t.1| ≤
      ∑ i, grid.lam i * |c i| := by
    rw [sum_sidesOnto onto_mem fun t _ => outward t * |c t.1|]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [laid.lam_eq, add_mul, Finset.sum_mul]
    refine le_trans (Finset.sum_le_sum fun d _ => ?_)
      (le_add_of_nonneg_left (mul_nonneg (lam_nonneg i) (abs_nonneg _)))
    unfold sideLoss ofReservoir
    rcases behind i d with k | p | _
    · simp
    · rcases opens : onto p with _ | j
      · simp only [opens, Option.elim_none]
        exact mul_nonneg (both_nonneg (i, d)).2 (abs_nonneg _)
      · simp only [opens, Option.elim_some]
        exact le_rfl
    · simp
  have sites := grid.sum_abs_add_le_of_step Δt_nonneg (e := c)
    (b := fun i => r i + Δt * ∑ d, sideFeed (D i) h (w i) (portLevel onto 0 b) (behind i) d)
      fun i => by linarith [step i]
  have given : ∑ i, |r i + Δt * ∑ d, sideFeed (D i) h (w i) (portLevel onto 0 b) (behind i) d| ≤
      ∑ i, |r i| + Δt * ∑ j ∈ held, ∑ t ∈ sidesOnto onto behind j, inward t * |b j| := by
    refine (Finset.sum_le_sum fun i _ => abs_add_le _ _).trans ?_
    rw [Finset.sum_add_distrib]
    simp only [abs_mul, abs_of_nonneg Δt_nonneg, ← Finset.mul_sum]
    exact add_le_add_right (mul_le_mul_of_nonneg_left fed Δt_nonneg) _
  -- a reservoir loses what it feeds and gains what the sites lose
  have tanks (j) (j_mem : j ∈ held) : size j * |b' j| ≤ size j * (|b j| + |x j|) -
      Δt * (V * ∑ t ∈ sidesOnto onto behind j, inward t * |b j|) +
        Δt * (V * ∑ t ∈ sidesOnto onto behind j, outward t * |c t.1|) := by
    have size_pos := spared.size_pos j j_mem
    obtain ⟨kept_nonneg, kept_le⟩ := spared.kept_mem j j_mem
    have rate (t : ι × Direction) : sideRate (D t.1 t.2) (h t.2.1) (w t.1 t.2) (c t.1) (b j) =
        inward t * b j - outward t * c t.1 := by
      simp only [sideRate, inward, outward]
      ring
    have takes : Δt * (V * ∑ t ∈ sidesOnto onto behind j, inward t) ≤ size j / 2 :=
      spared.takes j j_mem
    have total : size j * (b j - Δt * takenFrom onto behind size V D h w c b j) =
        (size j - Δt * (V * ∑ t ∈ sidesOnto onto behind j, inward t)) * b j +
          Δt * (V * ∑ t ∈ sidesOnto onto behind j, outward t * c t.1) := by
      simp only [takenFrom, rate, Finset.sum_sub_distrib, ← Finset.sum_mul]
      field_simp
      ring
    have received : |V * ∑ t ∈ sidesOnto onto behind j, outward t * c t.1| ≤
        V * ∑ t ∈ sidesOnto onto behind j, outward t * |c t.1| := by
      rw [abs_mul, abs_of_nonneg V_nonneg]
      refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans_eq
        (Finset.sum_congr rfl fun t _ => ?_)) V_nonneg
      rw [abs_mul, abs_of_nonneg (both_nonneg t).2]
    have inside : size j * |b j - Δt * takenFrom onto behind size V D h w c b j| ≤
        (size j - Δt * (V * ∑ t ∈ sidesOnto onto behind j, inward t)) * |b j| +
          Δt * (V * ∑ t ∈ sidesOnto onto behind j, outward t * |c t.1|) := by
      rw [← abs_of_pos size_pos, ← abs_mul, abs_of_pos size_pos, total]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul Δt, abs_of_nonneg Δt_nonneg, abs_of_nonneg (by linarith :
        0 ≤ size j - Δt * (V * ∑ t ∈ sidesOnto onto behind j, inward t))]
      exact add_le_add_right (mul_le_mul_of_nonneg_left received Δt_nonneg) _
    rw [exchange j j_mem]
    have share := mul_le_mul_of_nonneg_left (mul_le_of_le_one_left
      (abs_nonneg (b j - Δt * takenFrom onto behind size V D h w c b j)) kept_le) size_pos.le
    have parts := mul_le_mul_of_nonneg_left (abs_add_le
      (kept j * (b j - Δt * takenFrom onto behind size V D h w c b j)) (x j)) size_pos.le
    rw [abs_mul, abs_of_nonneg kept_nonneg] at parts
    rw [← Finset.sum_mul]
    linarith
  have all := Finset.sum_le_sum tanks
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib] at all
  simp only [← Finset.mul_sum] at all
  have one := mul_le_mul_of_nonneg_left (sites.trans given) V_nonneg
  have two := mul_le_mul_of_nonneg_left lost (mul_nonneg V_nonneg Δt_nonneg)
  linarith

/-- One step adds little where the steps are short. -/
private theorem div_one_sub_le {M Δt a : ℝ} (M_nonneg : 0 ≤ M) (Δt_nonneg : 0 ≤ Δt)
    (Δt_le : Δt ≤ 1 / 2) : M * Real.exp a / (1 - Δt) ≤ M * Real.exp (a + 2 * Δt) := by
  have grows : 1 ≤ Real.exp (2 * Δt) * (1 - Δt) := by
    have := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (2 * Δt))
      (by linarith : 0 ≤ 1 - Δt)
    nlinarith
  rw [div_le_iff₀ (by linarith), Real.exp_add, ← mul_assoc, mul_assoc (M * _)]
  exact le_mul_of_one_le_right (by positivity) grows

/-- **A reservoir keeps below `M`** what does not exceed `M` in it and at its ports, but for what
the flow draws. -/
theorem _root_.MicroSimulator.IsSpared.abs_kept_le {onto : σ → Option ℕ} {held : Finset ℕ}
    {size kept : ℕ → ℝ} {V C₀ Δt M : ℝ}
    (spared : IsSpared onto behind held size V C₀ D h w Δt kept) (V_nonneg : 0 ≤ V)
    (D_nonneg : ∀ i d, 0 ≤ D i d) (h_pos : ∀ a, 0 < h a) (Δt_nonneg : 0 ≤ Δt) {c : ι → ℝ}
    (c_le : ∀ i, |c i| ≤ M) {b : ℕ → ℝ} {j : ℕ} (j_mem : j ∈ held) (b_le : |b j| ≤ M) :
    |kept j * (b j - Δt * takenFrom onto behind size V D h w c b j)| ≤ M * (1 + Δt * C₀) := by
  have size_pos := spared.size_pos j j_mem
  have M_nonneg : 0 ≤ M := (abs_nonneg _).trans b_le
  let inward (t : ι × Direction) : ℝ := D t.1 t.2 / h t.2.1 ^ 2 + max (-w t.1 t.2) 0 / h t.2.1
  let outward (t : ι × Direction) : ℝ := D t.1 t.2 / h t.2.1 ^ 2 + max (w t.1 t.2) 0 / h t.2.1
  have outward_nonneg (t) : 0 ≤ outward t := by
    have := D_nonneg t.1 t.2
    have := h_pos t.2.1
    positivity
  have rate (t : ι × Direction) : sideRate (D t.1 t.2) (h t.2.1) (w t.1 t.2) (c t.1) (b j) =
      inward t * b j - outward t * c t.1 := by
    simp only [sideRate, inward, outward]
    ring
  have apart (t : ι × Direction) : outward t - inward t = w t.1 t.2 / h t.2.1 := by
    have := max_zero_sub_max_neg_zero_eq_self (w t.1 t.2)
    simp only [inward, outward]
    linear_combination this / h t.2.1
  set I := V * ∑ t ∈ sidesOnto onto behind j, inward t with I_eq
  set O := V * ∑ t ∈ sidesOnto onto behind j, outward t
  have gap : O - I ≤ C₀ * size j := by
    have := (le_abs_self _).trans (spared.drawn j j_mem)
    simp only [← apart, Finset.sum_sub_distrib, mul_sub] at this
    exact this
  have takes : Δt * I ≤ size j / 2 := spared.takes j j_mem
  have total : size j * (b j - Δt * takenFrom onto behind size V D h w c b j) =
      (size j - Δt * I) * b j + Δt * (V * ∑ t ∈ sidesOnto onto behind j, outward t * c t.1) := by
    simp only [takenFrom, rate, Finset.sum_sub_distrib, ← Finset.sum_mul, I_eq]
    field_simp
    ring
  have received : |V * ∑ t ∈ sidesOnto onto behind j, outward t * c t.1| ≤ O * M := by
    rw [abs_mul, abs_of_nonneg V_nonneg, mul_assoc, Finset.sum_mul]
    refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun t _ => ?_)) V_nonneg
    rw [abs_mul, abs_of_nonneg (outward_nonneg t)]
    exact mul_le_mul_of_nonneg_left (c_le _) (outward_nonneg t)
  have inside : |b j - Δt * takenFrom onto behind size V D h w c b j| ≤ M * (1 + Δt * C₀) := by
    refine le_of_mul_le_mul_left ?_ size_pos
    rw [← abs_of_pos size_pos, ← abs_mul, abs_of_pos size_pos, total]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (by linarith : 0 ≤ size j - Δt * I),
      abs_of_nonneg Δt_nonneg]
    have one := mul_le_mul_of_nonneg_left b_le (by linarith : 0 ≤ size j - Δt * I)
    have two := mul_le_mul_of_nonneg_left received Δt_nonneg
    have three := mul_le_mul_of_nonneg_left gap (mul_nonneg Δt_nonneg M_nonneg)
    linarith
  obtain ⟨kept_nonneg, kept_le⟩ := spared.kept_mem j j_mem
  rw [abs_mul, abs_of_nonneg kept_nonneg]
  exact (mul_le_of_le_one_left (abs_nonneg _) kept_le).trans inside

/-- **Two steps at the same stated levels** come as near as they begin and as what else they are
given, by the amounts at the sites and in the reservoirs. -/
theorem sum_abs_sub_le_of_exchange (laid : IsLaid grid behind D h w lam)
    (lam_nonneg : ∀ i, 0 ≤ lam i) {onto : σ → Option ℕ} {held : Finset ℕ}
    (onto_mem : ∀ p j, onto p = some j → j ∈ held) {size kept : ℕ → ℝ} {V C₀ Δt : ℝ}
    (spared : IsSpared onto behind held size V C₀ D h w Δt kept) (V_nonneg : 0 ≤ V)
    (Δt_nonneg : 0 ≤ Δt) {ℓ : σ → ℝ} {c C r R : ι → ℝ} {b b' B B' x X : ℕ → ℝ}
    (step : ∀ i, c i - Δt * (grid.rate c 0 i +
      ∑ d, sideFeed (D i) h (w i) (portLevel onto ℓ b) (behind i) d) = r i)
    (step' : ∀ i, C i - Δt * (grid.rate C 0 i +
      ∑ d, sideFeed (D i) h (w i) (portLevel onto ℓ B) (behind i) d) = R i)
    (exchange : ∀ j ∈ held, b' j =
      kept j * (b j - Δt * takenFrom onto behind size V D h w c b j) + x j)
    (exchange' : ∀ j ∈ held, B' j =
      kept j * (B j - Δt * takenFrom onto behind size V D h w C B j) + X j) :
    V * ∑ i, |c i - C i| + ∑ j ∈ held, size j * |b' j - B' j| ≤
      V * ∑ i, |r i - R i| + ∑ j ∈ held, size j * (|b j - B j| + |x j - X j|) := by
  refine laid.sum_abs_le_of_exchange lam_nonneg onto_mem spared V_nonneg Δt_nonneg
    (fun i => ?_) fun j j_mem => ?_
  · have linear : grid.rate (fun i => c i - C i) 0 i = grid.rate c 0 i - grid.rate C 0 i := by
      simp only [TransportGrid.rate_eq, Pi.zero_apply, mul_sub, Finset.sum_sub_distrib]
      ring
    have feeds : ∑ d, sideFeed (D i) h (w i) (portLevel onto 0 fun j => b j - B j) (behind i) d =
        ∑ d, sideFeed (D i) h (w i) (portLevel onto ℓ b) (behind i) d -
          ∑ d, sideFeed (D i) h (w i) (portLevel onto ℓ B) (behind i) d := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun d _ => ?_
      unfold sideFeed
      rcases behind i d with k | p | _
      · simp
      · rcases opens : onto p with _ | j <;> simp [portLevel, opens, mul_sub]
      · simp
    rw [linear, feeds, ← step i, ← step' i]
    ring
  · have linear : takenFrom onto behind size V D h w (fun i => c i - C i) (fun j => b j - B j) j =
        takenFrom onto behind size V D h w c b j - takenFrom onto behind size V D h w C B j := by
      simp only [takenFrom, ← sub_div, ← mul_sub, ← Finset.sum_sub_distrib]
      congr 2
      refine Finset.sum_congr rfl fun t _ => ?_
      simp only [sideRate]
      ring
    rw [linear, exchange j j_mem, exchange' j j_mem]
    ring

/-- **Two steps that differ in the levels alone** differ by what the difference of the levels makes
by itself, at the sites and in the reservoirs. -/
theorem _root_.MicroSimulator.sub_of_levels {onto : σ → Option ℕ} {held : Finset ℕ}
    {size : ℕ → ℝ} {V Δt : ℝ} {f c₀ c c' : ι → ℝ} {ℓ ℓ' : σ → ℝ} {b₀ b b' r kept : ℕ → ℝ}
    (step : grid.IsBackwardEuler Δt c₀ (fun i => f i +
      ∑ d, sideFeed (D i) h (w i) (portLevel onto ℓ b₀) (behind i) d) c)
    (step' : grid.IsBackwardEuler Δt c₀ (fun i => f i +
      ∑ d, sideFeed (D i) h (w i) (portLevel onto ℓ' b₀) (behind i) d) c')
    (exchange : ∀ j ∈ held, b j = kept j *
      (b₀ j - Δt * takenFrom onto behind size V D h w c b₀ j) + r j)
    (exchange' : ∀ j ∈ held, b' j = kept j *
      (b₀ j - Δt * takenFrom onto behind size V D h w c' b₀ j) + r j) :
    grid.IsBackwardEuler Δt 0 (fun i => ∑ d, sideFeed (D i) h (w i)
        (portLevel onto (fun p => ℓ p - ℓ' p) 0) (behind i) d) (fun i => c i - c' i) ∧
      ∀ j ∈ held, b j - b' j = kept j *
        (0 - Δt * takenFrom onto behind size V D h w (fun i => c i - c' i) 0 j) := by
  refine ⟨fun i => ?_, fun j j_mem => ?_⟩
  · have linear : grid.rate (fun i => c i - c' i) 0 i = grid.rate c 0 i - grid.rate c' 0 i := by
      simp only [TransportGrid.rate_eq, Pi.zero_apply, mul_sub, Finset.sum_sub_distrib]
      ring
    have feeds : ∑ d, sideFeed (D i) h (w i) (portLevel onto (fun p => ℓ p - ℓ' p) 0)
        (behind i) d = ∑ d, sideFeed (D i) h (w i) (portLevel onto ℓ b₀) (behind i) d -
          ∑ d, sideFeed (D i) h (w i) (portLevel onto ℓ' b₀) (behind i) d := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun d _ => ?_
      unfold sideFeed
      rcases behind i d with j | p | _
      · simp
      · rcases opens : onto p with _ | j <;> simp [portLevel, opens, mul_sub]
      · simp
    have one := step i
    have two := step' i
    dsimp only at one two ⊢
    rw [linear, feeds, Pi.zero_apply]
    linear_combination one - two
  · have takes : takenFrom onto behind size V D h w (fun i => c i - c' i) 0 j =
        takenFrom onto behind size V D h w c b₀ j - takenFrom onto behind size V D h w c' b₀ j := by
      simp only [takenFrom, ← sub_div, ← mul_sub, ← Finset.sum_sub_distrib]
      congr 2
      refine Finset.sum_congr rfl fun t _ => ?_
      simp only [sideRate, Pi.zero_apply]
      ring
    rw [exchange j j_mem, exchange' j j_mem, takes]
    ring

/-- **Two runs that differ in the levels stated for their ports stay as near as these.** Where a run
takes steps with the sources `f` at the sites and `r` in the reservoirs, and with the levels `ℓ n`,
there is one from the same start with the levels `ℓ' n`. The two differ by at most
`δ n e^((2 + C₀) T)` before the step `n`, at the sites and in the reservoirs, where the stated
levels differ by at most `δ n` in it and by no more in any before. -/
theorem exists_releveled {onto : σ → Option ℕ} {held : Finset ℕ}
    (onto_mem : ∀ p j, onto p = some j → j ∈ held) {size : ℕ → ℝ} {V C₀ : ℝ} (V_nonneg : 0 ≤ V)
    (C₀_nonneg : 0 ≤ C₀) {N : ℕ} {Δt T : ℝ} (Δt_nonneg : 0 ≤ Δt) (Δt_le : Δt ≤ 1 / 2)
    (ends : N * Δt ≤ T) {grid : ℕ → TransportGrid ι} {D w : ℕ → ι → Direction → ℝ}
    {lam : ℕ → ι → ℝ} (laid : ∀ n < N, IsLaid (grid n) behind (D n) h (w n) (lam n))
    (lam_nonneg : ∀ n < N, ∀ i, 0 ≤ lam n i) (conserves : ∀ n < N, ∀ i, -1 ≤ ∑ d, w n i d / h d.1)
    {kept : ℕ → ℕ → ℝ}
    (spared : ∀ n < N, IsSpared onto behind held size V C₀ (D n) h (w n) Δt (kept n))
    {ℓ ℓ' : ℕ → σ → ℝ} {δ : ℕ → ℝ} (near : ∀ n < N, ∀ p, onto p = none → |ℓ' n p - ℓ n p| ≤ δ n)
    (monotone : Monotone δ) (δ_nonneg : 0 ≤ δ 0) {f c : ℕ → ι → ℝ} {r b : ℕ → ℕ → ℝ}
    (steps : ∀ n < N, (grid n).IsBackwardEuler Δt (c n) (fun i => f n i +
      ∑ d, sideFeed (D n i) h (w n i) (portLevel onto (ℓ n) (b n)) (behind i) d) (c (n + 1)))
    (exchanges : ∀ n < N, ∀ j ∈ held, b (n + 1) j = kept n j * (b n j -
      Δt * takenFrom onto behind size V (D n) h (w n) (c (n + 1)) (b n) j) + r n j) :
    ∃ (c' : ℕ → ι → ℝ) (b' : ℕ → ℕ → ℝ), c' 0 = c 0 ∧ b' 0 = b 0 ∧
      (∀ n < N, (grid n).IsBackwardEuler Δt (c' n) (fun i => f n i +
        ∑ d, sideFeed (D n i) h (w n i) (portLevel onto (ℓ' n) (b' n)) (behind i) d)
          (c' (n + 1))) ∧
      (∀ n < N, ∀ j ∈ held, b' (n + 1) j = kept n j * (b' n j -
        Δt * takenFrom onto behind size V (D n) h (w n) (c' (n + 1)) (b' n) j) + r n j) ∧
      ∀ n ≤ N, (∀ i, |c' n i - c n i| ≤ δ n * Real.exp ((2 + C₀) * T)) ∧
        ∀ j ∈ held, |b' n j - b n j| ≤ δ n * Real.exp ((2 + C₀) * T) := by
  choose next next_step using fun (n : ℕ) (y : ι → ℝ) (x : ℕ → ℝ) =>
    ((grid n).existsUnique_isBackwardEuler Δt_nonneg y (fun i => f n i +
      ∑ d, sideFeed (D n i) h (w n i) (portLevel onto (ℓ' n) x) (behind i) d)).exists
  let after (n : ℕ) (now : (ι → ℝ) × (ℕ → ℝ)) : (ι → ℝ) × (ℕ → ℝ) :=
    (next n now.1 now.2, fun j => kept n j * (now.2 j - Δt * takenFrom onto behind size V (D n) h
      (w n) (next n now.1 now.2) now.2 j) + r n j)
  let run (n : ℕ) : (ι → ℝ) × (ℕ → ℝ) := n.rec (c 0, b 0) after
  have stepped (n : ℕ) := next_step n (run n).1 (run n).2
  refine ⟨fun n => (run n).1, fun n => (run n).2, rfl, rfl, fun n _ => stepped n,
    fun n _ j _ => rfl, fun n n_le => ?_⟩
  have nonneg (n : ℕ) : 0 ≤ δ n := δ_nonneg.trans (monotone (Nat.zero_le n))
  have each : ∀ n ≤ N, (∀ i, |(run n).1 i - c n i| ≤ δ n * Real.exp ((2 + C₀) * (n * Δt))) ∧
      ∀ j ∈ held, |(run n).2 j - b n j| ≤ δ n * Real.exp ((2 + C₀) * (n * Δt)) := by
    intro n
    induction n with
    | zero => exact fun _ => ⟨fun i => by simpa [run] using δ_nonneg, fun j _ => by
        simpa [run] using δ_nonneg⟩
    | succ n before =>
      intro n_lt
      obtain ⟨sites, tanks⟩ := before (by omega)
      let e (i : ι) : ℝ := (run (n + 1)).1 i - c (n + 1) i
      let x (j : ℕ) : ℝ := (run n).2 j - b n j
      have step : (grid n).IsBackwardEuler Δt (fun i => (run n).1 i - c n i)
          (fun i => ∑ d, sideFeed (D n i) h (w n i) (fun p => portLevel onto (ℓ' n) (run n).2 p -
            portLevel onto (ℓ n) (b n) p) (behind i) d) e := by
        intro i
        have linear : (grid n).rate e 0 i =
            (grid n).rate (run (n + 1)).1 0 i - (grid n).rate (c (n + 1)) 0 i := by
          simp only [e, TransportGrid.rate_eq, Pi.zero_apply, mul_sub, Finset.sum_sub_distrib]
          ring
        have feeds : ∑ d, sideFeed (D n i) h (w n i) (fun p => portLevel onto (ℓ' n) (run n).2 p -
            portLevel onto (ℓ n) (b n) p) (behind i) d =
            ∑ d, sideFeed (D n i) h (w n i) (portLevel onto (ℓ' n) (run n).2) (behind i) d -
              ∑ d, sideFeed (D n i) h (w n i) (portLevel onto (ℓ n) (b n)) (behind i) d := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun d _ => ?_
          unfold sideFeed
          cases behind i d <;> simp [mul_sub]
        beta_reduce
        rw [linear, feeds]
        have one := stepped n i
        have two := steps n n_lt i
        change (run (n + 1)).1 i - Δt * (grid n).rate (run (n + 1)).1 0 i = _ at one
        dsimp only at one two
        simp only [e]
        linear_combination one - two
      have grown : δ n ≤ δ n * Real.exp ((2 + C₀) * (n * Δt)) :=
        le_mul_of_one_le_right (nonneg n) (Real.one_le_exp (by positivity))
      have levels (p : σ) : |portLevel onto (ℓ' n) (run n).2 p - portLevel onto (ℓ n) (b n) p| ≤
          δ n * Real.exp ((2 + C₀) * (n * Δt)) := by
        unfold portLevel
        rcases opens : onto p with _ | j
        · exact (near n n_lt p opens).trans grown
        · exact tanks j (onto_mem p j opens)
      set M := δ n * Real.exp ((2 + C₀) * (n * Δt)) with M_eq
      have M_nonneg : 0 ≤ M := mul_nonneg (nonneg n) (Real.exp_nonneg _)
      have rest_pos : 0 < 1 - Δt := by linarith
      have M_le : M ≤ M / (1 - Δt) := le_div_self M_nonneg rest_pos (by linarith)
      have sites' := (laid n n_lt).abs_le_of_levels (lam_nonneg n n_lt) (conserves n n_lt)
        Δt_nonneg (by linarith) levels sites step
      have more : M / (1 - Δt) ≤ M / (1 - Δt) * (1 + Δt * C₀) :=
        le_mul_of_one_le_right (by positivity) (by nlinarith [mul_nonneg Δt_nonneg C₀_nonneg])
      have last : M / (1 - Δt) * (1 + Δt * C₀) ≤
          δ (n + 1) * Real.exp ((2 + C₀) * ((n + 1 : ℕ) * Δt)) := by
        have one := div_one_sub_le (a := (2 + C₀) * (n * Δt)) (nonneg n) Δt_nonneg Δt_le
        have two : 1 + Δt * C₀ ≤ Real.exp (Δt * C₀) := by
          linarith [Real.add_one_le_exp (Δt * C₀)]
        refine (mul_le_mul one two (by positivity) (by have := nonneg n; positivity)).trans ?_
        rw [mul_assoc, ← Real.exp_add]
        refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right (monotone n.le_succ)
          (Real.exp_nonneg _))
        push_cast
        ring_nf
      refine ⟨fun i => ((sites' i).trans more).trans last, fun j j_mem => ?_⟩
      have kept_le := (spared n n_lt).abs_kept_le (M := M / (1 - Δt)) V_nonneg
        (laid n n_lt).D_nonneg (laid n n_lt).h_pos Δt_nonneg sites' (b := x) j_mem
          ((tanks j j_mem).trans M_le)
      have difference : (run (n + 1)).2 j - b (n + 1) j = kept n j * (x j -
          Δt * takenFrom onto behind size V (D n) h (w n) e x j) := by
        have linear : takenFrom onto behind size V (D n) h (w n) e x j =
            takenFrom onto behind size V (D n) h (w n) (run (n + 1)).1 (run n).2 j -
              takenFrom onto behind size V (D n) h (w n) (c (n + 1)) (b n) j := by
          simp only [takenFrom, ← sub_div, ← mul_sub, ← Finset.sum_sub_distrib]
          congr 2
          refine Finset.sum_congr rfl fun t _ => ?_
          simp only [sideRate, e, x]
          ring
        rw [linear, exchanges n n_lt j j_mem]
        change kept n j * ((run n).2 j - Δt * takenFrom onto behind size V (D n) h (w n)
          (run (n + 1)).1 (run n).2 j) + r n j - _ = _
        simp only [x]
        ring
      rw [difference]
      exact kept_le.trans last
  have grows : Real.exp ((2 + C₀) * (n * Δt)) ≤ Real.exp ((2 + C₀) * T) := by
    have := (mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ).mpr n_le) Δt_nonneg).trans ends
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left this (by positivity))
  obtain ⟨sites, tanks⟩ := each n n_le
  exact ⟨fun i => (sites i).trans (mul_le_mul_of_nonneg_left grows (nonneg n)),
    fun j j_mem => (tanks j j_mem).trans (mul_le_mul_of_nonneg_left grows (nonneg n))⟩

end MicroSimulator.IsLaid
