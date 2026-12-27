module

public import MicroSimulator.Transport.Scheme.Jacobi /- existsUnique_isBackwardEuler -/
public import MicroSimulator.Transport.Scheme.Exchanged /- sidesOnto, ofReservoir -/
public import MicroSimulator.Transport.Scheme.Stability /- sum_sq_le_of_losses -/

/-!
# What ports send into the grid in one step

When the levels at the ports jump, the first step after the jump feeds the sites at levels that are
off by a fixed amount, however short the step is. A port feeds the site beside it in proportion to
`D / h²`, so a bound by the largest value says nothing. What matters is how far it gets. In one step
of length `Δt` a signal diffuses over a distance of about `√(D Δt)`, and this layer holds little.

`IsLaid.sum_sq_le_of_ports` says so without the layer. Let `χ` be any field between zero and one
that is one at each site beside such a port, and zero beside a port onto a reservoir, whose level
does not jump. The response of the grid to a level of one in the ports
stays near `χ` in the mean square, up to `χ` itself and to `Δt` times the squares of its slope and
of the velocity. If `χ` is the indicator of a thin layer around the ports, smoothed over its width,
both are small once the step is short enough for that width. The same bounds what the sites lose to
the reservoirs, by its squares.
-/

@[expose] public section

open MicroSimulator.Lattice (Direction)

namespace MicroSimulator.IsLaid

variable {ι σ : Type*} [Fintype ι] {grid : TransportGrid ι}
  {behind : ι → Direction → Behind ι σ} {D : ι → Direction → ℝ} {h : Fin 3 → ℝ}
  {w : ι → Direction → ℝ} {lam : ι → ℝ}

/-- The same grid without a loss inside the sites. -/
private theorem exists_lossless (laid : IsLaid grid behind D h w lam) :
    ∃ grid' : TransportGrid ι, IsLaid grid' behind D h w 0 ∧ grid'.k = grid.k ∧
      grid'.u = grid.u ∧ ∀ i, grid.lam i = lam i + grid'.lam i := by
  refine ⟨{ grid with
    lam := fun i => ∑ d, sideLoss (D i) h (w i) (behind i) d
    lam_nonneg := fun i => Finset.sum_nonneg fun d _ => ?_ },
    { laid with
      lam_eq := fun i => by simp }, rfl, rfl, laid.lam_eq⟩
  have := laid.D_nonneg i d
  have := laid.h_pos d.1
  unfold sideLoss
  split <;> positivity

/-- What a side carries between two sites with nearly the same share of a signal. -/
private theorem sq_sideRate_le {D D₁ α h w a b s : ℝ} (α_pos : 0 < α) (D_ge : α ≤ D) (D_le : D ≤ D₁)
    (h_pos : 0 < h) (a_mem : a ∈ Set.Icc (0 : ℝ) 1) (b_mem : b ∈ Set.Icc (0 : ℝ) 1)
    (slow : |b - a| ≤ s * h) :
    sideRate D h w a b ^ 2 ≤ D / h ^ 2 * (2 * D₁ * s ^ 2 + 2 * w ^ 2 / α) := by
  have D_pos : 0 < D := α_pos.trans_le D_ge
  let f := max w 0 * a - max (-w) 0 * b
  have f_sq : f ^ 2 ≤ w ^ 2 := by
    rcases le_total w 0 with neg | pos
    · have : f = w * b := by simp [f, max_eq_right neg, max_eq_left (neg_nonneg.mpr neg)]
      rw [this, mul_pow]
      exact mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ b_mem.1 b_mem.2)
    · have : f = w * a := by simp [f, max_eq_left pos, max_eq_right (neg_nonpos.mpr pos)]
      rw [this, mul_pow]
      exact mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ a_mem.1 a_mem.2)
  have t_sq : (b - a) ^ 2 ≤ s ^ 2 * h ^ 2 := by
    rw [← sq_abs, ← mul_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) slow 2
  have split : sideRate D h w a b = D / h ^ 2 * (b - a) - f / h := by
    unfold sideRate
    simp only [f]
    ring
  have one : (D / h ^ 2 * (b - a)) ^ 2 ≤ D / h ^ 2 * (D₁ * s ^ 2) := by
    calc (D / h ^ 2 * (b - a)) ^ 2 = D / h ^ 2 * (D / h ^ 2 * (b - a) ^ 2) := by ring
      _ ≤ D / h ^ 2 * (D / h ^ 2 * (s ^ 2 * h ^ 2)) := by gcongr
      _ = D / h ^ 2 * (D * s ^ 2) := by field_simp
      _ ≤ _ := by gcongr
  have two : (f / h) ^ 2 ≤ D / h ^ 2 * (w ^ 2 / α) := by
    calc (f / h) ^ 2 ≤ w ^ 2 / h ^ 2 := by rw [div_pow]; gcongr
      _ = α / h ^ 2 * (w ^ 2 / α) := by field_simp
      _ ≤ _ := by gcongr
  rw [split]
  have three : 2 * w ^ 2 / α = 2 * (w ^ 2 / α) := by ring
  rw [three]
  nlinarith [sq_nonneg (D / h ^ 2 * (b - a) + f / h)]

omit [Fintype ι] in
/-- What a port at the level one gives to a site that is full. -/
private theorem feed_sub_loss {D : Direction → ℝ} {w : Direction → ℝ}
    {behind : Direction → Behind ι σ} {d : Direction} {p : σ} (here : behind d = .port p) :
    sideFeed D h w (fun _ => 1) behind d - sideLoss D h w behind d = -(w d / h d.1) := by
  have parts := max_zero_sub_max_neg_zero_eq_self (w d)
  simp only [sideFeed, sideLoss, here, mul_one]
  linear_combination (-1 / h d.1) * parts

/-- What a site loses through a side to a reservoir, per unit of its concentration. -/
noncomputable def tankLoss (onto : σ → Option ℕ) (D : Direction → ℝ) (h : Fin 3 → ℝ)
    (w : Direction → ℝ) (behind : Direction → Behind ι σ) (d : Direction) : ℝ :=
  ofReservoir onto (fun _ => D d / h d.1 ^ 2 + max (w d) 0 / h d.1) (behind d)

open Classical in
/-- The level that is one at each port but those onto reservoirs. -/
private noncomputable def one (onto : σ → Option ℕ) (p : σ) : ℝ := if onto p = none then 1 else 0

/-- **The response of a grid to a level of one in the ports** over a step from nothing, where no
signal is lost inside the sites, and the ports onto reservoirs are at zero. -/
private theorem sum_sq_le_of_ones (laid : IsLaid grid behind D h w 0) {α D₁ : ℝ} (α_pos : 0 < α)
    (D_ge : ∀ i d, α ≤ D i d) (D_le : ∀ i d, D i d ≤ D₁)
    (conserves : ∀ i, -1 ≤ ∑ d, w i d / h d.1) {Δt s : ℝ} (Δt_nonneg : 0 ≤ Δt) (Δt_le : Δt ≤ 1 / 2)
    {onto : σ → Option ℕ} {χ c : ι → ℝ} (χ_mem : ∀ i, χ i ∈ Set.Icc (0 : ℝ) 1)
    (full : ∀ i d p, behind i d = .port p → χ i = one onto p)
    (slow : ∀ i j d, behind i d = .site j → |χ j - χ i| ≤ s * h d.1)
    (step : grid.IsBackwardEuler Δt 0
      (fun i => ∑ d, sideFeed (D i) h (w i) (one onto) (behind i) d) c) :
    ∑ i, c i ^ 2 + Δt * ∑ i, (∑ d, tankLoss onto (D i) h (w i) (behind i) d) * c i ^ 2 ≤
      7 * ∑ i, χ i ^ 2 + 5 * Δt * ∑ i, ∑ d, (2 * D₁ * s ^ 2 + 2 * w i d ^ 2 / α) := by
  classical
  let F (i : ι) (d : Direction) : ℝ := 2 * D₁ * s ^ 2 + 2 * w i d ^ 2 / α
  have D₁_nonneg (i : ι) (d) : 0 ≤ D₁ := α_pos.le.trans ((D_ge i d).trans (D_le i d))
  have F_nonneg (i d) : 0 ≤ F i d := by
    have := D₁_nonneg i d
    positivity
  let a (i j : ι) : ℝ := grid.k i j * (χ j - χ i) - grid.upwindFlux χ i j
  let A (i j : ι) : ℝ := ∑ d, if behind i d = .site j then F i d else 0
  let opens (i : ι) (d : Direction) : Prop := ∃ p, behind i d = .port p ∧ onto p = none
  let q (i : ι) : ℝ := ∑ d, tankLoss onto (D i) h (w i) (behind i) d
  let p (i : ι) : ℝ := ∑ d, if opens i d then -(w i d / h d.1) else 0
  let P (i : ι) : ℝ := ∑ d, if opens i d then F i d else 0
  have p_eq (i : ι) : p i = ∑ d, sideFeed (D i) h (w i) (one onto) (behind i) d -
      grid.lam i * χ i := by
    rw [laid.lam_eq i, Pi.zero_apply, zero_add, Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun d _ => ?_
    cases there : behind i d with
    | port r =>
      by_cases stated : onto r = none
      · have := feed_sub_loss (D := D i) (h := h) (w := w i) there
        simp only [sideFeed, there] at this ⊢
        simp only [opens, there, full i d r there, one, stated, ite_true, mul_one]
        simpa [stated] using this.symm
      · simp [opens, there, full i d r there, one, stated, sideFeed]
    | site j => simp [opens, there, sideFeed, sideLoss]
    | wall => simp [opens, there, sideFeed, sideLoss]
  -- what is lost to the reservoirs is not spent
  have split (i : ι) : grid.lam i - q i =
      ∑ d, if opens i d then sideLoss (D i) h (w i) (behind i) d else 0 := by
    rw [laid.lam_eq i, Pi.zero_apply, zero_add, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun d _ => ?_
    cases there : behind i d with
    | port r =>
      rcases stated : onto r with _ | j <;>
        simp [opens, there, stated, tankLoss, ofReservoir, sideLoss]
    | site j => simp [opens, there, tankLoss, ofReservoir, sideLoss]
    | wall => simp [opens, there, tankLoss, ofReservoir, sideLoss]
  have loss_nonneg (i d) : 0 ≤ sideLoss (D i) h (w i) (behind i) d := by
    have := laid.D_nonneg i d
    have := laid.h_pos d.1
    unfold sideLoss
    split <;> positivity
  have tank_nonneg (i d) : 0 ≤ tankLoss onto (D i) h (w i) (behind i) d := by
    have := laid.D_nonneg i d
    have := laid.h_pos d.1
    unfold tankLoss ofReservoir
    rcases behind i d with j | r | _
    · exact le_rfl
    · rcases stated : onto r with _ | j
      · simp [stated]
      · simp only [stated, Option.elim_some]
        positivity
    · exact le_rfl
  have q_χ (i : ι) : q i * χ i = 0 := by
    simp only [q]
    rw [Finset.sum_mul]
    refine Finset.sum_eq_zero fun d _ => ?_
    cases there : behind i d with
    | port r => rcases stated : onto r with _ | j <;>
        simp [there, stated, tankLoss, ofReservoir, full i d r there, one]
    | site j => simp [there, tankLoss, ofReservoir]
    | wall => simp [there, tankLoss, ofReservoir]
  have squares := TransportGrid.sum_sq_le_of_losses (grid := grid) (e := fun i => c i - χ i)
    (b := fun i => -χ i) (a := a) (A := A) (p := p) (P := P) (q := q) (δ := 1) Δt_nonneg
    (fun i => (conserves i).trans (laid.sum_le_outflow (fun _ => le_rfl) i))
    (fun i j => by
      simp only [a]
      rw [grid.upwindFlux_antisymm, grid.k_symm]
      ring)
    (fun i j => Finset.sum_nonneg fun d _ => by split_ifs; exacts [F_nonneg i d, le_rfl])
    (fun i => Finset.sum_nonneg fun d _ => by split_ifs; exacts [F_nonneg i d, le_rfl])
    (fun i => sub_nonneg.mp ((split i).symm ▸ Finset.sum_nonneg fun d _ => by
      split_ifs; exacts [loss_nonneg i d, le_rfl]))
    (fun i j => by
      simp only [a, A]
      rw [laid.pair_eq, laid.k_eq]
      refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun d _ => ?_) (fun d _ => ?_)
        fun d _ => ?_
      · have := laid.D_nonneg i d
        have := laid.h_pos d.1
        split_ifs <;> positivity
      · split_ifs
        exacts [F_nonneg i d, le_rfl]
      · split_ifs with there
        · exact sq_sideRate_le α_pos (D_ge i d) (D_le i d) (laid.h_pos _) (χ_mem i) (χ_mem j)
            (slow i j d there)
        · simp)
    (fun i => by
      rw [split]
      simp only [p, P]
      refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun d _ => ?_) (fun d _ => ?_)
        fun d _ => ?_
      · split_ifs
        exacts [loss_nonneg i d, le_rfl]
      · split_ifs
        exacts [F_nonneg i d, le_rfl]
      · by_cases here : opens i d
        · rw [ite_eq_left here, ite_eq_left here, ite_eq_left here]
          obtain ⟨r, r_eq, -⟩ := here
          have h_pos := laid.h_pos d.1
          have := D₁_nonneg i d
          simp only [sideLoss, r_eq]
          calc (-(w i d / h d.1)) ^ 2 = α / h d.1 ^ 2 * (w i d ^ 2 / α) := by field_simp
            _ ≤ (D i d / h d.1 ^ 2 + max (w i d) 0 / h d.1) * F i d := by
              refine mul_le_mul ?_ ?_ (by positivity) ?_
              · have := D_ge i d
                exact (by gcongr : α / h d.1 ^ 2 ≤ D i d / h d.1 ^ 2).trans
                  (le_add_of_nonneg_right (by positivity))
              · have : 0 ≤ w i d ^ 2 / α := by positivity
                have : 0 ≤ 2 * D₁ * s ^ 2 := by positivity
                simp only [F, mul_div_assoc]
                linarith
              · have := laid.D_nonneg i d
                positivity
        · simp [here])
    (fun i => by
      have solved := step i
      have linear : grid.rate (fun i => c i - χ i) 0 i = grid.rate c 0 i - grid.rate χ 0 i := by
        simp only [TransportGrid.rate_eq, Pi.zero_apply, mul_sub, Finset.sum_sub_distrib]
        ring
      have own : grid.rate χ 0 i = ∑ j, a i j - grid.lam i * χ i := by
        simp [TransportGrid.rate, a]
      rw [linear, own, p_eq]
      simp only [Pi.zero_apply] at solved
      linear_combination solved)
  have total : ∑ i, ∑ j, A i j + ∑ i, P i ≤ ∑ i, ∑ d, F i d := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    simp only [A, P]
    rw [Finset.sum_comm, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun d _ => ?_
    cases there : behind i d with
    | port r =>
      by_cases stated : onto r = none
      · simp [opens, there, stated]
      · simpa [opens, there, stated] using F_nonneg i d
    | site j => simp [opens, there]
    | wall => simpa [opens, there] using F_nonneg i d
  set E := ∑ i, (c i - χ i) ^ 2
  set X := ∑ i, χ i ^ 2 with X_eq
  have E_nonneg : 0 ≤ E := Finset.sum_nonneg fun i _ => sq_nonneg _
  have given := mul_le_mul_of_nonneg_left total Δt_nonneg
  have half := mul_le_mul_of_nonneg_right Δt_le E_nonneg
  have tanks_eq : ∑ i, q i * (c i - χ i) ^ 2 = ∑ i, q i * c i ^ 2 :=
    Finset.sum_congr rfl fun i _ => by linear_combination (χ i - 2 * c i) * q_χ i
  have tanks_nonneg : 0 ≤ Δt * ∑ i, q i * c i ^ 2 := mul_nonneg Δt_nonneg
    (Finset.sum_nonneg fun i _ => mul_nonneg (Finset.sum_nonneg fun d _ => tank_nonneg i d)
      (sq_nonneg _))
  simp only [neg_sq] at squares
  rw [tanks_eq] at squares
  have parts : ∑ i, c i ^ 2 ≤ 2 * E + 2 * X := by
    simp only [E, X, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ => by nlinarith [sq_nonneg (c i - 2 * χ i)]
  change _ + Δt * ∑ i, q i * c i ^ 2 ≤ 7 * X + 5 * Δt * ∑ i, ∑ d, F i d
  linarith

/-- **What the ports send into the grid in one step** from nothing, at levels of at most `Λ`, where
those onto reservoirs are at zero. The field `χ` lies between zero and one, and is one beside a port
and zero beside one onto a reservoir. Between two sites it changes by at most `s` times their
distance. -/
theorem sum_sq_le_of_ports (laid : IsLaid grid behind D h w lam) (lam_nonneg : ∀ i, 0 ≤ lam i)
    {α D₁ : ℝ} (α_pos : 0 < α) (D_ge : ∀ i d, α ≤ D i d) (D_le : ∀ i d, D i d ≤ D₁)
    (conserves : ∀ i, -1 ≤ ∑ d, w i d / h d.1) {Δt s Λ : ℝ} (Δt_nonneg : 0 ≤ Δt)
    (Δt_le : Δt ≤ 1 / 2) {onto : σ → Option ℕ} {χ c : ι → ℝ}
    (χ_mem : ∀ i, χ i ∈ Set.Icc (0 : ℝ) 1)
    (full : ∀ i d p, behind i d = .port p → onto p = none → χ i = 1)
    (clear : ∀ i d p, behind i d = .port p → onto p ≠ none → χ i = 0)
    (slow : ∀ i j d, behind i d = .site j → |χ j - χ i| ≤ s * h d.1)
    {ℓ : σ → ℝ} (Λ_nonneg : 0 ≤ Λ) (ℓ_le : ∀ p, onto p = none → |ℓ p| ≤ Λ)
    (still : ∀ p, onto p ≠ none → ℓ p = 0) (step : grid.IsBackwardEuler Δt 0
      (fun i => ∑ d, sideFeed (D i) h (w i) ℓ (behind i) d) c) :
    ∑ i, c i ^ 2 + Δt * ∑ i, (∑ d, tankLoss onto (D i) h (w i) (behind i) d) * c i ^ 2 ≤
      Λ ^ 2 * (7 * ∑ i, χ i ^ 2 +
        5 * Δt * ∑ i, ∑ d, (2 * D₁ * s ^ 2 + 2 * w i d ^ 2 / α)) := by
  have one_nonneg (p : σ) : 0 ≤ one onto p := by unfold one; split_ifs <;> norm_num
  obtain ⟨grid', laid', k_eq, u_eq, lam_eq⟩ := laid.exists_lossless
  let feed (ℓ : σ → ℝ) (i : ι) : ℝ := ∑ d, sideFeed (D i) h (w i) ℓ (behind i) d
  obtain ⟨y, y_step⟩ := (grid'.existsUnique_isBackwardEuler Δt_nonneg 0 (feed (one onto))).exists
  have gives (i d) {t : ℝ} (t_nonneg : 0 ≤ t) (p : σ) (le : -t ≤ ℓ p) :
      0 ≤ (D i d / h d.1 ^ 2 + max (-w i d) 0 / h d.1) * (t + ℓ p) := by
    have := laid.D_nonneg i d
    have := laid.h_pos d.1
    have : 0 ≤ t + ℓ p := by linarith
    positivity
  have y_nonneg := y_step.nonneg Δt_nonneg (fun _ => le_rfl) fun i =>
    Finset.sum_nonneg fun d _ => by
      have := laid.D_nonneg i d
      have := laid.h_pos d.1
      unfold sideFeed
      split
      · exact mul_nonneg (by positivity) (one_nonneg _)
      · exact le_rfl
  -- the response to the level `Λ` is above that to the levels, in either sign
  have above (r : ℝ) (sign : |r| = 1) (i : ι) : 0 ≤ Λ * y i + r * c i := by
    refine TransportGrid.IsBackwardEuler.nonneg (grid := grid) (Δt := Δt) (c := 0)
      (s := fun i => Λ * lam i * y i + (Λ * feed (one onto) i + r * feed ℓ i))
      (c' := fun i => Λ * y i + r * c i) (fun i => ?_) Δt_nonneg (fun _ => le_rfl) (fun i => ?_) i
    · have one := y_step i
      have two := step i
      have rates : grid.rate (fun i => Λ * y i + r * c i) 0 i =
          Λ * (grid'.rate y 0 i - lam i * y i) + r * grid.rate c 0 i := by
        simp only [TransportGrid.rate, TransportGrid.upwindFlux, k_eq, u_eq, lam_eq,
          Pi.zero_apply, add_zero, mul_add, mul_sub, Finset.mul_sum, Finset.sum_add_distrib,
          Finset.sum_sub_distrib]
        ring_nf
        simp only [← Finset.mul_sum, ← Finset.sum_mul]
        ring_nf
      beta_reduce
      rw [rates]
      simp only [Pi.zero_apply] at one two ⊢
      change _ = 0 + Δt * feed ℓ i at two
      linear_combination Λ * one + r * two
    · refine add_nonneg (mul_nonneg (mul_nonneg Λ_nonneg (lam_nonneg i)) (y_nonneg i)) ?_
      simp only [feed]
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_nonneg fun d _ => ?_
      unfold sideFeed
      cases behind i d with
      | port p =>
        have := laid.D_nonneg i d
        have := laid.h_pos d.1
        have : 0 ≤ Λ * one onto p + r * ℓ p := by
          by_cases stated : onto p = none
          · have : -Λ ≤ r * ℓ p :=
              (abs_le.mp (by rw [abs_mul, sign, one_mul]; exact ℓ_le p stated)).1
            simp only [one, stated, ite_true]
            linarith
          · simp [one, stated, still p stated]
        have : 0 ≤ (D i d / h d.1 ^ 2 + max (-w i d) 0 / h d.1) *
          (Λ * one onto p + r * ℓ p) := by positivity
        dsimp only
        linarith
      | site j => simp
      | wall => simp
  have each (i : ι) : c i ^ 2 ≤ Λ ^ 2 * y i ^ 2 := by
    rw [← mul_pow]
    exact sq_le_sq' (by linarith [above 1 (by simp) i]) (by linarith [above (-1) (by simp) i])
  have lost_nonneg (i : ι) : 0 ≤ ∑ d, tankLoss onto (D i) h (w i) (behind i) d :=
    Finset.sum_nonneg fun d _ => by
      have := laid.D_nonneg i d
      have := laid.h_pos d.1
      unfold tankLoss ofReservoir
      rcases behind i d with j | p | _
      · exact le_rfl
      · rcases stated : onto p with _ | j
        · simp [stated]
        · simp only [stated, Option.elim_some]
          positivity
      · exact le_rfl
  have own := laid'.sum_sq_le_of_ones (onto := onto) α_pos D_ge D_le conserves Δt_nonneg Δt_le
    χ_mem (fun i d p here => by
      by_cases stated : onto p = none
      · simp [one, stated, full i d p here stated]
      · simp [one, stated, clear i d p here stated]) slow y_step
  refine le_trans ?_ (mul_le_mul_of_nonneg_left own (sq_nonneg Λ))
  have tanks := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) =>
    mul_le_mul_of_nonneg_left (each i) (lost_nonneg i)
  have sites := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => each i
  rw [← Finset.mul_sum] at sites
  have same : ∑ i, (∑ d, tankLoss onto (D i) h (w i) (behind i) d) * (Λ ^ 2 * y i ^ 2) =
      Λ ^ 2 * ∑ i, (∑ d, tankLoss onto (D i) h (w i) (behind i) d) * y i ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [same] at tanks
  linarith [mul_le_mul_of_nonneg_left tanks Δt_nonneg]

end MicroSimulator.IsLaid
