module

public import MicroSimulator.Transport.Scheme.Laid /- IsLaid -/

/-!
# A course that misses the fluxes a little

A run of the scheme is compared with a course of values at the sites. The course changes by what a
flux of its own brings through the sides of each site, and the scheme changes the same values by
another. Where the course comes from a signal near a corner, the two fluxes are near each other in
the mean square and at no single side.

Let `x_id` be the difference of the two at the side `d` of the site `i`. It is opposite on the two
sides of a face and nothing at a wall. Over a step the errors `e` of the run then satisfy

  `(1 - Δt δ) Σ_i e_i'² ≤ Σ_i (e_i + Δt ρ_i)² + Δt / α · Σ_i Σ_d x_id²`,

`IsLaid.sum_sq_le`, where `ρ` is what else the equations of the step fail by and `α` the
least diffusivity. No spacing divides the `x_id`, so the errors of the run are small where the sums
of the `x_id²` over the sites and the steps are.
-/

@[expose] public section

open MicroSimulator.Lattice (Direction)

namespace MicroSimulator.IsLaid

variable {ι σ : Type*} [Fintype ι] {grid : TransportGrid ι} {behind : ι → Direction → Behind ι σ}
  {D : ι → Direction → ℝ} {h : Fin 3 → ℝ} {w : ι → Direction → ℝ} {lam : ι → ℝ}

open Classical in
/-- **The squares of a step** in which the flux through each side is off by `x`. -/
theorem sum_sq_le_of_sides (laid : IsLaid grid behind D h w lam) {α : ℝ} (α_pos : 0 < α)
    (D_ge : ∀ i d, α ≤ D i d)
    (lam_nonneg : ∀ i, 0 ≤ lam i) {Δt δ : ℝ} (Δt_nonneg : 0 ≤ Δt)
    (conserves : ∀ i, -δ ≤ ∑ d, w i d / h d.1) {x : ι → Direction → ℝ}
    (opposite : ∀ i j d, behind i d = .site j → x j (d.1, !d.2) = -x i d)
    (closed : ∀ i d, behind i d = .wall → x i d = 0) {e b : ι → ℝ}
    (step : ∀ i, e i - Δt * grid.rate e 0 i = b i + Δt * ∑ d, x i d / h d.1) :
    (1 - Δt * δ) * ∑ i, e i ^ 2 ≤ ∑ i, b i ^ 2 + Δt * ((∑ i, ∑ d, x i d ^ 2) / α) := by
  let ported (i : ι) (d : Direction) : Prop := ∃ p, behind i d = .port p
  -- what is missed between two sites, and at the ports of one
  let a (i j : ι) : ℝ := ∑ d, if behind i d = .site j then x i d / h d.1 else 0
  let A (i j : ι) : ℝ := ∑ d, if behind i d = .site j then x i d ^ 2 / α else 0
  let p (i : ι) : ℝ := ∑ d, if ported i d then x i d / h d.1 else 0
  let P (i : ι) : ℝ := ∑ d, if ported i d then x i d ^ 2 / α else 0
  have each (f : ι → Direction → ℝ) (none : ∀ i d, behind i d = .wall → f i d = 0) (i : ι) :
      ∑ j, (∑ d, if behind i d = .site j then f i d else 0) +
        ∑ d, (if ported i d then f i d else 0) = ∑ d, f i d := by
    rw [Finset.sum_comm, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun d _ => ?_
    rcases here : behind i d with j | q | _
    · simp [ported, here]
    · simp [ported, here]
    · simp [ported, here, none i d here]
  have only {i j : ι} {d : Direction} (there : behind i d = .site j) (f : Direction → ℝ) :
      (∑ e, if behind i e = .site j then f e else 0) = f d := by
    rw [Finset.sum_eq_single d (fun e _ other => ite_eq_right fun here =>
      other (laid.once i j e d here there)) (by simp), ite_eq_left there]
  have a_antisymm (i j : ι) : a i j = -a j i := by
    by_cases shared : ∃ d, behind i d = .site j
    · obtain ⟨d, there⟩ := shared
      simp only [a, only there, only (laid.back i j d there), opposite i j d there]
      ring
    · have shared' : ¬∃ d, behind j d = .site i := fun ⟨d, there⟩ =>
        shared ⟨_, laid.back j i d there⟩
      push Not at shared shared'
      simp [a, shared, shared']
  have a_le (i j : ι) : a i j ^ 2 ≤ grid.k i j * A i j := by
    rw [laid.k_eq]
    by_cases shared : ∃ d, behind i d = .site j
    · obtain ⟨d, there⟩ := shared
      simp only [a, A, only there]
      have := laid.h_pos d.1
      refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (D_ge i d) (sq_nonneg (h d.1))) (by positivity))
      field_simp
    · push Not at shared
      simp [a, A, shared]
  have p_le (i : ι) : p i ^ 2 ≤ grid.lam i * P i := by
    have conductance : ∑ d, (if ported i d then α / h d.1 ^ 2 else 0) ≤ grid.lam i := by
      rw [laid.lam_eq]
      refine le_add_of_nonneg_of_le (lam_nonneg i) (Finset.sum_le_sum fun d _ => ?_)
      have := laid.h_pos d.1
      rcases here : behind i d with j | q | _
      · simp [ported, sideLoss, here]
      · simp only [ported, sideLoss, here, Behind.port.injEq, exists_eq', ↓reduceIte]
        exact le_add_of_le_of_nonneg (div_le_div_of_nonneg_right (D_ge i d) (sq_nonneg _))
          (by positivity)
      · simp [ported, sideLoss, here]
    have P_nonneg : 0 ≤ P i := Finset.sum_nonneg fun d _ => by split_ifs <;> positivity
    refine (Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ (fun d _ => ?_) (fun d _ => ?_)
      fun d _ => ?_).trans (mul_le_mul_of_nonneg_right conductance P_nonneg)
    · split_ifs <;> positivity
    · split_ifs <;> positivity
    · have := laid.h_pos d.1
      split_ifs
      · exact le_of_eq (by field_simp)
      · simp
  have squares := TransportGrid.sum_sq_le_of_defect (a := a) (A := A) (p := p) (P := P) (b := b)
    Δt_nonneg (fun i => (conserves i).trans (laid.sum_le_outflow lam_nonneg i)) a_antisymm
      (fun i j => Finset.sum_nonneg fun d _ => by split_ifs <;> positivity)
        (fun i => Finset.sum_nonneg fun d _ => by split_ifs <;> positivity) a_le p_le fun i => by
      rw [step i, ← each (fun i d => x i d / h d.1) (fun i d here => by simp [closed i d here]) i]
  refine squares.trans_eq ?_
  rw [← Finset.sum_add_distrib, Finset.sum_div]
  congr 2
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_div]
  exact each (fun i d => x i d ^ 2 / α) (fun i d here => by simp [closed i d here]) i

/-- **The error of a step** against a course whose values at the sites change by what the fluxes `y`
bring through the sides, and by `r` besides. The run fails the equations of the step by `f`. -/
theorem sum_sq_le (laid : IsLaid grid behind D h w lam) {α : ℝ} (α_pos : 0 < α)
    (D_ge : ∀ i d, α ≤ D i d) (lam_nonneg : ∀ i, 0 ≤ lam i) {Δt δ : ℝ} (Δt_pos : 0 < Δt)
    (conserves : ∀ i, -δ ≤ ∑ d, w i d / h d.1) {level : σ → ℝ} {c c' φ φ' m f r : ι → ℝ}
    {y : ι → Direction → ℝ}
    (step : ∀ i, (c' i - c i) / Δt =
      grid.rate c' (fun j => m j + ∑ d, sideFeed (D j) h (w j) level (behind j) d) i + f i)
    (course : ∀ i, (φ' i - φ i) / Δt = ∑ d, y i d / h d.1 + r i)
    (opposite : ∀ i j d, behind i d = .site j → y j (d.1, !d.2) = -y i d)
    (closed : ∀ i d, behind i d = .wall → y i d = 0) :
    (1 - Δt * δ) * ∑ i, (c' i - φ' i) ^ 2 ≤
      ∑ i, (c i - φ i + Δt * (m i - lam i * φ' i + f i - r i)) ^ 2 +
        Δt * ((∑ i, ∑ d, (h d.1 * sideRate (D i d) (h d.1) (w i d) (φ' i)
          ((behind i d).value φ' level (φ' i)) - y i d) ^ 2) / α) := by
  classical
  have only {i j : ι} {d : Direction} (there : behind i d = .site j) (f : Direction → ℝ) :
      (∑ e, if behind i e = .site j then f e else 0) = f d := by
    rw [Finset.sum_eq_single d (fun e _ other => ite_eq_right fun here =>
      other (laid.once i j e d here there)) (by simp), ite_eq_left there]
  refine laid.sum_sq_le_of_sides α_pos D_ge lam_nonneg Δt_pos.le conserves
    (x := fun i d => h d.1 * sideRate (D i d) (h d.1) (w i d) (φ' i)
      ((behind i d).value φ' level (φ' i)) - y i d) (fun i j d there => ?_)
        (fun i d here => ?_) (e := fun i => c' i - φ' i) fun i => ?_
  · have back := laid.back i j d there
    have h_pos := laid.h_pos d.1
    have conducts : D j (d.1, !d.2) = D i d := by
      have := grid.k_symm i j
      rw [laid.k_eq, laid.k_eq, only there, only back] at this
      exact ((div_left_inj' (by positivity)).mp this).symm
    have carries : w j (d.1, !d.2) = -w i d := by
      have := grid.u_antisymm j i
      rw [laid.u_eq, laid.u_eq, only there, only back, ← neg_div] at this
      exact (div_left_inj' h_pos.ne').mp this
    simp only [there, back, Behind.value, conducts, carries, opposite i j d there, sideRate,
      neg_neg]
    ring
  · simp [here, Behind.value, sideRate, laid.still i d here, closed i d here]
  · have run := step i
    have own := course i
    rw [div_eq_iff Δt_pos.ne'] at run own
    have scheme := laid.rate_eq φ' m level i
    have difference :
        grid.rate c' (fun j => m j + ∑ d, sideFeed (D j) h (w j) level (behind j) d) i -
        grid.rate φ' (fun j => m j + ∑ d, sideFeed (D j) h (w j) level (behind j) d) i =
          grid.rate (fun i => c' i - φ' i) 0 i := by
      rw [grid.rate_eq, grid.rate_eq, grid.rate_eq, Pi.zero_apply]
      simp only [mul_sub, Finset.sum_sub_distrib]
      ring
    have parts : ∑ d, (h d.1 * sideRate (D i d) (h d.1) (w i d) (φ' i)
        ((behind i d).value φ' level (φ' i)) - y i d) / h d.1 =
          ∑ d, sideRate (D i d) (h d.1) (w i d) (φ' i) ((behind i d).value φ' level (φ' i)) -
            ∑ d, y i d / h d.1 := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun d _ => ?_
      have := laid.h_pos d.1
      field_simp
    rw [parts, ← difference, scheme]
    linear_combination run - own

end MicroSimulator.IsLaid
