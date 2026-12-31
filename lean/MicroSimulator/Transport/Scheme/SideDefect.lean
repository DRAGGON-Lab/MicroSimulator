module

public import MicroSimulator.Transport.Scheme.Exchanged /- IsExchanged, reservoir_sq_le -/

/-!
# A course that misses the fluxes a little

A run of the scheme is compared with a course of values at the sites. The course changes by what a
flux of its own brings through the sides of each site, and the scheme changes the same values by
another. Where the course comes from a signal near a corner, the two fluxes are near each other in
the mean square and at no single side.

Let `x_id` be the difference of the two at the side `d` of the site `i`. It is opposite on the two
sides of a face and nothing at a wall. Over a step the errors `e` of the run then satisfy

  `(1 - Δt δ) Σ_i e_i'² ≤ Σ_i (e_i + Δt ρ_i)² + Δt / α · Σ_i Σ_d x_id²`,

where `ρ` is what else the equations of the step fail by and `α` the least diffusivity. No spacing
divides the `x_id`, so the errors of the run are small where the sums of the `x_id²` over the sites
and the steps are.

`IsLaid.sum_sq_le` says so of the sites and the reservoirs behind the ports together. The square of
the error of a level counts there with the volume of its reservoir.
-/

@[expose] public section

open MicroSimulator.Lattice (Direction)

namespace MicroSimulator.IsLaid

variable {ι σ : Type*} [Fintype ι] {grid : TransportGrid ι} {behind : ι → Direction → Behind ι σ}
  {D : ι → Direction → ℝ} {h : Fin 3 → ℝ} {w : ι → Direction → ℝ} {lam : ι → ℝ}

/-- **What a side adds to the squares** in a step, for the errors `e` of the sites and `ε` of the
levels, where the flux through the side is off by `x` besides. -/
noncomputable def sideSquare (behind : ι → Direction → Behind ι σ) (α : ℝ) (D : ι → Direction → ℝ)
    (h : Fin 3 → ℝ) (w x : ι → Direction → ℝ) (e : ι → ℝ) (ε : σ → ℝ) (i : ι) (d : Direction) : ℝ :=
  match behind i d with
  | .site _ => x i d ^ 2 / α
  | .port p => 2 * (e i * (sideRate (D i d) (h d.1) (w i d) (e i) (ε p) + x i d / h d.1) +
      w i d / h d.1 / 2 * e i ^ 2)
  | .wall => 0

open Classical in
/-- **The squares of a step** in which the flux through each side is off by `x`, and the levels at
the ports by `ε`. -/
theorem sum_sq_le_of_sides (laid : IsLaid grid behind D h w lam) {α : ℝ} (α_pos : 0 < α)
    (D_ge : ∀ i d, α ≤ D i d)
    (lam_nonneg : ∀ i, 0 ≤ lam i) {Δt δ : ℝ} (Δt_nonneg : 0 ≤ Δt)
    (conserves : ∀ i, -δ ≤ ∑ d, w i d / h d.1) {x : ι → Direction → ℝ}
    (opposite : ∀ i j d, behind i d = .site j → x j (d.1, !d.2) = -x i d)
    (closed : ∀ i d, behind i d = .wall → x i d = 0) {e b : ι → ℝ} {ε : σ → ℝ}
    (step : ∀ i, e i - Δt * grid.rate e 0 i = b i +
      Δt * ∑ d, (x i d / h d.1 + sideFeed (D i) h (w i) ε (behind i) d)) :
    (1 - Δt * δ) * ∑ i, e i ^ 2 ≤ ∑ i, b i ^ 2 +
      Δt * ∑ i, ∑ d, sideSquare behind α D h w x e ε i d := by
  let ported (i : ι) (d : Direction) : Prop := ∃ p, behind i d = .port p
  -- what is missed between two sites, and at the ports of one
  let a (i j : ι) : ℝ := ∑ d, if behind i d = .site j then x i d / h d.1 else 0
  let A (i j : ι) : ℝ := ∑ d, if behind i d = .site j then x i d ^ 2 / α else 0
  let given (i : ι) (d : Direction) : ℝ := x i d / h d.1 + sideFeed (D i) h (w i) ε (behind i) d
  let p (i : ι) : ℝ := ∑ d, if ported i d then given i d else 0
  have each (f : ι → Direction → ℝ) (i : ι) (none : ∀ d, behind i d = .wall → f i d = 0) :
      ∑ j, (∑ d, if behind i d = .site j then f i d else 0) =
        ∑ d, (f i d - if ported i d then f i d else 0) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d _ => ?_
    rcases here : behind i d with j | q | _
    · simp [ported, here]
    · simp [ported, here]
    · simp [ported, here, none d here]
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
  have squares := TransportGrid.sum_sq_le_of_defect (a := a) (A := A) (p := p) (b := b)
    Δt_nonneg a_antisymm (fun i j => Finset.sum_nonneg fun d _ => by split_ifs <;> positivity)
      a_le fun i => by
        have passed (d : Direction) : given i d =
            (x i d / h d.1 - if ported i d then x i d / h d.1 else 0) +
              if ported i d then given i d else 0 := by
          rcases here : behind i d with j | q | _
          · simp [given, ported, here, sideFeed]
          · simp [given, ported, here]
          · simp [given, ported, here, sideFeed, closed i d here]
        rw [step i, each (fun i d => x i d / h d.1) i fun d here => by simp [closed i d here],
          ← Finset.sum_add_distrib]
        exact congrArg (b i + Δt * ·) (Finset.sum_congr rfl fun d _ => passed d)
  have sides : ∑ i, ∑ j, A i j + ∑ i, (2 * (e i * p i) -
      (grid.outflow i + 2 * grid.lam i) * e i ^ 2) ≤
        ∑ i, ∑ d, sideSquare behind α D h w x e ε i d + δ * ∑ i, e i ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    have runs : grid.outflow i =
        ∑ d, (w i d / h d.1 - if ported i d then w i d / h d.1 else 0) := by
      rw [← each (fun i d => w i d / h d.1) i fun d here => by simp [laid.still i d here]]
      exact Finset.sum_congr rfl fun j _ => laid.u_eq i j
    have spent : ∑ j, A i j =
        ∑ d, (x i d ^ 2 / α - if ported i d then x i d ^ 2 / α else 0) :=
      each (fun i d => x i d ^ 2 / α) i fun d here => by simp [closed i d here]
    have kept := mul_le_mul_of_nonneg_right (conserves i) (sq_nonneg (e i))
    have lost := mul_nonneg (lam_nonneg i) (sq_nonneg (e i))
    have whole : ∑ d, (x i d ^ 2 / α - if ported i d then x i d ^ 2 / α else 0) +
        (2 * (e i * p i) - ((∑ d, (w i d / h d.1 - if ported i d then w i d / h d.1 else 0)) +
          2 * ∑ d, sideLoss (D i) h (w i) (behind i) d) * e i ^ 2) =
        ∑ d, sideSquare behind α D h w x e ε i d - (∑ d, w i d / h d.1) * e i ^ 2 := by
      simp only [p, Finset.mul_sum, Finset.sum_mul, add_mul, ← Finset.sum_add_distrib,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun d _ => ?_
      rcases here : behind i d with j | q | _
      · simp only [ported, here, sideLoss, sideSquare, reduceCtorEq, exists_false, ↓reduceIte]
        ring
      · simp only [ported, given, here, sideLoss, sideFeed, sideSquare, sideRate,
          Behind.port.injEq, exists_eq', ↓reduceIte]
        ring
      · simp [ported, here, sideLoss, sideSquare, closed i d here, laid.still i d here]
    rw [spent, runs, laid.lam_eq]
    linarith
  have := mul_le_mul_of_nonneg_left sides Δt_nonneg
  linarith

/-- What a side with a right level adds is at most what it is off by. -/
private theorem port_square_le {α D h w x e : ℝ} (α_pos : 0 < α) (D_ge : α ≤ D) (h_pos : 0 < h) :
    2 * (e * (sideRate D h w e 0 + x / h) + w / h / 2 * e ^ 2) ≤ x ^ 2 / α := by
  have rate : sideRate D h w e 0 = -(D / h ^ 2 + max w 0 / h) * e := by
    unfold sideRate
    ring
  have flow : w / h ≤ 2 * (max w 0 / h) := by
    have := div_le_div_of_nonneg_right (le_max_left w 0) h_pos.le
    have : 0 ≤ max w 0 / h := by positivity
    linarith
  have spreads := div_le_div_of_nonneg_right D_ge (sq_nonneg h)
  have one := mul_le_mul_of_nonneg_right flow (sq_nonneg e)
  have two := mul_le_mul_of_nonneg_right spreads (sq_nonneg e)
  have square : 0 ≤ (α / h * e - x) ^ 2 / α := by positivity
  have same : (α / h * e - x) ^ 2 / α = α / h ^ 2 * e ^ 2 - 2 * (e * (x / h)) + x ^ 2 / α := by
    field_simp
    ring
  have more : 0 ≤ α / h ^ 2 * e ^ 2 := by positivity
  rw [rate]
  linarith

open Classical in
/-- **The error of a step** against a course whose values at the sites change by what the fluxes `y`
bring through the sides, and by `r` besides, while its levels in the reservoirs change from `ψ` to
`ψ'` by what these fluxes take, and by `R` besides. The run fails the equations of the sites by `f`.
-/
theorem sum_sq_le (laid : IsLaid grid behind D h w lam) {α : ℝ} (α_pos : 0 < α)
    (D_ge : ∀ i d, α ≤ D i d) (lam_nonneg : ∀ i, 0 ≤ lam i) {Δt δ : ℝ} (Δt_pos : 0 < Δt)
    (Δt_le : Δt ≤ 1 / 32) (conserves : ∀ i, -δ ≤ ∑ d, w i d / h d.1) {onto : σ → Option ℕ}
    {held : Finset ℕ} (onto_mem : ∀ p j, onto p = some j → j ∈ held) {size kept made : ℕ → ℝ}
    {V C₀ : ℝ} (V_pos : 0 < V) (C₀_nonneg : 0 ≤ C₀) (short : C₀ * Δt ≤ 1 / 8)
    {level : σ → ℝ} {c c' φ φ' m f r : ι → ℝ} {b b' ψ ψ' R : ℕ → ℝ} {y : ι → Direction → ℝ}
    (exchanged : IsExchanged onto behind held size V C₀ D h w Δt kept made c' b b')
    (step : ∀ i, (c' i - c i) / Δt = grid.rate c'
      (fun j => m j + ∑ d, sideFeed (D j) h (w j) (portLevel onto level b) (behind j) d) i + f i)
    (course : ∀ i, (φ' i - φ i) / Δt = ∑ d, y i d / h d.1 + r i)
    (course' : ∀ j ∈ held, (ψ' j - ψ j) / Δt =
      R j - (size j)⁻¹ * (V * ∑ t ∈ sidesOnto onto behind j, y t.1 t.2 / h t.2.1))
    (opposite : ∀ i j d, behind i d = .site j → y j (d.1, !d.2) = -y i d)
    (closed : ∀ i d, behind i d = .wall → y i d = 0) :
    (1 - Δt * δ) * (V * ∑ i, (c' i - φ' i) ^ 2) + ∑ j ∈ held, size j * (b' j - ψ' j) ^ 2 ≤
      V * ∑ i, (c i - φ i + Δt * (m i - lam i * φ' i + f i - r i)) ^ 2 +
        (1 + (10 + 2 * C₀ + 2 * C₀ ^ 2) * Δt) * ∑ j ∈ held, size j * (b j - ψ j) ^ 2 +
        (10 + 2 * C₀ + 2 * C₀ ^ 2) * ∑ j ∈ held, size j * (ψ' j - ψ j) ^ 2 +
        2 * Δt * ∑ j ∈ held, size j *
          (kept j * (made j - R j) - (1 - kept j) / Δt * ψ' j) ^ 2 +
        32 * Δt * ((V * ∑ i, ∑ d, (h d.1 * sideRate (D i d) (h d.1) (w i d) (φ' i)
          ((behind i d).value φ' (portLevel onto level ψ') (φ' i)) - y i d) ^ 2) / α) := by
  let x (i : ι) (d : Direction) : ℝ := h d.1 * sideRate (D i d) (h d.1) (w i d) (φ' i)
    ((behind i d).value φ' (portLevel onto level ψ') (φ' i)) - y i d
  let e (i : ι) : ℝ := c' i - φ' i
  let ε (j : ℕ) : ℝ := b j - ψ' j
  let C₁ : ℝ := 10 + 2 * C₀ + 2 * C₀ ^ 2
  have only {i j : ι} {d : Direction} (there : behind i d = .site j) (f : Direction → ℝ) :
      (∑ e, if behind i e = .site j then f e else 0) = f d := by
    rw [Finset.sum_eq_single d (fun e _ other => ite_eq_right fun here =>
      other (laid.once i j e d here there)) (by simp), ite_eq_left there]
  have sites := laid.sum_sq_le_of_sides α_pos D_ge lam_nonneg Δt_pos.le conserves (x := x)
    (fun i j d there => ?_) (fun i d here => ?_) (e := e) (ε := portLevel onto 0 ε)
      (b := fun i => c i - φ i + Δt * (m i - lam i * φ' i + f i - r i)) fun i => ?_
  rotate_left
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
    simp only [x, there, back, Behind.value, conducts, carries, opposite i j d there, sideRate,
      neg_neg]
    ring
  · simp [x, here, Behind.value, sideRate, laid.still i d here, closed i d here]
  · have run := step i
    have own := course i
    rw [div_eq_iff Δt_pos.ne'] at run own
    let feed (ℓ : σ → ℝ) (i : ι) : ℝ := ∑ d, sideFeed (D i) h (w i) ℓ (behind i) d
    have scheme := laid.rate_eq φ' m (portLevel onto level ψ') i
    have difference :
        grid.rate c' (fun j => m j + feed (portLevel onto level b) j) i -
        grid.rate φ' (fun j => m j + feed (portLevel onto level ψ') j) i =
          grid.rate e 0 i +
            (feed (portLevel onto level b) i - feed (portLevel onto level ψ') i) := by
      rw [grid.rate_eq, grid.rate_eq, grid.rate_eq, Pi.zero_apply]
      simp only [e, mul_sub, Finset.sum_sub_distrib]
      ring
    have feeds : feed (portLevel onto level b) i - feed (portLevel onto level ψ') i =
        feed (portLevel onto 0 ε) i := by
      simp only [feed, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun d _ => ?_
      unfold sideFeed
      cases behind i d with
      | port p =>
        simp only [portLevel]
        cases onto p <;> simp [ε, mul_sub]
      | site j => simp
      | wall => simp
    have parts : ∑ d, x i d / h d.1 = ∑ d, sideRate (D i d) (h d.1) (w i d) (φ' i)
        ((behind i d).value φ' (portLevel onto level ψ') (φ' i)) - ∑ d, y i d / h d.1 := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun d _ => ?_
      have := laid.h_pos d.1
      simp only [x]
      field_simp
    rw [Finset.sum_add_distrib, parts]
    change e i - Δt * grid.rate e 0 i = _ + Δt * (_ + feed (portLevel onto 0 ε) i)
    rw [← feeds]
    simp only [e] at difference ⊢
    linear_combination run - own + Δt * difference + Δt * scheme
  -- the sides at each reservoir
  let G (t : ι × Direction) (j : ℕ) : ℝ :=
    sideRate (D t.1 t.2) (h t.2.1) (w t.1 t.2) (e t.1) (ε j) + x t.1 t.2 / h t.2.1
  let gain (t : ι × Direction) (j : ℕ) : ℝ :=
    e t.1 * G t j + w t.1 t.2 / h t.2.1 / 2 * e t.1 ^ 2
  have x_nonneg (i : ι) (d : Direction) : 0 ≤ x i d ^ 2 / α := by positivity
  have split : ∑ i, ∑ d, sideSquare behind α D h w x e (portLevel onto 0 ε) i d ≤
      ∑ i, ∑ d, x i d ^ 2 / α + ∑ j ∈ held, 2 * ∑ t ∈ sidesOnto onto behind j, gain t j -
        ∑ j ∈ held, ∑ t ∈ sidesOnto onto behind j, x t.1 t.2 ^ 2 / α := by
    simp only [Finset.mul_sum]
    rw [sum_sidesOnto onto_mem fun t j => 2 * gain t j,
      sum_sidesOnto onto_mem fun t _ => x t.1 t.2 ^ 2 / α]
    simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun d _ => ?_
    rcases here : behind i d with k | p | _
    · simp [sideSquare, here, ofReservoir]
    · rcases opens : onto p with _ | k
      · simp only [sideSquare, here, portLevel, opens, Option.elim_none, Pi.zero_apply, ofReservoir]
        linarith [port_square_le (w := w i d) (x := x i d) (e := e i) α_pos (D_ge i d)
          (laid.h_pos d.1)]
      · simp only [sideSquare, here, portLevel, opens, Option.elim_some, gain, G, ofReservoir]
        linarith
    · simp only [sideSquare, here, ofReservoir]
      linarith [x_nonneg i d]
  have part : ∑ j ∈ held, ∑ t ∈ sidesOnto onto behind j, x t.1 t.2 ^ 2 / α ≤
      ∑ i, ∑ d, x i d ^ 2 / α := by
    rw [sum_sidesOnto onto_mem fun t _ => x t.1 t.2 ^ 2 / α]
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun d _ => ?_
    rcases behind i d with k | p | _
    · exact x_nonneg i d
    · rcases opens : onto p with _ | k
      · simpa [ofReservoir, opens] using x_nonneg i d
      · simp [ofReservoir, opens]
    · exact x_nonneg i d
  -- the step of each reservoir
  have each (j : ℕ) (j_mem : j ∈ held) : 2 * Δt * (V * ∑ t ∈ sidesOnto onto behind j, gain t j) +
      size j * (b' j - ψ' j) ^ 2 ≤ (1 + C₁ * Δt) * (size j * (b j - ψ j) ^ 2) +
        C₁ * (size j * (ψ' j - ψ j) ^ 2) + 2 * Δt * (size j *
          (kept j * (made j - R j) - (1 - kept j) / Δt * ψ' j) ^ 2) +
            32 * Δt * (V * ∑ t ∈ sidesOnto onto behind j, x t.1 t.2 ^ 2 / α) := by
    set S := sidesOnto onto behind j
    have s_pos := exchanged.size_pos j j_mem
    have kept_mem := exchanged.kept_mem j j_mem
    let κ (t : ι × Direction) : ℝ := D t.1 t.2 / h t.2.1 ^ 2 + max (-w t.1 t.2) 0 / h t.2.1
    let v (t : ι × Direction) : ℝ := w t.1 t.2 / h t.2.1
    have out (t : ι × Direction) :
        κ t + v t = D t.1 t.2 / h t.2.1 ^ 2 + max (w t.1 t.2) 0 / h t.2.1 := by
      have := max_zero_sub_max_neg_zero_eq_self (w t.1 t.2)
      simp only [κ, v]
      linear_combination (-1 / h t.2.1) * this
    have h_pos (t : ι × Direction) := laid.h_pos t.2.1
    have D_pos (t : ι × Direction) : 0 < D t.1 t.2 := α_pos.trans_le (D_ge _ _)
    have drawn := exchanged.drawn j j_mem
    have takes : Δt * (V * ∑ t ∈ S, (κ t + v t)) ≤ 5 / 8 * size j := by
      have half := exchanged.takes j j_mem
      have := mul_le_mul_of_nonneg_left ((le_abs_self _).trans drawn) Δt_pos.le
      have := mul_le_mul_of_nonneg_right short s_pos.le
      rw [Finset.sum_add_distrib]
      linarith
    have base := reservoir_sq_le S (κ := κ) (v := v) (e := fun t => e t.1)
      (y := fun t => x t.1 t.2 / h t.2.1) (ε₀ := b j - ψ j) (Δψ := ψ' j - ψ j) (G := fun t => G t j)
      V_pos s_pos Δt_pos Δt_le C₀_nonneg
      (fun t _ => by have := h_pos t; have := D_pos t; positivity)
      (fun t _ => by rw [out]; have := h_pos t; have := D_pos t; positivity) takes drawn
      fun t _ => by
        rw [out]
        simp only [G, ε, κ, sideRate]
        ring
    have small : V * ∑ t ∈ S, (x t.1 t.2 / h t.2.1) ^ 2 / (κ t + v t) ≤
        V * ∑ t ∈ S, x t.1 t.2 ^ 2 / α := by
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t _ => ?_) V_pos.le
      have pos := h_pos t
      have D_pos := D_pos t
      have least : α / h t.2.1 ^ 2 ≤ κ t + v t := by
        rw [out]
        exact le_add_of_le_of_nonneg (div_le_div_of_nonneg_right (D_ge _ _) (sq_nonneg _))
          (by positivity)
      refine (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) least).trans_eq ?_
      field_simp
    -- what the course does in the step
    have own := course' j j_mem
    rw [div_eq_iff Δt_pos.ne'] at own
    have lets (t : ι × Direction) (t_mem : t ∈ S) :
        sideRate (D t.1 t.2) (h t.2.1) (w t.1 t.2) (c' t.1) (b j) =
          G t j + y t.1 t.2 / h t.2.1 := by
      obtain ⟨p, there, opens⟩ : ∃ p, behind t.1 t.2 = .port p ∧ onto p = some j := by
        simpa [S, sidesOnto] using t_mem
      have := (h_pos t).ne'
      simp only [G, x, e, ε, there, Behind.value, portLevel, opens, Option.elim_some, sideRate]
      field_simp
      ring
    have moved : b' j - ψ' j =
        kept j * (b j - ψ j - Δt / size j * (V * ∑ t ∈ S, G t j)) +
          Δt * (kept j * (made j - R j) - (1 - kept j) / Δt * ψ' j) := by
      rw [exchanged.step j j_mem, takenFrom, Finset.sum_congr rfl lets, Finset.sum_add_distrib]
      field_simp
      field_simp at own
      linear_combination (-kept j) * own
    set X := b j - ψ j - Δt / size j * (V * ∑ t ∈ S, G t j)
    set ρ := kept j * (made j - R j) - (1 - kept j) / Δt * ψ' j
    have square : (b' j - ψ' j) ^ 2 ≤ (1 + Δt) * X ^ 2 + 2 * Δt * ρ ^ 2 := by
      rw [moved]
      have shrinks : (kept j * X) ^ 2 ≤ X ^ 2 := by
        rw [mul_pow]
        exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ kept_mem.1 kept_mem.2)
      have one := mul_nonneg Δt_pos.le (sq_nonneg (kept j * X - ρ))
      have two := mul_le_mul_of_nonneg_left shrinks Δt_pos.le
      have three := mul_le_mul_of_nonneg_right Δt_le (mul_nonneg Δt_pos.le (sq_nonneg ρ))
      have four : 0 ≤ Δt * ρ ^ 2 := by positivity
      linarith
    have scaled := mul_le_mul_of_nonneg_left square s_pos.le
    have small' := mul_le_mul_of_nonneg_left small (by positivity : 0 ≤ 32 * Δt)
    simp only [gain, C₁]
    linarith
  have total := Finset.sum_le_sum each
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at total
  have scaled := mul_le_mul_of_nonneg_left (sites.trans (add_le_add_right
    (mul_le_mul_of_nonneg_left split Δt_pos.le) _)) V_pos.le
  have less := mul_le_mul_of_nonneg_left part (by positivity : 0 ≤ 31 * (Δt * V))
  have whole : (V * ∑ i, ∑ d, x i d ^ 2) / α = V * ∑ i, ∑ d, x i d ^ 2 / α := by
    simp only [mul_div_assoc, Finset.sum_div]
  change _ ≤ _ + _ + _ + _ + 32 * Δt * ((V * ∑ i, ∑ d, x i d ^ 2) / α)
  rw [whole]
  simp only [e, ← Finset.mul_sum, C₁] at scaled total
  linarith

end MicroSimulator.IsLaid
