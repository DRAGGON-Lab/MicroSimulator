module

public import MicroSimulator.Flow.Resolved.Inflow /- inflow_faceMean, relevel -/
public import MicroSimulator.Flow.Shallow.Convergence /- size, mul_size_sq_le -/

/-!
# The pressures that carry stated speeds

A port that states a speed takes whatever pressure brings in what is stated. How far a solve may
lose volume depends on this pressure, which works on what is lost, and the solver finds it only at
the end. This module bounds it before, by the device and what is asked of it, on every fine enough
grid.

Two facts hold the pressure from both sides. A velocity that enters through one port alone is worked
on by the pressure of this port alone. In the balance of forces this work is met by what resists the
fluid, which by the inequality of Cauchy and Schwarz is at most in proportion to the root of the
energy that the solve spends, `FluidGrid.abs_work_sub_le`. And this energy is what the pressures of
the ports do to the speeds, which are stated. So it is in proportion to the pressure and not to its
square. A pressure is thus at most in proportion to its own root, and has a bound. What the solve
loses enters by the square of the pressure, and so its share has to be small.
-/

@[expose] public section

open MeasureTheory Set Matrix Filter Topology
open scoped RealInnerProductSpace

namespace MicroSimulator

/-- **What is at most in proportion to its own root has a bound.** Here `S` is one and the pressures
`X`, `r` is the root of the energy, and `δ` the share that the solve loses. -/
theorem le_of_le_root {S X N α r b w c B κ δ : ℝ} (S_eq : S = 1 + X) (X_nonneg : 0 ≤ X)
    (B_nonneg : 0 ≤ B) (κ_nonneg : 0 ≤ κ) (δ_nonneg : 0 ≤ δ) (δ_le : δ ≤ 1)
    (small : 16 * N ^ 2 * (α ^ 2 * (1 + κ + c ^ 2) + w ^ 2) * δ ≤ 1)
    (pressed : X ≤ N * (α * r + (b + δ * S) * w))
    (spent : r ^ 2 ≤ X * (B + δ * S) + κ * δ * S ^ 2 + (b + δ * S) * (c * r)) :
    S ≤ 4 + 16 * N ^ 2 * (α ^ 2 * (B + b ^ 2 * c ^ 2) + w ^ 2 * b ^ 2) := by
  have S_ge : 1 ≤ S := by linarith
  have δ_sq : δ ^ 2 ≤ δ := by nlinarith
  have δS : (δ * S) ^ 2 ≤ δ * S ^ 2 := by
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right δ_sq (sq_nonneg S)
  have force : (b + δ * S) ^ 2 ≤ 2 * b ^ 2 + 2 * (δ * S ^ 2) := by
    nlinarith [sq_nonneg (b - δ * S)]
  have energy : r ^ 2 ≤ 2 * B * S + 2 * b ^ 2 * c ^ 2 + 2 * (δ * S ^ 2) * (1 + κ + c ^ 2) := by
    have one : (b + δ * S) * (c * r) ≤ r ^ 2 / 2 + (b + δ * S) ^ 2 * c ^ 2 / 2 := by
      nlinarith [sq_nonneg (r - (b + δ * S) * c)]
    have two : X * (B + δ * S) ≤ S * (B + δ * S) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have three := mul_le_mul_of_nonneg_right force (sq_nonneg c)
    have four : 0 ≤ δ * S ^ 2 * κ := by positivity
    nlinarith
  have square : X ^ 2 ≤ N ^ 2 * (2 * α ^ 2 * r ^ 2 + 2 * ((b + δ * S) ^ 2 * w ^ 2)) := by
    refine (pow_le_pow_left₀ X_nonneg pressed 2).trans ?_
    rw [mul_pow]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg N)
    nlinarith [sq_nonneg (α * r - (b + δ * S) * w)]
  have inner : 2 * α ^ 2 * r ^ 2 + 2 * ((b + δ * S) ^ 2 * w ^ 2) ≤
      4 * (α ^ 2 * (B * S + b ^ 2 * c ^ 2) + w ^ 2 * b ^ 2) +
        4 * (δ * S ^ 2) * (α ^ 2 * (1 + κ + c ^ 2) + w ^ 2) := by
    have one := mul_le_mul_of_nonneg_left energy (by positivity : 0 ≤ 2 * α ^ 2)
    have two := mul_le_mul_of_nonneg_right force (sq_nonneg w)
    linarith
  have whole := square.trans (mul_le_mul_of_nonneg_left inner (sq_nonneg N))
  have lost := mul_le_mul_of_nonneg_right small (sq_nonneg S)
  have S_sq : S ^ 2 ≤ 2 + 2 * X ^ 2 := by rw [S_eq]; nlinarith [sq_nonneg (1 - X)]
  have grown : 16 * N ^ 2 * (α ^ 2 * (B * S + b ^ 2 * c ^ 2) + w ^ 2 * b ^ 2) ≤
      16 * N ^ 2 * (α ^ 2 * (B + b ^ 2 * c ^ 2) + w ^ 2 * b ^ 2) * S := by
    rw [mul_assoc _ _ S]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have one := mul_le_mul_of_nonneg_left S_ge (by positivity : 0 ≤ α ^ 2 * (b ^ 2 * c ^ 2))
    have two := mul_le_mul_of_nonneg_left S_ge (by positivity : 0 ≤ w ^ 2 * b ^ 2)
    linarith
  have last : S ^ 2 ≤
      (4 + 16 * N ^ 2 * (α ^ 2 * (B + b ^ 2 * c ^ 2) + w ^ 2 * b ^ 2)) * S := by nlinarith
  exact le_of_mul_le_mul_right (by rwa [← sq]) (by linarith : 0 < S)

namespace FluidGrid

variable {σ : Type*} [DecidableEq σ] {device : Device σ} {g : FluidGrid ℝ} {o : ℝ³} {P : σ → ℝ}
  {held : g.shape.Face → ℝ} {T F : Finset σ} {M : Matrix g.shape.Face g.shape.Face ℝ}

omit [DecidableEq σ] in
/-- **What the forces of a solve do to other velocities** `E`: what resists the fluid does to them
what the ports do and what the pressure does to the volume that they lose, up to what the forces
`y` that are left over do. -/
theorem abs_work_sub_le (fills : g.Fills o device P held) (h_pos : ∀ a, 0 < g.h a)
    (wide : ∀ a, 0 < g.shape.dim a) (bounded : Bornology.IsBounded device.Ω)
    (apart : ∀ i k, i ≠ k → Disjoint (device.port i) (device.port k))
    (none : ∀ i ∉ F, device.port i = ∅) {U : g.shape.Face → ℝ} {Q : g.shape.Sites → ℝ} {y : ℝ}
    (balance : ∀ x, g.carries x → |(M *ᵥ U + g.G *ᵥ Q) x - g.force 0 held 0 x| ≤ y)
    (y_nonneg : 0 ≤ y) {E : g.shape.Face → ℝ} (idle : ∀ x, g.carries x = false → E x = 0) :
    |(∏ a, g.h a) * (E ⬝ᵥ M *ᵥ U) - ∑ i ∈ F, P i * g.inflow o device i E -
      (∏ a, g.h a) * ∑ t, Q t * (g.D *ᵥ E) t| ≤
        y * (2 * √(3 * volume.real device.Ω) * g.size E) := by
  have V_nonneg : 0 ≤ ∏ a, g.h a := Finset.prod_nonneg fun a _ => (h_pos a).le
  have turned : ∑ x, E x * (g.G *ᵥ Q) x = -∑ t, Q t * (g.D *ᵥ E) t := by
    change E ⬝ᵥ g.G *ᵥ Q = _
    rw [G, neg_mulVec, dotProduct_neg, mulVec_transpose, dotProduct_comm, ← dotProduct_mulVec]
    rfl
  have whole : (∏ a, g.h a) * (E ⬝ᵥ M *ᵥ U) - ∑ i ∈ F, P i * g.inflow o device i E -
      (∏ a, g.h a) * ∑ t, Q t * (g.D *ᵥ E) t =
        (∏ a, g.h a) * ∑ x, E x * ((M *ᵥ U + g.G *ᵥ Q) x - g.force 0 held 0 x) := by
    rw [← fills.work_held apart none E]
    simp only [Pi.add_apply, mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      turned]
    simp only [dotProduct]
    ring
  have each : |∑ x, E x * ((M *ᵥ U + g.G *ᵥ Q) x - g.force 0 held 0 x)| ≤
      y * (2 * ∑ x, g.halvesBeside 1 x * |E x|) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    by_cases carries : g.carries x
    · rw [abs_mul, mul_comm]
      refine mul_le_mul (balance x carries) ?_ (abs_nonneg _) y_nonneg
      have := mul_le_mul_of_nonneg_right (half_le_halvesBeside wide (fills.clear x carries))
        (abs_nonneg (E x))
      linarith
    · simp [idle x (by simpa using carries)]
  rw [whole, abs_mul, abs_of_nonneg V_nonneg]
  refine (mul_le_mul_of_nonneg_left each V_nonneg).trans ?_
  have sums := mul_le_mul_of_nonneg_left (fills.sum_abs_le_size h_pos bounded E)
    (mul_nonneg zero_le_two y_nonneg)
  linarith

omit [DecidableEq σ] in
/-- The inequality of Cauchy and Schwarz for what resists the fluid. -/
private theorem abs_dotProduct_le (symm : ∀ u v, u ⬝ᵥ M *ᵥ v = v ⬝ᵥ M *ᵥ u)
    (nonneg : ∀ u, 0 ≤ u ⬝ᵥ M *ᵥ u) (u v : g.shape.Face → ℝ) :
    |u ⬝ᵥ M *ᵥ v| ≤ √(u ⬝ᵥ M *ᵥ u) * √(v ⬝ᵥ M *ᵥ v) := by
  have all (t : ℝ) : 0 ≤ u ⬝ᵥ M *ᵥ u * (t * t) + 2 * (u ⬝ᵥ M *ᵥ v) * t + v ⬝ᵥ M *ᵥ v := by
    refine (nonneg (t • u + v)).trans_eq ?_
    simp only [mulVec_add, mulVec_smul, dotProduct_add, add_dotProduct, dotProduct_smul,
      smul_dotProduct, smul_eq_mul, symm v u]
    ring
  have less := discrim_le_zero all
  rw [discrim] at less
  rw [← Real.sqrt_mul (nonneg u)]
  exact Real.abs_le_sqrt (by linarith)

/-- **The pressures of the ports that state a speed are bounded** by the device and by what is asked
of the solve. The test velocities `w` bring in through each of these ports what a share of them
says, `shares`. The solve is resisted by `M`, and what it loses counts at most a share `δ` of the
square of the pressures. -/
theorem one_add_sum_abs_le {J : Type*} [Fintype J] {w : J → ℝ³ → ℝ³}
    (tests : ∀ j, device.IsTestVelocity (w j)) (stills : ∀ j, g.IsStillBeside device (w j))
    {share : σ → J → ℝ}
    (shares : ∀ i ∈ T, ∀ k ∈ T,
      (Pi.single i 1 : σ → ℝ) k = ∑ j, share i j * device.entering k (tests j).toMotion.fst)
    (stands : ∀ i, ∃ χ, device.untied.IsTestSolute (Pi.single i 1) χ)
    (fills : g.Fills o device P held) (h_pos : ∀ a, 0 < g.h a)
    (wide : ∀ a, 0 < g.shape.dim a) (bounded : Bornology.IsBounded device.Ω)
    (apart : ∀ i k, i ≠ k → Disjoint (device.port i) (device.port k))
    (none : ∀ i ∉ F, device.port i = ∅) (subset : T ⊆ F)
    (symm : ∀ u v, u ⬝ᵥ M *ᵥ v = v ⬝ᵥ M *ᵥ u) (nonneg : ∀ u, 0 ≤ u ⬝ᵥ M *ᵥ u)
    {U : g.shape.Face → ℝ} {Q : g.shape.Sites → ℝ} (idle : ∀ x, g.carries x = false → U x = 0)
    {X S C B b c δ α ω : ℝ} (X_eq : X = ∑ i ∈ T, |P i|) (S_eq : S = 1 + X)
    (B_nonneg : 0 ≤ B) (b_nonneg : 0 ≤ b) (c_nonneg : 0 ≤ c) (δ_nonneg : 0 ≤ δ) (δ_le : δ ≤ 1)
    (α_nonneg : 0 ≤ α) (ω_nonneg : 0 ≤ ω) (C_nonneg : 0 ≤ C)
    (reaches : ∀ i ∈ F, ∀ E : g.shape.Face → ℝ, (∀ x, g.carries x = false → E x = 0) →
      |g.inflow o device i E| ≤ C * (g.size E + (∏ a, g.h a) * ∑ t, |(g.D *ᵥ E) t|))
    (balance : ∀ x, g.carries x → |(M *ᵥ U + g.G *ᵥ Q) x - g.force 0 held 0 x| ≤ b + δ * S)
    (others : ∀ i ∈ F, i ∉ T → |P i| ≤ B)
    (asked : ∀ i ∈ T, |g.inflow o device i U| ≤ B + δ * S) (leaks : g.leak U Q ≤ δ * S ^ 2)
    (moved : g.size U ≤ c * √((∏ a, g.h a) * (U ⬝ᵥ M *ᵥ U)))
    (tested : ∀ j, √((∏ a, g.h a) * (g.faceMean o (fun a x => w j x a) ⬝ᵥ
      M *ᵥ g.faceMean o fun a x => w j x a)) ≤ α)
    (sized : ∀ j, g.size (g.faceMean o fun a x => w j x a) ≤ ω) {N K b' : ℝ}
    (N_eq : N = ∑ i ∈ T, ∑ j, |share i j|) (K_eq : K = 1 + 2 * √(3 * volume.real device.Ω))
    (b'_eq : b' = b + F.card * (B * C))
    (small : 16 * N ^ 2 * (α ^ 2 * (1 + (1 + F.card * (B * C)) + (K * c) ^ 2) + (K * ω) ^ 2) * δ ≤
      1) :
    S ≤ 4 + 16 * N ^ 2 *
      (α ^ 2 * (B + b' ^ 2 * (K * c) ^ 2) + (K * ω) ^ 2 * b' ^ 2) := by
  have V_nonneg : 0 ≤ ∏ a, g.h a := Finset.prod_nonneg fun a _ => (h_pos a).le
  have X_nonneg : 0 ≤ X := X_eq ▸ Finset.sum_nonneg fun i _ => abs_nonneg _
  have S_nonneg : 0 ≤ S := by linarith
  have N_nonneg : 0 ≤ N :=
    N_eq ▸ Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => abs_nonneg _
  have k_nonneg : 0 ≤ 2 * √(3 * volume.real device.Ω) := by positivity
  have BC_nonneg : 0 ≤ F.card * (B * C) := by positivity
  have size_nonneg (E : g.shape.Face → ℝ) : 0 ≤ g.size E := Real.sqrt_nonneg _
  have y_nonneg : 0 ≤ b + δ * S := by positivity
  set r := √((∏ a, g.h a) * (U ⬝ᵥ M *ᵥ U)) with r_eq
  have r_nonneg : 0 ≤ r := Real.sqrt_nonneg _
  have work {E : g.shape.Face → ℝ} (idle : ∀ x, g.carries x = false → E x = 0) :=
    abs_work_sub_le fills h_pos wide bounded apart none balance y_nonneg idle
  have parts (E : g.shape.Face → ℝ) : ∑ i ∈ F, P i * g.inflow o device i E =
      ∑ i ∈ F \ T, P i * g.inflow o device i E + ∑ i ∈ T, P i * g.inflow o device i E :=
    (Finset.sum_sdiff subset).symm
  -- the ports that hold a pressure
  have rest {E : g.shape.Face → ℝ} (idle : ∀ x, g.carries x = false → E x = 0) :
      |∑ i ∈ F \ T, P i * g.inflow o device i E| ≤
        F.card * (B * C) * (g.size E + (∏ a, g.h a) * ∑ t, |(g.D *ᵥ E) t|) := by
    have lost : 0 ≤ g.size E + (∏ a, g.h a) * ∑ t, |(g.D *ᵥ E) t| :=
      add_nonneg (size_nonneg E) (by positivity)
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _
      (B * C * (g.size E + (∏ a, g.h a) * ∑ t, |(g.D *ᵥ E) t|)) fun i i_mem => ?_).trans ?_)
    · obtain ⟨i_mem, i_notMem⟩ := Finset.mem_sdiff.mp i_mem
      rw [abs_mul, mul_assoc]
      exact mul_le_mul (others i i_mem i_notMem) (reaches i i_mem E idle) (abs_nonneg _) B_nonneg
    · rw [nsmul_eq_mul, ← mul_assoc]
      refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by positivity)) lost
      exact_mod_cast Finset.card_le_card Finset.sdiff_subset
  -- a velocity that conserves volume is worked on by the pressures alone
  have pressed (j : J) : |∑ k ∈ T, P k * device.entering k (tests j).toMotion.fst| ≤
      α * r + (b' + δ * S) * (K * ω) := by
    set W := g.faceMean o fun a x => w j x a with W_eq
    have still (x) (closed : g.carries x = false) : W x = 0 := by simp [W_eq, faceMean, closed]
    have kept : g.D *ᵥ W = 0 := fills.D_mulVec_faceMean h_pos (tests j) (stills j)
    have own : ∑ k ∈ T, P k * device.entering k (tests j).toMotion.fst =
        ∑ k ∈ T, P k * g.inflow o device k W := by
      refine Finset.sum_congr rfl fun k _ => ?_
      obtain ⟨χ, one⟩ := stands k
      rw [fills.inflow_faceMean h_pos one (tests j) (stills j), (tests j).entering_toMotion one]
    have law := work still
    have held := rest still
    simp only [kept, Pi.zero_apply, mul_zero, Finset.sum_const_zero, sub_zero, abs_zero,
      add_zero] at law held
    rw [parts] at law
    have cauchy : |(∏ a, g.h a) * (W ⬝ᵥ M *ᵥ U)| ≤ α * r := by
      rw [abs_mul, abs_of_nonneg V_nonneg]
      refine (mul_le_mul_of_nonneg_left (abs_dotProduct_le symm nonneg W U) V_nonneg).trans ?_
      refine le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_right (tested j) r_nonneg)
      rw [r_eq, Real.sqrt_mul V_nonneg, Real.sqrt_mul V_nonneg]
      nth_rewrite 1 [← Real.mul_self_sqrt V_nonneg]
      ring
    have size_le := sized j
    rw [← W_eq] at size_le
    have one : (b + δ * S) * (2 * √(3 * volume.real device.Ω) * g.size W) ≤
        (b + δ * S) * (2 * √(3 * volume.real device.Ω) * ω) := by gcongr
    have two : F.card * (B * C) * g.size W ≤ F.card * (B * C) * ω := by gcongr
    have three : 0 ≤ (b + δ * S) * ω + F.card * (B * C) *
        (2 * √(3 * volume.real device.Ω) * ω) := by positivity
    rw [own, b'_eq, K_eq]
    rw [abs_le] at law held cauchy ⊢
    constructor <;> linarith [law.1, law.2, held.1, held.2, cauchy.1, cauchy.2]
  have bound_nonneg : 0 ≤ α * r + (b' + δ * S) * (K * ω) := by
    rw [b'_eq, K_eq]
    positivity
  have whole : X ≤ N * (α * r + (b' + δ * S) * (K * ω)) := by
    rw [X_eq, N_eq, Finset.sum_mul]
    refine Finset.sum_le_sum fun i i_mem => ?_
    have split : P i =
        ∑ j, share i j * ∑ k ∈ T, P k * device.entering k (tests j).toMotion.fst := by
      calc P i = ∑ k ∈ T, P k * (Pi.single i 1 : σ → ℝ) k := by
            simp [Pi.single_apply, i_mem]
        _ = ∑ k ∈ T, ∑ j, P k * (share i j * device.entering k (tests j).toMotion.fst) :=
            Finset.sum_congr rfl fun k k_mem => by rw [shares i i_mem k k_mem, Finset.mul_sum]
        _ = _ := by
            rw [Finset.sum_comm]
            simp only [Finset.mul_sum]
            exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
    rw [split, Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (pressed j) (abs_nonneg _)
  -- the energy is what the pressures do to the speeds
  have spent : r ^ 2 ≤ X * (B + δ * S) + (1 + F.card * (B * C)) * δ * S ^ 2 +
      (b' + δ * S) * (K * c * r) := by
    have law := (le_abs_self _).trans (work idle)
    rw [parts, ← Real.sq_sqrt (mul_nonneg V_nonneg (nonneg U)), ← r_eq] at law
    have stated : ∑ i ∈ T, P i * g.inflow o device i U ≤ X * (B + δ * S) := by
      rw [X_eq, Finset.sum_mul]
      refine Finset.sum_le_sum fun i i_mem => (le_abs_self _).trans ?_
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (asked i i_mem) (abs_nonneg _)
    have worked : (∏ a, g.h a) * ∑ t, Q t * (g.D *ᵥ U) t ≤ δ * S ^ 2 := by
      refine le_trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t _ => ?_) V_nonneg) leaks
      refine (le_abs_self _).trans ?_
      rw [abs_mul, mul_comm]
      exact mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
    have lost : (∏ a, g.h a) * ∑ t, |(g.D *ᵥ U) t| ≤ δ * S ^ 2 := by
      refine le_trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t _ => ?_) V_nonneg) leaks
      exact le_mul_of_one_le_right (abs_nonneg _) (by linarith [abs_nonneg (Q t)])
    have held := (le_abs_self _).trans (rest idle)
    have one := mul_le_mul_of_nonneg_left lost BC_nonneg
    have two : (b + δ * S) * (2 * √(3 * volume.real device.Ω) * g.size U) ≤
        (b + δ * S) * (2 * √(3 * volume.real device.Ω) * (c * r)) := by gcongr
    have three := mul_le_mul_of_nonneg_left moved BC_nonneg
    have four : 0 ≤ (b + δ * S) * (c * r) + F.card * (B * C) *
        (2 * √(3 * volume.real device.Ω) * (c * r)) := by positivity
    rw [b'_eq, K_eq]
    linarith
  exact le_of_le_root S_eq X_nonneg B_nonneg (by positivity) δ_nonneg δ_le small whole spent

/-- **One bound serves for all grids.** There are test velocities such that, wherever these have
bounds that do not depend on the grid, neither do the pressures. Through the port `i` of `T` alone,
of those in `T`, some flow gets in that test velocities come near. -/
theorem exists_one_add_sum_abs_le (few : {i | (device.port i).Nonempty}.Finite)
    (closed : ∀ i, IsCompact (device.port i)) (bounded : Bornology.IsBounded device.Ω)
    (apart : ∀ i k, i ≠ k → Disjoint (device.port i) (device.port k))
    (through : ∀ i ∈ T, ∃ v ∈ device.testFlows.topologicalClosure,
      ∀ k ∈ T, device.entering k v = (Pi.single i 1 : σ → ℝ) k) :
    ∃ (n : ℕ) (w : Fin n → ℝ³ → ℝ³), (∀ j, device.IsTestVelocity (w j)) ∧
      ∀ B ≥ 0, ∀ c ≥ 0, ∀ α ≥ 0, ∀ ω ≥ 0, ∃ L ≥ 1, ∃ δ₀ > 0, ∀ {g : FluidGrid ℝ} {o : ℝ³}
        {P : σ → ℝ} {held U : g.shape.Face → ℝ} {Q : g.shape.Sites → ℝ}
        {M : Matrix g.shape.Face g.shape.Face ℝ} {δ : ℝ}, 0 ≤ δ → δ ≤ δ₀ →
          ∑ a, g.h a ≤ δ₀ → g.Fills o device P held → (∀ a, 0 < g.h a) → (∀ a, 0 < g.shape.dim a) →
          (∀ u v, u ⬝ᵥ M *ᵥ v = v ⬝ᵥ M *ᵥ u) → (∀ u, 0 ≤ u ⬝ᵥ M *ᵥ u) →
          (∀ x, g.carries x = false → U x = 0) →
          (∀ x, g.carries x → |(M *ᵥ U + g.G *ᵥ Q) x - g.force 0 held 0 x| ≤
            B + δ * (1 + ∑ i ∈ T, |P i|)) →
          (∀ i ∉ T, |P i| ≤ B) →
          (∀ i ∈ T, |g.inflow o device i U| ≤ B + δ * (1 + ∑ i ∈ T, |P i|)) →
          g.leak U Q ≤ δ * (1 + ∑ i ∈ T, |P i|) ^ 2 →
          g.size U ≤ c * √((∏ a, g.h a) * (U ⬝ᵥ M *ᵥ U)) →
          (∀ j, √((∏ a, g.h a) * (g.faceMean o (fun a x => w j x a) ⬝ᵥ
            M *ᵥ g.faceMean o fun a x => w j x a)) ≤ α) →
          (∀ j, g.size (g.faceMean o fun a x => w j x a) ≤ ω) → 1 + ∑ i ∈ T, |P i| ≤ L := by
  let F : Finset σ := few.toFinset ∪ T
  have none (i : σ) (i_notMem : i ∉ F) : device.port i = ∅ :=
    not_nonempty_iff_eq_empty.mp fun some =>
      i_notMem (Finset.mem_union_left _ (by simpa using some))
  have stands (i : σ) : ∃ χ, device.untied.IsTestSolute (Pi.single i 1) χ :=
    (device.untied.exists_isTestSolute F none (fun _ => subset_rfl) closed
      (fun i _ k _ ne => apart i k ne) (Pi.single i 1)).imp fun _ found => found.1
  obtain ⟨C, C_nonneg, reaches⟩ := exists_abs_inflow_le apart none bounded stands
  obtain ⟨n, w, tests, _, _, shared⟩ := device.exists_shares T
  have each (i : σ) : ∃ share : Fin n → ℝ, i ∈ T → ∀ k ∈ T,
      (Pi.single i 1 : σ → ℝ) k = ∑ j, share j * device.entering k (tests j).toMotion.fst := by
    by_cases i_mem : i ∈ T
    · obtain ⟨v, v_mem, enters⟩ := through i i_mem
      obtain ⟨a, -, same⟩ := shared v v_mem
      exact ⟨a, fun _ k k_mem => (enters k k_mem).symm.trans (same k k_mem)⟩
    · exact ⟨0, fun mem => absurd mem i_mem⟩
  choose share shares using each
  obtain ⟨δ₁, δ₁_pos, stills⟩ := exists_isStillBeside (device := device)
    (fun j => (tests j).compact) fun j => (tests j).no_slip
  refine ⟨n, w, tests, fun B B_nonneg c c_nonneg α α_nonneg ω ω_nonneg => ?_⟩
  let N : ℝ := ∑ i ∈ T, ∑ j, |share i j|
  let K : ℝ := 1 + 2 * √(3 * volume.real device.Ω)
  let b' : ℝ := B + F.card * (B * C)
  let D : ℝ := 16 * N ^ 2 * (α ^ 2 * (1 + (1 + F.card * (B * C)) + (K * c) ^ 2) + (K * ω) ^ 2)
  have D_nonneg : 0 ≤ D := by positivity
  have least : 0 ≤ 16 * N ^ 2 * (α ^ 2 * (B + b' ^ 2 * (K * c) ^ 2) + (K * ω) ^ 2 * b' ^ 2) := by
    positivity
  refine ⟨_, by linarith, min (1 / (D + 1)) δ₁, by positivity,
    fun {g o P held U Q M δ} δ_nonneg δ_le h_le fills h_pos wide symm nonneg idle balance others
      asked leaks moved tested sized =>
      one_add_sum_abs_le tests (stills g (h_le.trans (min_le_right _ _)))
        (fun i i_mem => shares i i_mem) stands fills h_pos wide bounded apart none
        Finset.subset_union_right symm nonneg idle rfl rfl B_nonneg B_nonneg c_nonneg δ_nonneg
        ((δ_le.trans (min_le_left _ _)).trans ?_)
          α_nonneg ω_nonneg C_nonneg (fun i i_mem E still => ?_) balance
        (fun i _ => others i) asked leaks moved tested sized (N := N) (K := K) (b' := b') rfl rfl
        rfl ?_⟩
  · exact (div_le_one (by positivity)).mpr (by linarith)
  · exact (reaches i i_mem fills h_pos still).trans (mul_le_mul_of_nonneg_left
      (add_le_add_left (fills.sqrt_extend_le h_pos E) _) C_nonneg)
  · refine (mul_le_mul_of_nonneg_left (δ_le.trans (min_le_left _ _)) D_nonneg).trans ?_
    rw [mul_one_div]
    exact (div_le_one (by positivity)).mpr (by linarith)

omit [DecidableEq σ] in
/-- No velocity at all is a test velocity. -/
private theorem isTestVelocity_zero : device.IsTestVelocity (0 : ℝ³ → ℝ³) where
  smooth := contDiff_const
  compact := HasCompactSupport.zero
  no_slip := by simp [tsupport]
  incompressible := fun x _ => by simp [div]
  normal := fun i x _ => ⟨0, by simp⟩

omit [DecidableEq σ] in
/-- **The means of finitely many test velocities over the faces** have a size with one bound for all
fine grids. -/
theorem exists_size_faceMean_le {J : Type*} [Finite J] {w : J → ℝ³ → ℝ³}
    (tests : ∀ j, device.IsTestVelocity (w j)) (bounded : Bornology.IsBounded device.Ω) :
    ∃ ω ≥ 0, ∃ δ₀ > 0, ∀ {g : FluidGrid ℝ} {o : ℝ³} {P : σ → ℝ} {held : g.shape.Face → ℝ},
      g.Fills o device P held → (∀ a, 0 < g.h a) → ∑ a, g.h a ≤ δ₀ →
        ∀ j, g.size (g.faceMean o fun a x => w j x a) ≤ ω := by
  classical
  cases nonempty_fintype J
  obtain ⟨δ₀, δ₀_pos, steady⟩ :=
    (Device.IsTestFamily.blends isTestVelocity_zero tests).steady 1 one_pos
  obtain ⟨δ₁, δ₁_pos, stills⟩ := exists_isStillBeside (device := device)
    (fun j => (tests j).compact) fun j => (tests j).no_slip
  have own (j : J) : w j = blend 0 w (Pi.single j 1) := by
    funext x
    simp [Blend.blend_apply, Pi.single_apply]
  have energy (j : J) :
      0 ≤ 6 * ((∫ x in device.Ω, ‖w j x‖ ^ 2) + 1 ^ 2 * volume.real device.Ω) := by
    positivity
  refine ⟨√(∑ j, 6 * ((∫ x in device.Ω, ‖w j x‖ ^ 2) + 1 ^ 2 * volume.real device.Ω)),
    Real.sqrt_nonneg _, min δ₀ δ₁, by positivity,
      fun fills h_pos h_le j => Real.le_sqrt_of_sq_le ?_⟩
  refine (fills.size_faceMean_sq_le h_pos bounded (tests j) (η := 1) (fun x y close =>
    steady (w j) ⟨Pi.single j 1, ?_, own j⟩ x y (close.trans (h_le.trans (min_le_left _ _))))
      (stills _ (h_le.trans (min_le_right _ _)) j)).trans
        (Finset.single_le_sum (fun j _ => energy j) (Finset.mem_univ j))
  exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun k => by
    by_cases same : k = j <;> simp [same]

/-- The square of the size of velocities. -/
private theorem size_sq (h_pos : ∀ a, 0 < g.h a) (E : g.shape.Face → ℝ) :
    g.size E ^ 2 = (∏ a, g.h a) * ∑ x, g.halvesBeside 1 x * E x ^ 2 :=
  Real.sq_sqrt (mul_nonneg (Finset.prod_nonneg fun a _ => (h_pos a).le)
    (Finset.sum_nonneg fun x _ => mul_nonneg (halvesBeside_nonneg (fun _ _ => zero_le_one) x)
      (sq_nonneg _)))

/-- **The pressures of a shallow solve are bounded**, on every fine grid alike. The sites resist the
fluid by no less than `least` and by no more than `B`, and all that the solve is given is at most
`B`. What it leaves of the balance, brings in amiss, and loses may grow with the pressures, the last
with their square, if it is a small share. -/
theorem exists_shallow_pressures_le (few : {i | (device.port i).Nonempty}.Finite)
    (closed : ∀ i, IsCompact (device.port i)) (bounded : Bornology.IsBounded device.Ω)
    (apart : ∀ i k, i ≠ k → Disjoint (device.port i) (device.port k))
    (through : ∀ i ∈ T, ∃ v ∈ device.testFlows.topologicalClosure,
      ∀ k ∈ T, device.entering k v = (Pi.single i 1 : σ → ℝ) k) {least B : ℝ}
    (least_pos : 0 < least) (B_nonneg : 0 ≤ B) :
    ∃ L ≥ 1, ∃ δ₀ > 0, ∀ {g : FluidGrid ℝ} {o : ℝ³} {P : σ → ℝ} {held U : g.shape.Face → ℝ}
      {rough Q : g.shape.Sites → ℝ} {δ : ℝ}, 0 ≤ δ → δ ≤ δ₀ → ∑ a, g.h a ≤ δ₀ →
        g.Fills o device P held → (∀ a, 0 < g.h a) → (∀ a, 0 < g.shape.dim a) →
        (∀ t, g.fluid t → rough t ∈ Icc least B) → (∀ x, g.carries x = false → U x = 0) →
        (∀ x, g.carries x → |g.halvesBeside rough x * U x + (g.G *ᵥ Q) x - g.force 0 held 0 x| ≤
          B + δ * (1 + ∑ i ∈ T, |P i|)) →
        (∀ i ∉ T, |P i| ≤ B) →
        (∀ i ∈ T, |g.inflow o device i U| ≤ B + δ * (1 + ∑ i ∈ T, |P i|)) →
        g.leak U Q ≤ δ * (1 + ∑ i ∈ T, |P i|) ^ 2 → 1 + ∑ i ∈ T, |P i| ≤ L := by
  obtain ⟨n, w, tests, all⟩ := exists_one_add_sum_abs_le few closed bounded apart through
  obtain ⟨ω, ω_nonneg, δ₁, δ₁_pos, sized⟩ := exists_size_faceMean_le tests bounded
  obtain ⟨L, L_ge, δ₂, δ₂_pos, all⟩ := all B B_nonneg (√(1 / least)) (Real.sqrt_nonneg _)
    (√(B * ω ^ 2)) (Real.sqrt_nonneg _) ω ω_nonneg
  refine ⟨L, L_ge, min δ₁ δ₂, by positivity, fun {g o P held U rough Q δ} δ_nonneg δ_le h_le fills
    h_pos wide rough_mem idle balance others asked leaks => ?_⟩
  have V_nonneg : 0 ≤ ∏ a, g.h a := Finset.prod_nonneg fun a _ => (h_pos a).le
  have energy (E : g.shape.Face → ℝ) : E ⬝ᵥ diagonal (g.halvesBeside rough) *ᵥ E =
      ∑ x, g.halvesBeside rough x * E x ^ 2 := by
    simp only [dotProduct, mulVec_diagonal]
    exact Finset.sum_congr rfl fun x _ => by ring
  have rough_nonneg (x : g.shape.Face) : 0 ≤ g.halvesBeside rough x :=
    halvesBeside_nonneg (fun t fluid => least_pos.le.trans (rough_mem t fluid).1) x
  have sized := fun j => sized fills h_pos (h_le.trans (min_le_left _ _)) j
  refine all (M := diagonal (g.halvesBeside rough)) δ_nonneg (δ_le.trans (min_le_right _ _))
    (h_le.trans (min_le_right _ _)) fills h_pos wide (fun u v => ?_) (fun u => ?_) idle
      (fun x carries => ?_) others asked leaks ?_ (fun j => ?_) sized
  · simp only [dotProduct, mulVec_diagonal]
    exact Finset.sum_congr rfl fun x _ => by ring
  · rw [energy]
    exact Finset.sum_nonneg fun x _ => mul_nonneg (rough_nonneg x) (sq_nonneg _)
  · simpa only [Pi.add_apply, mulVec_diagonal] using balance x carries
  · rw [energy, ← Real.sqrt_mul (by positivity)]
    refine Real.le_sqrt_of_sq_le ?_
    rw [one_div, ← div_eq_inv_mul, le_div_iff₀ least_pos, mul_comm]
    exact mul_size_sq_le h_pos (fun t fluid => (rough_mem t fluid).1) U
  · have squared : g.size (g.faceMean o fun a x => w j x a) ^ 2 ≤ ω ^ 2 :=
      pow_le_pow_left₀ (Real.sqrt_nonneg _) (sized j) 2
    set W := g.faceMean o fun a x => w j x a
    rw [energy]
    refine Real.sqrt_le_sqrt (le_trans ?_ (mul_le_mul_of_nonneg_left squared B_nonneg))
    rw [size_sq h_pos, mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ V_nonneg
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    have side (s : Option g.shape.Sites) :
        (s.filter g.fluid).elim 0 rough ≤ B * (s.filter g.fluid).elim 0 1 := by
      cases s with
      | none => simp
      | some t =>
        by_cases fluid : g.fluid t
        · simpa [Option.filter, fluid] using (rough_mem t fluid).2
        · simp [Option.filter, fluid]
    unfold halvesBeside
    linarith [side (g.shape.lowerSite x.1 x.2), side (g.shape.upperSite x.1 x.2)]

omit [DecidableEq σ] in
/-- **What viscosity takes of the means of test velocities** has one bound for all fine grids. The
solver at rest is near no flow, and so it is as far from a test velocity as this is from none. -/
theorem exists_energy_faceMean_le {J : Type*} [Finite J] {axis : σ → Fin 3} {w : J → ℝ³ → ℝ³}
    (tests : ∀ j, device.IsTestVelocity (w j)) (few : {i | (device.port i).Nonempty}.Finite)
    (closed : ∀ i, IsCompact (device.port i)) (bounded : Bornology.IsBounded device.Ω)
    (lies : device.LiesAcross axis) {H : ℝ} (H_pos : 0 < H) :
    ∃ D ≥ 0, ∃ δ₀ > 0, ∀ {g : FluidGrid ℝ} {o : ℝ³} {P : σ → ℝ} {held : g.shape.Face → ℝ},
      g.IsLaidOver o device axis P held → (∀ a, 0 < g.h a) → ∑ a, g.h a ≤ δ₀ →
      (∃ a, g.IsSheltered a ∧ (g.shape.dim a + 1) * g.h a ≤ H) →
        ∀ j, (∏ a, g.h a) * (g.faceMean o (fun a x => w j x a) ⬝ᵥ
          g.A 0 *ᵥ g.faceMean o fun a x => w j x a) ≤ D := by
  classical
  cases nonempty_fintype J
  have fields : device.Smoothed axis (0 : σ → ℝ) 0 0 0 :=
    { test := isTestVelocity_zero
      stress := ⟨contDiff_const, HasCompactSupport.zero, fun i x _ => by simp⟩
      pressure := ⟨contDiff_const, HasCompactSupport.zero, 0, fun i => .of_forall fun x => by
        cases device.untied.reservoirs.behind i <;> simp⟩ }
  obtain ⟨δ₀, δ₀_pos, near⟩ := exists_energy_le tests bounded few closed lies (d := 0) (s := 0)
    continuousOn_const continuousOn_const fields H_pos one_pos
  let most (j : J) : ℝ := 18 * (H ^ 2 *
    (∫ x in device.Ω, ‖imbalance 0 0 (blend 0 w (Pi.single j 1)) 0 0 x‖ ^ 2) + 4 *
      ∫ x in device.Ω, ‖velocityGradient (blend 0 w (Pi.single j 1)) x - (0 : ℝ³ → _) x‖ ^ 2) + 1
  have most_nonneg (j : J) : 0 ≤ most j := by positivity
  refine ⟨2 * ∑ j, most j, mul_nonneg zero_le_two (Finset.sum_nonneg fun j _ => most_nonneg j), δ₀,
    δ₀_pos, fun {g o P held} laid h_pos h_le sheltered j => ?_⟩
  have own : w j = blend 0 w (Pi.single j 1) := by
    funext x
    simp [Blend.blend_apply, Pi.single_apply]
  have nothing (x : g.shape.Face) : g.meanBeside 0 x = 0 := by
    unfold meanBeside
    split <;> simp
  have rest : g.IsSolveOver o device axis 0 0 0 0 0 0 0 H δ₀ 0 0 0 :=
    { h_pos := h_pos
      h_le := h_le
      laid := { laid with
        port := fun x up carries edge => by
          obtain ⟨i, -, there⟩ := laid.port x up carries edge
          exact ⟨i, rfl, there⟩ }
      sheltered := sheltered
      drag_nonneg := fun _ => le_rfl
      dragged := fun x _ => by simp
      pushed := fun x _ => by simp [nothing]
      idle := fun _ _ => rfl
      balance := fun x _ => by
        have zero : g.force 0 0 0 x = 0 := by
          unfold force
          simp only [Pi.zero_apply, nothing]
          cases g.shape.lowerSite x.1 x.2 <;> cases g.shape.upperSite x.1 x.2 <;> simp
        simp [zero]
      leaks := by simpa [leak] using δ₀_pos.le }
  have small : g.errorEnergy 0 (0 - g.faceMean o fun a x => w j x a) ≤ most j := by
    refine own ▸ (near (Pi.single j 1) ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun k => by
      by_cases same : k = j <;> simp [same]) le_rfl rest).trans_eq ?_
    simp [most]
  rw [zero_sub, errorEnergy, mulVec_neg, neg_dotProduct_neg] at small
  simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero] at small
  have one := Finset.single_le_sum (f := most) (fun j _ => most_nonneg j) (Finset.mem_univ j)
  linarith

/-- **So are those of a resolved solve**, between walls at most `H` apart. -/
theorem exists_resolved_pressures_le {axis : σ → Fin 3}
    (few : {i | (device.port i).Nonempty}.Finite) (closed : ∀ i, IsCompact (device.port i))
    (bounded : Bornology.IsBounded device.Ω)
    (apart : ∀ i k, i ≠ k → Disjoint (device.port i) (device.port k))
    (lies : device.LiesAcross axis)
    (through : ∀ i ∈ T, ∃ v ∈ device.testFlows.topologicalClosure,
      ∀ k ∈ T, device.entering k v = (Pi.single i 1 : σ → ℝ) k) {H B : ℝ} (H_pos : 0 < H)
    (B_nonneg : 0 ≤ B) :
    ∃ L ≥ 1, ∃ δ₀ > 0, ∀ {g : FluidGrid ℝ} {o : ℝ³} {P : σ → ℝ} {held drag U : g.shape.Face → ℝ}
      {Q : g.shape.Sites → ℝ} {δ : ℝ}, 0 ≤ δ → δ ≤ δ₀ → ∑ a, g.h a ≤ δ₀ →
        g.IsLaidOver o device axis P held → (∀ a, 0 < g.h a) →
        (∃ a, g.IsSheltered a ∧ (g.shape.dim a + 1) * g.h a ≤ H) → (∀ x, drag x ∈ Icc 0 B) →
        (∀ x, g.carries x = false → U x = 0) →
        (∀ x, g.carries x → |(g.A drag *ᵥ U + g.G *ᵥ Q) x - g.force 0 held 0 x| ≤
          B + δ * (1 + ∑ i ∈ T, |P i|)) →
        (∀ i ∉ T, |P i| ≤ B) →
        (∀ i ∈ T, |g.inflow o device i U| ≤ B + δ * (1 + ∑ i ∈ T, |P i|)) →
        g.leak U Q ≤ δ * (1 + ∑ i ∈ T, |P i|) ^ 2 → 1 + ∑ i ∈ T, |P i| ≤ L := by
  obtain ⟨n, w, tests, all⟩ := exists_one_add_sum_abs_le few closed bounded apart through
  obtain ⟨ω, ω_nonneg, δ₁, δ₁_pos, sized⟩ := exists_size_faceMean_le tests bounded
  obtain ⟨D, D_nonneg, δ₂, δ₂_pos, slowed⟩ :=
    exists_energy_faceMean_le tests few closed bounded lies H_pos
  obtain ⟨L, L_ge, δ₃, δ₃_pos, all⟩ := all B B_nonneg H H_pos.le
    (√(D + B * (2 * ω ^ 2))) (Real.sqrt_nonneg _) ω ω_nonneg
  refine ⟨L, L_ge, min (min δ₁ δ₂) δ₃, by positivity, fun {g o P held drag U Q δ} δ_nonneg δ_le h_le
    laid h_pos sheltered drag_mem idle balance others asked leaks => ?_⟩
  have V_nonneg : 0 ≤ ∏ a, g.h a := Finset.prod_nonneg fun a _ => (h_pos a).le
  have wide (a : Fin 3) : 0 < g.shape.dim a := one_pos.trans (laid.deep a)
  have dragOn_mem (x : g.shape.Face) : g.dragOn drag x ∈ Icc 0 B := by
    unfold dragOn
    split_ifs
    exacts [drag_mem x, ⟨le_rfl, B_nonneg⟩]
  have still : g.dragOn 0 = 0 := by
    funext x
    simp [dragOn]
  have energy (E : g.shape.Face → ℝ) : E ⬝ᵥ g.A drag *ᵥ E =
      E ⬝ᵥ g.A 0 *ᵥ E + ∑ x, g.dragOn drag x * E x ^ 2 := by
    rw [dotProduct_A, dotProduct_A, still, add_assoc, ← Finset.sum_add_distrib]
    simp only [Pi.zero_apply, add_zero, add_mul]
  have E_nonneg (E : g.shape.Face → ℝ) : 0 ≤ E ⬝ᵥ g.A 0 *ᵥ E := by
    rw [dotProduct_A, still]
    refine add_nonneg (mul_nonneg (by norm_num) (Finset.sum_nonneg fun x _ =>
      Finset.sum_nonneg fun y _ => mul_nonneg (w_nonneg x y) (sq_nonneg _)))
        (Finset.sum_nonneg fun x _ => mul_nonneg ?_ (sq_nonneg _))
    simpa using hold_nonneg x
  have drag_nonneg (E : g.shape.Face → ℝ) : 0 ≤ ∑ x, g.dragOn drag x * E x ^ 2 :=
    Finset.sum_nonneg fun x _ => mul_nonneg (dragOn_mem x).1 (sq_nonneg _)
  have sized := fun j => sized laid.toFills h_pos
    (h_le.trans ((min_le_left _ _).trans (min_le_left _ _))) j
  refine all (M := g.A drag) δ_nonneg (δ_le.trans (min_le_right _ _))
    (h_le.trans (min_le_right _ _)) laid.toFills h_pos wide (fun u v => ?_) (fun u => ?_) idle
      balance others asked leaks ?_ (fun j => ?_) sized
  · have symm : (g.A drag)ᵀ = g.A drag := by
      simp only [A, transpose_add, diagonal_transpose, WeightedGraph.transpose_laplacian w_symm]
    rw [dotProduct_mulVec, ← mulVec_transpose, symm, dotProduct_comm]
  · rw [energy]
    exact add_nonneg (E_nonneg u) (drag_nonneg u)
  · have squares := sum_sq_le_of_sheltered sheltered h_pos idle
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, Real.sq_sqrt (mul_nonneg V_nonneg (by
      rw [energy]; exact add_nonneg (E_nonneg U) (drag_nonneg U))), size_sq h_pos, mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ V_nonneg
    refine (Finset.sum_le_sum fun x _ => ?_).trans (squares.trans (mul_le_mul_of_nonneg_left ?_
      (sq_nonneg H)))
    · refine mul_le_of_le_one_left (sq_nonneg _) ?_
      have each (side : Option g.shape.Sites) :
          (side.filter g.fluid).elim (0 : ℝ) (1 : g.shape.Sites → ℝ) ≤ 1 := by
        cases side.filter g.fluid <;> simp
      unfold halvesBeside
      linarith [each (g.shape.lowerSite x.1 x.2), each (g.shape.upperSite x.1 x.2)]
    · rw [energy]
      exact le_add_of_nonneg_right (drag_nonneg U)
  · set W := g.faceMean o fun a x => w j x a with W_eq
    have closed (x) (idle : g.carries x = false) : W x = 0 := by simp [W_eq, faceMean, idle]
    have viscous := slowed laid h_pos (h_le.trans ((min_le_left _ _).trans (min_le_right _ _)))
      sheltered j
    have squares := laid.toFills.sum_sq_le_size h_pos wide closed
    have squared := pow_le_pow_left₀ (Real.sqrt_nonneg _) (sized j) 2
    refine Real.sqrt_le_sqrt ?_
    rw [energy, mul_add]
    refine add_le_add viscous ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (squares.trans
      (mul_le_mul_of_nonneg_left squared zero_le_two)) B_nonneg)
    rw [mul_left_comm B, Finset.mul_sum Finset.univ _ B]
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ =>
      mul_le_mul_of_nonneg_right (dragOn_mem x).2 (sq_nonneg _)) V_nonneg

end FluidGrid

end MicroSimulator
