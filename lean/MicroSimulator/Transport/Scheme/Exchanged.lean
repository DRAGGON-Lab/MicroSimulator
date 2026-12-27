module

public import MicroSimulator.Transport.Scheme.Laid /- IsLaid, sideRate -/

/-!
# What a step exchanges with reservoirs

Some ports of a grid open onto *reservoirs*, each a mixed volume of liquid. A port stands at the
level of its reservoir, `portLevel`, and over a step the reservoir loses what enters through the
sides at its ports, `sidesOnto`. The level at the ports is that at the start of the step, while the
concentrations at the sites are those at its end.

An error of the level acts on the sites beside the ports, where the squares of the spacing divide
it, and the errors there act on the reservoir. What bounds both is diffusion through the ports. It
spends the square of the difference between the error at a site and that of the level behind it. The
error of the level that a step adds is paid from this as long as a step takes no more than a part of
what a reservoir holds, `reservoir_sq_le`.
-/

@[expose] public section

open MicroSimulator.Lattice (Direction)

namespace MicroSimulator

variable {ι σ : Type*}

/-- **The levels at the ports**: that of the reservoir behind a port, for the levels `b` of the
reservoirs, and the level that is stated for the port if there is none. -/
def portLevel (onto : σ → Option ℕ) (level : σ → ℝ) (b : ℕ → ℝ) (p : σ) : ℝ :=
  (onto p).elim (level p) b

open Classical in
/-- **The sides at the ports of a reservoir.** -/
noncomputable def sidesOnto [Fintype ι] (onto : σ → Option ℕ)
    (behind : ι → Direction → Behind ι σ) (j : ℕ) : Finset (ι × Direction) :=
  {t | ∃ p, behind t.1 t.2 = .port p ∧ onto p = some j}

/-- **What a side at the port of a reservoir makes**, from what it makes at each reservoir. -/
def ofReservoir (onto : σ → Option ℕ) (F : ℕ → ℝ) : Behind ι σ → ℝ
  | .port p => (onto p).elim 0 F
  | _ => 0

/-- **A sum over the sides of the reservoirs** is one over the sides of the sites. -/
theorem sum_sidesOnto [Fintype ι] {onto : σ → Option ℕ} {behind : ι → Direction → Behind ι σ}
    {held : Finset ℕ} (onto_mem : ∀ p j, onto p = some j → j ∈ held)
    (F : ι × Direction → ℕ → ℝ) : ∑ j ∈ held, ∑ t ∈ sidesOnto onto behind j, F t j =
      ∑ i, ∑ d, ofReservoir onto (F (i, d)) (behind i d) := by
  classical
  rw [← Fintype.sum_prod_type' (f := fun i d => ofReservoir onto (F (i, d)) (behind i d))]
  have each (j : ℕ) : ∑ t ∈ sidesOnto onto behind j, F t j =
      ∑ t, if t ∈ sidesOnto onto behind j then F t j else 0 := by
    rw [Finset.sum_ite_mem, Finset.univ_inter]
  rw [Finset.sum_congr rfl fun j _ => each j, Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => ?_
  rcases here : behind t.1 t.2 with k | p | _
  · exact Finset.sum_eq_zero fun j _ => ite_eq_right (by simp [sidesOnto, here])
  · rcases opens : onto p with _ | k
    · simp only [ofReservoir, opens, Option.elim_none]
      exact Finset.sum_eq_zero fun j _ => ite_eq_right (by simp [sidesOnto, here, opens])
    · simp only [ofReservoir, opens, Option.elim_some]
      rw [Finset.sum_eq_single_of_mem k (onto_mem p k opens) fun j _ other =>
        ite_eq_right (by simpa [sidesOnto, here, opens] using fun eq => other eq.symm)]
      exact ite_eq_left (by simp [sidesOnto, here, opens])
  · exact Finset.sum_eq_zero fun j _ => ite_eq_right (by simp [sidesOnto, here])

/-- What a side between two sites makes of `x`, by half the change of a number `c` across it. -/
noncomputable def acrossSide (behind : ι → Direction → Behind ι σ) (c : ι → ℝ)
    (x : ι → Direction → ℝ) (i : ι) (d : Direction) : ℝ :=
  match behind i d with
  | .site k => (c i - c k) / 2 * x i d
  | _ => 0

/-- **What crosses the ports of a reservoir** is what each site gives, weighed by a number `c` that
is one beside these ports and zero beside all others, less what the sites exchange by the changes of
this number. -/
theorem sum_sidesOnto_eq [Fintype ι] {onto : σ → Option ℕ} {behind : ι → Direction → Behind ι σ}
    {x : ι → Direction → ℝ} (back : ∀ i j d, behind i d = .site j →
      behind j (d.1, !d.2) = .site i)
    (opposite : ∀ i j d, behind i d = .site j → x j (d.1, !d.2) = -x i d)
    (closed : ∀ i d, behind i d = .wall → x i d = 0) {c : ι → ℝ} {j : ℕ}
    (beside : ∀ i d p, behind i d = .port p → c i * x i d = if onto p = some j then x i d else 0) :
    ∑ t ∈ sidesOnto onto behind j, x t.1 t.2 =
      ∑ i, c i * ∑ d, x i d - ∑ i, ∑ d, acrossSide behind c x i d := by
  classical
  -- each side of a face by the other
  let over (t : ι × Direction) : ι × Direction :=
    if let .site k := behind t.1 t.2 then (k, (t.2.1, !t.2.2)) else t
  have twice : Function.Involutive over := by
    rintro ⟨i, d⟩
    rcases here : behind i d with k | p | _
    · have there := back i k d here
      simp [over, here, there]
    · simp [over, here]
    · simp [over, here]
  let own (t : ι × Direction) : ℝ :=
    if let .site _ := behind t.1 t.2 then c t.1 * x t.1 t.2 else 0
  let next (t : ι × Direction) : ℝ :=
    if let .site k := behind t.1 t.2 then c k * x t.1 t.2 else 0
  have turned : ∑ t, own t = -∑ t, next t := by
    rw [← Equiv.sum_comp twice.toPerm own, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun ⟨i, d⟩ _ => ?_
    rcases here : behind i d with k | p | _
    · have there := back i k d here
      simp [over, own, next, here, there, opposite i k d here]
    · simp [over, own, next, here]
    · simp [over, own, next, here]
  have split : ∑ i, c i * ∑ d, x i d =
      ∑ t, own t + ∑ t ∈ sidesOnto onto behind j, x t.1 t.2 := by
    have chosen : ∑ t ∈ sidesOnto onto behind j, x t.1 t.2 =
        ∑ t, if t ∈ sidesOnto onto behind j then x t.1 t.2 else 0 := by
      rw [Finset.sum_ite_mem, Finset.univ_inter]
    rw [chosen, ← Finset.sum_add_distrib, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    rcases here : behind i d with k | p | _
    · simp [own, here, sidesOnto]
    · simp [own, here, sidesOnto, beside i d p here]
    · simp [own, here, sidesOnto, closed i d here]
  have halves : ∑ i, ∑ d, acrossSide behind c x i d =
      1 / 2 * (∑ t, own t - ∑ t, next t) := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun d _ => ?_
    rcases here : behind i d with k | p | _
    · simp only [own, next, here, acrossSide]
      ring
    · simp [own, next, here, acrossSide]
    · simp [own, next, here, acrossSide]
  rw [split, halves]
  linarith

/-- **A step takes little from the reservoirs** `held` of the volumes `size`, beside sites that hold
`V` each. They keep the shares `kept` as the rest runs over. No more is taken from one than half of
what it holds, and the flow draws no more from it than `C₀` times its volume in a unit of time. -/
structure IsSpared [Fintype ι] (onto : σ → Option ℕ) (behind : ι → Direction → Behind ι σ)
    (held : Finset ℕ) (size : ℕ → ℝ) (V C₀ : ℝ) (D : ι → Direction → ℝ) (h : Fin 3 → ℝ)
    (w : ι → Direction → ℝ) (Δt : ℝ) (kept : ℕ → ℝ) : Prop where
  /-- no reservoir is empty -/
  size_pos : ∀ j ∈ held, 0 < size j
  /-- what is kept is a share -/
  kept_mem : ∀ j ∈ held, kept j ∈ Set.Icc 0 1
  /-- a step takes at most half of what is there -/
  takes : ∀ j ∈ held, Δt * (V * ∑ t ∈ sidesOnto onto behind j,
    (D t.1 t.2 / h t.2.1 ^ 2 + max (-w t.1 t.2) 0 / h t.2.1)) ≤ size j / 2
  /-- the flow does not draw too fast -/
  drawn : ∀ j ∈ held, |V * ∑ t ∈ sidesOnto onto behind j, w t.1 t.2 / h t.2.1| ≤ C₀ * size j

/-- **What a step takes from a reservoir**: what enters the sites `c` through the sides at its ports
from the level `b`, by the volume of the reservoir. -/
noncomputable def takenFrom [Fintype ι] (onto : σ → Option ℕ)
    (behind : ι → Direction → Behind ι σ) (size : ℕ → ℝ) (V : ℝ) (D : ι → Direction → ℝ)
    (h : Fin 3 → ℝ) (w : ι → Direction → ℝ) (c : ι → ℝ) (b : ℕ → ℝ) (j : ℕ) : ℝ :=
  V * (∑ t ∈ sidesOnto onto behind j,
    sideRate (D t.1 t.2) (h t.2.1) (w t.1 t.2) (c t.1) (b j)) / size j

/-- **A step of the reservoirs** from the levels `b` to `b'`, beside sites that come to the
concentrations `c'`. What enters the grid through the sides of a reservoir leaves it, and `made` is
fed into it. -/
structure IsExchanged [Fintype ι] (onto : σ → Option ℕ) (behind : ι → Direction → Behind ι σ)
    (held : Finset ℕ) (size : ℕ → ℝ) (V C₀ : ℝ) (D : ι → Direction → ℝ) (h : Fin 3 → ℝ)
    (w : ι → Direction → ℝ) (Δt : ℝ) (kept made : ℕ → ℝ) (c' : ι → ℝ) (b b' : ℕ → ℝ) : Prop
    extends IsSpared onto behind held size V C₀ D h w Δt kept where
  /-- each takes its step -/
  step : ∀ j ∈ held, b' j =
    kept j * (b j - Δt * takenFrom onto behind size V D h w c' b j + Δt * made j)

/-- **The square of the error of a level over a step** that takes from the reservoir what enters the
grid through its sides `S`. The error of the level is `ε₀`, and it is `ε₀ - Δψ` against the course
at the end of the step. Those of the sites are `e`, a side lets in `G`, and what it is off besides
is `y`. Diffusion through the sides pays for what the errors do to each other. -/
theorem reservoir_sq_le {τ : Type*} (S : Finset τ) {V s Δt C₀ ε₀ Δψ : ℝ} {κ v e y : τ → ℝ}
    (V_pos : 0 < V) (s_pos : 0 < s) (Δt_pos : 0 < Δt) (Δt_le : Δt ≤ 1 / 32) (C₀_nonneg : 0 ≤ C₀)
    (κ_nonneg : ∀ t ∈ S, 0 ≤ κ t) (loses : ∀ t ∈ S, 0 < κ t + v t)
    (takes : Δt * (V * ∑ t ∈ S, (κ t + v t)) ≤ 5 / 8 * s) (drawn : |V * ∑ t ∈ S, v t| ≤ C₀ * s)
    {G : τ → ℝ} (G_eq : ∀ t ∈ S, G t = κ t * (ε₀ - Δψ) - (κ t + v t) * e t + y t) :
    2 * Δt * (V * ∑ t ∈ S, (e t * G t + v t / 2 * e t ^ 2)) +
        (1 + Δt) * (s * (ε₀ - Δt / s * (V * ∑ t ∈ S, G t)) ^ 2) ≤
      (1 + (10 + 2 * C₀ + 2 * C₀ ^ 2) * Δt) * (s * ε₀ ^ 2) +
        (10 + 2 * C₀ + 2 * C₀ ^ 2) * (s * Δψ ^ 2) +
          32 * Δt * (V * ∑ t ∈ S, y t ^ 2 / (κ t + v t)) := by
  set ε := ε₀ - Δψ with ε_eq
  let z (t : τ) : ℝ := e t - ε
  set Λ := V * ∑ t ∈ S, (κ t + v t) with Λ_eq
  set A := V * ∑ t ∈ S, (κ t + v t) * z t ^ 2 with A_eq
  set H := V * ∑ t ∈ S, y t ^ 2 / (κ t + v t) with H_eq
  set W := V * ∑ t ∈ S, v t with W_eq
  set P := V * ∑ t ∈ S, (κ t + v t) * z t with P_eq
  set Y := V * ∑ t ∈ S, y t with Y_eq
  set K := V * ∑ t ∈ S, G t with K_eq
  have A_nonneg : 0 ≤ A := mul_nonneg V_pos.le
    (Finset.sum_nonneg fun t t_mem => mul_nonneg (loses t t_mem).le (sq_nonneg _))
  have H_nonneg : 0 ≤ H := mul_nonneg V_pos.le
    (Finset.sum_nonneg fun t t_mem => div_nonneg (sq_nonneg _) (loses t t_mem).le)
  have K_split : K = -P - W * ε + Y := by
    simp only [K, P, W, Y, z, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_neg_distrib,
      ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t t_mem => ?_
    rw [G_eq t t_mem]
    ring
  have P_sq : P ^ 2 ≤ Λ * A := by
    have := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul S (r := fun t => (κ t + v t) * z t)
      (f := fun t => κ t + v t) (g := fun t => (κ t + v t) * z t ^ 2)
      (fun t t_mem => (loses t t_mem).le)
      (fun t t_mem => mul_nonneg (loses t t_mem).le (sq_nonneg _)) fun t _ => (by ring : _ = _).le
    have := mul_le_mul_of_nonneg_left this (sq_nonneg V)
    simp only [P, Λ, A]
    linarith
  have Y_sq : Y ^ 2 ≤ Λ * H := by
    have := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul S (r := y)
      (f := fun t => κ t + v t) (g := fun t => y t ^ 2 / (κ t + v t))
      (fun t t_mem => (loses t t_mem).le)
      (fun t t_mem => div_nonneg (sq_nonneg _) (loses t t_mem).le) fun t t_mem => by
        rw [mul_div_cancel₀ _ (loses t t_mem).ne']
    have := mul_le_mul_of_nonneg_left this (sq_nonneg V)
    simp only [Y, Λ, H]
    linarith
  -- what the sites make of the errors
  have sites : V * ∑ t ∈ S, (e t * G t + v t / 2 * e t ^ 2) ≤
      ε * K - 15 / 32 * A + W / 2 * ε ^ 2 + 8 * H := by
    have each : ∑ t ∈ S, (e t * G t + v t / 2 * e t ^ 2) ≤ ∑ t ∈ S, (ε * G t -
        15 / 32 * ((κ t + v t) * z t ^ 2) + v t / 2 * ε ^ 2 + 8 * (y t ^ 2 / (κ t + v t))) := by
      refine Finset.sum_le_sum fun t t_mem => ?_
      have pos := loses t t_mem
      have young : z t * y t ≤ 1 / 32 * ((κ t + v t) * z t ^ 2) + 8 * (y t ^ 2 / (κ t + v t)) := by
        have square : 0 ≤ ((κ t + v t) * z t - 16 * y t) ^ 2 / (32 * (κ t + v t)) := by positivity
        have same : ((κ t + v t) * z t - 16 * y t) ^ 2 / (32 * (κ t + v t)) =
            1 / 32 * ((κ t + v t) * z t ^ 2) + 8 * (y t ^ 2 / (κ t + v t)) - z t * y t := by
          field_simp
          ring
        linarith
      have less := mul_nonneg (κ_nonneg t t_mem) (sq_nonneg (z t))
      rw [G_eq t t_mem] at *
      simp only [z] at *
      linarith
    refine (mul_le_mul_of_nonneg_left each V_pos.le).trans_eq ?_
    simp only [K, A, W, H, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← Finset.sum_mul, ← Finset.sum_div]
    ring
  -- what is taken in a step, by the errors
  set q := Δt ^ 2 / s with q_eq
  have q_nonneg : 0 ≤ q := by positivity
  have qΛ : q * Λ ≤ 5 / 8 * Δt := by
    have : q * Λ = Δt / s * (Δt * Λ) := by simp only [q]; ring
    rw [this]
    refine (mul_le_mul_of_nonneg_left takes (by positivity)).trans_eq ?_
    field_simp
  have qP : q * P ^ 2 ≤ 5 / 8 * Δt * A := by
    have := mul_le_mul_of_nonneg_left P_sq q_nonneg
    have := mul_le_mul_of_nonneg_right qΛ A_nonneg
    linarith
  have qY : q * Y ^ 2 ≤ 5 / 8 * Δt * H := by
    have := mul_le_mul_of_nonneg_left Y_sq q_nonneg
    have := mul_le_mul_of_nonneg_right qΛ H_nonneg
    linarith
  have qW : q * (W * ε) ^ 2 ≤ Δt / 32 * (C₀ ^ 2 * (s * ε ^ 2)) := by
    have squared := pow_le_pow_left₀ (abs_nonneg _) drawn 2
    rw [sq_abs] at squared
    have one := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right squared (sq_nonneg ε))
      q_nonneg
    have two : q * ((C₀ * s) ^ 2 * ε ^ 2) = Δt * (Δt * (C₀ ^ 2 * (s * ε ^ 2))) := by
      simp only [q]
      field_simp
    have three := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right Δt_le
      (by positivity : 0 ≤ C₀ ^ 2 * (s * ε ^ 2))) Δt_pos.le
    linarith
  have qK : q * K ^ 2 ≤ 9 / 8 * (q * P ^ 2) + 18 * (q * (W * ε) ^ 2) + 18 * (q * Y ^ 2) := by
    have : K ^ 2 ≤ 9 / 8 * P ^ 2 + 18 * (W * ε) ^ 2 + 18 * Y ^ 2 := by
      rw [K_split]
      nlinarith [sq_nonneg (P / 8 + (-W * ε + Y)), sq_nonneg (W * ε + Y)]
    have := mul_le_mul_of_nonneg_left this q_nonneg
    linarith
  have qK_nonneg : 0 ≤ q * K ^ 2 := by positivity
  have moved : -(2 * Δt * (Δψ * K)) ≤ 10 * (s * Δψ ^ 2) + 1 / 10 * (q * K ^ 2) := by
    have square : 0 ≤ 1 / 10 * (s * (10 * Δψ + Δt / s * K) ^ 2) := by positivity
    have same : 1 / 10 * (s * (10 * Δψ + Δt / s * K) ^ 2) =
        10 * (s * Δψ ^ 2) + 2 * Δt * (Δψ * K) + 1 / 10 * (q * K ^ 2) := by
      simp only [q]
      field_simp
      ring
    linarith
  have longer : -(2 * Δt * (Δt * (ε₀ * K))) ≤ Δt * (s * ε₀ ^ 2) + 1 / 32 * (q * K ^ 2) := by
    have square : 0 ≤ Δt * (s * (ε₀ + Δt / s * K) ^ 2) := by positivity
    have same : Δt * (s * (ε₀ + Δt / s * K) ^ 2) =
        Δt * (s * ε₀ ^ 2) + 2 * Δt * (Δt * (ε₀ * K)) + Δt * (q * K ^ 2) := by
      simp only [q]
      field_simp
      ring
    have := mul_le_mul_of_nonneg_right Δt_le qK_nonneg
    linarith
  have opened : (1 + Δt) * (s * (ε₀ - Δt / s * K) ^ 2) = s * ε₀ ^ 2 + Δt * (s * ε₀ ^ 2) -
      2 * Δt * (ε₀ * K) - 2 * Δt * (Δt * (ε₀ * K)) + (1 + Δt) * (q * K ^ 2) := by
    simp only [q]
    field_simp
    ring
  have short := mul_le_mul_of_nonneg_right Δt_le qK_nonneg
  have errors : s * ε ^ 2 ≤ 2 * (s * ε₀ ^ 2) + 2 * (s * Δψ ^ 2) := by
    have := mul_le_mul_of_nonneg_left (add_sq_le (a := ε₀) (b := -Δψ)) s_pos.le
    rw [← sub_eq_add_neg, neg_sq] at this
    linarith
  have flow : W * ε ^ 2 ≤ C₀ * (s * ε ^ 2) := by
    have := mul_le_mul_of_nonneg_right ((le_abs_self _).trans drawn) (sq_nonneg ε)
    linarith
  have scaled := mul_le_mul_of_nonneg_left sites (by positivity : 0 ≤ 2 * Δt)
  have flow' := mul_le_mul_of_nonneg_left flow Δt_pos.le
  have h₁ := mul_le_mul_of_nonneg_left errors (by positivity : 0 ≤ Δt * (C₀ + C₀ ^ 2))
  have h₂ : Δt * ((C₀ + C₀ ^ 2) * (s * Δψ ^ 2)) ≤ (C₀ + C₀ ^ 2) * (s * Δψ ^ 2) :=
    mul_le_of_le_one_left (by positivity) (by linarith)
  have h₃ : 0 ≤ Δt * A := by positivity
  have h₄ : 0 ≤ Δt * H := by positivity
  have h₅ : 0 ≤ Δt * (s * ε₀ ^ 2) := by positivity
  have h₆ : 0 ≤ Δt * (C₀ ^ 2 * (s * ε ^ 2)) := by positivity
  rw [opened]
  have ε_K : ε * K = ε₀ * K - Δψ * K := by simp only [ε]; ring
  rw [ε_K] at scaled
  linarith

end MicroSimulator
