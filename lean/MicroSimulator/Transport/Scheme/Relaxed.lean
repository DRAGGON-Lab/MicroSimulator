module

public import MicroSimulator.Transport.Scheme.Exchanged /- takenFrom, portLevel -/
public import MicroSimulator.Transport.Scheme.Jacobi /- sweep -/
public import MicroSimulator.Transport.Scheme.Limited /- limitedRate, vanLeerFaceValue_bounds -/

/-!
# The sweeps of a step keep its concentrations from going negative

`Jacobi` solves a step of the upwind scheme by sweeps. The limited scheme is solved in the same way,
but its sweeps go only a share `ω` of the way to the value that balances a site. What a site lacks
of its balance is

  `r_i + Δt · rate(c)_i - c_i`,

and a sweep adds to `c_i` the share `ω` of this over the diagonal `1 + Δt · loss_i`,
`TransportGrid.relaxed`. With the upwind scheme and `ω = 1` this is the sweep of `Jacobi`.

A sweep can take from a site only what the site loses to its faces and by decay. A face carries out
of a site at most `m` times its concentration, where `m` is one for the upwind scheme and two for
the limiter of van Leer. A sweep therefore leaves at least the share `1 - ω m` of what was there,
and no concentration becomes negative if `ω m ≤ 1`, `TransportGrid.relaxed_nonneg`. This holds after
each sweep, and not only in the limit. So a solve that stops early does not end below zero either,
`TransportGrid.IsSwept.nonneg`. The limiter of van Leer allows a share of one half and no more.
Enough sweeps of the upwind scheme solve its step to any tolerance, `TransportGrid.exists_isSwept`.

For this the right side of the step must not be negative. It is what the site has at the start, with
what the cells release and what the ports feed, less what the cells take up. The uptake is in
proportion to the concentration, so it leaves something in a step that is short enough,
`rightSide_nonneg`. A reservoir keeps its level from going negative if a step takes at most half of
what it holds, `sub_takenFrom_nonneg`.
-/

@[expose] public section

open MicroSimulator.Lattice (Direction)

open Filter Topology

namespace MicroSimulator

namespace TransportGrid

variable {ι : Type*} [Fintype ι] (grid : TransportGrid ι) (Δt : ℝ)

/-- **A relaxed sweep** with the face values `φ`: each site goes the share `ω` of the way to the
value that balances it against its neighbors as they stand. -/
noncomputable def relaxed (ω : ℝ) (φ : ι → ι → ℝ) (rhs c : ι → ℝ) (i : ι) : ℝ :=
  c i + ω * ((rhs i + Δt * grid.limitedRate φ c 0 i - c i) / (1 + Δt * grid.loss i))

/-- **The field `c'` is reached from `c` by sweeps** for the right side `rhs`. The faces carry at
most `m` times what is upwind of them, and a sweep goes at most the share `1 / m` of the way. -/
inductive IsSwept (rhs : ι → ℝ) (c : ι → ℝ) : (ι → ℝ) → Prop
  /-- no sweep changes nothing -/
  | start : IsSwept rhs c c
  /-- one more sweep -/
  | sweep {c' : ι → ℝ} (before : IsSwept rhs c c') {ω m : ℝ} {φ : ι → ι → ℝ} (ω_nonneg : 0 ≤ ω)
    (m_ge : 1 ≤ m) (share : ω * m ≤ 1)
    (faces : (∀ i, 0 ≤ c' i) → ∀ i j, 0 ≤ φ i j ∧ φ i j ≤ m * c' i) :
    IsSwept rhs c (grid.relaxed Δt ω φ rhs c')

variable {grid Δt} {rhs c c' : ι → ℝ}

/-- With the upwind face values the limited scheme is the upwind scheme. -/
theorem limitedRate_upwind (s : ι → ℝ) (i : ι) :
    grid.limitedRate (fun i _ => c i) c s i = grid.rate c s i := by
  rw [grid.rate_eq]
  simp only [limitedRate, limitedFlux, gain, loss, add_mul, Finset.sum_mul, ← sub_sub,
    ← Finset.sum_sub_distrib]
  refine congrArg (· - _ + _) (Finset.sum_congr rfl fun j _ => by ring)

/-- With the upwind scheme and the whole share it is the sweep of an implicit step. -/
theorem relaxed_one (Δt_nonneg : 0 ≤ Δt) :
    grid.relaxed Δt 1 (fun i _ => c i) rhs c = grid.sweep Δt rhs c := by
  funext i
  have pos := grid.one_add_loss_pos Δt_nonneg i
  rw [relaxed, sweep, limitedRate_upwind, grid.rate_eq, one_mul]
  simp only [Pi.zero_apply, add_zero]
  field_simp
  ring

/-- **A sweep keeps concentrations from going negative**, if it goes at most the share `1 / m` of
the way and the faces carry at most `m` times what is upwind of them. -/
theorem relaxed_nonneg (Δt_nonneg : 0 ≤ Δt) {ω m : ℝ} {φ : ι → ι → ℝ} (ω_nonneg : 0 ≤ ω)
    (m_ge : 1 ≤ m) (share : ω * m ≤ 1) (rhs_nonneg : ∀ i, 0 ≤ rhs i) (c_nonneg : ∀ i, 0 ≤ c i)
    (faces : ∀ i j, 0 ≤ φ i j ∧ φ i j ≤ m * c i) (i : ι) : 0 ≤ grid.relaxed Δt ω φ rhs c i := by
  have pos := grid.one_add_loss_pos Δt_nonneg i
  have c_i := c_nonneg i
  have most : c i ≤ m * c i := le_mul_of_one_le_left c_i m_ge
  -- a site loses at most `m` times what the upwind scheme takes
  have rate : -(grid.loss i * (m * c i)) ≤ grid.limitedRate φ c 0 i := by
    have each (j : ι) : -((grid.k i j + max (grid.u i j) 0) * (m * c i)) ≤
        grid.k i j * (c j - c i) - grid.limitedFlux φ i j := by
      have one := mul_nonneg (grid.k_nonneg i j) (c_nonneg j)
      have two := mul_le_mul_of_nonneg_left most (grid.k_nonneg i j)
      have three := mul_le_mul_of_nonneg_left (faces i j).2 (le_max_right (grid.u i j) 0)
      have four := mul_nonneg (le_max_right (grid.u j i) 0) (faces j i).1
      unfold limitedFlux
      linarith
    have sum := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => each j
    rw [Finset.sum_neg_distrib, ← Finset.sum_mul] at sum
    have lost := mul_le_mul_of_nonneg_left most (grid.lam_nonneg i)
    unfold limitedRate loss
    simp only [Pi.zero_apply]
    linarith
  have scaled := mul_le_mul_of_nonneg_left rate Δt_nonneg
  have least : -(m * c i) ≤
      (rhs i + Δt * grid.limitedRate φ c 0 i - c i) / (1 + Δt * grid.loss i) := by
    rw [le_div_iff₀ pos]
    linarith [rhs_nonneg i]
  have part := mul_le_mul_of_nonneg_left least ω_nonneg
  have kept := mul_le_mul_of_nonneg_right share c_i
  unfold relaxed
  linarith

/-- **So do any number of them.** -/
theorem IsSwept.nonneg (swept : grid.IsSwept Δt rhs c c') (Δt_nonneg : 0 ≤ Δt)
    (rhs_nonneg : ∀ i, 0 ≤ rhs i) (c_nonneg : ∀ i, 0 ≤ c i) : ∀ i, 0 ≤ c' i := by
  induction swept with
  | start => exact c_nonneg
  | sweep _ ω_nonneg m_ge share faces before =>
    exact relaxed_nonneg Δt_nonneg ω_nonneg m_ge share rhs_nonneg before (faces before)

/-- A sweep of the upwind scheme is such a sweep. -/
theorem IsSwept.upwind (swept : grid.IsSwept Δt rhs c c') (Δt_nonneg : 0 ≤ Δt) :
    grid.IsSwept Δt rhs c (grid.sweep Δt rhs c') := by
  rw [← relaxed_one Δt_nonneg]
  exact swept.sweep zero_le_one le_rfl (by norm_num) fun c_nonneg i _ =>
    ⟨c_nonneg i, (one_mul _).ge⟩

/-- **So is one of the limited scheme** that goes half of the way, whichever site is taken for the
one that is two upwind of a face. -/
theorem IsSwept.vanLeer (swept : grid.IsSwept Δt rhs c c') (far : ι → ι → ι) :
    grid.IsSwept Δt rhs c (grid.relaxed Δt (1 / 2)
      (fun i j => vanLeerFaceValue (c' i) (c' j) (c' (far i j))) rhs c') :=
  swept.sweep (m := 2) (by norm_num) (by norm_num) (by norm_num) fun c_nonneg =>
    vanLeerFaceValue_bounds far c_nonneg

/-- **Sweeps solve a step of the upwind scheme** as exactly as is asked: from any start some number
of them leaves no more than `τ` of the balance of each site. -/
theorem exists_isSwept (Δt_nonneg : 0 ≤ Δt) (rhs c : ι → ℝ) {τ : ℝ}
    (τ_pos : 0 < τ) : ∃ c', grid.IsSwept Δt rhs c c' ∧
      ∀ i, |c' i - Δt * grid.limitedRate (fun i _ => c' i) c' 0 i - rhs i| ≤ τ := by
  obtain ⟨exact, step, -⟩ := grid.existsUnique_isBackwardEuler Δt_nonneg rhs 0
  have near := tendsto_iterate_sweep (start := c) Δt_nonneg step
  have same : (fun i => rhs i + Δt * (0 : ι → ℝ) i) = rhs := by simp
  rw [same] at near
  have swept (n : ℕ) : grid.IsSwept Δt rhs c ((grid.sweep Δt rhs)^[n] c) := by
    induction n with
    | zero => exact .start
    | succ n before =>
      rw [Function.iterate_succ_apply']
      exact before.upwind Δt_nonneg
  have left (i : ι) : Continuous fun c' : ι → ℝ => |c' i - Δt * grid.rate c' 0 i - rhs i| := by
    simp only [grid.rate_eq]
    fun_prop
  have small : ∀ᶠ n in atTop, ∀ i, |(grid.sweep Δt rhs)^[n] c i -
      Δt * grid.rate ((grid.sweep Δt rhs)^[n] c) 0 i - rhs i| < τ := by
    refine eventually_all.mpr fun i => (((left i).tendsto exact).comp near).eventually_lt_const ?_
    have met : exact i - Δt * grid.rate exact 0 i = rhs i := by simpa using step i
    rwa [met, sub_self, abs_zero]
  obtain ⟨n, small⟩ := small.exists
  exact ⟨_, swept n, fun i => by
    rw [limitedRate_upwind]
    exact (small i).le⟩

end TransportGrid

/-- **The right side of a step is not negative**, if the uptake over the step, which is `x` for each
unit of what a site has, leaves something of it. The site is given `m` and `f` besides. -/
theorem rightSide_nonneg {Δt c m x f : ℝ} (Δt_nonneg : 0 ≤ Δt) (c_nonneg : 0 ≤ c)
    (m_nonneg : 0 ≤ m) (f_nonneg : 0 ≤ f) (affords : Δt * x ≤ 1) :
    0 ≤ c + Δt * (m - x * c + f) := by
  have left := mul_nonneg (sub_nonneg.mpr affords) c_nonneg
  have given := mul_nonneg Δt_nonneg (add_nonneg m_nonneg f_nonneg)
  linarith

/-- **A reservoir does not go below zero** where a step takes at most half of what it holds. -/
theorem sub_takenFrom_nonneg {ι σ : Type*} [Fintype ι] {onto : σ → Option ℕ}
    {behind : ι → Direction → Behind ι σ} {size : ℕ → ℝ} {V Δt : ℝ} {D : ι → Direction → ℝ}
    {h : Fin 3 → ℝ} {w : ι → Direction → ℝ} {c : ι → ℝ} {b : ℕ → ℝ} {j : ℕ} (V_nonneg : 0 ≤ V)
    (Δt_nonneg : 0 ≤ Δt) (size_pos : 0 < size j) (D_nonneg : ∀ i s, 0 ≤ D i s)
    (h_pos : ∀ a, 0 < h a) (c_nonneg : ∀ i, 0 ≤ c i) (b_nonneg : 0 ≤ b j)
    (takes : Δt * (V * ∑ t ∈ sidesOnto onto behind j,
      (D t.1 t.2 / h t.2.1 ^ 2 + max (-w t.1 t.2) 0 / h t.2.1)) ≤ size j / 2) :
    0 ≤ b j - Δt * takenFrom onto behind size V D h w c b j := by
  set I := ∑ t ∈ sidesOnto onto behind j,
    (D t.1 t.2 / h t.2.1 ^ 2 + max (-w t.1 t.2) 0 / h t.2.1) with I_eq
  have enters : ∑ t ∈ sidesOnto onto behind j,
      sideRate (D t.1 t.2) (h t.2.1) (w t.1 t.2) (c t.1) (b j) ≤ I * b j := by
    rw [I_eq, Finset.sum_mul]
    refine Finset.sum_le_sum fun t _ => ?_
    have pos := h_pos t.2.1
    have one : 0 ≤ D t.1 t.2 * c t.1 / h t.2.1 ^ 2 :=
      div_nonneg (mul_nonneg (D_nonneg _ _) (c_nonneg _)) (sq_nonneg _)
    have two : 0 ≤ max (w t.1 t.2) 0 * c t.1 / h t.2.1 :=
      div_nonneg (mul_nonneg (le_max_right _ _) (c_nonneg _)) pos.le
    have split : sideRate (D t.1 t.2) (h t.2.1) (w t.1 t.2) (c t.1) (b j) =
        (D t.1 t.2 / h t.2.1 ^ 2 + max (-w t.1 t.2) 0 / h t.2.1) * b j -
          D t.1 t.2 * c t.1 / h t.2.1 ^ 2 - max (w t.1 t.2) 0 * c t.1 / h t.2.1 := by
      unfold sideRate
      ring
    linarith
  have scaled := mul_le_mul_of_nonneg_left enters (mul_nonneg Δt_nonneg V_nonneg)
  have half := mul_le_mul_of_nonneg_right takes b_nonneg
  have most : Δt * takenFrom onto behind size V D h w c b j ≤ b j := by
    unfold takenFrom
    rw [← mul_div_assoc, div_le_iff₀ size_pos]
    have : 0 ≤ size j * b j := mul_nonneg size_pos.le b_nonneg
    linarith
  linarith

end MicroSimulator
