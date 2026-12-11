module

public import Mathlib.Analysis.SpecialFunctions.Exp /- Real.exp -/

/-!
# Links

The poles of cells stick to the surfaces of a device through *links*. A link binds, carries
force, and lets go, each at random, and what a cell's links carry together decides whether a flow
detaches it. This is the adhesive dynamics of Hammer and Apte (1992).

## Rates and steps

A link under force `f` lets go at the rate of Bell's law (Bell 1978),

  `k_off(f) = k₀ e^{f / f°}`,

with the unbinding rate `k₀` and the force scale `f°`. A force scale of zero leaves the rate
independent of force, which the formula gives in Lean as it stands, because division by zero is
zero.

An event of rate `k` happens within a step of length `Δt` with probability

  `1 - e^{-k Δt}`.

A free site of a pole within reach of a wall binds with this probability at the binding rate, and
a link lets go with it at the rate of Bell's law. The probability that nothing happens over two
steps is the product of the probabilities for each, so drawing once per step agrees with drawing
over any division of it, as long as the rate does not change within the step.

## Groups

The `n` links of a pole act together as one spring of stiffness `n k`, for the stiffness `k` of
one link, which holds the end of the cell's centerline at the point where the first of them
bound. In the contact problem of `Complementarity` the group is a row along each axis with
compliance `1 / (n k)`, with the bounds `± n s` for the strength `s` of one link, and with no
lever, so its force does not enter a cell's axial load and the problem stays convex.

A group that carries the force `F` shares it among its links, `F / n` each. Two things follow.
Within its bounds no link carries more than its strength. And a group with fewer links puts more
on each, so its links let go faster: links that let go one at a time leave the rest to carry
more, which is how a pole peels off under a steady load.

A group displaced by `φ` from the point it holds, with nothing else acting, carries the force of
Hooke's law, `-n k φ`, which closes its gap, and that force is within its bounds as long as the
displacement is at most `s / k`.
-/

@[expose] public section

open Real

namespace MicroSimulator

/-- **Bell's law** (Bell 1978). The rate `k_off(f) = k₀ e^{f / f°}` at which a link under force
`f` lets go, for the unbinding rate `k₀` and force scale `f°`. -/
noncomputable def bellRate (k₀ forceScale f : ℝ) : ℝ :=
  k₀ * exp (f / forceScale)

/-- **The probability of an event within a step**, `1 - e^{-k Δt}`, for an event of rate `k` and
a step of length `Δt`. -/
noncomputable def stepProbability (k Δt : ℝ) : ℝ :=
  1 - exp (-(k * Δt))

variable {k₀ forceScale f f' k Δt Δt' : ℝ}

/-- A link that carries no force lets go at the unbinding rate. -/
theorem bellRate_zero : bellRate k₀ forceScale 0 = k₀ := by
  simp [bellRate]

/-- **A force scale of zero leaves the rate independent of force.** -/
theorem bellRate_of_forceScale_zero : bellRate k₀ 0 f = k₀ := by
  simp [bellRate]

/-- **A link under more force lets go faster.** -/
theorem bellRate_le_bellRate (k₀_nonneg : 0 ≤ k₀) (forceScale_pos : 0 < forceScale)
    (f_le_f' : f ≤ f') : bellRate k₀ forceScale f ≤ bellRate k₀ forceScale f' := by
  unfold bellRate
  exact mul_le_mul_of_nonneg_left
    (exp_le_exp.mpr (div_le_div_of_nonneg_right f_le_f' forceScale_pos.le)) k₀_nonneg

/-- Nothing happens in a step of no length. -/
theorem stepProbability_zero : stepProbability k 0 = 0 := by
  simp [stepProbability]

/-- The probability of an event within a step is not negative. -/
theorem stepProbability_nonneg (k_nonneg : 0 ≤ k) (Δt_nonneg : 0 ≤ Δt) :
    0 ≤ stepProbability k Δt := by
  unfold stepProbability
  have decayed : exp (-(k * Δt)) ≤ 1 :=
    exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg k_nonneg Δt_nonneg))
  linarith

/-- **No step makes an event certain.** -/
theorem stepProbability_lt_one : stepProbability k Δt < 1 := by
  unfold stepProbability
  linarith [exp_pos (-(k * Δt))]

/-- **Steps compose.** Nothing happens over two steps with the product of the probabilities that
nothing happens in each. -/
theorem one_sub_stepProbability_add :
    1 - stepProbability k (Δt + Δt') =
      (1 - stepProbability k Δt) * (1 - stepProbability k Δt') := by
  unfold stepProbability
  rw [sub_sub_cancel, sub_sub_cancel, sub_sub_cancel, ← exp_add]
  congr 1
  ring

/-- **The links of one pole.** `n` links of stiffness `k` each, of which each carries at most the
strength `s`. -/
structure LinkGroup where
  /-- `n`, the number of links -/
  n : ℕ
  /-- `k`, the stiffness of one link -/
  k : ℝ
  /-- `s`, the most one link carries -/
  s : ℝ
  /-- the group has a link -/
  n_pos : 0 < n
  /-- a link is a spring -/
  k_pos : 0 < k
  /-- a link carries force -/
  s_nonneg : 0 ≤ s

namespace LinkGroup

variable (group : LinkGroup)

/-- **The stiffness** of the group, `n k`. -/
def stiffness : ℝ :=
  group.n * group.k

/-- **The compliance** of the group's rows, `1 / (n k)`. -/
noncomputable def compliance : ℝ :=
  1 / group.stiffness

/-- **The capacity** of the group, `n s`: the bound of its rows. -/
def capacity : ℝ :=
  group.n * group.s

/-- **The share** of one link in a force `F` on the group, `F / n`. -/
noncomputable def share (F : ℝ) : ℝ :=
  F / group.n

/-- The number of links, as a positive real. -/
theorem n_pos' : (0 : ℝ) < group.n :=
  Nat.cast_pos.mpr group.n_pos

/-- The stiffness of a group is positive. -/
theorem stiffness_pos : 0 < group.stiffness :=
  mul_pos group.n_pos' group.k_pos

/-- **Within its bounds, no link carries more than its strength.** -/
theorem abs_share_le {F : ℝ} (within : |F| ≤ group.capacity) : |group.share F| ≤ group.s := by
  have n_pos := group.n_pos'
  unfold share
  rw [abs_div, abs_of_pos n_pos, div_le_iff₀ n_pos]
  unfold capacity at within
  linarith

/-- **Hooke's law closes the gap.** A group displaced by `φ` carries `-n k φ`, and with that
force its row has no gap: `φ + (1 / (n k)) · (-n k φ) = 0`. -/
theorem gap_hooke (φ : ℝ) : φ + group.compliance * (-group.stiffness * φ) = 0 := by
  have stiffness_ne := group.stiffness_pos.ne'
  unfold compliance
  field_simp
  ring

/-- **The force of Hooke's law is within the bounds** as long as the displacement is at most
`s / k`. -/
theorem abs_hooke_le {φ : ℝ} (small : |φ| ≤ group.s / group.k) :
    |-group.stiffness * φ| ≤ group.capacity := by
  have n_pos := group.n_pos'
  have k_pos := group.k_pos
  have scaled : group.k * |φ| ≤ group.s := by
    rw [le_div_iff₀ k_pos] at small
    linarith
  unfold stiffness capacity
  rw [abs_mul, abs_neg, abs_of_pos (mul_pos n_pos k_pos)]
  nlinarith

end LinkGroup

/-- **Fewer links let go faster.** Under one force `F`, the links of a group of `m` each carry
more than the links of a larger group of `n`, so their rate of letting go is higher. -/
theorem bellRate_share_le {m n : ℕ} {F : ℝ} (k₀_nonneg : 0 ≤ k₀)
    (forceScale_pos : 0 < forceScale) (F_nonneg : 0 ≤ F) (m_pos : 0 < m) (m_le_n : m ≤ n) :
    bellRate k₀ forceScale (F / n) ≤ bellRate k₀ forceScale (F / m) := by
  apply bellRate_le_bellRate k₀_nonneg forceScale_pos
  have m_pos' : (0 : ℝ) < m := Nat.cast_pos.mpr m_pos
  have m_le_n' : (m : ℝ) ≤ n := Nat.cast_le.mpr m_le_n
  exact div_le_div_of_nonneg_left F_nonneg m_pos' m_le_n'

end MicroSimulator
