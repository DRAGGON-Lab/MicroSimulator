module

public import MicroSimulator.Example /- Example -/
public import Mathlib.Algebra.BigOperators.Intervals /- Finset.sum_Ico_eq_sum_range -/
public import Mathlib.Analysis.SpecialFunctions.Exp /- Real.exp -/
public import Mathlib.Data.Fintype.BigOperators /- sums over the subsets of Fin n -/
public import Mathlib.Data.Nat.Choose.Sum /- add_pow -/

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

A free site of a pole near a wall binds with this probability at the binding rate times how near the
pole is, one at touch and none at the reach, and a link lets go with it at the rate of Bell's law.
The probability that nothing happens over two steps is the product of the probabilities for each, so
drawing once per step agrees with drawing over any division of it, as long as the rate does not
change within the step.

## Groups

The `n` links of a pole act together as one spring of stiffness `n k`, for the stiffness `k` of
one link, which holds the end of the cell's centerline at the group's *anchor*. A link binds at
rest, at the end of the centerline where that stands, and the force of `n` springs from different
points is that of one spring from the mean of those points. So the anchor is the mean of the points
at which the links bound, and new links move it without changing the force
(`meanAnchor_force`).

In the contact problem of `Contact.Complementarity` the group is a row along each axis with
compliance `1 / (n k)`. The magnitude of the force of the three rows together is at most `n s`, for
the strength `s` of one link (`Contact.Limits`). The force acts at the end of the cell, so it
presses on the cell or pulls at it along its axis as any other force there does, with the lever of
`Contact.Rows`.

A group that carries a force of magnitude `F` shares it among its links, `F / n` each. Two things
follow. Within its capacity no link carries more than its strength, and a group pulled to its
capacity lets go of them all. And a group with fewer links puts more on each, so its links let go
faster: links that let go one at a time leave the rest to carry more, which is how a pole peels off
under a steady load.

A group displaced by `φ` from the point it holds, with nothing else acting, carries the force of
Hooke's law, `-n k φ`, which closes its gap, and that force is within its capacity as long as the
displacement is at most `s / k`.

## How many links are left

If each of `n` links survives a step with probability `p`, independently, the number of survivors
is binomial: `j` survive with probability `C(n, j) pʲ (1 - p)ⁿ⁻ʲ`, and `n p` are expected. When
the free sites among `M` then bind with probability `β` each, the pole is expected to hold
`n p + (M - n p) β`.

## The force that detaches a pole

In the limit of short steps the mean number `m` of links under a steady force `F` follows
(Bell 1978)

  `dm/dt = k_on (M - m) - k₀ e^{F / (m f°)} m`.

Without force it is steady at `M k_on / (k_on + k₀)` only. Letting go takes at least `e k₀ F / f°`
links per unit time for every `m`, because `eˣ ≥ e x`, and binding supplies at most `k_on M`. So
once `e k₀ F / f° > k_on M` the mean number falls whatever it is, and the force detaches the pole.
-/

@[expose] public section

open Finset Real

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

/-- **The anchor of a group after links bind**: the mean of the points at which its links bound, for
`n` links of anchor `a` joined by `m` new ones at `b`. -/
def meanAnchor {K : Type*} [Add K] [Mul K] [Div K] (n m a b : K) : K :=
  (n * a + m * b) / (n + m)

/-- **Links that bind at rest add no force.** At the point `b` where new links bind, the group pulls
toward its new anchor as hard as it did toward the old one. -/
theorem meanAnchor_force {n m a b : ℝ} (n_pos : 0 < n) (m_nonneg : 0 ≤ m) :
    (n + m) * k * (meanAnchor n m a b - b) = n * k * (a - b) := by
  have total_ne : n + m ≠ 0 := by positivity
  unfold meanAnchor
  field_simp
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

/-- **The capacity** of the group, `n s`: the most force its rows exert together. -/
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

/-- **Within its capacity, no link carries more than its strength.** -/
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

/-- **The force of Hooke's law is within the capacity** as long as the displacement is at most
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

/-! ## The number of links that survive a step -/

section Survivors

variable {n j : ℕ} {p q : ℝ}

/-- **The probability of `j` survivors** among `n` links that each survive with probability `p`,
independently: `C(n, j) pʲ (1 - p)ⁿ⁻ʲ`. -/
noncomputable def survivorMass (n : ℕ) (p : ℝ) (j : ℕ) : ℝ :=
  n.choose j * p ^ j * (1 - p) ^ (n - j)

/-- No more links survive than there were. -/
theorem survivorMass_of_lt (n_lt_j : n < j) : survivorMass n p j = 0 := by
  simp [survivorMass, Nat.choose_eq_zero_of_lt n_lt_j]

/-- **Independent trials give the binomial mass.** The outcome in which exactly the links of `S`
survive has the product of `p` over `S` and `1 - p` over the rest as its probability, and the
outcomes with `j` survivors have `survivorMass n p j` together. -/
theorem sum_powersetCard_prod_trials (n : ℕ) (p : ℝ) (j : ℕ) :
    ∑ S ∈ powersetCard j (univ : Finset (Fin n)), ∏ i, (if i ∈ S then p else 1 - p) =
      survivorMass n p j := by
  have outcome : ∀ S ∈ powersetCard j (univ : Finset (Fin n)),
      ∏ i, (if i ∈ S then p else 1 - p) = p ^ j * (1 - p) ^ (n - j) := by
    intro S S_in
    have card_S : #S = j := (mem_powersetCard.mp S_in).2
    rw [prod_ite, prod_const, prod_const, filter_mem_eq_inter, univ_inter, filter_not,
      filter_mem_eq_inter, univ_inter, ← compl_eq_univ_sdiff, card_compl, Fintype.card_fin,
      card_S]
  rw [sum_congr rfl outcome, sum_const, card_powersetCard, card_univ, Fintype.card_fin,
    nsmul_eq_mul, survivorMass]
  ring

/-- **The masses sum to one.** -/
theorem sum_survivorMass (n : ℕ) (p : ℝ) : ∑ j ∈ range (n + 1), survivorMass n p j = 1 := by
  have binomial := add_pow p (1 - p) n
  rw [add_sub_cancel, one_pow] at binomial
  rw [binomial]
  exact sum_congr rfl fun j _ => by unfold survivorMass; ring

/-- A sum weighted by the number of survivors is a sum over one link fewer. -/
private theorem sum_mul_survivorMass_succ (n : ℕ) (p : ℝ) (g : ℕ → ℝ) :
    ∑ j ∈ range (n + 2), j * survivorMass (n + 1) p j * g j =
      (n + 1) * p * ∑ j ∈ range (n + 1), survivorMass n p j * g (j + 1) := by
  rw [sum_range_succ', mul_sum]
  simp only [Nat.cast_zero, zero_mul, add_zero]
  refine sum_congr rfl fun j _ => ?_
  have absorb : ((n : ℝ) + 1) * n.choose j = (n + 1).choose (j + 1) * (j + 1) := by
    exact_mod_cast Nat.add_one_mul_choose_eq n j
  unfold survivorMass
  rw [Nat.add_sub_add_right, pow_succ]
  push_cast
  linear_combination -(p ^ j * p * (1 - p) ^ (n - j) * g (j + 1)) * absorb

/-- **The expected number of survivors is `n p`.** -/
theorem sum_mul_survivorMass (n : ℕ) (p : ℝ) :
    ∑ j ∈ range (n + 1), j * survivorMass n p j = n * p := by
  cases n with
  | zero => simp
  | succ n =>
    have shifted := sum_mul_survivorMass_succ n p fun _ => 1
    simp only [mul_one] at shifted
    rw [shifted, sum_survivorMass]
    push_cast
    ring

/-- **Survivors of survivors.** If `m` of `n` links survive with probability `p` each and then
`j` of those with probability `q` each, `j` of the `n` survive with probability `p q` each. -/
theorem sum_survivorMass_mul_survivorMass (n : ℕ) (p q : ℝ) (j : ℕ) :
    ∑ m ∈ range (n + 1), survivorMass n p m * survivorMass m q j = survivorMass n (p * q) j := by
  rcases lt_or_ge n j with n_lt_j | j_le_n
  · rw [survivorMass_of_lt n_lt_j]
    refine sum_eq_zero fun m m_in => ?_
    rw [survivorMass_of_lt ((Nat.lt_succ_iff.mp (mem_range.mp m_in)).trans_lt n_lt_j),
      mul_zero]
  · have below : ∑ m ∈ range j, survivorMass n p m * survivorMass m q j = 0 :=
      sum_eq_zero fun m m_in => by rw [survivorMass_of_lt (mem_range.mp m_in), mul_zero]
    have binomial := add_pow (p * (1 - q)) (1 - p) (n - j)
    have base : p * (1 - q) + (1 - p) = 1 - p * q := by ring
    rw [base] at binomial
    rw [← sum_range_add_sum_Ico _ (Nat.le_succ_of_le j_le_n), below, zero_add,
      sum_Ico_eq_sum_range, Nat.succ_sub j_le_n]
    unfold survivorMass
    rw [binomial, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    have absorb : (n.choose (j + i) : ℝ) * (j + i).choose j = n.choose j * (n - j).choose i := by
      have identity := Nat.choose_mul (n := n) (Nat.le_add_right j i)
      rw [Nat.add_sub_cancel_left] at identity
      exact_mod_cast identity
    rw [Nat.add_sub_cancel_left, Nat.sub_add_eq, mul_pow, mul_pow, pow_add]
    linear_combination
      (p ^ j * p ^ i * (1 - p) ^ (n - j - i) * q ^ j * (1 - q) ^ i) * absorb

/-- **Two steps at a fixed rate are one step of the summed length.** -/
theorem sum_survivorMass_step_add (n : ℕ) (k Δt Δt' : ℝ) (j : ℕ) :
    ∑ m ∈ range (n + 1), survivorMass n (1 - stepProbability k Δt) m *
        survivorMass m (1 - stepProbability k Δt') j =
      survivorMass n (1 - stepProbability k (Δt + Δt')) j := by
  rw [sum_survivorMass_mul_survivorMass, one_sub_stepProbability_add]

/-- **The expected number of links after a step**, from `n` links that each survive with
probability `p` and `M` sites whose free ones each bind with probability `β`:
`n p + (M - n p) β`. The mean of the binding, `j + (M - j) β`, is taken as given. -/
theorem sum_survivorMass_mul_bound (n : ℕ) (p M β : ℝ) :
    ∑ j ∈ range (n + 1), survivorMass n p j * (j + (M - j) * β) =
      n * p + (M - n * p) * β := by
  have total := sum_survivorMass n p
  have mean := sum_mul_survivorMass n p
  calc ∑ j ∈ range (n + 1), survivorMass n p j * (j + (M - j) * β)
      = ∑ j ∈ range (n + 1), ((1 - β) * (j * survivorMass n p j)
          + M * β * survivorMass n p j) := sum_congr rfl fun j _ => by ring
    _ = (1 - β) * (n * p) + M * β * 1 := by
        rw [sum_add_distrib, ← mul_sum, ← mul_sum, total, mean]
    _ = n * p + (M - n * p) * β := by ring

end Survivors

/-! ## The mean number of links under a steady force -/

/-- **The adhesion of a pole**: the rates at which its links bind and let go, and the sites that
hold them. -/
structure Adhesion where
  /-- `k_on`, the rate at which a free site binds -/
  bindingRate : ℝ
  /-- `k₀`, the rate at which a link that carries no force lets go -/
  unbindingRate : ℝ
  /-- `f°`, the force that multiplies the rate of letting go by `e` -/
  forceScale : ℝ
  /-- `M`, the links a pole can hold -/
  sites : ℕ
  /-- sites bind, or do not -/
  bindingRate_nonneg : 0 ≤ bindingRate
  /-- links let go, or do not -/
  unbindingRate_nonneg : 0 ≤ unbindingRate
  /-- the force scale is a force -/
  forceScale_pos : 0 < forceScale

namespace Adhesion

variable (adhesion : Adhesion) {F x : ℝ}

/-- **The unbinding flux** `k₀ e^{F / (m f°)} m`: the rate at which `m` links that share the
force `F` let go, for a real `m` (Bell 1978). -/
noncomputable def unbindingFlux (F m : ℝ) : ℝ :=
  bellRate adhesion.unbindingRate adhesion.forceScale (F / m) * m

/-- **The rate of change of the mean number of links** of a pole within reach of a wall under
the force `F`, `k_on (M - m) - k₀ e^{F / (m f°)} m` (Bell 1978). -/
noncomputable def meanRate (F m : ℝ) : ℝ :=
  adhesion.bindingRate * (adhesion.sites - m) - adhesion.unbindingFlux F m

/-- **The unbinding flux is at least `e k₀ F / f°`** at every positive number of links. -/
theorem le_unbindingFlux (x_pos : 0 < x) :
    exp 1 * adhesion.unbindingRate * F / adhesion.forceScale ≤ adhesion.unbindingFlux F x := by
  have tangent : exp 1 * (F / x / adhesion.forceScale) ≤ exp (F / x / adhesion.forceScale) := by
    have line := add_one_le_exp (F / x / adhesion.forceScale - 1)
    rw [sub_add_cancel, exp_sub, le_div_iff₀ (exp_pos 1)] at line
    linarith
  have scale_pos := adhesion.forceScale_pos
  have scaled := mul_le_mul_of_nonneg_left tangent
    (mul_nonneg adhesion.unbindingRate_nonneg x_pos.le)
  have same : adhesion.unbindingRate * x * (exp 1 * (F / x / adhesion.forceScale)) =
      exp 1 * adhesion.unbindingRate * F / adhesion.forceScale := by
    field_simp
  unfold unbindingFlux bellRate
  linarith

/-- **The floor is the minimum**: the unbinding flux is `e k₀ F / f°` at `m = F / f°`, where
each link carries the force scale. -/
theorem unbindingFlux_div (F_ne : F ≠ 0) :
    adhesion.unbindingFlux F (F / adhesion.forceScale) =
      exp 1 * adhesion.unbindingRate * F / adhesion.forceScale := by
  have scale_ne := adhesion.forceScale_pos.ne'
  have each : F / (F / adhesion.forceScale) / adhesion.forceScale = 1 := by
    field_simp
  unfold unbindingFlux bellRate
  rw [each]
  ring

/-- **Without force the mean number of links is steady at `M k_on / (k_on + k₀)` only.** -/
theorem meanRate_zero_eq_zero_iff
    (turnover : 0 < adhesion.bindingRate + adhesion.unbindingRate) :
    adhesion.meanRate 0 x = 0 ↔
      x = adhesion.sites * adhesion.bindingRate /
        (adhesion.bindingRate + adhesion.unbindingRate) := by
  unfold meanRate unbindingFlux
  rw [zero_div, bellRate_zero, eq_div_iff turnover.ne']
  constructor <;> intro equal <;> linarith

/-- **A force large enough detaches a pole.** Once `e k₀ F / f° > k_on M`, letting go outruns
binding however many links hold, so the mean number falls at every positive count and there is no
steady state. The force `k_on M f° / (e k₀)` is an upper bound on the critical force and not that
force itself. -/
theorem meanRate_neg (x_pos : 0 < x)
    (critical : adhesion.bindingRate * adhesion.sites <
      exp 1 * adhesion.unbindingRate * F / adhesion.forceScale) :
    adhesion.meanRate F x < 0 := by
  have floor := adhesion.le_unbindingFlux (F := F) x_pos
  have supply := mul_nonneg adhesion.bindingRate_nonneg x_pos.le
  unfold meanRate
  linarith

end Adhesion

/-! ## Worked examples -/

/-- **The worked examples of binding**: groups that new links join while the end of the cell stands
elsewhere, so that their anchor moves, and a pole whose first links bind. -/
def anchorExamples : List Example :=
  let bound (name : String) (held added : ℕ) (anchor poleEnd : Fin 3 → ℚ) : Example :=
    { name := name, shape := ⟨1, 1, 1⟩, h := ![1, 1, 1]
      inputs := [("links held", .number held), ("links added", .number added),
        ("anchor", .list [anchor 0, anchor 1, anchor 2]),
        ("end of the pole", .list [poleEnd 0, poleEnd 1, poleEnd 2])]
      answers := [
        ("links", .known (.number (held + added))),
        ("anchor after", .ofList ((List.finRange 3).map fun axis =>
          meanAnchor (held : Rounded) (added : Rounded) (anchor axis) (poleEnd axis)))] }
  [bound "one link joined by three" 1 3 ![1 / 2, 1 / 4, 0] ![3 / 4, 1 / 8, 1 / 2],
    bound "five links joined by two" 5 2 ![2, -1 / 2, 3 / 4] ![15 / 8, -1 / 4, 1 / 2],
    bound "the first links of a pole" 0 4 ![0, 0, 0] ![1 / 4, 5 / 8, -3 / 2]]

end MicroSimulator
