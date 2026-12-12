module

public import MicroSimulator.Mechanics.Model.Links /- bellRate, stepProbability -/
public import Mathlib.Algebra.BigOperators.Intervals /- Finset.sum_Ico_eq_sum_range -/
public import Mathlib.Algebra.Order.Field.Basic /- div_le_div_of_nonneg_left -/
public import Mathlib.Data.Fintype.BigOperators /- sums over the subsets of Fin n -/
public import Mathlib.Data.Nat.Choose.Sum /- add_pow -/
public import Mathlib.Probability.Distributions.Binomial /- Bin(n, p) -/

/-!
# Links that let go and bind

`Links` states the rates at which a link binds and lets go, and `Rows` the three rows with which
a group of links enters the contact step. This module states what happens to the *number* of
links of a group at the end of a step, as the engine draws it, and what follows for the number a
pole is expected to hold.

## What the engine computes

The engine advances the links in `advance_links`, in `cpp/core/links.cpp`, once per step and
after the contact step, on the host for every backend. The contact step leaves each group its
*tension*, the Euclidean size of the force of its three rows, computed in `step_accept` of
`cpp/cpu/kernels/contact_step.hpp`, `cpp/cuda/kernels/contact_step.cuh`, and
`cpp/metal/kernels/contact_step_kernels.metal` with the same arithmetic.

For a group of `n` links with tension `T`, an adhesion with strength `s` per link, unbinding rate
`k₀`, force scale `f°`, binding rate `k_on`, and `M` sites to a pole, and a step of length `Δt`:

1. *Giving way.* If `T ≥ 0.999 n s` the group lets go of every link, and nothing is drawn.
2. *Letting go.* Otherwise each link carries `T / n` and lets go at the rate

     `k₀ e^{(T / n) / f°}` if `f° > 0`, and `k₀` otherwise.

   An event of rate `k` has the chance `1 - e^{-k Δt}` if `k > 0` and `0` otherwise. The engine
   draws one number in `[0, 1)` for each link, and the link lets go if its draw is below the
   chance. A group left with no link is removed.
3. *Binding.* Then, if the pole is within reach of a wall and holds fewer than `M` links, each
   of its free sites, `M` less the links *left by the release*, binds if a draw of its own is
   below the chance of the binding rate. A pole whose group was removed starts a new one, held
   at the point where the end of its centerline is, with no tension.

So the links of a group are drawn one by one, not as one draw of their number, and letting go
comes before binding: a site freed in a step can bind again in the same step, and a link bound in
a step cannot let go in it.

The draws are not a stream. The engine computes a draw in `draw_unit`, in `cpp/core/random.hpp`,
as a mixing function of a key: the model's seed, the cell, the bit pattern of the time at which
the step began, a purpose, and an index. Letting go and binding have different purposes, the
trials of one group take consecutive indices, and the two poles of a cell start `2¹⁶` indices
apart, which is more than the `65535` sites a pole may hold. Every trial of every group in every
step therefore has a key of its own. That makes the draws repeat exactly; that they behave as
independent uniform numbers is a property of the mixing function, which this module assumes and
does not state.

## What is proved

*The number that happens.* `happen` counts the trials whose draw is below a chance, and the
survivors of a release are the links whose draw is not below it. `Adhesion.released` and
`Adhesion.bound` are the two halves of the step, and `Adhesion.advanceLinks` their composition.
For an adhesion that passes the engine's validation, the engine's rate is that of Bell's law and
its chance is the step probability of `Links`, the survival of a link is

  `σ = e^{-k₀ e^{(T / n) / f°} Δt}`,

and a group below its strength puts less than `0.999 s` on each link.

*Independent trials.* If each of `n` links survives with probability `p`, independently, the
outcome in which exactly the links of a set `S` survive has probability
`∏ᵢ (p if i ∈ S, 1 - p otherwise)`. The outcomes with `j` survivors together have probability

  `survivorMass n p j = C(n, j) pʲ (1 - p)ⁿ⁻ʲ`,

which is the mass of Mathlib's binomial distribution `Bin(n, p)`. The masses sum to one, their
mean is `n p`, and their variance is `n p (1 - p)`, each proved from the mass function as a
finite sum. The independence of the trials is the product form of the weight of an outcome; no
probability space is built.

*Steps compose at a fixed force.* Survivors of survivors are binomial with the product
probability,

  `Σ_m survivorMass n p m · survivorMass m q j = survivorMass n (p q) j`,

and at a fixed rate the survival over two steps is the product of the survivals, so two steps of
release at a fixed force on each link are one step of the summed length. The engine's steps are
not at a fixed force: the tension is shared among the links that are left, so the rate of the
second step depends on how many the first left, and binding comes between.

*Load sharing.* At one tension, a group of fewer links has a lower survival for each: `σ` does
not fall as `n` rises, and it rises strictly where the force scale, the unbinding rate, the step,
and the tension are positive. The expected number of survivors `n σ(n)` therefore rises more than
in proportion to `n`:

  `n · (m σ(m)) ≤ m · (n σ(n))` for `m ≤ n`.

*The expected number after a step.* With `j` survivors and a chance `β` of binding, the pole is
expected to hold `j + (M - j) β`, so from `n` links it is expected to hold

  `n σ + (M - n σ) β`,

at the tension the last accepted substep of the contact step left, for a pole within reach of a
wall that holds `n ≤ M` links below the tension at which it gives way, if the draws are
independent and uniform. At fixed `σ` and `β` this map has the one fixed point
`M β / (1 - σ (1 - β))`.

*A force that detaches.* The mean number of links of a pole under a constant force `F` follows, in
the limit of short steps and with the load shared equally, (Bell 1978)

  `dm/dt = k_on (M - m) - k₀ e^{F / (m f°)} m`.

Without force its only steady state is `m = M k_on / (k_on + k₀)`. The unbinding flux
`k₀ e^{F / (m f°)} m` is at least `e k₀ F / f°` for every `m > 0`, with equality at `m = F / f°`,
because `eˣ ≥ e x`. Binding supplies at most `k_on M`. So once

  `e k₀ F / f° > k_on M`

the mean number falls at every positive `m` and there is no steady state: the force detaches
the pole. The condition is sufficient and is not shown to be necessary: it leaves out what
binding loses to the sites already held, `k_on m`, so `k_on M f° / (e k₀)` is an upper bound on
the critical force of the equation and not that force itself. This is a statement about the
mean equation with `m` a real number. The engine has two further ways to detach: the count is an
integer and can reach zero by chance below this force, and a group gives way at once at
`T ≥ 0.999 n s`, which caps the force on a link, so the minimum of the flux at `m = F / f°` is
reached only where `f° < 0.999 s`.
-/

@[expose] public section

open Finset Real
open scoped ProbabilityTheory unitInterval

namespace MicroSimulator

/-! ## The draws -/

/-- **The chance of an event within a step**, `1 - e^{-k Δt}` for a positive rate and zero
otherwise. The engine computes it as `chance`, in `cpp/core/links.cpp`. -/
noncomputable def linkChance (rate Δt : ℝ) : ℝ :=
  if 0 < rate then stepProbability rate Δt else 0

/-- **The number of trials that happen.** Trial `i` happens if its draw is below the chance. The
engine computes it as `happen`, in `cpp/core/links.cpp`, with `draws i` the value of `draw_unit`
at the `i`-th index from the group's key. -/
noncomputable def happen (trials : ℕ) (probability : ℝ) (draws : ℕ → ℝ) : ℕ :=
  #{trial ∈ range trials | draws trial < probability}

/-- **The share of a group's strength at which it gives way**, `0.999`. The engine holds it as
`given_way_fraction`, in `cpp/core/links.cpp`. -/
noncomputable def givenWayFraction : ℝ :=
  0.999

/-- **An adhesion**, as far as the release and binding of links read it. The engine holds it as
`Adhesion`, and its conditions are those of `validate_adhesion`, in
`cpp/core/contact_dynamics.cpp`. -/
structure Adhesion where
  /-- `s`, the most force one link carries -/
  strength : ℝ
  /-- `k_on`, the rate at which a free site binds -/
  bindingRate : ℝ
  /-- `k₀`, the rate at which a link that carries no force lets go -/
  unbindingRate : ℝ
  /-- `f°`, the force that multiplies the rate of letting go by `e`; zero is no dependence -/
  forceScale : ℝ
  /-- `M`, the links a pole can hold -/
  sites : ℕ
  /-- a link carries force -/
  strength_nonneg : 0 ≤ strength
  /-- sites bind, or do not -/
  bindingRate_nonneg : 0 ≤ bindingRate
  /-- links let go, or do not -/
  unbindingRate_nonneg : 0 ≤ unbindingRate
  /-- the force scale is a force, or absent -/
  forceScale_nonneg : 0 ≤ forceScale
  /-- a pole holds at least one link -/
  sites_pos : 0 < sites

namespace Adhesion

variable (adhesion : Adhesion)

/-- **The rate at which a link of a group lets go**, by Bell's law at the group's tension shared
among its links, and the unbinding rate where the force scale is not positive. The engine
computes it in `advance_links`, in `cpp/core/links.cpp`. -/
noncomputable def releaseRate (tension : ℝ) (count : ℕ) : ℝ :=
  adhesion.unbindingRate *
    (if 0 < adhesion.forceScale then exp (tension / count / adhesion.forceScale) else 1)

/-- **The survival of a link** over a step: the probability that it does not let go. -/
noncomputable def survival (Δt tension : ℝ) (count : ℕ) : ℝ :=
  1 - linkChance (adhesion.releaseRate tension count) Δt

/-- **The links a release leaves.** A group at its strength lets go of them all; otherwise each
link lets go if its draw is below its chance. The engine computes it in the first loop of
`advance_links`, in `cpp/core/links.cpp`. -/
noncomputable def released (Δt tension : ℝ) (count : ℕ) (draws : ℕ → ℝ) : ℕ :=
  if givenWayFraction * (count * adhesion.strength) ≤ tension then 0
  else count - happen count (linkChance (adhesion.releaseRate tension count) Δt) draws

/-- **The links a pole within reach of a wall holds after binding**, from the `held` it had. A
full pole binds nothing; otherwise each free site binds if its draw is below the chance of the
binding rate. The engine computes it in the last loop of `advance_links`, in
`cpp/core/links.cpp`. -/
noncomputable def bound (Δt : ℝ) (held : ℕ) (draws : ℕ → ℝ) : ℕ :=
  if adhesion.sites ≤ held then held
  else held + happen (adhesion.sites - held) (linkChance adhesion.bindingRate Δt) draws

/-- **The links of a pole after a step**: a release, and then binding where the pole is within
reach of a wall. The engine computes it as `advance_links`, in `cpp/core/links.cpp`, for an
adhesion of positive strength; a pole without a group has `count = 0` and no tension. -/
noncomputable def advanceLinks (Δt tension : ℝ) (count : ℕ) (withinReach : Bool)
    (releaseDraws bindingDraws : ℕ → ℝ) : ℕ :=
  if withinReach then
    adhesion.bound Δt (adhesion.released Δt tension count releaseDraws) bindingDraws
  else adhesion.released Δt tension count releaseDraws

end Adhesion

variable {rate Δt Δt' tension p q F : ℝ} {trials count n m j : ℕ} {draws : ℕ → ℝ}

/-- **The engine's chance is the step probability** for a rate that is not negative. It is
useful for applying the theorems of `Links` to what the engine draws. -/
theorem linkChance_eq (rate_nonneg : 0 ≤ rate) : linkChance rate Δt = stepProbability rate Δt := by
  unfold linkChance
  split_ifs with positive
  · rfl
  · have rate_zero : rate = 0 := le_antisymm (not_lt.mp positive) rate_nonneg
    simp [rate_zero, stepProbability]

/-- **No more trials happen than there are.** It is useful for keeping a count within its
group. -/
theorem happen_le : happen trials p draws ≤ trials := by
  unfold happen
  exact (card_filter_le _ _).trans (card_range trials).le

/-- **The trials that do not happen** are those whose draw is not below the chance. It is useful
for reading the survivors of a release as the links that pass their trial. -/
theorem sub_happen :
    trials - happen trials p draws = #{trial ∈ range trials | p ≤ draws trial} := by
  have split := card_filter_add_card_filter_not (s := range trials) (fun trial => draws trial < p)
  rw [card_range] at split
  simp only [not_lt] at split
  unfold happen
  omega

namespace Adhesion

variable (adhesion : Adhesion)

/-- **The engine's rate is that of Bell's law** at the tension shared among the links. It is
useful for applying `bellRate_le_bellRate` to what the engine draws. -/
theorem releaseRate_eq :
    adhesion.releaseRate tension count =
      bellRate adhesion.unbindingRate adhesion.forceScale (tension / count) := by
  unfold releaseRate
  split_ifs with positive
  · rfl
  · have scale_zero : adhesion.forceScale = 0 :=
      le_antisymm (not_lt.mp positive) adhesion.forceScale_nonneg
    rw [scale_zero, bellRate_of_forceScale_zero, mul_one]

/-- The rate at which a link lets go is not negative. -/
theorem releaseRate_nonneg : 0 ≤ adhesion.releaseRate tension count := by
  rw [releaseRate_eq, bellRate]
  exact mul_nonneg adhesion.unbindingRate_nonneg (exp_pos _).le

/-- **The survival of a link** is `e^{-k_off(T / n) Δt}`. It is useful for every statement about
how survival depends on the tension, the count, and the step. -/
theorem survival_eq :
    adhesion.survival Δt tension count =
      exp (-(bellRate adhesion.unbindingRate adhesion.forceScale (tension / count) * Δt)) := by
  unfold survival
  rw [linkChance_eq adhesion.releaseRate_nonneg, releaseRate_eq, stepProbability, sub_sub_cancel]

/-- The survival of a link is positive. -/
theorem survival_pos : 0 < adhesion.survival Δt tension count := by
  rw [survival_eq]
  exact exp_pos _

/-- **The survival of a link is a probability** over a step that is not negative. It is useful
as the hypothesis under which the masses of the survivors are not negative. -/
theorem survival_le_one (Δt_nonneg : 0 ≤ Δt) : adhesion.survival Δt tension count ≤ 1 := by
  rw [survival_eq, exp_le_one_iff, ← releaseRate_eq]
  exact neg_nonpos.mpr (mul_nonneg adhesion.releaseRate_nonneg Δt_nonneg)

/-- **A release leaves no more links than there were.** It is useful for the invariant that a
pole holds at most its sites. -/
theorem released_le : adhesion.released Δt tension count draws ≤ count := by
  unfold released
  split_ifs
  · exact Nat.zero_le count
  · exact Nat.sub_le _ _

/-- **A group at its strength lets go of every link.** It is useful as the deterministic way a
pole detaches. -/
theorem released_of_givenWay
    (given_way : givenWayFraction * (count * adhesion.strength) ≤ tension) :
    adhesion.released Δt tension count draws = 0 := by
  unfold released
  split_ifs
  rfl

/-- **The survivors of a release** of a group below its strength are the links whose draw is not
below their chance of letting go. It is useful for reading a release as `count` trials of
survival. -/
theorem released_of_holding
    (holding : tension < givenWayFraction * (count * adhesion.strength)) :
    adhesion.released Δt tension count draws =
      #{trial ∈ range count |
        linkChance (adhesion.releaseRate tension count) Δt ≤ draws trial} := by
  unfold released
  split_ifs with given_way
  · exact absurd given_way (not_le.mpr holding)
  · exact sub_happen

/-- **A link of a group below its strength carries less than `0.999` of its own.** It is useful
for bounding the rate of letting go that the engine ever draws with. -/
theorem share_lt_of_holding (count_pos : 0 < count)
    (holding : tension < givenWayFraction * (count * adhesion.strength)) :
    tension / count < givenWayFraction * adhesion.strength := by
  have count_pos' : (0 : ℝ) < count := Nat.cast_pos.mpr count_pos
  rw [div_lt_iff₀ count_pos']
  linarith

/-- **Binding takes no link away.** It is useful for the order of the step: a link bound in a
step is not let go in it. -/
theorem le_bound {held : ℕ} : held ≤ adhesion.bound Δt held draws := by
  unfold bound
  split_ifs
  · exact le_rfl
  · exact Nat.le_add_right _ _

/-- **A pole holds at most its sites** after binding, if it did before. It is useful as the
invariant of the count over a step. -/
theorem bound_le {held : ℕ} (within : held ≤ adhesion.sites) :
    adhesion.bound Δt held draws ≤ adhesion.sites := by
  unfold bound
  split_ifs
  · exact within
  · have at_most := happen_le (trials := adhesion.sites - held)
      (p := linkChance adhesion.bindingRate Δt) (draws := draws)
    omega

/-- **A step leaves a pole at most its sites**, if it held at most that many. It is useful as
the invariant under which the indices of the two poles of a cell stay apart. -/
theorem advanceLinks_le {withinReach : Bool} {releaseDraws bindingDraws : ℕ → ℝ}
    (within : count ≤ adhesion.sites) :
    adhesion.advanceLinks Δt tension count withinReach releaseDraws bindingDraws ≤
      adhesion.sites := by
  have kept := (adhesion.released_le (Δt := Δt) (tension := tension) (count := count)
    (draws := releaseDraws)).trans within
  unfold advanceLinks
  split_ifs
  · exact adhesion.bound_le kept
  · exact kept

end Adhesion

/-! ## The number of survivors -/

/-- **The probability of `j` survivors** among `n` links that each survive with probability `p`,
independently: `C(n, j) pʲ (1 - p)ⁿ⁻ʲ`, the binomial mass. It is zero for `j > n`. -/
noncomputable def survivorMass (n : ℕ) (p : ℝ) (j : ℕ) : ℝ :=
  n.choose j * p ^ j * (1 - p) ^ (n - j)

/-- The probability of a number of survivors is not negative. -/
theorem survivorMass_nonneg (p_nonneg : 0 ≤ p) (p_le_one : p ≤ 1) : 0 ≤ survivorMass n p j := by
  unfold survivorMass
  have complement : 0 ≤ 1 - p := sub_nonneg.mpr p_le_one
  positivity

/-- No more links survive than there were. -/
theorem survivorMass_of_lt (n_lt_j : n < j) : survivorMass n p j = 0 := by
  simp [survivorMass, Nat.choose_eq_zero_of_lt n_lt_j]

/-- **The mass of the survivors is that of the binomial distribution** of Mathlib. It is useful
for carrying a statement about `Bin(n, p)` over to the survivors. -/
theorem survivorMass_eq_binomial (n j : ℕ) (p : I) :
    survivorMass n p j = Bin(n, p).real {j} :=
  (ProbabilityTheory.binomial_real_singleton n j p).symm

/-- **Independent trials give the binomial mass.** The outcome in which exactly the links of `S`
survive has the product of `p` over `S` and `1 - p` over the rest as its probability, and the
outcomes with `j` survivors have `survivorMass n p j` together. It is useful as the reason the
number of links left by the engine's one draw per link has this mass. -/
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

/-- **The masses sum to one.** It is useful as the statement that `survivorMass n p` is a
distribution on `0, …, n`. -/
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

/-- **The expected number of survivors is `n p`.** It is useful as the mean of a release: `n`
times the survival of a link. -/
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

/-- **The second factorial moment of the survivors is `n (n - 1) p²`.** It is useful for the
variance. -/
theorem sum_mul_pred_mul_survivorMass (n : ℕ) (p : ℝ) :
    ∑ j ∈ range (n + 1), j * ((j : ℝ) - 1) * survivorMass n p j = n * ((n : ℝ) - 1) * p ^ 2 := by
  cases n with
  | zero => simp
  | succ n =>
    have shifted := sum_mul_survivorMass_succ n p fun j => (j : ℝ) - 1
    have mean := sum_mul_survivorMass n p
    calc ∑ j ∈ range (n + 1 + 1), j * ((j : ℝ) - 1) * survivorMass (n + 1) p j
        = ∑ j ∈ range (n + 2), j * survivorMass (n + 1) p j * ((j : ℝ) - 1) :=
          sum_congr rfl fun j _ => by ring
      _ = (n + 1) * p * ∑ j ∈ range (n + 1), j * survivorMass n p j := by
          rw [shifted]
          congr 1
          exact sum_congr rfl fun j _ => by push_cast; ring
      _ = ((n + 1 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) - 1) * p ^ 2 := by
          rw [mean]
          push_cast
          ring

/-- **The variance of the number of survivors is `n p (1 - p)`.** It is useful for the size of
the scatter of a pole's count about its mean: its standard deviation is at most `√n / 2`. -/
theorem sum_sq_sub_mul_survivorMass (n : ℕ) (p : ℝ) :
    ∑ j ∈ range (n + 1), ((j : ℝ) - n * p) ^ 2 * survivorMass n p j = n * p * (1 - p) := by
  have total := sum_survivorMass n p
  have mean := sum_mul_survivorMass n p
  have factorial := sum_mul_pred_mul_survivorMass n p
  calc ∑ j ∈ range (n + 1), ((j : ℝ) - n * p) ^ 2 * survivorMass n p j
      = ∑ j ∈ range (n + 1), (j * ((j : ℝ) - 1) * survivorMass n p j
          + (1 - 2 * (n * p)) * (j * survivorMass n p j)
          + (n * p) ^ 2 * survivorMass n p j) := sum_congr rfl fun j _ => by ring
    _ = n * ((n : ℝ) - 1) * p ^ 2 + (1 - 2 * (n * p)) * (n * p) + (n * p) ^ 2 * 1 := by
        rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, total, mean, factorial]
    _ = n * p * (1 - p) := by ring

/-- **Survivors of survivors.** If `m` of `n` links survive with probability `p` each and then
`j` of those with probability `q` each, `j` of the `n` survive with probability `p q` each. It
is useful for composing releases whose probabilities do not depend on the count. -/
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

/-- **Two steps of release at a fixed rate are one step of the summed length.** It is useful
for knowing that the release of a group does not depend on how a step is divided, as long as the
force on each link stays what it was; in the engine it does not, since the links left share the
tension. -/
theorem sum_survivorMass_step_add (n : ℕ) (k Δt Δt' : ℝ) (j : ℕ) :
    ∑ m ∈ range (n + 1), survivorMass n (1 - stepProbability k Δt) m *
        survivorMass m (1 - stepProbability k Δt') j =
      survivorMass n (1 - stepProbability k (Δt + Δt')) j := by
  rw [sum_survivorMass_mul_survivorMass, one_sub_stepProbability_add]

/-- **The expected number of links after binding**, from `n` links that each survive with
probability `p` and `M` sites whose free ones each bind with probability `β`, is
`n p + (M - n p) β`. It is the mean count after a step of the engine for a pole within reach of
a wall that holds `n ≤ M` links below the tension at which it gives way, if the draws are
independent and uniform, at the tension the last accepted substep of the contact step left. The
theorem takes the mean of the binding, `j + (M - j) β`, as given. -/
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

/-- **The fixed point of the expected step.** At a fixed survival `σ` and chance of binding `β`,
the expected count after a step equals the count before it at `M β / (1 - σ (1 - β))` only. It
is useful for comparing the fixed point of the engine's expected step with the steady state of
the rate equation, `M k_on / (k_on + k₀)`, which it approaches as the step shortens. The
comparison is not proved here, and the two differ at first order in the step. -/
theorem expected_step_eq_self_iff {survive β M x : ℝ} (turnover : 1 - survive * (1 - β) ≠ 0) :
    x * survive + (M - x * survive) * β = x ↔ x = M * β / (1 - survive * (1 - β)) := by
  rw [eq_div_iff turnover]
  constructor <;> intro equal <;> linarith

/-! ## Load sharing -/

namespace Adhesion

variable (adhesion : Adhesion)

/-- **Fewer links, lower survival for each.** At one tension, a link of a group of `m` survives
a step with no more probability than a link of a larger group of `n`. It is useful as the
reason a pole peels off: every link that lets go lowers the survival of the rest. -/
theorem survival_le_survival (Δt_nonneg : 0 ≤ Δt) (tension_nonneg : 0 ≤ tension)
    (m_pos : 0 < m) (m_le_n : m ≤ n) :
    adhesion.survival Δt tension m ≤ adhesion.survival Δt tension n := by
  rw [survival_eq, survival_eq, exp_le_exp, neg_le_neg_iff]
  apply mul_le_mul_of_nonneg_right _ Δt_nonneg
  rcases adhesion.forceScale_nonneg.eq_or_lt' with scale_zero | scale_pos
  · rw [scale_zero, bellRate_of_forceScale_zero, bellRate_of_forceScale_zero]
  · exact bellRate_share_le adhesion.unbindingRate_nonneg scale_pos tension_nonneg m_pos m_le_n

/-- **Strictly fewer links, strictly lower survival**, where the rate depends on force, links let
go, the step has length, and the group is pulled. It is useful for knowing that the acceleration
of a release under load is never absent. -/
theorem survival_lt_survival (scale_pos : 0 < adhesion.forceScale)
    (rate_pos : 0 < adhesion.unbindingRate) (Δt_pos : 0 < Δt) (tension_pos : 0 < tension)
    (m_pos : 0 < m) (m_lt_n : m < n) :
    adhesion.survival Δt tension m < adhesion.survival Δt tension n := by
  have m_pos' : (0 : ℝ) < m := Nat.cast_pos.mpr m_pos
  have m_lt_n' : (m : ℝ) < n := Nat.cast_lt.mpr m_lt_n
  have share : tension / n < tension / m := div_lt_div_of_pos_left tension_pos m_pos' m_lt_n'
  rw [survival_eq, survival_eq, exp_lt_exp, neg_lt_neg_iff]
  apply mul_lt_mul_of_pos_right _ Δt_pos
  unfold bellRate
  exact mul_lt_mul_of_pos_left (exp_lt_exp.mpr (div_lt_div_of_pos_right share scale_pos)) rate_pos

/-- **The expected number of survivors** of a group of `n` links at one tension, `n σ(n)`. -/
noncomputable def expectedSurvivors (Δt tension : ℝ) (n : ℕ) : ℝ :=
  n * adhesion.survival Δt tension n

/-- **The expected number of survivors is the mean of their mass.** It is useful for reading
`expectedSurvivors` as the average of what the engine draws. -/
theorem sum_mul_survivorMass_survival (Δt tension : ℝ) (n : ℕ) :
    ∑ j ∈ range (n + 1), j * survivorMass n (adhesion.survival Δt tension n) j =
      adhesion.expectedSurvivors Δt tension n :=
  sum_mul_survivorMass n _

/-- **The expected number of survivors rises more than in proportion to the count.** At one
tension, `n · (m σ(m)) ≤ m · (n σ(n))` for `m ≤ n`: a group of twice the links is expected to
keep at least twice as many. It is useful as the quantitative form of peeling. -/
theorem mul_expectedSurvivors_le (Δt_nonneg : 0 ≤ Δt) (tension_nonneg : 0 ≤ tension)
    (m_pos : 0 < m) (m_le_n : m ≤ n) :
    n * adhesion.expectedSurvivors Δt tension m ≤ m * adhesion.expectedSurvivors Δt tension n := by
  have survival := adhesion.survival_le_survival Δt_nonneg tension_nonneg m_pos m_le_n
  have product : (0 : ℝ) ≤ n * m := by positivity
  unfold expectedSurvivors
  nlinarith [mul_le_mul_of_nonneg_left survival product]

/-- **A larger group is expected to keep more links.** It is useful with
`mul_expectedSurvivors_le`: the expected count rises with the count, and faster than it. -/
theorem expectedSurvivors_le (Δt_nonneg : 0 ≤ Δt) (tension_nonneg : 0 ≤ tension)
    (m_pos : 0 < m) (m_le_n : m ≤ n) :
    adhesion.expectedSurvivors Δt tension m ≤ adhesion.expectedSurvivors Δt tension n := by
  have survival := adhesion.survival_le_survival Δt_nonneg tension_nonneg m_pos m_le_n
  have m_le_n' : (m : ℝ) ≤ n := Nat.cast_le.mpr m_le_n
  have m_nonneg : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have positive := (adhesion.survival_pos (Δt := Δt) (tension := tension) (count := n)).le
  unfold expectedSurvivors
  nlinarith [mul_le_mul_of_nonneg_left survival m_nonneg,
    mul_le_mul_of_nonneg_right m_le_n' positive]

/-! ## The mean number of links under a constant force -/

/-- **The unbinding flux** `k₀ e^{F / (m f°)} m`: the rate at which `m` links that share the
force `F` let go, for a real `m` (Bell 1978). -/
noncomputable def unbindingFlux (F m : ℝ) : ℝ :=
  bellRate adhesion.unbindingRate adhesion.forceScale (F / m) * m

/-- **The rate of change of the mean number of links** of a pole within reach of a wall under
the force `F`, `k_on (M - m) - k₀ e^{F / (m f°)} m` (Bell 1978). -/
noncomputable def meanRate (F m : ℝ) : ℝ :=
  adhesion.bindingRate * (adhesion.sites - m) - adhesion.unbindingFlux F m

variable {x : ℝ}

/-- **The unbinding flux is at least `e k₀ F / f°`** at every positive number of links. It is
useful as the floor that binding must exceed for a pole to hold. -/
theorem le_unbindingFlux (scale_pos : 0 < adhesion.forceScale) (x_pos : 0 < x) :
    exp 1 * adhesion.unbindingRate * F / adhesion.forceScale ≤ adhesion.unbindingFlux F x := by
  have tangent : exp 1 * (F / x / adhesion.forceScale) ≤ exp (F / x / adhesion.forceScale) := by
    have line := add_one_le_exp (F / x / adhesion.forceScale - 1)
    rw [sub_add_cancel, exp_sub, le_div_iff₀ (exp_pos 1)] at line
    linarith
  have scaled := mul_le_mul_of_nonneg_left tangent
    (mul_nonneg adhesion.unbindingRate_nonneg x_pos.le)
  have same : adhesion.unbindingRate * x * (exp 1 * (F / x / adhesion.forceScale)) =
      exp 1 * adhesion.unbindingRate * F / adhesion.forceScale := by
    field_simp
  unfold unbindingFlux bellRate
  linarith

/-- **The unbinding flux is `e k₀ F / f°` at `m = F / f°`**, where each link carries the force
scale. It is useful with `le_unbindingFlux`: the floor is the minimum. -/
theorem unbindingFlux_div (scale_pos : 0 < adhesion.forceScale) (F_ne : F ≠ 0) :
    adhesion.unbindingFlux F (F / adhesion.forceScale) =
      exp 1 * adhesion.unbindingRate * F / adhesion.forceScale := by
  have scale_ne := scale_pos.ne'
  have each : F / (F / adhesion.forceScale) / adhesion.forceScale = 1 := by
    field_simp
  unfold unbindingFlux bellRate
  rw [each]
  ring

/-- **Without force the mean number of links is steady at `M k_on / (k_on + k₀)` only.** It is
useful as the number of links a resting pole holds on average, in the limit of short steps. -/
theorem meanRate_zero_eq_zero_iff
    (turnover : 0 < adhesion.bindingRate + adhesion.unbindingRate) :
    adhesion.meanRate 0 x = 0 ↔
      x = adhesion.sites * adhesion.bindingRate /
        (adhesion.bindingRate + adhesion.unbindingRate) := by
  unfold meanRate unbindingFlux
  rw [zero_div, bellRate_zero, eq_div_iff turnover.ne']
  constructor <;> intro equal <;> linarith

/-- **Under a force large enough the mean number of links falls at every positive count.** Once
`e k₀ F / f° > k_on M`, letting go outruns binding however many links hold. The force
`k_on M f° / (e k₀)` is an upper bound on the critical force and not that force itself. It is
useful as a condition under which a steady force detaches a pole whatever its links. -/
theorem meanRate_neg (scale_pos : 0 < adhesion.forceScale) (x_pos : 0 < x)
    (critical : adhesion.bindingRate * adhesion.sites <
      exp 1 * adhesion.unbindingRate * F / adhesion.forceScale) :
    adhesion.meanRate F x < 0 := by
  have floor := adhesion.le_unbindingFlux (F := F) scale_pos x_pos
  have supply := mul_nonneg adhesion.bindingRate_nonneg x_pos.le
  unfold meanRate
  linarith

/-- **Under a force large enough there is no steady number of links.** It is useful as one half
of the classical result of Bell for the engine's constants: a steady state exists only where
`e k₀ F / f° ≤ k_on M`, which bounds the critical force from above. -/
theorem meanRate_ne_zero (scale_pos : 0 < adhesion.forceScale) (x_pos : 0 < x)
    (critical : adhesion.bindingRate * adhesion.sites <
      exp 1 * adhesion.unbindingRate * F / adhesion.forceScale) :
    adhesion.meanRate F x ≠ 0 :=
  (adhesion.meanRate_neg scale_pos x_pos critical).ne

end Adhesion

end MicroSimulator
