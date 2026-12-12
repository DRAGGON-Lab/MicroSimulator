import MicroSimulator.Mechanics.Scheme.LinkBreaking

/-!
# Links that let go and bind

The release and binding of the links of a pole, the binomial mass of the survivors with its mean
and variance, the composition of steps, load sharing, and the critical force, used from outside
the library.
-/

open MicroSimulator Finset Real
open scoped ProbabilityTheory unitInterval

/-- The engine's chance is the step probability. -/
example (rate Δt : ℝ) (rate_nonneg : 0 ≤ rate) :
    linkChance rate Δt = stepProbability rate Δt :=
  linkChance_eq rate_nonneg

/-- The trials that do not happen are those whose draw is not below the chance. -/
example (trials : ℕ) (p : ℝ) (draws : ℕ → ℝ) :
    trials - happen trials p draws = #{trial ∈ range trials | p ≤ draws trial} :=
  sub_happen

/-- The engine's rate is that of Bell's law at the shared tension. -/
example (adhesion : Adhesion) (tension : ℝ) (count : ℕ) :
    adhesion.releaseRate tension count =
      bellRate adhesion.unbindingRate adhesion.forceScale (tension / count) :=
  adhesion.releaseRate_eq

/-- The survival of a link. -/
example (adhesion : Adhesion) (Δt tension : ℝ) (count : ℕ) :
    adhesion.survival Δt tension count =
      exp (-(bellRate adhesion.unbindingRate adhesion.forceScale (tension / count) * Δt)) :=
  adhesion.survival_eq

/-- A group at its strength lets go of every link. -/
example (adhesion : Adhesion) (Δt tension : ℝ) (count : ℕ) (draws : ℕ → ℝ)
    (given_way : givenWayFraction * (count * adhesion.strength) ≤ tension) :
    adhesion.released Δt tension count draws = 0 :=
  adhesion.released_of_givenWay given_way

/-- The survivors of a release are the links whose draw is not below their chance. -/
example (adhesion : Adhesion) (Δt tension : ℝ) (count : ℕ) (draws : ℕ → ℝ)
    (holding : tension < givenWayFraction * (count * adhesion.strength)) :
    adhesion.released Δt tension count draws =
      #{trial ∈ range count |
        linkChance (adhesion.releaseRate tension count) Δt ≤ draws trial} :=
  adhesion.released_of_holding holding

/-- A link of a group below its strength carries less than `0.999` of its own. -/
example (adhesion : Adhesion) (tension : ℝ) (count : ℕ) (count_pos : 0 < count)
    (holding : tension < givenWayFraction * (count * adhesion.strength)) :
    tension / count < givenWayFraction * adhesion.strength :=
  adhesion.share_lt_of_holding count_pos holding

/-- A step leaves a pole at most its sites. -/
example (adhesion : Adhesion) (Δt tension : ℝ) (count : ℕ) (withinReach : Bool)
    (releaseDraws bindingDraws : ℕ → ℝ) (within : count ≤ adhesion.sites) :
    adhesion.advanceLinks Δt tension count withinReach releaseDraws bindingDraws ≤
      adhesion.sites :=
  adhesion.advanceLinks_le within

/-- The mass of the survivors is that of the binomial distribution. -/
example (n j : ℕ) (p : I) : survivorMass n p j = Bin(n, p).real {j} :=
  survivorMass_eq_binomial n j p

/-- Independent trials give the binomial mass. -/
example (n : ℕ) (p : ℝ) (j : ℕ) :
    ∑ S ∈ powersetCard j (univ : Finset (Fin n)), ∏ i, (if i ∈ S then p else 1 - p) =
      survivorMass n p j :=
  sum_powersetCard_prod_trials n p j

/-- The masses sum to one. -/
example (n : ℕ) (p : ℝ) : ∑ j ∈ range (n + 1), survivorMass n p j = 1 :=
  sum_survivorMass n p

/-- The expected number of survivors is `n p`. -/
example (n : ℕ) (p : ℝ) : ∑ j ∈ range (n + 1), j * survivorMass n p j = n * p :=
  sum_mul_survivorMass n p

/-- The variance of the number of survivors is `n p (1 - p)`. -/
example (n : ℕ) (p : ℝ) :
    ∑ j ∈ range (n + 1), ((j : ℝ) - n * p) ^ 2 * survivorMass n p j = n * p * (1 - p) :=
  sum_sq_sub_mul_survivorMass n p

/-- Survivors of survivors are binomial with the product probability. -/
example (n : ℕ) (p q : ℝ) (j : ℕ) :
    ∑ m ∈ range (n + 1), survivorMass n p m * survivorMass m q j = survivorMass n (p * q) j :=
  sum_survivorMass_mul_survivorMass n p q j

/-- Two steps of release at a fixed rate are one step of the summed length. -/
example (n : ℕ) (k Δt Δt' : ℝ) (j : ℕ) :
    ∑ m ∈ range (n + 1), survivorMass n (1 - stepProbability k Δt) m *
        survivorMass m (1 - stepProbability k Δt') j =
      survivorMass n (1 - stepProbability k (Δt + Δt')) j :=
  sum_survivorMass_step_add n k Δt Δt' j

/-- The expected number of links after binding. -/
example (n : ℕ) (p M β : ℝ) :
    ∑ j ∈ range (n + 1), survivorMass n p j * (j + (M - j) * β) = n * p + (M - n * p) * β :=
  sum_survivorMass_mul_bound n p M β

/-- The fixed point of the expected step. -/
example (survive β M x : ℝ) (turnover : 1 - survive * (1 - β) ≠ 0) :
    x * survive + (M - x * survive) * β = x ↔ x = M * β / (1 - survive * (1 - β)) :=
  expected_step_eq_self_iff turnover

/-- Fewer links, lower survival for each. -/
example (adhesion : Adhesion) (Δt tension : ℝ) (m n : ℕ) (Δt_nonneg : 0 ≤ Δt)
    (tension_nonneg : 0 ≤ tension) (m_pos : 0 < m) (m_le_n : m ≤ n) :
    adhesion.survival Δt tension m ≤ adhesion.survival Δt tension n :=
  adhesion.survival_le_survival Δt_nonneg tension_nonneg m_pos m_le_n

/-- Strictly fewer links, strictly lower survival. -/
example (adhesion : Adhesion) (Δt tension : ℝ) (m n : ℕ) (scale_pos : 0 < adhesion.forceScale)
    (rate_pos : 0 < adhesion.unbindingRate) (Δt_pos : 0 < Δt) (tension_pos : 0 < tension)
    (m_pos : 0 < m) (m_lt_n : m < n) :
    adhesion.survival Δt tension m < adhesion.survival Δt tension n :=
  adhesion.survival_lt_survival scale_pos rate_pos Δt_pos tension_pos m_pos m_lt_n

/-- The expected number of survivors is the mean of their mass. -/
example (adhesion : Adhesion) (Δt tension : ℝ) (n : ℕ) :
    ∑ j ∈ range (n + 1), j * survivorMass n (adhesion.survival Δt tension n) j =
      adhesion.expectedSurvivors Δt tension n :=
  adhesion.sum_mul_survivorMass_survival Δt tension n

/-- The expected number of survivors rises more than in proportion to the count. -/
example (adhesion : Adhesion) (Δt tension : ℝ) (m n : ℕ) (Δt_nonneg : 0 ≤ Δt)
    (tension_nonneg : 0 ≤ tension) (m_pos : 0 < m) (m_le_n : m ≤ n) :
    n * adhesion.expectedSurvivors Δt tension m ≤ m * adhesion.expectedSurvivors Δt tension n :=
  adhesion.mul_expectedSurvivors_le Δt_nonneg tension_nonneg m_pos m_le_n

/-- A larger group is expected to keep more links. -/
example (adhesion : Adhesion) (Δt tension : ℝ) (m n : ℕ) (Δt_nonneg : 0 ≤ Δt)
    (tension_nonneg : 0 ≤ tension) (m_pos : 0 < m) (m_le_n : m ≤ n) :
    adhesion.expectedSurvivors Δt tension m ≤ adhesion.expectedSurvivors Δt tension n :=
  adhesion.expectedSurvivors_le Δt_nonneg tension_nonneg m_pos m_le_n

/-- The unbinding flux is at least `e k₀ F / f°`. -/
example (adhesion : Adhesion) (F x : ℝ) (scale_pos : 0 < adhesion.forceScale) (x_pos : 0 < x) :
    exp 1 * adhesion.unbindingRate * F / adhesion.forceScale ≤ adhesion.unbindingFlux F x :=
  adhesion.le_unbindingFlux scale_pos x_pos

/-- The floor of the unbinding flux is reached at `m = F / f°`. -/
example (adhesion : Adhesion) (F : ℝ) (scale_pos : 0 < adhesion.forceScale) (F_ne : F ≠ 0) :
    adhesion.unbindingFlux F (F / adhesion.forceScale) =
      exp 1 * adhesion.unbindingRate * F / adhesion.forceScale :=
  adhesion.unbindingFlux_div scale_pos F_ne

/-- Without force the mean number of links is steady at `M k_on / (k_on + k₀)` only. -/
example (adhesion : Adhesion) (x : ℝ)
    (turnover : 0 < adhesion.bindingRate + adhesion.unbindingRate) :
    adhesion.meanRate 0 x = 0 ↔
      x = adhesion.sites * adhesion.bindingRate /
        (adhesion.bindingRate + adhesion.unbindingRate) :=
  adhesion.meanRate_zero_eq_zero_iff turnover

/-- Above the critical force the mean number of links falls at every positive count. -/
example (adhesion : Adhesion) (F x : ℝ) (scale_pos : 0 < adhesion.forceScale) (x_pos : 0 < x)
    (critical : adhesion.bindingRate * adhesion.sites <
      exp 1 * adhesion.unbindingRate * F / adhesion.forceScale) :
    adhesion.meanRate F x < 0 :=
  adhesion.meanRate_neg scale_pos x_pos critical

/-- Above the critical force there is no steady number of links. -/
example (adhesion : Adhesion) (F x : ℝ) (scale_pos : 0 < adhesion.forceScale) (x_pos : 0 < x)
    (critical : adhesion.bindingRate * adhesion.sites <
      exp 1 * adhesion.unbindingRate * F / adhesion.forceScale) :
    adhesion.meanRate F x ≠ 0 :=
  adhesion.meanRate_ne_zero scale_pos x_pos critical
