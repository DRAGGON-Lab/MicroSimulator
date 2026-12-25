module

public import Mathlib.Algebra.BigOperators.Ring.Finset /- Finset.sum_mul -/
public import Mathlib.Algebra.Order.BigOperators.Group.Finset /- Finset.sum_nonneg -/
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic /- ℝ as an ordered field -/

/-!
# Fluxes through faces

On the grid a solute has one concentration `c_i` at each site `i`, and it moves between two sites
through the face they share. The scheme gives each face a single *flux*, which leaves one site
and enters the other, so whatever one site loses its neighbor gains.

A *transport grid* holds, for each pair of sites,

* `k_ij ≥ 0`, the diffusive conductance of their face, with `k_ij = k_ji`, and
* `u_ij`, the volume the flow carries from `i` to `j` per unit time and unit site volume, with
  `u_ij = -u_ji`,

both zero for sites that share no open face, and a loss rate `λ_i ≥ 0` at each site. A wall is a
pair with no conductance and no flow.

The *upwind* flux from `i` to `j` takes the concentration of the site the flow comes from,

  `q_ij = max(u_ij, 0) c_i - max(u_ji, 0) c_j`,

and the rate of change of the concentration at a site, with a source `s_i`, is

  `rate_i = Σ_j (k_ij (c_j - c_i) - q_ij) - λ_i c_i + s_i`.

Because `q_ij = -q_ji` and `k` is symmetric, the fluxes cancel in pairs when summed over the
grid, and the total changes only by the reactions and the sources:

  `Σ_i rate_i = Σ_i (s_i - λ_i c_i)`.

A *fixed boundary* is a face onto a reservoir at a held concentration. What crosses it is
affine in the site's concentration, so it is a loss rate and a source, neither of them negative,
and a grid with fixed boundaries is again a transport grid: every theorem about the closed grid
holds for it, and the conservation law gains the amount that crossed each boundary face, which is
the ledger a step reports.

The same holds for any correction that is itself one flux per face, such as the limited
correction of `Limited`: an antisymmetric flux sums to zero.

The rate is also a matrix acting on the concentrations. Site `i` receives `(k_ij + max(u_ji, 0))`
of each neighbor's concentration and loses `Σ_j (k_ij + max(u_ij, 0)) + λ_i` of its own. Every
coefficient a site receives is at least zero, which is what the positivity of the time steps in
`TimeStep` rests on.

The statements are over any finite set of sites, so that no theorem depends on the shape of the
lattice.
-/

@[expose] public section

namespace MicroSimulator

/-- **A transport grid.** Sites indexed by `ι`, with the diffusive conductance and the flow of
each face between two sites, and a loss rate at each site, in numbers `K`. -/
structure TransportGrid (ι : Type*) [Fintype ι] (K : Type := ℝ) [Field K] [LinearOrder K] where
  /-- `k`, the diffusive conductance of the face between two sites -/
  k : ι → ι → K
  /-- `u`, the volume the flow carries from the first site to the second -/
  u : ι → ι → K
  /-- `λ`, the loss rate at each site -/
  lam : ι → K
  /-- a face conducts the same in both directions -/
  k_symm : ∀ i j, k i j = k j i
  /-- diffusion never runs uphill -/
  k_nonneg : ∀ i j, 0 ≤ k i j
  /-- what a face carries out of one site it carries into the other -/
  u_antisymm : ∀ i j, u i j = -u j i
  /-- a loss removes -/
  lam_nonneg : ∀ i, 0 ≤ lam i

namespace TransportGrid

section Definitions

variable {ι : Type*} [Fintype ι] {K : Type} [Field K] [LinearOrder K] (grid : TransportGrid ι K)
  (c s : ι → K)

/-- **The upwind flux** from site `i` to site `j`,
`q_ij = max(u_ij, 0) c_i - max(u_ji, 0) c_j`. -/
def upwindFlux (i j : ι) : K :=
  max (grid.u i j) 0 * c i - max (grid.u j i) 0 * c j

/-- **The rate of change** of the concentration at site `i`,
`Σ_j (k_ij (c_j - c_i) - q_ij) - λ_i c_i + s_i`. -/
def rate (i : ι) : K :=
  ∑ j, (grid.k i j * (c j - c i) - grid.upwindFlux c i j) - grid.lam i * c i + s i

/-- **What a site receives** of the concentration of another, `k_ij + max(u_ji, 0)`. -/
def gain (i j : ι) : K :=
  grid.k i j + max (grid.u j i) 0

/-- **What a site loses** of its own concentration, `Σ_j (k_ij + max(u_ij, 0)) + λ_i`. -/
def loss (i : ι) : K :=
  ∑ j, (grid.k i j + max (grid.u i j) 0) + grid.lam i

/-- **What a boundary feeds a site**, `(kb_i + max(-ub_i, 0)) cb_i`, from a reservoir at
concentration `cb_i`: a source. -/
def boundarySource (kb ub cb : ι → K) (i : ι) : K :=
  (kb i + max (-ub i) 0) * cb i

end Definitions

variable {ι : Type*} [Fintype ι] (grid : TransportGrid ι) {c s : ι → ℝ}

/-- The upwind flux is one flux per face: what leaves one site enters the other. -/
theorem upwindFlux_antisymm (i j : ι) : grid.upwindFlux c i j = -grid.upwindFlux c j i := by
  unfold upwindFlux
  ring

/-- What a site receives is not negative. -/
theorem gain_nonneg (i j : ι) : 0 ≤ grid.gain i j :=
  add_nonneg (grid.k_nonneg i j) (le_max_right _ _)

/-- What a site loses is not negative. -/
theorem loss_nonneg (i : ι) : 0 ≤ grid.loss i :=
  add_nonneg
    (Finset.sum_nonneg fun j _ => add_nonneg (grid.k_nonneg i j) (le_max_right _ _))
    (grid.lam_nonneg i)

/-- **The rate is what a site receives less what it loses**,
`rate_i = Σ_j gain_ij c_j - loss_i c_i + s_i`. -/
theorem rate_eq (i : ι) :
    grid.rate c s i = ∑ j, grid.gain i j * c j - grid.loss i * c i + s i := by
  unfold rate loss gain upwindFlux
  rw [add_mul, Finset.sum_mul]
  have regrouped : ∑ j, (grid.k i j * (c j - c i)
      - (max (grid.u i j) 0 * c i - max (grid.u j i) 0 * c j)) =
      ∑ j, (grid.k i j + max (grid.u j i) 0) * c j
        - ∑ j, (grid.k i j + max (grid.u i j) 0) * c i := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [regrouped]
  ring

/-- **An antisymmetric flux sums to zero.** Fluxes that leave one site and enter another cancel
in pairs over the grid. -/
theorem sum_sum_eq_zero_of_antisymm {q : ι → ι → ℝ} (antisymm : ∀ i j, q i j = -q j i) :
    ∑ i, ∑ j, q i j = 0 := by
  have swapped : ∑ i, ∑ j, q i j = -∑ i, ∑ j, q i j := by
    nth_rewrite 1 [Finset.sum_comm]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ => antisymm j i
  linarith

/-- **Transport conserves the solute.** Summed over the grid, the concentration changes only by
the reactions and the sources: `Σ_i rate_i = Σ_i (s_i - λ_i c_i)`. -/
theorem sum_rate : ∑ i, grid.rate c s i = ∑ i, (s i - grid.lam i * c i) := by
  have fluxes : ∑ i, ∑ j, (grid.k i j * (c j - c i) - grid.upwindFlux c i j) = 0 := by
    apply sum_sum_eq_zero_of_antisymm
    intro i j
    rw [grid.k_symm i j, grid.upwindFlux_antisymm i j]
    ring
  have split : ∑ i, grid.rate c s i =
      ∑ i, ∑ j, (grid.k i j * (c j - c i) - grid.upwindFlux c i j)
        + ∑ i, (s i - grid.lam i * c i) := by
    unfold rate
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [split, fluxes, zero_add]

/-- **What a site receives of the others is what they lose to it**, apart from their own loss
rates: `Σ_i gain_ij = loss_j - λ_j`. -/
theorem sum_gain (j : ι) : ∑ i, grid.gain i j = grid.loss j - grid.lam j := by
  unfold gain loss
  rw [add_sub_cancel_right]
  exact Finset.sum_congr rfl fun i _ => by rw [grid.k_symm i j]

/-- **A grid with fixed boundaries.** Site `i` has a boundary face of diffusive conductance
`kb_i ≥ 0` that carries the flow `ub_i` out of the grid, onto a reservoir. The face removes
`kb_i + max(ub_i, 0)` of the site's own concentration, which joins the site's loss rate. -/
def withBoundary {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (grid : TransportGrid ι K) (kb ub : ι → K) (kb_nonneg : ∀ i, 0 ≤ kb i) : TransportGrid ι K :=
  { grid with
    lam := fun i => grid.lam i + kb i + max (ub i) 0
    lam_nonneg := fun i =>
      add_nonneg (add_nonneg (grid.lam_nonneg i) (kb_nonneg i)) (le_max_right _ _) }

/-- **What crosses a boundary face** into the grid,
`kb_i (cb_i - c_i) + max(-ub_i, 0) cb_i - max(ub_i, 0) c_i`: the diffusive flux toward or from the
reservoir, and the flow, which brings in the reservoir's concentration or carries out the
site's. -/
def boundaryAmount (kb ub cb c : ι → ℝ) (i : ι) : ℝ :=
  kb i * (cb i - c i) + max (-ub i) 0 * cb i - max (ub i) 0 * c i

variable {kb ub cb : ι → ℝ}

omit [Fintype ι] in
/-- A boundary feeds nothing negative from a reservoir that holds nothing negative. -/
theorem boundarySource_nonneg (kb_nonneg : ∀ i, 0 ≤ kb i) (cb_nonneg : ∀ i, 0 ≤ cb i) (i : ι) :
    0 ≤ boundarySource kb ub cb i :=
  mul_nonneg (add_nonneg (kb_nonneg i) (le_max_right _ _)) (cb_nonneg i)

/-- **A fixed boundary is a loss and a source.** The rate of a grid with boundaries, fed by them,
is the rate of the closed grid plus what crosses each boundary face. -/
theorem rate_withBoundary (kb_nonneg : ∀ i, 0 ≤ kb i) (i : ι) :
    (grid.withBoundary kb ub kb_nonneg).rate c (fun i => s i + boundarySource kb ub cb i) i =
      grid.rate c s i + boundaryAmount kb ub cb c i := by
  unfold rate upwindFlux withBoundary boundarySource boundaryAmount
  ring

/-- **The ledger of a step.** With fixed boundaries, the concentration summed over the grid
changes by the reactions, the sources, and what crossed the boundaries. -/
theorem sum_rate_withBoundary (kb_nonneg : ∀ i, 0 ≤ kb i) :
    ∑ i, (grid.withBoundary kb ub kb_nonneg).rate c (fun i => s i + boundarySource kb ub cb i) i =
      ∑ i, (s i - grid.lam i * c i) + ∑ i, boundaryAmount kb ub cb c i := by
  rw [Finset.sum_congr rfl fun i _ => grid.rate_withBoundary kb_nonneg i, Finset.sum_add_distrib,
    grid.sum_rate]

end TransportGrid

end MicroSimulator
