module

public import MicroSimulator.Flow.Resolved.StaggeredGrid /- StaggeredGrid, IsFlow -/
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic /- injective iff surjective -/
public import Mathlib.LinearAlgebra.Matrix.ToLin /- Matrix.mulVecLin -/

/-!
# The port solve

A device is driven through its ports. Some hold a stated pressure and the others carry a stated
flux, and the flow has to be found for whatever those values are, at every step where a schedule
changes them. The solver does not solve the flow system again each time. It uses that the flow is
linear in what the ports hold.

For each port `k` let `b_k` be the forcing of that port held alone at unit pressure, and
`(u_k, p_k)` the flow it drives, solved once. Then:

* *Superposition.* For any pressures `π`, the combination `Σ_k π_k u_k` is the flow of the
  forcing `Σ_k π_k b_k`. It is divergence-free because each `u_k` is.
* *Fluxes.* The flux through port `j` of that combination is `Σ_k C_jk π_k`, with the
  conductances `C_jk = b_j · u_k` of `StaggeredGrid`.
* *The small dense system.* The ports that carry a stated flux need pressures `π` with
  `C π = q`. The quadratic form of `C` is the dissipation of the combined flow,

    `Σ_j Σ_k x_j C_jk x_k = w · A w`,   `w = Σ_k x_k u_k`,

  so `C` is positive definite when the unit flows of those ports are linearly independent, and
  then there is exactly one set of pressures for every set of fluxes.

The independence is what the rule "one port holds a pressure" is for. With every port held at one
pressure nothing flows, so the unit flows of *all* the ports of a device sum to zero and are
dependent; the ports that remain once one is held are the ones the system is solved for. That the
rule gives the independence is not proved here: the theorems take it as a hypothesis.

Cells that push on the fluid drive a flow of their own with every port at zero, and it adds to the
others, `IsFlow.add_sum`. So does what a step of a fluid with inertia inherits, on the grid with
that inertia. None of these flows depends on what the ports hold, so one set of them serves every
time of a schedule.
-/

@[expose] public section

open Matrix

namespace MicroSimulator

namespace StaggeredGrid

variable {φ ι : Type*} [Fintype φ] [Fintype ι] {grid : StaggeredGrid φ ι} {κ : Type*} [Fintype κ]
  {b : κ → φ → ℝ} {us : κ → φ → ℝ} {ps : κ → ι → ℝ}

omit [Fintype κ] in
/-- Nothing drives nothing. -/
theorem isFlow_zero : grid.IsFlow 0 0 0 :=
  ⟨by simp, by simp⟩

/-- **Superposition over the ports.** The combination of the unit flows with the pressures `π`
is the flow of the combined forcing. -/
theorem isFlow_sum (flows : ∀ k, grid.IsFlow (b k) (us k) (ps k)) (π : κ → ℝ) :
    grid.IsFlow (∑ k, π k • b k) (∑ k, π k • us k) (∑ k, π k • ps k) := by
  classical
  have partial_sum : ∀ S : Finset κ,
      grid.IsFlow (∑ k ∈ S, π k • b k) (∑ k ∈ S, π k • us k) (∑ k ∈ S, π k • ps k) := by
    intro S
    induction S using Finset.induction_on with
    | empty => simpa using isFlow_zero (grid := grid)
    | insert a S not_mem step =>
      rw [Finset.sum_insert not_mem, Finset.sum_insert not_mem, Finset.sum_insert not_mem]
      exact ((flows a).smul (π a)).add step
  exact partial_sum Finset.univ

/-- **The flux through a port is linear in the pressures**, `b_j · Σ_k π_k u_k = Σ_k C_jk π_k`. -/
theorem flux_sum (j : κ) (π : κ → ℝ) :
    b j ⬝ᵥ (∑ k, π k • us k) = ∑ k, (b j ⬝ᵥ us k) * π k := by
  rw [dotProduct_sum]
  exact Finset.sum_congr rfl fun k _ => by rw [dotProduct_smul, smul_eq_mul, mul_comm]

/-- **The form of the conductances is the dissipation of the combined flow.** -/
theorem conductance_form (flows : ∀ k, grid.IsFlow (b k) (us k) (ps k)) (x : κ → ℝ) :
    ∑ j, ∑ k, x j * (b j ⬝ᵥ us k) * x k =
      (∑ j, x j • us j) ⬝ᵥ grid.A *ᵥ (∑ j, x j • us j) := by
  have inner : ∀ j, ∑ k, x j * (b j ⬝ᵥ us k) * x k =
      x j * (us j ⬝ᵥ grid.A *ᵥ (∑ k, x k • us k)) := by
    intro j
    rw [grid.dotProduct_A_comm (us j) (∑ k, x k • us k), sum_dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [smul_dotProduct, smul_eq_mul, conductance_eq flows j k, grid.dotProduct_A_comm]
    ring
  rw [Finset.sum_congr rfl fun j _ => inner j, sum_dotProduct]
  exact Finset.sum_congr rfl fun j _ => by rw [smul_dotProduct, smul_eq_mul]

/-- **Independent unit flows make the conductances positive definite.** -/
theorem conductance_pos (flows : ∀ k, grid.IsFlow (b k) (us k) (ps k))
    (independent : ∀ x : κ → ℝ, ∑ k, x k • us k = 0 → x = 0) {x : κ → ℝ} (x_ne_zero : x ≠ 0) :
    0 < ∑ j, ∑ k, x j * (b j ⬝ᵥ us k) * x k := by
  rw [conductance_form flows]
  exact grid.dotProduct_A_pos fun combined => x_ne_zero (independent x combined)

/-- **The port system has exactly one solution.** Where the unit flows of the ports that carry a
stated flux are independent, there is exactly one set of pressures whose combined flow carries
the stated flux `q_j` through every such port. -/
theorem existsUnique_port_pressures (flows : ∀ k, grid.IsFlow (b k) (us k) (ps k))
    (independent : ∀ x : κ → ℝ, ∑ k, x k • us k = 0 → x = 0) (q : κ → ℝ) :
    ∃! π : κ → ℝ, ∀ j, b j ⬝ᵥ (∑ k, π k • us k) = q j := by
  classical
  let C : Matrix κ κ ℝ := Matrix.of fun j k => b j ⬝ᵥ us k
  have applied : ∀ (π : κ → ℝ) (j : κ), (C *ᵥ π) j = b j ⬝ᵥ (∑ k, π k • us k) := by
    intro π j
    rw [flux_sum]
    rfl
  have kernel : ∀ x : κ → ℝ, C.mulVecLin x = 0 → x = 0 := by
    intro x annihilated
    by_contra x_ne_zero
    have positive := conductance_pos flows independent x_ne_zero
    have form : ∑ j, ∑ k, x j * (b j ⬝ᵥ us k) * x k = x ⬝ᵥ C *ᵥ x := by
      change _ = ∑ j, x j * ∑ k, (b j ⬝ᵥ us k) * x k
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by ring
    have vanishes : C *ᵥ x = 0 := annihilated
    rw [form, vanishes, dotProduct_zero] at positive
    exact lt_irrefl 0 positive
  have injective : Function.Injective C.mulVecLin :=
    (injective_iff_map_eq_zero C.mulVecLin).mpr kernel
  have surjective := LinearMap.injective_iff_surjective.mp injective
  obtain ⟨π, delivers⟩ := surjective q
  refine ⟨π, fun j => ?_, fun π' delivers' => injective ?_⟩
  · rw [← applied]
    exact congrFun delivers j
  · rw [delivers]
    funext j
    exact (applied π' j).trans (delivers' j)

variable {fDriven uDriven : φ → ℝ} {pDriven : ι → ℝ}

/-- **The flow of the cells and the ports together.** The flow the cells drive with every port
at zero, added to the unit flows weighted by the port pressures `π`, is the flow of the cells'
forcing with the ports at `π`. -/
theorem IsFlow.add_sum (driven : grid.IsFlow fDriven uDriven pDriven)
    (flows : ∀ k, grid.IsFlow (b k) (us k) (ps k)) (π : κ → ℝ) :
    grid.IsFlow (fDriven + ∑ k, π k • b k) (uDriven + ∑ k, π k • us k)
      (pDriven + ∑ k, π k • ps k) :=
  driven.add (isFlow_sum flows π)

/-- **A fresh solve returns the combination.** Any flow of the cells' forcing with the ports at
`π` has the velocity of the combined stored flows, so combining loses nothing to solving
again. -/
theorem IsFlow.u_eq_add_sum {u : φ → ℝ} {p : ι → ℝ}
    (driven : grid.IsFlow fDriven uDriven pDriven) (flows : ∀ k, grid.IsFlow (b k) (us k) (ps k))
    (π : κ → ℝ) (solved : grid.IsFlow (fDriven + ∑ k, π k • b k) u p) :
    u = uDriven + ∑ k, π k • us k :=
  solved.u_unique (driven.add_sum flows π)

/-- **The speed ports' pressures exist and are unique on top of any field.** Where the unit
flows of the speed ports are independent, there is exactly one set of pressures for them whose
flows, added to the field `w` of the cells and the pressure ports, carry the stated flux `q_m`
through every speed port. It is the small dense system of each step, whose matrix does not
depend on `w` or `q`. -/
theorem existsUnique_speed_port_pressures (flows : ∀ k, grid.IsFlow (b k) (us k) (ps k))
    (independent : ∀ x : κ → ℝ, ∑ k, x k • us k = 0 → x = 0) (w : φ → ℝ) (q : κ → ℝ) :
    ∃! π : κ → ℝ, ∀ m, b m ⬝ᵥ (w + ∑ k, π k • us k) = q m := by
  have remaining := existsUnique_port_pressures flows independent fun m => q m - b m ⬝ᵥ w
  simpa only [dotProduct_add, eq_sub_iff_add_eq'] using remaining

omit [Fintype φ] [Fintype ι] in
/-- The combination of the unit flows is linear in a common factor of the port values. -/
theorem sum_mul_smul (a : ℝ) (π : κ → ℝ) (us : κ → φ → ℝ) :
    ∑ k, (a * π k) • us k = a • ∑ k, π k • us k := by
  rw [Finset.smul_sum]
  exact Finset.sum_congr rfl fun k _ => by rw [mul_smul]

omit [Fintype ι] in
/-- **Port values multiplied by a common factor multiply every port's flux by it**, where the
cells force nothing. -/
theorem flux_sum_mul (j : κ) (a : ℝ) (π : κ → ℝ) :
    b j ⬝ᵥ (∑ k, (a * π k) • us k) = a * (b j ⬝ᵥ ∑ k, π k • us k) := by
  rw [sum_mul_smul, dotProduct_smul, smul_eq_mul]

end StaggeredGrid

end MicroSimulator
