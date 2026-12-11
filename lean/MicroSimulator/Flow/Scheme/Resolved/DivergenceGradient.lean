module

public import Mathlib.Algebra.BigOperators.Field /- Finset.sum_div -/
public import Mathlib.Algebra.BigOperators.Fin /- Fin.sum_univ_succ, Fin.sum_univ_castSucc -/
public import Mathlib.Algebra.BigOperators.Ring.Finset /- Finset.sum_mul -/
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic /- ℝ as an ordered field -/

/-!
# The divergence and gradient kernels

`StaggeredGrid` rests on one relation between the two operators that join velocities to
pressures: the gradient is the negative transpose of the divergence. This module states the two
kernels of the resolved solver as they are computed and proves that relation for them.

Along one axis the sites are `n` in a row, and the faces across that axis are `n + 1`: face `k`
stands between site `k - 1` and site `k`, with one face beyond each end. Every other coordinate
is carried along unchanged, as an index `r`.

* The *divergence* at a fluid site is the difference of what its two faces carry, over the
  spacing: `(u_{k+1} - u_k) / h`. A solid site has none.
* The *gradient* at a face that carries flow is the difference of the pressures of its two sites,
  `(p_k - p_{k-1}) / h`, where a site that is solid or lies beyond the grid counts as zero. A
  face that carries no flow has none.

Summing by parts along the row, for a velocity that vanishes on the faces that carry no flow,

  `Σ_sites p (D u) = -Σ_faces (G p) u`.

There is no boundary term: the pressure beyond each end counts as zero, which is exactly what
the two end faces would have contributed.

In three dimensions the divergence is the sum of the three along the axes, and the gradient has
one component for each, so the relation holds for the whole operators. Where a grid places its
walls between sites, the divergence reads each face's velocity times its weight, and the
relation then joins the pressure to the *volume* a face carries, not to its velocity; that is the
system of `WeightedContinuity`.

The engine computes these as `divergence_value` and `gradient_value`, in
`cpp/metal/kernels/flow.metal` and `cpp/cuda/kernels/flow.cu`, and as `flux_divergence` and
`gradient` in `cpp/core/flow_resolved_system.hpp`.
-/

@[expose] public section

namespace MicroSimulator

variable {n : ℕ} {R : Type*}

/-- **The value above a face**: the value at the site on the face's upper side, or zero beyond
the end of the row. -/
def upperValue (q : Fin n → ℝ) (k : Fin (n + 1)) : ℝ :=
  if inside : k.val < n then q ⟨k.val, inside⟩ else 0

/-- **The value below a face**: the value at the site on the face's lower side, or zero before
the start of the row. -/
def lowerValue (q : Fin n → ℝ) (k : Fin (n + 1)) : ℝ :=
  if inside : 0 < k.val then q ⟨k.val - 1, by omega⟩ else 0

/-- The site above the lower face of site `k` is site `k`. -/
theorem upperValue_castSucc (q : Fin n → ℝ) (k : Fin n) : upperValue q k.castSucc = q k := by
  simp [upperValue]

/-- Beyond the last face there is no site. -/
theorem upperValue_last (q : Fin n → ℝ) : upperValue q (Fin.last n) = 0 := by
  simp [upperValue]

/-- The site below the upper face of site `k` is site `k`. -/
theorem lowerValue_succ (q : Fin n → ℝ) (k : Fin n) : lowerValue q k.succ = q k := by
  simp [lowerValue]

/-- Before the first face there is no site. -/
theorem lowerValue_zero (q : Fin n → ℝ) : lowerValue q 0 = 0 := by
  simp [lowerValue]

/-- **Summation by parts along a row.** For values `q` at the sites and `u` at the faces,
`Σ_k q_k (u_{k+1} - u_k) = -Σ_j (q above j - q below j) u_j`, with no boundary term. -/
theorem sum_mul_sub_eq_neg_sum (q : Fin n → ℝ) (u : Fin (n + 1) → ℝ) :
    ∑ k : Fin n, q k * (u k.succ - u k.castSucc) =
      -∑ j : Fin (n + 1), (upperValue q j - lowerValue q j) * u j := by
  have above : ∑ j : Fin (n + 1), upperValue q j * u j = ∑ k : Fin n, q k * u k.castSucc := by
    rw [Fin.sum_univ_castSucc, upperValue_last, zero_mul, add_zero]
    exact Finset.sum_congr rfl fun k _ => by rw [upperValue_castSucc]
  have below : ∑ j : Fin (n + 1), lowerValue q j * u j = ∑ k : Fin n, q k * u k.succ := by
    rw [Fin.sum_univ_succ, lowerValue_zero, zero_mul, zero_add]
    exact Finset.sum_congr rfl fun k _ => by rw [lowerValue_succ]
  simp only [sub_mul, mul_sub, Finset.sum_sub_distrib, above, below]
  ring

variable [Fintype R]

/-- **The divergence kernel along one axis.** At a fluid site, the difference of what its two
faces carry over the spacing; zero at a solid site. -/
noncomputable def axisDivergence (h : ℝ) (fluid : Fin n × R → Prop) [DecidablePred fluid]
    (u : Fin (n + 1) × R → ℝ) (s : Fin n × R) : ℝ :=
  if fluid s then (u (s.1.succ, s.2) - u (s.1.castSucc, s.2)) / h else 0

/-- **The pressure a face reads at a site**: the pressure of a fluid site, and zero at a solid
one. -/
def maskedPressure (fluid : Fin n × R → Prop) [DecidablePred fluid] (p : Fin n × R → ℝ)
    (s : Fin n × R) : ℝ :=
  if fluid s then p s else 0

/-- **The gradient kernel along one axis.** At a face that carries flow, the difference of the
pressures of its two sites over the spacing, a site that is solid or beyond the grid counting as
zero; zero at a face that carries no flow. -/
noncomputable def axisGradient (h : ℝ) (fluid : Fin n × R → Prop) [DecidablePred fluid]
    (active : Fin (n + 1) × R → Prop) [DecidablePred active] (p : Fin n × R → ℝ)
    (f : Fin (n + 1) × R) : ℝ :=
  if active f then
    (upperValue (fun k => maskedPressure fluid p (k, f.2)) f.1
      - lowerValue (fun k => maskedPressure fluid p (k, f.2)) f.1) / h
  else 0

variable {h : ℝ} {fluid : Fin n × R → Prop} [DecidablePred fluid]
  {active : Fin (n + 1) × R → Prop} [DecidablePred active] {p : Fin n × R → ℝ}
  {u : Fin (n + 1) × R → ℝ}

/-- **The gradient is the negative transpose of the divergence**, along one axis: for a velocity
that vanishes on the faces that carry no flow, `Σ_sites p (D u) = -Σ_faces (G p) u`. -/
theorem sum_mul_axisDivergence (vanishes : ∀ f, ¬ active f → u f = 0) :
    ∑ s, p s * axisDivergence h fluid u s = -∑ f, axisGradient h fluid active p f * u f := by
  have by_row : ∀ r : R,
      ∑ k : Fin n, p (k, r) * axisDivergence h fluid u (k, r) =
        -∑ j : Fin (n + 1), axisGradient h fluid active p (j, r) * u (j, r) := by
    intro r
    have parts := sum_mul_sub_eq_neg_sum (fun k => maskedPressure fluid p (k, r))
      (fun j => u (j, r))
    have left : ∑ k : Fin n, p (k, r) * axisDivergence h fluid u (k, r) =
        (∑ k : Fin n, maskedPressure fluid p (k, r) * (u (k.succ, r) - u (k.castSucc, r))) / h := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun k _ => ?_
      unfold axisDivergence maskedPressure
      split_ifs <;> ring
    have right : ∑ j : Fin (n + 1), axisGradient h fluid active p (j, r) * u (j, r) =
        (∑ j : Fin (n + 1),
          (upperValue (fun k => maskedPressure fluid p (k, r)) j
            - lowerValue (fun k => maskedPressure fluid p (k, r)) j) * u (j, r)) / h := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ => ?_
      unfold axisGradient
      split_ifs with carries
      · ring
      · rw [vanishes (j, r) carries]
        ring
    rw [left, right, parts]
    ring
  rw [Fintype.sum_prod_type_right, Fintype.sum_prod_type_right, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun r _ => by_row r

/-- **With weights, the relation joins the pressure to the volume a face carries.** For weights
`W` on the faces, `Σ_sites p D(W u) = -Σ_faces (G p) (W u)`. -/
theorem sum_mul_axisDivergence_weighted (W : Fin (n + 1) × R → ℝ)
    (vanishes : ∀ f, ¬ active f → u f = 0) :
    ∑ s, p s * axisDivergence h fluid (fun f => W f * u f) s =
      -∑ f, axisGradient h fluid active p f * (W f * u f) :=
  sum_mul_axisDivergence fun f idle => by rw [vanishes f idle, mul_zero]

/-! ## In three dimensions -/

section Lattice

variable {nx ny nz : ℕ}

/-- The sites of the lattice, read with the second coordinate first. -/
def alongY : Fin nx × Fin ny × Fin nz ≃ Fin ny × (Fin nx × Fin nz) :=
  ⟨fun s => (s.2.1, s.1, s.2.2), fun t => (t.2.1, t.1, t.2.2), fun _ => rfl, fun _ => rfl⟩

/-- The sites of the lattice, read with the third coordinate first. -/
def alongZ : Fin nx × Fin ny × Fin nz ≃ Fin nz × (Fin nx × Fin ny) :=
  ⟨fun s => (s.2.2, s.1, s.2.1), fun t => (t.2.1, t.2.2, t.1), fun _ => rfl, fun _ => rfl⟩

variable (hx hy hz : ℝ) (fluid : Fin nx × Fin ny × Fin nz → Prop) [DecidablePred fluid]

/-- **The divergence kernel**: at a fluid site, the sum over the three axes of the difference of
what its two faces carry over the spacing. The faces across each axis are indexed with that axis
first. -/
noncomputable def latticeDivergence (ux : Fin (nx + 1) × (Fin ny × Fin nz) → ℝ)
    (uy : Fin (ny + 1) × (Fin nx × Fin nz) → ℝ) (uz : Fin (nz + 1) × (Fin nx × Fin ny) → ℝ)
    (s : Fin nx × Fin ny × Fin nz) : ℝ :=
  axisDivergence hx fluid ux s
    + axisDivergence hy (fun t => fluid (alongY.symm t)) uy (alongY s)
    + axisDivergence hz (fun t => fluid (alongZ.symm t)) uz (alongZ s)

variable {hx hy hz fluid} {p : Fin nx × Fin ny × Fin nz → ℝ}
  {ux : Fin (nx + 1) × (Fin ny × Fin nz) → ℝ} {uy : Fin (ny + 1) × (Fin nx × Fin nz) → ℝ}
  {uz : Fin (nz + 1) × (Fin nx × Fin ny) → ℝ}
  {activeX : Fin (nx + 1) × (Fin ny × Fin nz) → Prop} [DecidablePred activeX]
  {activeY : Fin (ny + 1) × (Fin nx × Fin nz) → Prop} [DecidablePred activeY]
  {activeZ : Fin (nz + 1) × (Fin nx × Fin ny) → Prop} [DecidablePred activeZ]

/-- **The gradient is the negative transpose of the divergence, on the lattice.** For a velocity
that vanishes on the faces that carry no flow, the pressure's work against the divergence is the
negative of the gradient's work against the velocity, summed over the three components. -/
theorem sum_mul_latticeDivergence (vanishesX : ∀ f, ¬ activeX f → ux f = 0)
    (vanishesY : ∀ f, ¬ activeY f → uy f = 0) (vanishesZ : ∀ f, ¬ activeZ f → uz f = 0) :
    ∑ s, p s * latticeDivergence hx hy hz fluid ux uy uz s =
      -(∑ f, axisGradient hx fluid activeX p f * ux f
        + ∑ f, axisGradient hy (fun t => fluid (alongY.symm t)) activeY
            (fun t => p (alongY.symm t)) f * uy f
        + ∑ f, axisGradient hz (fun t => fluid (alongZ.symm t)) activeZ
            (fun t => p (alongZ.symm t)) f * uz f) := by
  have first := sum_mul_axisDivergence (h := hx) (fluid := fluid) (p := p) vanishesX
  have second := sum_mul_axisDivergence (h := hy) (fluid := fun t => fluid (alongY.symm t))
    (p := fun t => p (alongY.symm t)) vanishesY
  have third := sum_mul_axisDivergence (h := hz) (fluid := fun t => fluid (alongZ.symm t))
    (p := fun t => p (alongZ.symm t)) vanishesZ
  have movedY : ∑ s, p s * axisDivergence hy (fun t => fluid (alongY.symm t)) uy (alongY s) =
      ∑ t, p (alongY.symm t) * axisDivergence hy (fun t => fluid (alongY.symm t)) uy t :=
    Fintype.sum_equiv alongY _ _ fun s => by rw [Equiv.symm_apply_apply]
  have movedZ : ∑ s, p s * axisDivergence hz (fun t => fluid (alongZ.symm t)) uz (alongZ s) =
      ∑ t, p (alongZ.symm t) * axisDivergence hz (fun t => fluid (alongZ.symm t)) uz t :=
    Fintype.sum_equiv alongZ _ _ fun s => by rw [Equiv.symm_apply_apply]
  unfold latticeDivergence
  simp only [mul_add, Finset.sum_add_distrib]
  rw [first, movedY, second, movedZ, third]
  ring

end Lattice

end MicroSimulator
