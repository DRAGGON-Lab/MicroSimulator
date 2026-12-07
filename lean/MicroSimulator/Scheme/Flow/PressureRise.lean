module

public import MicroSimulator.Model.Flow.Examples.BrinkmanClosure /- three_mul_cosh_le -/
public import MicroSimulator.Model.Flow.Examples.PlanePoiseuille /- planePoiseuille, its flux -/
public import MicroSimulator.Scheme.Flow.DivergenceGradient /- axisGradient, maskedPressure -/
public import MicroSimulator.Scheme.Flow.MomentumKernel /- FaceLattice, momentumValue -/
public import Mathlib.Algebra.BigOperators.Intervals /- Finset.sum_Ioc_succ_top -/
public import Mathlib.Order.Interval.Finset.Fin /- Fin.map_valEmbedding_Ioc -/

/-!
# The rise in pressure across a colony

Cells at rest in a channel hold back the fluid that passes them, and the pressure upstream rises.
This module states how far the rise in pressure, times the channel's cross-section, is the force
of the fluid on the cells: exactly in the shallow solver over a gap of one height, and in the
resolved solver up to what the cells change in the shear on the walls.

Every statement is a balance of momentum over a *slab*, the fluid between two cross-sections of
the channel.

## The resolved solver

The resolved solver's momentum equation on a face that carries flow, divided by the viscosity, is

  `Σ_j w_ij (u_i - u_j) + e_i u_i + c_i u_i + (G p)_i = s_i`.

The first two terms are the momentum kernel of `MomentumKernel` for the channel without cells:
the viscous differences between joined faces, and the face's own coefficient `e_i`, which holds
its walls. `c_i` is the drag of the cells on the face, `s_i` their source, and `G p` the
gradient kernel of `DivergenceGradient`, the pressure being that of the engine over the
viscosity. The kernel is linear in the drag array it is handed, so a channel with cells is the
channel without them and the term `c_i u_i`; that is `momentumValue_addDrag`.

Sum the equation over the streamwise faces of a slab: the faces between the centers of site `a`
and site `b` along the axis, in a set `T` of rows.

* The gradients telescope along each row to the difference of the pressures at the two
  cross-sections, `Σ_T (p_a - p_b) / h`.
* The viscous differences between two faces of the slab cancel in pairs, because the weights are
  symmetric. What is left is the *exchange* of the slab with the faces outside it,
  `Σ_{i in S} Σ_{j not in S} w_ij (u_i - u_j)`: the normal viscous stress through the two
  cross-sections, and the shear through the sides of the slab where `T` is not the whole
  channel.
* The own coefficients give the *wall shear*, `Σ_S e_i u_i`. A wall half a spacing from a face
  adds `2 u / h²`, the stress `μ u / (h/2)` of `DiscretePoiseuille` over `μ h`.

So

  `Σ_T (p_a - p_b) / h = Σ_S (c_i u_i - s_i) + Σ_S e_i u_i + exchange`,

and `Σ_S (c_i u_i - s_i)` is the force of the fluid on the cells of the slab, over the viscosity
and the volume of a site. Times that volume, the left side is the difference of pressure summed
over the cross-section with the areas of its faces. This is `slab_balance`. It holds for every
field that satisfies the momentum equation on the faces of the slab, in three dimensions, with
any walls; it does not use continuity. It is stated for the faces of the first axis, which are
indexed as the gradient kernel indexes them; the other two axes are the same statement with the
coordinates renamed.

Subtract the same balance for the channel without cells. The *rise* in the pressure difference
is

  `rise / h = Σ_S (c_i u_i - s_i) + Σ_S e_i (u_i - u⁰_i) + (exchange - exchange⁰)`,

which is `slab_pressure_rise`. The rise times the cross-section is therefore the force on the
cells exactly when two things hold, and `slab_pressure_rise_eq_fluidForce` is that statement.

* The cells leave the summed wall shear of the slab as it was, `Σ_S e_i u_i = Σ_S e_i u⁰_i`.
* The exchange through the slab's surface is as it was. It vanishes for both flows where the
  slab spans the channel and the profile no longer changes along the axis at its two ends, by
  `exchange_eq_zero`.

A stated flux does not give the first. The wall shear of a face is its own velocity over its
distance to the wall, and cells move the flux away from themselves and change the profile, so the
same flux gives another wall shear. The exact profile through a uniform bed between two plates
shows it. With `τ` the shear stress on each plate and `Q` the flux through the gap `H`,

  `G H = μ k² Q + 2 τ`,   `τ = (G / k) tanh(k H / 2)`,

and the empty gap carries the same flux under `G₀ = 12 μ Q / H³` with the shear `6 μ Q / H²` on
each plate. So `(G - G₀) H = μ k² Q + 2 (τ - 6 μ Q / H²)`, and `τ ≥ 6 μ Q / H²`: the plug of a bed
shears the plates harder than the parabola of the same flux. The rise in pressure times the gap
is at least the drag of the bed and exceeds it by twice the added shear. These are
`brinkmanChannel_balance`, `brinkmanChannel_rise` and `brinkmanChannel_drag_le_rise`.

## The shallow solver

The shallow solver has no profile to change. The flux through the face between two columns is

  `q = hm(c_l, c_u) ((p_l - p_u) / h + (f_l + f_u) / 2)`,

with `hm` the harmonic mean of `PressureGrid`, `c` the conductance of each column and `f` the
force of its cells as a pressure gradient. The conductance of a column with cells of
depth-averaged drag `d` in a gap `H` is `c₀ / (1 + H² d / 12)`, so its resistance is that of
the floor and roof and that of the cells, added:

  `1 / c = 1 / c₀ + H² d / (12 c₀)`.

Each face therefore gives `p_l - p_u = h (q (1/c_l + 1/c_u) / 2 - (f_l + f_u) / 2)`, and summing
along a run of columns and over the rows across the channel,

  `Σ_rows (p_a - p_b) = h Σ_faces (q (1/c_l + 1/c_u) / 2 - (f_l + f_u) / 2)`.

Where the gap has one height over the run, the part of the floor and roof is `h / c₀` times the
flux summed over the faces, which is the same in any flow that carries the same flux through
every cross-section, however the cells spread it across the channel. The rise in the summed
pressure over the empty channel of the same flux is then the cells' part alone,

  `h Σ_faces (q (H² / (12 c₀)) (d_l + d_u) / 2 - (f_l + f_u) / 2)`,

the drag of the cells on the flux that passes them less their source. This is
`shallow_pressure_rise`, and it is exact. A run whose gap varies needs more: the same flux
through every face, which holds along a single row of columns.

## What is idealized

The sums are those of the grid and the equations those of the kernels, over `ℝ`. The slab ends at
the centers of two sites, so the half site between a port and the first center is outside it.
The force of the fluid on the cells is the one the solve sees, `c u - s` on each face; the force
summed over the cells themselves equals it once the exchange between cells and fluid has
settled, which is what the engine's `flow_coupling_residual` measures. The shallow run takes the
columns of each row in order along the axis and does not state the continuity that makes the
flux through every cross-section the same.

The engine computes the face flux of the shallow solver in `body_flux` and in `velocity` of
`DepthAveragedFlowSystem`, and the conductance of a column with cells in the constructor of
`ShallowFlowReduction`, all in `cpp/core/flow_depth_system.hpp`.

The two sides of the balance are compared in `python/tests/test_flow_coupling.py`, as the
`fluid_force` of a step and the rise in the pressure of the inlet port times the cross-section.
For the shallow solver the test holds them equal to a relative `1e-4`; for the resolved solver it
holds their ratio between 0.6 and 1.4.
-/

@[expose] public section

open Matrix Real

namespace MicroSimulator

/-! ## The sum of the momentum operator over a set of faces -/

namespace PressureGrid

variable {φ : Type*} [Fintype φ] [DecidableEq φ] (faces : PressureGrid φ)

/-- **The exchange** of a set of faces with the faces outside it,
`Σ_{i in S} Σ_{j not in S} w_ij (x_i - x_j)`: what viscosity carries out through the surface of
the set. -/
def exchange (S : Finset φ) (x : φ → ℝ) : ℝ :=
  ∑ i ∈ S, ∑ j ∈ Sᶜ, faces.w i j * (x i - x j)

variable {faces} {e x : φ → ℝ} {S : Finset φ}

omit [DecidableEq φ] in
/-- The differences between the faces of a set cancel in pairs. -/
private theorem sum_inside_eq_zero : ∑ i ∈ S, ∑ j ∈ S, faces.w i j * (x i - x j) = 0 := by
  have swapped : ∑ i ∈ S, ∑ j ∈ S, faces.w i j * (x i - x j) =
      -∑ i ∈ S, ∑ j ∈ S, faces.w i j * (x i - x j) := by
    nth_rewrite 1 [Finset.sum_comm]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ => by rw [faces.w_symm j i]; ring
  linarith

/-- **The outflow of a set of faces is its exchange with the faces outside.** It is the discrete
divergence theorem of the viscous term: only the surface of the set contributes. -/
theorem sum_outflow_eq_exchange : ∑ i ∈ S, faces.outflow x i = faces.exchange S x := by
  have split : ∀ i, faces.outflow x i =
      ∑ j ∈ S, faces.w i j * (x i - x j) + ∑ j ∈ Sᶜ, faces.w i j * (x i - x j) :=
    fun i => (Finset.sum_add_sum_compl S _).symm
  rw [Finset.sum_congr rfl fun i _ => split i, Finset.sum_add_distrib, sum_inside_eq_zero,
    zero_add, exchange]

/-- **A set of faces exchanges nothing** where every face outside it that is joined to one of its
own holds the same value. It is useful for a slab that spans a channel whose profile no longer
changes along the axis at the slab's two ends. -/
theorem exchange_eq_zero (same : ∀ i ∈ S, ∀ j ∉ S, faces.w i j ≠ 0 → x i = x j) :
    faces.exchange S x = 0 := by
  unfold exchange
  refine Finset.sum_eq_zero fun i i_in => Finset.sum_eq_zero fun j j_out => ?_
  by_cases joined : faces.w i j = 0
  · rw [joined, zero_mul]
  · rw [same i i_in j (Finset.mem_compl.mp j_out) joined, sub_self, mul_zero]

/-- The stencil on one face: its outflow and its own coefficient. -/
theorem stencil_mulVec_apply (i : φ) :
    (faces.stencil e *ᵥ x) i = faces.outflow x i + e i * x i := by
  rw [stencil, add_mulVec, Pi.add_apply, laplacian_mulVec, mulVec_diagonal]

/-- **The momentum operator summed over a set of faces** is the set's own coefficients and its
exchange with the faces outside. It is the momentum balance of a control volume for any operator
of the form `L + diag(e)`. -/
theorem sum_stencil_mulVec :
    ∑ i ∈ S, (faces.stencil e *ᵥ x) i = ∑ i ∈ S, e i * x i + faces.exchange S x := by
  rw [← sum_outflow_eq_exchange, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by rw [stencil_mulVec_apply, add_comm]

end PressureGrid

/-! ## The gradient kernel summed along a slab -/

section Gradient

variable {n : ℕ} {R : Type*}

/-- **The faces of a slab** along one row: those between the center of site `a` and the center of
site `b`. -/
def slabFaces (a b : Fin n) : Finset (Fin (n + 1)) :=
  Finset.Ioc a.castSucc b.castSucc

/-- Differences of consecutive values sum to the difference of the ends. -/
private theorem sum_Ioc_sub_pred (Q : ℕ → ℝ) {a b : ℕ} (a_le_b : a ≤ b) :
    ∑ k ∈ Finset.Ioc a b, (Q k - Q (k - 1)) = Q b - Q a := by
  induction b, a_le_b using Nat.le_induction with
  | base => simp
  | succ b a_le_b sum =>
    rw [Finset.sum_Ioc_succ_top a_le_b, sum, Nat.add_sub_cancel]
    ring

/-- **The differences across the faces of a slab telescope** to the difference of the values at
its two cross-sections. -/
theorem sum_slabFaces (q : Fin n → ℝ) {a b : Fin n} (a_le_b : a ≤ b) :
    ∑ j ∈ slabFaces a b, (upperValue q j - lowerValue q j) = q b - q a := by
  set Q : ℕ → ℝ := fun k => if inside : k < n then q ⟨k, inside⟩ else 0 with Q_def
  have read : ∀ j ∈ slabFaces a b,
      upperValue q j - lowerValue q j = Q j.val - Q (j.val - 1) := by
    intro j j_in
    rw [slabFaces, Finset.mem_Ioc, Fin.lt_def, Fin.le_def] at j_in
    simp only [Fin.val_castSucc] at j_in
    have positive : 0 < j.val := by omega
    have inside : j.val < n := by omega
    have below : j.val - 1 < n := by omega
    simp only [upperValue, lowerValue, Q_def, positive, inside, below, ↓reduceDIte]
  have moved : ∑ j ∈ slabFaces a b, (Q j.val - Q (j.val - 1)) =
      ∑ k ∈ Finset.Ioc a.val b.val, (Q k - Q (k - 1)) := by
    rw [slabFaces, ← Fin.val_castSucc a, ← Fin.val_castSucc b, ← Fin.map_valEmbedding_Ioc,
      Finset.sum_map]
    rfl
  rw [Finset.sum_congr rfl read, moved, sum_Ioc_sub_pred Q a_le_b]
  simp only [Q_def, a.isLt, b.isLt, ↓reduceDIte, Fin.eta]

variable {h : ℝ} {fluid : Fin n × R → Prop} [DecidablePred fluid]
  {active : Fin (n + 1) × R → Prop} [DecidablePred active] {p : Fin n × R → ℝ}

/-- **The gradient kernel summed over a slab** is the difference of the pressures at its two
cross-sections, summed over the rows, over the spacing. A solid site counts as zero, as the
kernel reads it. It turns the pressure term of a momentum balance into the pressures the balance
is about. -/
theorem sum_axisGradient_slab {a b : Fin n} (a_le_b : a ≤ b) (T : Finset R)
    (carries : ∀ j ∈ slabFaces a b, ∀ r ∈ T, active (j, r)) :
    ∑ f ∈ slabFaces a b ×ˢ T, axisGradient h fluid active p f =
      (∑ r ∈ T, (maskedPressure fluid p (b, r) - maskedPressure fluid p (a, r))) / h := by
  rw [Finset.sum_product_right, Finset.sum_div]
  refine Finset.sum_congr rfl fun r r_in => ?_
  have row : ∀ j ∈ slabFaces a b, axisGradient h fluid active p (j, r) =
      (upperValue (fun k => maskedPressure fluid p (k, r)) j
        - lowerValue (fun k => maskedPressure fluid p (k, r)) j) / h := by
    intro j j_in
    unfold axisGradient
    simp only [carries j j_in r r_in, ↓reduceIte]
  rw [Finset.sum_congr rfl row, ← Finset.sum_div, sum_slabFaces _ a_le_b]

end Gradient

/-! ## The balance of a slab in the resolved solver -/

/-- **The force of the fluid on the cells of a set of faces**, over the viscosity and the volume
of a site: the cells' drag on the fluid's velocity less their source, `Σ_S (c_i u_i - s_i)`. The
engine reports a force summed over its cells as `fluid_force`, a field of `StepReport` in
`cpp/include/microsimulator/model.hpp`. That the two agree is not proved. -/
def fluidForce {φ : Type*} (c s u : φ → ℝ) (S : Finset φ) : ℝ :=
  ∑ i ∈ S, (c i * u i - s i)

namespace FaceLattice

variable {nx ny nz : ℕ} (faces : FaceLattice nx ny nz)

/-- **The faces of a channel with the drag of cells added.** The kernel is handed the sum of the
two drags. -/
noncomputable def addDrag (c : Lattice nx ny nz → ℝ) (c_nonneg : ∀ i, 0 ≤ c i) :
    FaceLattice nx ny nz where
  component := faces.component
  h := faces.h
  active := faces.active
  present := faces.present
  drag := fun i => faces.drag i + c i
  decidableActive := faces.decidableActive
  decidablePresent := faces.decidablePresent
  h_pos := faces.h_pos
  coefficient_nonneg := fun i active_i => by
    have base := faces.coefficient_nonneg i active_i
    have added := c_nonneg i
    linarith
  present_of_active := faces.present_of_active

variable {faces} {x : Lattice nx ny nz → ℝ}

/-- **The kernel is linear in the drag it is handed.** With the drag of cells added, it returns
what it returns for the channel without them and the cells' drag on the face's velocity. It lets
a balance keep the walls and the cells apart. -/
theorem momentumValue_addDrag (c : Lattice nx ny nz → ℝ) (c_nonneg : ∀ i, 0 ≤ c i)
    {i : Lattice nx ny nz} (active_i : faces.active i) :
    (faces.addDrag c c_nonneg).momentumValue x i = faces.momentumValue x i + c i * x i := by
  have with_cells : (faces.addDrag c c_nonneg).momentumValue x i =
      (faces.drag i + c i) * x i - ∑ d : Lattice.Direction,
        if Lattice.siteCount nx ny nz faces.component d.1 = 1 then 0
        else (faces.neighborValue x i d - x i) / faces.h d.1 ^ 2 := by
    unfold momentumValue
    split_ifs with held
    · rfl
    · exact absurd active_i held
  have without : faces.momentumValue x i =
      faces.drag i * x i - ∑ d : Lattice.Direction,
        if Lattice.siteCount nx ny nz faces.component d.1 = 1 then 0
        else (faces.neighborValue x i d - x i) / faces.h d.1 ^ 2 := by
    unfold momentumValue
    split_ifs
    rfl
  rw [with_cells, without]
  ring

/-- **The momentum kernel summed over a set of faces** is the wall shear of the set, `Σ e_i x_i`,
and its exchange with the faces outside. It is the control-volume balance of the kernel the
engine runs. -/
theorem sum_momentumValue (vanishes : ∀ j, ¬ faces.active j → x j = 0)
    (S : Finset (Lattice nx ny nz)) :
    ∑ i ∈ S, faces.momentumValue x i =
      ∑ i ∈ S, faces.e i * x i + faces.pressureGrid.exchange S x := by
  rw [← PressureGrid.sum_stencil_mulVec]
  exact Finset.sum_congr rfl fun i _ => momentumValue_eq_stencil vanishes i

end FaceLattice

section Slab

variable {n ny nz : ℕ} {faces : FaceLattice (n + 1) ny nz}
  {fluid : Fin n × (Fin ny × Fin nz) → Prop} [DecidablePred fluid]
  {u u₀ c s : Lattice (n + 1) ny nz → ℝ} {p p₀ : Fin n × (Fin ny × Fin nz) → ℝ} {a b : Fin n}
  {T : Finset (Fin ny × Fin nz)}

/-- **The momentum balance of a slab.** For a field that satisfies the momentum equation on the
streamwise faces between two cross-sections, the difference of the pressures at the
cross-sections, summed over the rows and over the spacing, is the force of the fluid on the
cells, the wall shear, and the exchange through the slab's surface. It is the identity every
statement about the pressure a colony raises starts from. -/
theorem slab_balance (a_le_b : a ≤ b) (vanishes : ∀ j, ¬ faces.active j → u j = 0)
    (carries : ∀ j ∈ slabFaces a b, ∀ r ∈ T, faces.active (j, r))
    (momentum : ∀ i ∈ slabFaces a b ×ˢ T,
      faces.momentumValue u i + c i * u i + axisGradient (faces.h 0) fluid faces.active p i
        = s i) :
    (∑ r ∈ T, (maskedPressure fluid p (a, r) - maskedPressure fluid p (b, r))) / faces.h 0 =
      fluidForce c s u (slabFaces a b ×ˢ T)
        + ∑ i ∈ slabFaces a b ×ˢ T, faces.e i * u i
        + faces.pressureGrid.exchange (slabFaces a b ×ˢ T) u := by
  have summed := Finset.sum_congr rfl momentum
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, sum_axisGradient_slab a_le_b T carries,
    FaceLattice.sum_momentumValue vanishes] at summed
  have flipped : (∑ r ∈ T, (maskedPressure fluid p (a, r) - maskedPressure fluid p (b, r)))
      / faces.h 0 =
      -((∑ r ∈ T, (maskedPressure fluid p (b, r) - maskedPressure fluid p (a, r)))
        / faces.h 0) := by
    rw [← neg_div, ← Finset.sum_neg_distrib]
    exact congrArg (· / faces.h 0) (Finset.sum_congr rfl fun r _ => by ring)
  have force : fluidForce c s u (slabFaces a b ×ˢ T) =
      ∑ i ∈ slabFaces a b ×ˢ T, c i * u i - ∑ i ∈ slabFaces a b ×ˢ T, s i :=
    Finset.sum_sub_distrib _ _
  rw [flipped, force]
  linarith

/-- **The rise in pressure across a colony, in the resolved solver.** The pressure difference
across a slab with cells, less that of the same slab without them, is the force of the fluid on
the cells, what the cells add to the wall shear, and what they add to the exchange through the
slab's surface. It says how far the rise in pressure is from the force on the cells. -/
theorem slab_pressure_rise (a_le_b : a ≤ b) (vanishes : ∀ j, ¬ faces.active j → u j = 0)
    (vanishes₀ : ∀ j, ¬ faces.active j → u₀ j = 0)
    (carries : ∀ j ∈ slabFaces a b, ∀ r ∈ T, faces.active (j, r))
    (momentum : ∀ i ∈ slabFaces a b ×ˢ T,
      faces.momentumValue u i + c i * u i + axisGradient (faces.h 0) fluid faces.active p i
        = s i)
    (momentum₀ : ∀ i ∈ slabFaces a b ×ˢ T,
      faces.momentumValue u₀ i + axisGradient (faces.h 0) fluid faces.active p₀ i = 0) :
    (∑ r ∈ T, ((maskedPressure fluid p (a, r) - maskedPressure fluid p (b, r))
        - (maskedPressure fluid p₀ (a, r) - maskedPressure fluid p₀ (b, r)))) / faces.h 0 =
      fluidForce c s u (slabFaces a b ×ˢ T)
        + ∑ i ∈ slabFaces a b ×ˢ T, faces.e i * (u i - u₀ i)
        + (faces.pressureGrid.exchange (slabFaces a b ×ˢ T) u
          - faces.pressureGrid.exchange (slabFaces a b ×ˢ T) u₀) := by
  have with_cells := slab_balance a_le_b vanishes carries momentum
  have momentum₀' : ∀ i ∈ slabFaces a b ×ˢ T,
      faces.momentumValue u₀ i + (fun _ => (0 : ℝ)) i * u₀ i
        + axisGradient (faces.h 0) fluid faces.active p₀ i = (fun _ => (0 : ℝ)) i := by
    intro i i_in
    rw [zero_mul, add_zero]
    exact momentum₀ i i_in
  have without := slab_balance a_le_b vanishes₀ carries momentum₀'
  have no_force : fluidForce (fun _ => (0 : ℝ)) (fun _ => (0 : ℝ)) u₀ (slabFaces a b ×ˢ T) = 0 := by
    simp [fluidForce]
  rw [no_force, zero_add] at without
  rw [Finset.sum_sub_distrib, sub_div, with_cells, without]
  simp only [mul_sub, Finset.sum_sub_distrib]
  ring

/-- **The rise in pressure times the cross-section is the force on the cells** where the cells
leave the summed wall shear of the slab and its exchange through its surface as they are without
them. These are the two hypotheses that make the claim exact. A bed between plates does not meet
the first, by `planePoiseuille_wallShear_le_brinkmanWallShear`. -/
theorem slab_pressure_rise_eq_fluidForce (a_le_b : a ≤ b)
    (vanishes : ∀ j, ¬ faces.active j → u j = 0) (vanishes₀ : ∀ j, ¬ faces.active j → u₀ j = 0)
    (carries : ∀ j ∈ slabFaces a b, ∀ r ∈ T, faces.active (j, r))
    (momentum : ∀ i ∈ slabFaces a b ×ˢ T,
      faces.momentumValue u i + c i * u i + axisGradient (faces.h 0) fluid faces.active p i
        = s i)
    (momentum₀ : ∀ i ∈ slabFaces a b ×ˢ T,
      faces.momentumValue u₀ i + axisGradient (faces.h 0) fluid faces.active p₀ i = 0)
    (same_wall_shear : ∑ i ∈ slabFaces a b ×ˢ T, faces.e i * u i =
      ∑ i ∈ slabFaces a b ×ˢ T, faces.e i * u₀ i)
    (same_exchange : faces.pressureGrid.exchange (slabFaces a b ×ˢ T) u =
      faces.pressureGrid.exchange (slabFaces a b ×ˢ T) u₀) :
    (∑ r ∈ T, ((maskedPressure fluid p (a, r) - maskedPressure fluid p (b, r))
        - (maskedPressure fluid p₀ (a, r) - maskedPressure fluid p₀ (b, r)))) / faces.h 0 =
      fluidForce c s u (slabFaces a b ×ˢ T) := by
  rw [slab_pressure_rise a_le_b vanishes vanishes₀ carries momentum momentum₀, same_exchange,
    sub_self, add_zero]
  simp only [mul_sub, Finset.sum_sub_distrib, same_wall_shear, sub_self, add_zero]

end Slab

/-! ## The exact profile through a bed between two plates -/

section Brinkman

variable {G μ k H : ℝ}

/-- **The shear stress of the Brinkman profile on a plate**, `τ = (G / k) tanh(k H / 2)`. -/
noncomputable def brinkmanWallShear (G k H : ℝ) : ℝ :=
  G / k * (sinh (k * H / 2) / cosh (k * H / 2))

/-- The shear stress on the lower plate is the viscosity times the slope of the profile there. -/
theorem brinkmanWallShear_eq_lower (μ_ne_zero : μ ≠ 0) (k_ne_zero : k ≠ 0) :
    μ * (-(G / (μ * k ^ 2)) * (k * sinh (k * (0 - H / 2)) / cosh (k * H / 2))) =
      brinkmanWallShear G k H := by
  have at_plate : k * (0 - H / 2) = -(k * H / 2) := by ring
  have cosh_ne := (cosh_pos (k * H / 2)).ne'
  unfold brinkmanWallShear
  rw [at_plate, sinh_neg]
  field_simp

/-- The shear stress on the upper plate is the viscosity times the slope of the profile there,
reversed. -/
theorem brinkmanWallShear_eq_upper (μ_ne_zero : μ ≠ 0) (k_ne_zero : k ≠ 0) :
    -(μ * (-(G / (μ * k ^ 2)) * (k * sinh (k * (H - H / 2)) / cosh (k * H / 2)))) =
      brinkmanWallShear G k H := by
  have at_plate : k * (H - H / 2) = k * H / 2 := by ring
  have cosh_ne := (cosh_pos (k * H / 2)).ne'
  unfold brinkmanWallShear
  rw [at_plate]
  field_simp

/-- **The momentum balance of a bed between two plates**, per unit area of plate: the pressure
gradient times the gap is the drag of the bed, `μ k² ∫ u`, and the shear on the two plates. It is
the continuum form of `slab_balance` for the profile `BrinkmanChannel` gives exactly. -/
theorem brinkmanChannel_balance (μ_ne_zero : μ ≠ 0) (k_ne_zero : k ≠ 0) :
    G * H = μ * k ^ 2 * (∫ y in (0 : ℝ)..H, brinkmanChannel G μ k H y)
      + 2 * brinkmanWallShear G k H := by
  have cosh_ne := (cosh_pos (k * H / 2)).ne'
  rw [integral_brinkmanChannel k_ne_zero]
  unfold brinkmanWallShear
  field_simp
  ring

/-- The empty gap carries the flux `Q` under the pressure gradient `12 μ Q / H³`. -/
theorem integral_planePoiseuille_of_flux {Q : ℝ} (μ_ne_zero : μ ≠ 0) (H_ne_zero : H ≠ 0) :
    ∫ y in (0 : ℝ)..H, planePoiseuille (12 * μ * Q / H ^ 3) μ H y = Q := by
  rw [integral_planePoiseuille]
  field_simp

/-- **A bed shears the plates harder than the empty gap of the same flux**:
`6 μ Q / H² ≤ (G / k) tanh(k H / 2)` for the flux `Q` of the Brinkman profile. It is why the rise
in pressure across a bed in the resolved solver is not the drag of the bed alone. -/
theorem planePoiseuille_wallShear_le_brinkmanWallShear (G_nonneg : 0 ≤ G) (μ_pos : 0 < μ)
    (k_pos : 0 < k) (H_pos : 0 < H) :
    6 * μ * (∫ y in (0 : ℝ)..H, brinkmanChannel G μ k H y) / H ^ 2 ≤
      brinkmanWallShear G k H := by
  rw [integral_brinkmanChannel k_pos.ne']
  unfold brinkmanWallShear
  set a := k * H / 2 with a_def
  have a_pos : 0 < a := by positivity
  have H_eq : H = 2 * a / k := by
    rw [a_def]
    field_simp
  have cosh_pos' := cosh_pos a
  have key := three_mul_cosh_le a_pos.le
  have ratio : 3 * a ≤ (3 + a ^ 2) * (sinh a / cosh a) := by
    have moved : (3 + a ^ 2) * (sinh a / cosh a) = (3 + a ^ 2) * sinh a / cosh a := by ring
    rw [moved, le_div_iff₀ cosh_pos']
    linarith
  have flux_eq : 6 * μ * (G / (μ * k ^ 2) * (H - 2 * sinh a / (k * cosh a))) / H ^ 2 =
      G / k * (3 * (a - sinh a / cosh a) / a ^ 2) := by
    rw [H_eq]
    field_simp
    ring
  rw [flux_eq]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [div_le_iff₀ (by positivity)]
  linarith

/-- **The rise in the pressure gradient across a bed, times the gap**, over the empty gap of the
same flux `Q`: the drag of the bed and twice what the bed adds to the shear on a plate. It is
the continuum form of `slab_pressure_rise`. -/
theorem brinkmanChannel_rise (μ_ne_zero : μ ≠ 0) (k_ne_zero : k ≠ 0) (H_ne_zero : H ≠ 0) :
    (G - 12 * μ * (∫ y in (0 : ℝ)..H, brinkmanChannel G μ k H y) / H ^ 3) * H =
      μ * k ^ 2 * (∫ y in (0 : ℝ)..H, brinkmanChannel G μ k H y)
        + 2 * (brinkmanWallShear G k H
          - 6 * μ * (∫ y in (0 : ℝ)..H, brinkmanChannel G μ k H y) / H ^ 2) := by
  have balance := brinkmanChannel_balance (G := G) (H := H) μ_ne_zero k_ne_zero
  have empty : 12 * μ * (∫ y in (0 : ℝ)..H, brinkmanChannel G μ k H y) / H ^ 3 * H =
      2 * (6 * μ * (∫ y in (0 : ℝ)..H, brinkmanChannel G μ k H y) / H ^ 2) := by
    field_simp
    ring
  linarith

/-- **The rise in pressure across a bed is at least its drag.** Between two plates, the rise in
the pressure gradient over the empty gap of the same flux, times the gap, is no less than the
drag of the bed per unit area of plate. The engine's claim that the two are equal holds in the
resolved model only up to the added wall shear. -/
theorem brinkmanChannel_drag_le_rise (G_nonneg : 0 ≤ G) (μ_pos : 0 < μ) (k_pos : 0 < k)
    (H_pos : 0 < H) :
    μ * k ^ 2 * (∫ y in (0 : ℝ)..H, brinkmanChannel G μ k H y) ≤
      (G - 12 * μ * (∫ y in (0 : ℝ)..H, brinkmanChannel G μ k H y) / H ^ 3) * H := by
  rw [brinkmanChannel_rise μ_pos.ne' k_pos.ne' H_pos.ne']
  have harder := planePoiseuille_wallShear_le_brinkmanWallShear G_nonneg μ_pos k_pos H_pos
  linarith

end Brinkman

/-! ## The balance of a run of columns in the shallow solver -/

section Shallow

/-- **The flux through the face between two columns** of the shallow solver: the harmonic mean
of their conductances times the fall of the pressure over the spacing, and the same mean times
the mean of the forces of their cells. The engine computes the first part in `velocity` of
`DepthAveragedFlowSystem` and the second in `body_flux`, in `cpp/core/flow_depth_system.hpp`,
with `harmonic_mean` of `cpp/core/flow_grid.hpp`. -/
noncomputable def shallowFaceFlux (h cl cu pl pu fl fu : ℝ) : ℝ :=
  -harmonicMean cl cu * (pu - pl) / h + harmonicMean cl cu * (fl / 2 + fu / 2)

/-- **The conductance of a column with cells**, `c₀ / (1 + H² d / 12)` for the conductance `c₀`
of the empty column, the gap `H` and the depth-averaged drag `d`. The engine computes it in the
constructor of `ShallowFlowReduction`, as `conductance_`, in
`cpp/core/flow_depth_system.hpp`. -/
noncomputable def shallowConductance (c₀ H d : ℝ) : ℝ :=
  c₀ / (1 + H ^ 2 * d / 12)

variable {h cl cu pl pu fl fu c₀ H d : ℝ}

/-- **The fall of the pressure across a face**, from its flux: the flux times the mean of the
resistances of the two columns, less the mean of the forces of their cells, times the spacing.
Half of each column lies between the two centers, and the two halves resist in series. -/
theorem sub_eq_of_shallowFaceFlux (h_ne_zero : h ≠ 0) (cl_pos : 0 < cl) (cu_pos : 0 < cu) :
    pl - pu = h * (shallowFaceFlux h cl cu pl pu fl fu * ((1 / cl + 1 / cu) / 2)
      - (fl + fu) / 2) := by
  have sum_pos : 0 < cl + cu := by linarith
  unfold shallowFaceFlux harmonicMean
  simp only [sum_pos, ↓reduceIte]
  field_simp
  ring

/-- **The resistance of a column with cells** is that of its floor and roof and that of its
cells, added: `1 / c = 1 / c₀ + H² d / (12 c₀)`. -/
theorem one_div_shallowConductance (c₀_ne_zero : c₀ ≠ 0) (d_nonneg : 0 ≤ d) :
    1 / shallowConductance c₀ H d = 1 / c₀ + H ^ 2 * d / (12 * c₀) := by
  have resistance_pos : 0 < 1 + H ^ 2 * d / 12 := by positivity
  unfold shallowConductance
  field_simp

/-- The conductance of a column with cells is positive. -/
theorem shallowConductance_pos (c₀_pos : 0 < c₀) (d_nonneg : 0 ≤ d) :
    0 < shallowConductance c₀ H d := by
  unfold shallowConductance
  positivity

variable {R : Type*} [Fintype R] {c p p₀ f d' : ℕ → R → ℝ} {a b : ℕ}

/-- **The flux through the face above column `i` of row `r`**, in a run of columns along the
axis. -/
noncomputable def shallowRunFlux (h : ℝ) (c p f : ℕ → R → ℝ) (i : ℕ) (r : R) : ℝ :=
  shallowFaceFlux h (c i r) (c (i + 1) r) (p i r) (p (i + 1) r) (f i r) (f (i + 1) r)

/-- **The momentum balance of a run of columns.** The fall of the pressure from the columns of
cross-section `a` to those of cross-section `b`, summed over the rows, is the spacing times the
sum over the faces between of the flux times the mean resistance of its two columns, less the
mean force of their cells. It is `slab_balance` for the shallow solver. -/
theorem sum_shallow_drop (h_ne_zero : h ≠ 0) (a_le_b : a ≤ b)
    (conducts : ∀ i ∈ Finset.Icc a b, ∀ r, 0 < c i r) :
    ∑ r, (p a r - p b r) =
      h * ∑ i ∈ Finset.Ico a b, ∑ r,
        (shallowRunFlux h c p f i r * ((1 / c i r + 1 / c (i + 1) r) / 2)
          - (f i r + f (i + 1) r) / 2) := by
  have telescoped : ∀ r, p a r - p b r = ∑ i ∈ Finset.Ico a b, (p i r - p (i + 1) r) := by
    intro r
    induction b, a_le_b using Nat.le_induction with
    | base => simp
    | succ b a_le_b sum =>
      have shorter := sum fun i i_in r =>
        conducts i (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp i_in).1,
          (Finset.mem_Icc.mp i_in).2.trans b.le_succ⟩) r
      rw [Finset.sum_Ico_succ_top a_le_b, ← shorter]
      ring
  rw [Finset.sum_congr rfl fun r _ => telescoped r, Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i i_in => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  have bounds := Finset.mem_Ico.mp i_in
  exact sub_eq_of_shallowFaceFlux h_ne_zero
    (conducts i (Finset.mem_Icc.mpr ⟨bounds.1, bounds.2.le⟩) r)
    (conducts (i + 1) (Finset.mem_Icc.mpr ⟨bounds.1.trans i.le_succ, bounds.2⟩) r)

/-- **The rise in pressure across a colony, in the shallow solver.** Over a run of columns of one
gap, with cells of drag `d` and force `f`, against the empty run that carries the same flux
through every cross-section: the rise in the fall of the pressure, summed over the rows, is the
spacing times the sum over the faces of the flux times the mean added resistance of its two
columns, less the mean force of their cells. The floor and the roof resist the two flows alike,
however the cells spread the flux across the channel, so the rise is what the cells' drag and
force give on the faces of the run, with the two end columns at half weight. That this sum is the
force the engine reports over its cells is not proved. -/
theorem shallow_pressure_rise (h_ne_zero : h ≠ 0) (c₀_pos : 0 < c₀) (a_le_b : a ≤ b)
    (d_nonneg : ∀ i r, 0 ≤ d' i r)
    (same_flux : ∀ i ∈ Finset.Ico a b,
      ∑ r, shallowRunFlux h (fun i r => shallowConductance c₀ H (d' i r)) p f i r =
        ∑ r, shallowRunFlux h (fun _ _ => c₀) p₀ (fun _ _ => 0) i r) :
    ∑ r, ((p a r - p b r) - (p₀ a r - p₀ b r)) =
      h * ∑ i ∈ Finset.Ico a b, ∑ r,
        (shallowRunFlux h (fun i r => shallowConductance c₀ H (d' i r)) p f i r
            * (H ^ 2 / (12 * c₀) * ((d' i r + d' (i + 1) r) / 2))
          - (f i r + f (i + 1) r) / 2) := by
  have with_cells := sum_shallow_drop (p := p) (f := f) h_ne_zero a_le_b
    (c := fun i r => shallowConductance c₀ H (d' i r))
    fun i _ r => shallowConductance_pos c₀_pos (d_nonneg i r)
  have without := sum_shallow_drop (p := p₀) (f := fun _ _ => 0) h_ne_zero a_le_b
    (c := fun _ _ => c₀) fun _ _ _ => c₀_pos
  rw [Finset.sum_sub_distrib, with_cells, without, ← mul_sub, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i i_in => ?_
  have empty_face : ∑ r, (shallowRunFlux h (fun _ _ => c₀) p₀ (fun _ _ => 0) i r
      * ((1 / c₀ + 1 / c₀) / 2) - ((0 : ℝ) + 0) / 2) =
      (∑ r, shallowRunFlux h (fun i r => shallowConductance c₀ H (d' i r)) p f i r) * (1 / c₀) := by
    rw [same_flux i i_in, Finset.sum_mul]
    exact Finset.sum_congr rfl fun r _ => by ring
  rw [empty_face, Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [one_div_shallowConductance c₀_pos.ne' (d_nonneg i r),
    one_div_shallowConductance c₀_pos.ne' (d_nonneg (i + 1) r)]
  ring

end Shallow

end MicroSimulator
