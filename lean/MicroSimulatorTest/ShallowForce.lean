import MicroSimulator.Coupling.Scheme.ShallowForce

/-!
# The force of cells on the shallow solver

The column's flux under a force, the forced pressure system, a run of columns, and the force the
cells return, used from outside the library.
-/

open MicroSimulator Numerics Real

/-- The column's conductance is that of the shallow closure, in units of the pressure scale. -/
example {μ H Hmax d : ℝ} (μ_ne_zero : μ ≠ 0) (Hmax_ne_zero : Hmax ≠ 0) :
    columnConductance H Hmax d = H * shallowMobility μ H d * pressureScale μ Hmax :=
  columnConductance_eq μ_ne_zero Hmax_ne_zero

/-- The column's flux under a force is `-H m (∇p - μ s)`. -/
example {μ H Hmax d s : ℝ} (gradP : ℝ) (μ_ne_zero : μ ≠ 0) (Hmax_ne_zero : Hmax ≠ 0) :
    columnConductance H Hmax d * (columnForce Hmax s - gradP / pressureScale μ Hmax) =
      -(H * shallowMobility μ H d) * (gradP - μ * s) :=
  columnConductance_mul_columnForce_sub gradP μ_ne_zero Hmax_ne_zero

/-- Drag only lowers a column's conductance. -/
example {H Hmax d : ℝ} (H_nonneg : 0 ≤ H) (d_nonneg : 0 ≤ d) :
    columnConductance H Hmax d ≤ columnConductance H Hmax 0 :=
  columnConductance_le H_nonneg d_nonneg

/-- A force along the channel acts as a fall of pressure in the balance of momentum. -/
example {G f μ k H y : ℝ} (μ_ne_zero : μ ≠ 0) (k_ne_zero : k ≠ 0) :
    μ * (-((G + f) / μ) * (cosh (k * (y - H / 2)) / cosh (k * H / 2))
      - k ^ 2 * brinkmanChannel (G + f) μ k H y) + f = -G :=
  momentum_brinkmanChannel_add_force μ_ne_zero k_ne_zero

/-- The flux under a pressure and a force is the sum of the two fluxes. -/
example {G f μ k H : ℝ} (k_ne_zero : k ≠ 0) :
    ∫ y in (0 : ℝ)..H, brinkmanChannel (G + f) μ k H y =
      (∫ y in (0 : ℝ)..H, brinkmanChannel G μ k H y)
        + ∫ y in (0 : ℝ)..H, brinkmanChannel f μ k H y :=
  integral_brinkmanChannel_add_force k_ne_zero

/-- The closure errs toward the drive. -/
example {G f μ k H : ℝ} (μ_pos : 0 < μ) (k_pos : 0 < k) (H_pos : 0 < H) :
    0 ≤ (H * shallowMobility μ H (k ^ 2) * (G + f)
      - ∫ y in (0 : ℝ)..H, brinkmanChannel (G + f) μ k H y) * (G + f) :=
  shallow_sub_integral_brinkmanChannel_mul_nonneg μ_pos k_pos H_pos

/-- The solver's flux under a force is within a fifth-order term of the exact one. -/
example {G f μ k H : ℝ} (μ_pos : 0 < μ) (k_pos : 0 < k) (H_pos : 0 < H) :
    |H * shallowMobility μ H (k ^ 2) * (G + f)
        - ∫ y in (0 : ℝ)..H, brinkmanChannel (G + f) μ k H y| ≤
      2 * |G + f| / (μ * k ^ 3) *
        ((k * H / 2) ^ 5 * (1 + 2 * (k * H / 2) ^ 2) / (15 * (3 + (k * H / 2) ^ 2))) :=
  abs_shallow_sub_integral_brinkmanChannel_le μ_pos k_pos H_pos

/-- A face is two half columns in series, meeting at one pressure. -/
example {a b forceA forceB pA pB Δ : ℝ} (a_pos : 0 < a) (b_pos : 0 < b) (Δ_pos : 0 < Δ) :
    ∃ onFace, upperPortFlux a forceA onFace pA Δ = faceFlux a b forceA forceB pA pB Δ ∧
      lowerPortFlux b forceB onFace pB Δ = faceFlux a b forceA forceB pA pB Δ :=
  exists_faceFlux_eq_portFlux a_pos b_pos Δ_pos

section System

variable {ι : Type*} [Fintype ι] (system : ForcedPressureGrid ι) {p q : ι → ℝ}

/-- The force leaves the operator as it is. -/
example (i : ι) : system.unforced.apply p i = system.apply p i :=
  system.apply_unforced i

/-- The force enters the right-hand side alone, as the divergence of the flux it drives. -/
example (i : ι) : system.rhs i = system.unforced.rhs i - system.forcedOutflow i :=
  system.rhs_eq_unforced_sub i

/-- A solved pressure conserves volume at every column. -/
example : system.IsSolution p ↔ ∀ i, system.net p i = 0 :=
  system.isSolution_iff_net_eq_zero

/-- What leaves through the open faces sums to zero. -/
example (solves : system.IsSolution p) : ∑ i, system.portFlux p i = 0 :=
  system.sum_portFlux solves

/-- The divergence of the forced flux sums to what the force drives out of the grid. -/
example : ∑ i, system.forcedOutflow i = ∑ i, system.e i :=
  system.sum_forcedOutflow

/-- The operator is symmetric. -/
example : ∑ i, q i * system.apply p i = ∑ i, p i * system.apply q i :=
  system.sum_mul_apply_comm

/-- The operator is positive. -/
example : 0 ≤ ∑ i, p i * system.apply p i :=
  system.sum_mul_apply_nonneg

/-- The operator is definite on a connected grid with a held pressure. -/
example (connected : system.grid.IsConnected) (held : system.IsHeld)
    (no_energy : ∑ i, p i * system.apply p i = 0) (i : ι) : p i = 0 :=
  system.eq_zero_of_energy_eq_zero connected held no_energy i

/-- The forced system has exactly one solution. -/
example (connected : system.grid.IsConnected) (held : system.IsHeld) :
    ∃! p, system.IsSolution p :=
  system.existsUnique_isSolution connected held

/-- The force and the ports are solved apart and added. -/
example (ports : system.unforced.IsSolution p) (force : system.atRest.IsSolution q) :
    system.IsSolution (p + q) :=
  system.isSolution_add ports force

end System

section Run

variable {c force p : ℕ → ℝ} {pLower pUpper Δ : ℝ} {n k : ℕ}

/-- A run of columns is resistors in series, and the forces add to the pressure difference. -/
example (c_pos : ∀ i ≤ n, 0 < c i) (Δ_pos : 0 < Δ)
    (balances : ∀ i ≤ n, runFlux c force p pLower pUpper Δ n i =
      runFlux c force p pLower pUpper Δ n (i + 1))
    (k_le : k ≤ n + 1) :
    runFlux c force p pLower pUpper Δ n k * (Δ * ∑ i ∈ Finset.range (n + 1), 1 / c i) =
      pLower - pUpper + Δ * ∑ i ∈ Finset.range (n + 1), force i :=
  runFlux_mul_resistance c_pos Δ_pos balances k_le

/-- With the ports at one pressure, a force along the run drives a flux along it. -/
example (c_pos : ∀ i ≤ n, 0 < c i) (Δ_pos : 0 < Δ)
    (balances : ∀ i ≤ n, runFlux c force p pLower pLower Δ n i =
      runFlux c force p pLower pLower Δ n (i + 1))
    (k_le : k ≤ n + 1) (pushes : 0 < ∑ i ∈ Finset.range (n + 1), force i) :
    0 < runFlux c force p pLower pLower Δ n k :=
  runFlux_pos c_pos Δ_pos balances k_le pushes

/-- A force against the run drives a flux against it. -/
example (c_pos : ∀ i ≤ n, 0 < c i) (Δ_pos : 0 < Δ)
    (balances : ∀ i ≤ n, runFlux c force p pLower pLower Δ n i =
      runFlux c force p pLower pLower Δ n (i + 1))
    (k_le : k ≤ n + 1) (pushes_back : ∑ i ∈ Finset.range (n + 1), force i < 0) :
    runFlux c force p pLower pLower Δ n k < 0 :=
  runFlux_neg c_pos Δ_pos balances k_le pushes_back

/-- With the ports at one pressure and no force in total, the run carries nothing. -/
example (c_pos : ∀ i ≤ n, 0 < c i) (Δ_pos : 0 < Δ)
    (balances : ∀ i ≤ n, runFlux c force p pLower pLower Δ n i =
      runFlux c force p pLower pLower Δ n (i + 1))
    (k_le : k ≤ n + 1) (no_push : ∑ i ∈ Finset.range (n + 1), force i = 0) :
    runFlux c force p pLower pLower Δ n k = 0 :=
  runFlux_eq_zero c_pos Δ_pos balances k_le no_push

end Run

/-- The columns carry the force the cells deposit. -/
example {κ σ ι : Type*} [Fintype κ] [Fintype σ] [Fintype ι] [DecidableEq ι] {column : σ → ι}
    {W : κ → σ → ℝ} {a : κ → ℝ} {μ Hmax Δz area : ℝ}
    (normalized : ∀ k, ∑ x, W k x = 1) (μ_ne_zero : μ ≠ 0) (Hmax_ne_zero : Hmax ≠ 0)
    (Δz_ne_zero : Δz ≠ 0) (area_ne_zero : area ≠ 0) :
    ∑ i, pressureScale μ Hmax
        * columnForce Hmax (columnMean column (fun x => spread W a x / (μ * (area * Δz))) i)
        * ((Finset.univ.filter fun x => column x = i).card * Δz) * area = ∑ k, a k :=
  sum_columnForce_mul_volume normalized μ_ne_zero Hmax_ne_zero Δz_ne_zero area_ne_zero
