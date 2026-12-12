import MicroSimulator.Coupling.Scheme.VolumeFraction

/-!
# Use of the volume fraction

Each statement about the deposited volume fraction, its cap, and the crowding it gives.
-/

open MicroSimulator Numerics

example (rod : Rod) : rod.B * volumePerBiomass rod.l rod.r = rod.capsuleVolume :=
  rod.B_mul_volumePerBiomass

example {κ ι : Type*} [Fintype κ] {w : κ → ι → ℝ} {rod : κ → Rod} {V : ℝ} (i : ι) :
    volumeFraction w rod V i = spread w (fun k => (rod k).capsuleVolume) i / V :=
  volumeFraction_eq_spread i

example {κ ι : Type*} [Fintype κ] {w : κ → ι → ℝ} {rod : κ → Rod} {V : ℝ}
    (w_nonneg : ∀ k i, 0 ≤ w k i) (V_pos : 0 < V) (i : ι) : 0 ≤ volumeFraction w rod V i :=
  volumeFraction_nonneg w_nonneg V_pos i

example {κ ι : Type*} [Fintype κ] {w : κ → ι → ℝ} {rod : κ → Rod} {V : ℝ}
    (w_nonneg : ∀ k i, 0 ≤ w k i) (V_pos : 0 < V) (k : κ) (i : ι) :
    w k i * (rod k).capsuleVolume / V ≤ volumeFraction w rod V i :=
  mul_capsuleVolume_div_le_volumeFraction w_nonneg V_pos k i

example {κ ι : Type*} [Fintype κ] [Fintype ι] {w : κ → ι → ℝ} {rod : κ → Rod} {V : ℝ}
    (V_ne_zero : V ≠ 0) (normalized : ∀ k, ∑ i, w k i = 1) :
    ∑ i, V * volumeFraction w rod V i = ∑ k, (rod k).capsuleVolume :=
  sum_volume_mul_volumeFraction_of_normalized V_ne_zero normalized

example {κ ι : Type*} [Fintype κ] [Fintype ι] {w : κ → ι → ℝ} {rod : κ → Rod} {V : ℝ}
    (V_ne_zero : V ≠ 0) (placed : Finset κ) (normalized : ∀ k ∈ placed, ∑ i, w k i = 1)
    (outside : ∀ k ∉ placed, ∀ i, w k i = 0) :
    ∑ i, V * volumeFraction w rod V i = ∑ k ∈ placed, (rod k).capsuleVolume :=
  sum_volume_mul_volumeFraction_of_placed V_ne_zero placed normalized outside

example {cap ϕ : ℝ} : cappedFraction cap ϕ ≤ cap :=
  cappedFraction_le_cap

example {cap ϕ : ℝ} (ϕ_nonneg : 0 ≤ ϕ) (cap_nonneg : 0 ≤ cap) : 0 ≤ cappedFraction cap ϕ :=
  cappedFraction_nonneg ϕ_nonneg cap_nonneg

example {cap ϕ : ℝ} (below : ϕ ≤ cap) : cappedFraction cap ϕ = ϕ :=
  cappedFraction_of_le below

example (cap : ℝ) : Monotone (cappedFraction cap) :=
  cappedFraction_mono cap

example {cap ϕ : ℝ} : 1 - cap ≤ 1 - cappedFraction cap ϕ :=
  one_sub_cap_le

example {cap ϕ : ℝ} (cap_lt_one : cap < 1) : 0 < 1 - cappedFraction cap ϕ :=
  one_sub_cappedFraction_pos cap_lt_one

example {k ϕ ψ : ℝ} (k_nonneg : 0 ≤ k) (ϕ_nonneg : 0 ≤ ϕ) (ϕ_le_ψ : ϕ ≤ ψ) (ψ_lt_one : ψ < 1) :
    crowding k ϕ ≤ crowding k ψ :=
  crowding_mono k_nonneg ϕ_nonneg ϕ_le_ψ ψ_lt_one

example : crowding 10 (9 / 10) = 9000 :=
  crowding_default

example {k cap ϕ : ℝ} (k_nonneg : 0 ≤ k) (ϕ_nonneg : 0 ≤ ϕ) (cap_nonneg : 0 ≤ cap)
    (cap_lt_one : cap < 1) : cellCrowding k cap ϕ ≤ crowding k cap :=
  cellCrowding_le k_nonneg ϕ_nonneg cap_nonneg cap_lt_one

example {k cap ϕ : ℝ} (k_nonneg : 0 ≤ k) (ϕ_nonneg : 0 ≤ ϕ) (cap_nonneg : 0 ≤ cap)
    (cap_lt_one : cap < 1) : 1 + cellCrowding k cap ϕ ≤ 1 + crowding k cap :=
  one_add_cellCrowding_le k_nonneg ϕ_nonneg cap_nonneg cap_lt_one

example {k cap ϕ ψ : ℝ} (k_nonneg : 0 ≤ k) (ϕ_nonneg : 0 ≤ ϕ) (ϕ_le_ψ : ϕ ≤ ψ)
    (cap_nonneg : 0 ≤ cap) (cap_lt_one : cap < 1) :
    cellCrowding k cap ϕ ≤ cellCrowding k cap ψ :=
  cellCrowding_mono k_nonneg ϕ_nonneg ϕ_le_ψ cap_nonneg cap_lt_one

example {ζ μ l r k cap ϕ : ℝ} (μ_nonneg : 0 ≤ μ) (l_nonneg : 0 ≤ l) (r_nonneg : 0 ≤ r)
    (k_nonneg : 0 ≤ k) (ϕ_nonneg : 0 ≤ ϕ) (cap_nonneg : 0 ≤ cap) (cap_lt_one : cap < 1) :
    crowdedAlong ζ μ l r (cellCrowding k cap ϕ) ≤ crowdedAlong ζ μ l r (crowding k cap) :=
  crowdedAlong_cellCrowding_le μ_nonneg l_nonneg r_nonneg k_nonneg ϕ_nonneg cap_nonneg cap_lt_one

example {ζ μ l r k cap ϕ : ℝ} (μ_nonneg : 0 ≤ μ) (l_nonneg : 0 ≤ l) (r_nonneg : 0 ≤ r)
    (k_nonneg : 0 ≤ k) (ϕ_nonneg : 0 ≤ ϕ) (cap_nonneg : 0 ≤ cap) (cap_lt_one : cap < 1) :
    crowdedAcross ζ μ l r (cellCrowding k cap ϕ) ≤ crowdedAcross ζ μ l r (crowding k cap) :=
  crowdedAcross_cellCrowding_le μ_nonneg l_nonneg r_nonneg k_nonneg ϕ_nonneg cap_nonneg cap_lt_one

example {ζ μ l r k cap ϕ : ℝ} (μ_nonneg : 0 ≤ μ) (l_nonneg : 0 ≤ l) (r_nonneg : 0 ≤ r)
    (k_nonneg : 0 ≤ k) (ϕ_nonneg : 0 ≤ ϕ) (cap_nonneg : 0 ≤ cap) (cap_lt_one : cap < 1) :
    ζ ≤ crowdedAlong ζ μ l r (cellCrowding k cap ϕ) :=
  le_crowdedAlong_cellCrowding μ_nonneg l_nonneg r_nonneg k_nonneg ϕ_nonneg cap_nonneg cap_lt_one

example {origin spacing x : ℝ} {n : ℕ} (n_pos : 0 < n) : nearestIndex origin spacing n x < n :=
  nearestIndex_lt n_pos

example {origin spacing x : ℝ} {n j : ℕ} (spacing_pos : 0 < spacing) (j_lt_n : j < n)
    (near : |x - (origin + j * spacing)| < spacing / 2) : nearestIndex origin spacing n x = j :=
  nearestIndex_of_abs_sub_lt spacing_pos j_lt_n near

example {κ ι : Type*} {cap : ℝ} {fraction : ι → ℝ} (fraction_nonneg : ∀ i, 0 ≤ fraction i)
    (cap_nonneg : 0 ≤ cap) (site : κ → ι) (cell : κ) :
    readFraction cap fraction site cell ∈ Set.Icc 0 cap :=
  readFraction_mem fraction_nonneg cap_nonneg site cell

example {κ ι : Type*} [Fintype ι] {w : κ → ι → ℝ} {field : ι → ℝ} {least greatest : ℝ}
    (w_nonneg : ∀ k i, 0 ≤ w k i) (normalized : ∀ k, ∑ i, w k i = 1)
    (field_mem : ∀ i, field i ∈ Set.Icc least greatest) (cell : κ) :
    read w field cell ∈ Set.Icc least greatest :=
  read_mem_Icc w_nonneg normalized field_mem cell
