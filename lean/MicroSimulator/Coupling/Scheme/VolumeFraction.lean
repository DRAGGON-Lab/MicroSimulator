module

public import MicroSimulator.Mechanics.Scheme.Drag.Drag /- crowdedAlong, crowdedAcross, bedDrag -/
public import MicroSimulator.Coupling.Scheme.Exchange /- read, spread -/
public import Mathlib.Algebra.Order.Round /- round -/

/-!
# The volume fraction of cells

Crowding raises the fluid's drag on a cell by a factor that depends on the *volume fraction*
`ϕ` of cells around it. This module states how the engine finds that fraction from the cells,
how it caps it, and what the cap does for the drag.

## The deposit

A deposit spreads each cell's biomass `B = πr²(l + 2r)` over the sites of the grid with the
cell's weights `w_ki`, and with it any value `a_k` the cell carries per unit of biomass. A site
of volume `V` ends with

  `(Σ_k a_k B_k w_ki) / V`.

For the volume fraction the value a cell carries is the volume it fills per unit of its biomass,

  `(l + 4r/3) / (l + 2r)`,

and `B` times this is the capsule volume `πr²l + (4/3)πr³`. So the fraction at a site is the
capsule volumes spread with the weights, over the site's volume:

  `ϕ_i = (Σ_k w_ki V_k) / V`.

The weights of a cell inside the grid sum to one: the engine clips the cell's tent at the edge
of the grid and at walls and divides what is left by its sum, so a cell at the edge deposits all
of its volume on the sites it still reaches. A cell whose center lies outside the grid has no
weights and deposits nothing. The volumes of the sites times their fractions therefore sum to
the capsule volumes of the cells inside the grid, `sum_volume_mul_volumeFraction_of_placed`.

Nothing keeps `ϕ_i` below one. Each cell adds `w_ki V_k / V` to it whatever the others add,
`mul_capsuleVolume_div_le_volumeFraction`, so cells that overlap, or weights that a wall has
gathered on few sites, raise it, and no bound on it is proved.

## The cap and the crowding

A cell takes the fraction at the site nearest its center, along each axis the index

  `clamp(round((x - origin) / spacing), 0, n - 1)`,

and caps it at `cap`, the model's `max_volume_fraction`, which lies strictly between zero and
one. It does not average the fraction under its weights; the deposit has averaged it already,
over the radius of the tent. The *crowding* of the cell is then

  `k ϕ / ((1 - ϕ)(1 - ϕ)(1 - ϕ))`

at the capped `ϕ`, with `k` the model's `hindrance`. This is the number that `Drag` takes as
given: the kernel adds `6πμ R_eq` times it to the cell's open drag, raised along and across the
axis.

The crowding rises with `ϕ` on `[0, 1)` and has no bound as `ϕ` nears one. The cap is what
bounds it: the capped fraction lies in `[0, cap]`, the fluid's share `1 - ϕ` is at least
`1 - cap > 0`, and the crowding is at most its value at the cap, `cellCrowding_le`. The drag the
contact step uses is then at most the crowded drag at the cap, `crowdedAlong_cellCrowding_le`
and `crowdedAcross_cellCrowding_le`. With the defaults `k = 10` and `cap = 0.9` the bound on the
crowding is `9000`.

The module states the arithmetic over `ℝ`. It does not state the tent weights, which
`Deposition` holds, nor the choice of the fluid region a cell beside a wall deposits in. The
fraction enters nothing but the crowding: the flow's continuity equation and the transport of
solutes do not use it.

The engine computes the volume per unit of biomass, the nearest site, the cap, and the crowding
in `sample_surroundings`, in `cpp/core/model.cpp`.

The engine computes the deposit in `cell_weights` and `deposit_biomass_cpu`, in
`cpp/cpu/cpu_deposition.cpp`, and in `deposit_sites`, in `cpp/cuda/cuda_cell_kernels.cu` and
`cpp/metal/kernels/deposition.metal`.
-/

@[expose] public section

namespace MicroSimulator

open Numerics

/-! ## The deposit -/

/-- **The volume a rod fills per unit of its biomass**, `(l + 4r/3) / (l + 2r)`. The engine
computes it in `sample_surroundings`, in `cpp/core/model.cpp`. -/
noncomputable def volumePerBiomass (l r : ℝ) : ℝ :=
  (l + 4 * r / 3) / (l + 2 * r)

/-- **A rod's biomass times its volume per unit of biomass is its capsule volume.** This is why
a deposit weighed by biomass yields a volume. -/
theorem Rod.B_mul_volumePerBiomass (rod : Rod) :
    rod.B * volumePerBiomass rod.l rod.r = rod.capsuleVolume := by
  have full_pos : 0 < rod.l + 2 * rod.r := rod.L_pos
  unfold Rod.B Rod.capsuleVolume volumePerBiomass
  rw [mul_div_assoc', div_eq_iff full_pos.ne']
  ring

/-- A rod's capsule volume is positive. -/
theorem Rod.capsuleVolume_pos (rod : Rod) : 0 < rod.capsuleVolume := by
  have l_nonneg := rod.l_nonneg
  have r_pos := rod.r_pos
  unfold Rod.capsuleVolume
  positivity

variable {κ ι : Type*} [Fintype κ] (w : κ → ι → ℝ)

/-- **What a site holds of a value the cells carry**: the value `a_k` of each cell times the
biomass `B_k w_ki` the cell deposits on the site, summed over the cells and divided by the
site's volume `V`. The engine computes it in `deposit_biomass_cpu`, in
`cpp/cpu/cpu_deposition.cpp`, and in `deposit_sites`, in `cpp/cuda/cuda_cell_kernels.cu` and
`cpp/metal/kernels/deposition.metal`. -/
noncomputable def depositedChannel (B a : κ → ℝ) (V : ℝ) (i : ι) : ℝ :=
  (∑ k, a k * (B k * w k i)) / V

/-- **The volume fraction of cells at a site**: the deposit of each rod's volume per unit of
biomass. -/
noncomputable def volumeFraction (rod : κ → Rod) (V : ℝ) : ι → ℝ :=
  depositedChannel w (fun k => (rod k).B) (fun k => volumePerBiomass (rod k).l (rod k).r) V

variable {w} {rod : κ → Rod} {V : ℝ}

/-- **The volume fraction is the capsule volumes, spread and divided by the site's volume.**
It joins the deposit to `spread`, whose properties then hold of it. -/
theorem volumeFraction_eq_spread (i : ι) :
    volumeFraction w rod V i = spread w (fun k => (rod k).capsuleVolume) i / V := by
  unfold volumeFraction depositedChannel spread
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  change volumePerBiomass (rod k).l (rod k).r * ((rod k).B * w k i)
    = w k i * (rod k).capsuleVolume
  rw [← (rod k).B_mul_volumePerBiomass]
  ring

/-- **The volume fraction is not negative**, as the weights are not. It is the lower end of the
range the capped fraction lies in. -/
theorem volumeFraction_nonneg (w_nonneg : ∀ k i, 0 ≤ w k i) (V_pos : 0 < V) (i : ι) :
    0 ≤ volumeFraction w rod V i := by
  rw [volumeFraction_eq_spread]
  exact div_nonneg
    (Finset.sum_nonneg fun k _ => mul_nonneg (w_nonneg k i) (rod k).capsuleVolume_pos.le) V_pos.le

/-- **Each cell adds its share to a site's fraction**, whatever the others add: the fraction is
at least `w_ki V_k / V`. So the fraction exceeds one wherever one cell, or several that overlap,
put more volume on a site than the site has. -/
theorem mul_capsuleVolume_div_le_volumeFraction (w_nonneg : ∀ k i, 0 ≤ w k i) (V_pos : 0 < V)
    (k : κ) (i : ι) : w k i * (rod k).capsuleVolume / V ≤ volumeFraction w rod V i := by
  rw [volumeFraction_eq_spread]
  refine div_le_div_of_nonneg_right ?_ V_pos.le
  exact Finset.single_le_sum (f := fun k => w k i * (rod k).capsuleVolume)
    (fun k _ => mul_nonneg (w_nonneg k i) (rod k).capsuleVolume_pos.le) (Finset.mem_univ k)

variable [Fintype ι]

/-- **The volume on the grid is each cell's volume times the sum of its weights.** It holds
for any weights, and the two statements of conservation follow from it. -/
theorem sum_volume_mul_volumeFraction (V_ne_zero : V ≠ 0) :
    ∑ i, V * volumeFraction w rod V i = ∑ k, (∑ i, w k i) * (rod k).capsuleVolume := by
  have site (i : ι) :
      V * volumeFraction w rod V i = ∑ k, w k i * (rod k).capsuleVolume := by
    rw [volumeFraction_eq_spread, mul_div_cancel₀ _ V_ne_zero, spread]
  simp only [site, Finset.sum_mul]
  exact Finset.sum_comm

/-- **Deposition conserves volume.** Where the weights of each cell sum to one, the volumes of
the sites times their fractions sum to the capsule volumes of the cells. -/
theorem sum_volume_mul_volumeFraction_of_normalized (V_ne_zero : V ≠ 0)
    (normalized : ∀ k, ∑ i, w k i = 1) :
    ∑ i, V * volumeFraction w rod V i = ∑ k, (rod k).capsuleVolume := by
  rw [sum_volume_mul_volumeFraction V_ne_zero]
  exact Finset.sum_congr rfl fun k _ => by rw [normalized k, one_mul]

/-- **Deposition conserves the volume of the cells inside the grid.** The weights of a cell
inside the grid sum to one, clipped at the edge or not, and a cell outside has none; the grid
then holds the capsule volumes of the cells inside it and nothing of the others. -/
theorem sum_volume_mul_volumeFraction_of_placed (V_ne_zero : V ≠ 0) (placed : Finset κ)
    (normalized : ∀ k ∈ placed, ∑ i, w k i = 1) (outside : ∀ k ∉ placed, ∀ i, w k i = 0) :
    ∑ i, V * volumeFraction w rod V i = ∑ k ∈ placed, (rod k).capsuleVolume := by
  rw [sum_volume_mul_volumeFraction V_ne_zero, ← Finset.sum_subset (Finset.subset_univ placed)]
  · exact Finset.sum_congr rfl fun k k_placed => by rw [normalized k k_placed, one_mul]
  · intro k _ k_outside
    rw [Finset.sum_eq_zero fun i _ => outside k k_outside i, zero_mul]

/-! ## The cap -/

/-- **The capped fraction**, the lesser of the fraction and the cap. The engine computes it in
`sample_surroundings`, in `cpp/core/model.cpp`. -/
def cappedFraction (cap ϕ : ℝ) : ℝ :=
  min ϕ cap

variable {cap ϕ ψ k : ℝ}

/-- **The capped fraction is at most the cap.** -/
theorem cappedFraction_le_cap : cappedFraction cap ϕ ≤ cap :=
  min_le_right _ _

/-- The capped fraction is at most the fraction. -/
theorem cappedFraction_le : cappedFraction cap ϕ ≤ ϕ :=
  min_le_left _ _

/-- **The capped fraction is not negative**, where the fraction and the cap are not. With
`cappedFraction_le_cap` it puts the capped fraction in `[0, cap]`. -/
theorem cappedFraction_nonneg (ϕ_nonneg : 0 ≤ ϕ) (cap_nonneg : 0 ≤ cap) :
    0 ≤ cappedFraction cap ϕ :=
  le_min ϕ_nonneg cap_nonneg

/-- **Below the cap the fraction is kept.** The cap changes nothing in a colony that is not
packed. -/
theorem cappedFraction_of_le (below : ϕ ≤ cap) : cappedFraction cap ϕ = ϕ :=
  min_eq_left below

/-- **Above the cap the fraction is the cap.** -/
theorem cappedFraction_of_ge (above : cap ≤ ϕ) : cappedFraction cap ϕ = cap :=
  min_eq_right above

/-- **The capped fraction never falls as the deposit rises.** -/
theorem cappedFraction_mono (cap : ℝ) : Monotone (cappedFraction cap) :=
  fun _ _ le => min_le_min_right cap le

/-- **The fluid keeps a share of every site**: `1 - ϕ` at the capped fraction is at least
`1 - cap`. This is the number the crowding divides by, three times over. -/
theorem one_sub_cap_le : 1 - cap ≤ 1 - cappedFraction cap ϕ :=
  sub_le_sub_left cappedFraction_le_cap 1

/-- **The fluid's share is positive** for a cap below one, so the crowding divides by no zero. -/
theorem one_sub_cappedFraction_pos (cap_lt_one : cap < 1) : 0 < 1 - cappedFraction cap ϕ :=
  lt_of_lt_of_le (sub_pos.mpr cap_lt_one) one_sub_cap_le

/-! ## The crowding -/

/-- **The crowding** at volume fraction `ϕ`, `k ϕ / ((1 - ϕ)(1 - ϕ)(1 - ϕ))`: what a bed adds
to the drag of a sphere, over the drag of that sphere alone. The engine computes it in
`sample_surroundings`, in `cpp/core/model.cpp`. -/
noncomputable def crowding (k ϕ : ℝ) : ℝ :=
  k * ϕ / ((1 - ϕ) * (1 - ϕ) * (1 - ϕ))

/-- **The crowding of a cell**: the crowding at the capped fraction of the site nearest it. -/
noncomputable def cellCrowding (k cap ϕ : ℝ) : ℝ :=
  crowding k (cappedFraction cap ϕ)

/-- Without hindrance there is no crowding. -/
theorem crowding_zero_left : crowding 0 ϕ = 0 := by
  simp [crowding]

/-- An empty site crowds nothing. -/
theorem crowding_zero_right : crowding k 0 = 0 := by
  simp [crowding]

/-- **The crowding is not negative** on `[0, 1)`. -/
theorem crowding_nonneg (k_nonneg : 0 ≤ k) (ϕ_nonneg : 0 ≤ ϕ) (ϕ_lt_one : ϕ < 1) :
    0 ≤ crowding k ϕ := by
  have open_pos : 0 < 1 - ϕ := sub_pos.mpr ϕ_lt_one
  unfold crowding
  positivity

/-- **The crowding rises with the volume fraction** on `[0, 1)`. So a bound on the fraction is
a bound on the crowding. -/
theorem crowding_mono (k_nonneg : 0 ≤ k) (ϕ_nonneg : 0 ≤ ϕ) (ϕ_le_ψ : ϕ ≤ ψ) (ψ_lt_one : ψ < 1) :
    crowding k ϕ ≤ crowding k ψ := by
  have open_ψ : 0 < 1 - ψ := sub_pos.mpr ψ_lt_one
  have open_le : 1 - ψ ≤ 1 - ϕ := sub_le_sub_left ϕ_le_ψ 1
  have ψ_nonneg : 0 ≤ ψ := ϕ_nonneg.trans ϕ_le_ψ
  have open_ϕ : 0 ≤ 1 - ϕ := open_ψ.le.trans open_le
  unfold crowding
  apply div_le_div₀ (mul_nonneg k_nonneg ψ_nonneg) (mul_le_mul_of_nonneg_left ϕ_le_ψ k_nonneg)
    (by positivity)
  gcongr

/-- **The crowding at the default cap and hindrance**, `10 · 0.9 / 0.1³ = 9000`. -/
theorem crowding_default : crowding 10 (9 / 10) = 9000 := by
  norm_num [crowding]

/-- The crowding of a cell is not negative. -/
theorem cellCrowding_nonneg (k_nonneg : 0 ≤ k) (ϕ_nonneg : 0 ≤ ϕ) (cap_nonneg : 0 ≤ cap)
    (cap_lt_one : cap < 1) : 0 ≤ cellCrowding k cap ϕ :=
  crowding_nonneg k_nonneg (cappedFraction_nonneg ϕ_nonneg cap_nonneg)
    (lt_of_le_of_lt cappedFraction_le_cap cap_lt_one)

/-- **The cap bounds the crowding.** However much volume the deposit puts on a site, the
crowding of a cell is at most the crowding at the cap. -/
theorem cellCrowding_le (k_nonneg : 0 ≤ k) (ϕ_nonneg : 0 ≤ ϕ) (cap_nonneg : 0 ≤ cap)
    (cap_lt_one : cap < 1) : cellCrowding k cap ϕ ≤ crowding k cap :=
  crowding_mono k_nonneg (cappedFraction_nonneg ϕ_nonneg cap_nonneg) cappedFraction_le_cap
    cap_lt_one

/-- **The cap bounds the factor on a sphere's drag**, `1 + k ϕ / (1 - ϕ)³`, by its value at the
cap. -/
theorem one_add_cellCrowding_le (k_nonneg : 0 ≤ k) (ϕ_nonneg : 0 ≤ ϕ) (cap_nonneg : 0 ≤ cap)
    (cap_lt_one : cap < 1) : 1 + cellCrowding k cap ϕ ≤ 1 + crowding k cap :=
  add_le_add_right (cellCrowding_le k_nonneg ϕ_nonneg cap_nonneg cap_lt_one) 1

/-- **The crowding of a cell never falls as the deposit rises.** -/
theorem cellCrowding_mono (k_nonneg : 0 ≤ k) (ϕ_nonneg : 0 ≤ ϕ) (ϕ_le_ψ : ϕ ≤ ψ)
    (cap_nonneg : 0 ≤ cap) (cap_lt_one : cap < 1) :
    cellCrowding k cap ϕ ≤ cellCrowding k cap ψ :=
  crowding_mono k_nonneg (cappedFraction_nonneg ϕ_nonneg cap_nonneg)
    (cappedFraction_mono cap ϕ_le_ψ) (lt_of_le_of_lt cappedFraction_le_cap cap_lt_one)

/-- **Below the cap the crowding is that of the fraction itself.** -/
theorem cellCrowding_of_le (below : ϕ ≤ cap) : cellCrowding k cap ϕ = crowding k ϕ := by
  rw [cellCrowding, cappedFraction_of_le below]

/-! ## The drag the contact step uses -/

variable {ζ μ l r c d : ℝ}

/-- What a bed adds to a sphere's drag rises with the crowding. -/
theorem bedDrag_mono (μ_nonneg : 0 ≤ μ) (l_nonneg : 0 ≤ l) (r_nonneg : 0 ≤ r) (c_le_d : c ≤ d) :
    bedDrag μ l r c ≤ bedDrag μ l r d := by
  have radius_nonneg : 0 ≤ equivalentRadius l r :=
    Real.rpow_nonneg (by positivity) _
  have π_pos := Real.pi_pos
  unfold bedDrag
  gcongr

/-- **The crowded drag along the axis rises with the crowding.** -/
theorem crowdedAlong_mono (μ_nonneg : 0 ≤ μ) (l_nonneg : 0 ≤ l) (r_nonneg : 0 ≤ r)
    (c_le_d : c ≤ d) : crowdedAlong ζ μ l r c ≤ crowdedAlong ζ μ l r d := by
  have bed := bedDrag_mono μ_nonneg l_nonneg r_nonneg c_le_d
  have slender := (slenderness_mem (L := l + 2 * r) (r := r)).1
  unfold crowdedAlong
  gcongr

/-- **The crowded drag across the axis rises with the crowding.** -/
theorem crowdedAcross_mono (μ_nonneg : 0 ≤ μ) (l_nonneg : 0 ≤ l) (r_nonneg : 0 ≤ r)
    (c_le_d : c ≤ d) : crowdedAcross ζ μ l r c ≤ crowdedAcross ζ μ l r d := by
  have bed := bedDrag_mono μ_nonneg l_nonneg r_nonneg c_le_d
  have slender := (slenderness_mem (L := l + 2 * r) (r := r)).1
  unfold crowdedAcross
  gcongr

/-- **The cap bounds the drag along the axis.** The drag the contact step gives a cell along
its axis is at most the crowded drag at the cap, however dense the deposit. -/
theorem crowdedAlong_cellCrowding_le (μ_nonneg : 0 ≤ μ) (l_nonneg : 0 ≤ l) (r_nonneg : 0 ≤ r)
    (k_nonneg : 0 ≤ k) (ϕ_nonneg : 0 ≤ ϕ) (cap_nonneg : 0 ≤ cap) (cap_lt_one : cap < 1) :
    crowdedAlong ζ μ l r (cellCrowding k cap ϕ) ≤ crowdedAlong ζ μ l r (crowding k cap) :=
  crowdedAlong_mono μ_nonneg l_nonneg r_nonneg
    (cellCrowding_le k_nonneg ϕ_nonneg cap_nonneg cap_lt_one)

/-- **The cap bounds the drag across the axis.** The drag the contact step gives a cell across
its axis is at most the crowded drag at the cap, however dense the deposit. -/
theorem crowdedAcross_cellCrowding_le (μ_nonneg : 0 ≤ μ) (l_nonneg : 0 ≤ l) (r_nonneg : 0 ≤ r)
    (k_nonneg : 0 ≤ k) (ϕ_nonneg : 0 ≤ ϕ) (cap_nonneg : 0 ≤ cap) (cap_lt_one : cap < 1) :
    crowdedAcross ζ μ l r (cellCrowding k cap ϕ) ≤ crowdedAcross ζ μ l r (crowding k cap) :=
  crowdedAcross_mono μ_nonneg l_nonneg r_nonneg
    (cellCrowding_le k_nonneg ϕ_nonneg cap_nonneg cap_lt_one)

/-- **A crowded cell is dragged at least as open fluid drags it**, with the crowding the engine
gives it. With `crowdedAlong_cellCrowding_le` it puts the drag between two numbers that do not
depend on the deposit. -/
theorem le_crowdedAlong_cellCrowding (μ_nonneg : 0 ≤ μ) (l_nonneg : 0 ≤ l) (r_nonneg : 0 ≤ r)
    (k_nonneg : 0 ≤ k) (ϕ_nonneg : 0 ≤ ϕ) (cap_nonneg : 0 ≤ cap) (cap_lt_one : cap < 1) :
    ζ ≤ crowdedAlong ζ μ l r (cellCrowding k cap ϕ) :=
  le_crowdedAlong μ_nonneg (cellCrowding_nonneg k_nonneg ϕ_nonneg cap_nonneg cap_lt_one)
    l_nonneg r_nonneg

/-! ## What a cell reads -/

/-- **The index of the site nearest a position along one axis**,
`clamp(round((x - origin) / spacing), 0, n - 1)`, for `n` sites centered at
`origin + j · spacing`. The engine computes it in `sample_surroundings`, in
`cpp/core/model.cpp`. -/
noncomputable def nearestIndex (origin spacing : ℝ) (n : ℕ) (x : ℝ) : ℕ :=
  (max 0 (min (round ((x - origin) / spacing)) ((n : ℤ) - 1))).toNat

variable {origin spacing x : ℝ} {n j : ℕ}

/-- **The nearest index is a site of the grid**, wherever the position lies. A cell outside the
grid so reads the site at the edge. -/
theorem nearestIndex_lt (n_pos : 0 < n) : nearestIndex origin spacing n x < n := by
  unfold nearestIndex
  omega

/-- **A position within half a spacing of a site's center has that site's index.** -/
theorem nearestIndex_of_abs_sub_lt (spacing_pos : 0 < spacing) (j_lt_n : j < n)
    (near : |x - (origin + j * spacing)| < spacing / 2) :
    nearestIndex origin spacing n x = j := by
  have bounds := abs_lt.mp near
  have scaled : (x - origin) / spacing = (x - (origin + j * spacing)) / spacing + j := by
    field_simp
    ring
  have lower : -(1 / 2) < (x - (origin + j * spacing)) / spacing := by
    rw [lt_div_iff₀ spacing_pos]
    linarith [bounds.1]
  have upper : (x - (origin + j * spacing)) / spacing < 1 / 2 := by
    rw [div_lt_iff₀ spacing_pos]
    linarith [bounds.2]
  have rounded : round ((x - origin) / spacing) = (j : ℤ) := by
    rw [round_eq, Int.floor_eq_iff]
    constructor
    · rw [scaled]
      push_cast
      linarith
    · rw [scaled]
      push_cast
      linarith
  unfold nearestIndex
  rw [rounded]
  omega

/-- **The fraction a cell reads**: the capped fraction at the site nearest it. The engine
computes it in `sample_surroundings`, in `cpp/core/model.cpp`. -/
def readFraction (cap : ℝ) (fraction : ι → ℝ) (site : κ → ι) (cell : κ) : ℝ :=
  cappedFraction cap (fraction (site cell))

omit [Fintype κ] [Fintype ι] in
/-- **A cell reads a fraction between zero and the cap.** -/
theorem readFraction_mem {fraction : ι → ℝ} (fraction_nonneg : ∀ i, 0 ≤ fraction i)
    (cap_nonneg : 0 ≤ cap) (site : κ → ι) (cell : κ) :
    readFraction cap fraction site cell ∈ Set.Icc 0 cap :=
  ⟨cappedFraction_nonneg (fraction_nonneg _) cap_nonneg, cappedFraction_le_cap⟩

omit [Fintype κ] in
/-- **A field read under a cell's weights lies between its least and greatest values**, where
the weights are not negative and sum to one. The engine reads the fluid's velocity this way. It
reads the volume fraction at one site, which `readFraction_mem` bounds. -/
theorem read_mem_Icc {field : ι → ℝ} {least greatest : ℝ} (w_nonneg : ∀ k i, 0 ≤ w k i)
    (normalized : ∀ k, ∑ i, w k i = 1) (field_mem : ∀ i, field i ∈ Set.Icc least greatest)
    (cell : κ) : read w field cell ∈ Set.Icc least greatest := by
  have as_least : least = ∑ i, w cell i * least := by
    rw [← Finset.sum_mul, normalized cell, one_mul]
  have as_greatest : greatest = ∑ i, w cell i * greatest := by
    rw [← Finset.sum_mul, normalized cell, one_mul]
  constructor
  · rw [as_least]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (field_mem i).1 (w_nonneg cell i)
  · rw [as_greatest]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (field_mem i).2 (w_nonneg cell i)

end MicroSimulator
