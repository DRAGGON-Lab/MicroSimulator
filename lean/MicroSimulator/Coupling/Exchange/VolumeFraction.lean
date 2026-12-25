module

public import MicroSimulator.Coupling.Exchange.Basic /- spread, sum_spread -/
public import MicroSimulator.Mechanics.Drag.Crowded /- crowdedAlong, crowdedAcross -/

/-!
# The volume fraction of cells

Crowding raises the fluid's drag on a cell by a factor that depends on the *volume fraction* `ϕ`
of cells around it (`Mechanics.Drag.Crowded`). The fraction at a site of volume `V` is the volumes
of the cells, spread over the grid with the weights `w_ki` of each, over the site's volume:

  `ϕ_i = (Σ_k w_ki V_k) / V`.

Where the weights of each cell sum to one, the sites hold together exactly the volume of the cells.

Nothing keeps `ϕ_i` below one, as cells that overlap put more volume on a site than the site has,
while the *crowding* `k ϕ / (1 - ϕ)³` grows without bound as `ϕ` nears one. So the fraction is
capped below one. The crowding rises with the fraction, so the cap bounds it, and with it the
drag, however dense the colony.
-/

@[expose] public section

namespace MicroSimulator

/-! ## The fraction -/

variable {κ ι : Type*} [Fintype κ] (w : κ → ι → ℝ)

/-- **The volume fraction of cells at a site** of volume `V`, `(Σ_k w_ki V_k) / V`. -/
noncomputable def volumeFraction (rod : κ → Rod) (V : ℝ) (i : ι) : ℝ :=
  spread w (fun k => (rod k).capsuleVolume) i / V

variable {w} {rod : κ → Rod} {V : ℝ}

/-- **The volume fraction is not negative**, as the weights are not. -/
theorem volumeFraction_nonneg (w_nonneg : ∀ k i, 0 ≤ w k i) (V_pos : 0 < V) (i : ι) :
    0 ≤ volumeFraction w rod V i := by
  refine div_nonneg (Finset.sum_nonneg fun k _ => mul_nonneg (w_nonneg k i) ?_) V_pos.le
  have l_nonneg := (rod k).l_nonneg
  have r_pos := (rod k).r_pos
  unfold Rod.capsuleVolume
  positivity

/-- **The grid holds the volume of the cells.** Where the weights of each cell sum to one, the
volumes of the sites times their fractions sum to the capsule volumes of the cells. -/
theorem sum_volume_mul_volumeFraction [Fintype ι] (V_ne_zero : V ≠ 0)
    (normalized : ∀ k, ∑ i, w k i = 1) :
    ∑ i, V * volumeFraction w rod V i = ∑ k, (rod k).capsuleVolume := by
  rw [← sum_spread normalized]
  exact Finset.sum_congr rfl fun i _ => mul_div_cancel₀ _ V_ne_zero

/-! ## The crowding -/

/-- **The crowding** at volume fraction `ϕ`, `k ϕ / (1 - ϕ)³`: what a bed adds to the drag of a
sphere, over the drag of that sphere alone. -/
noncomputable def crowding (k ϕ : ℝ) : ℝ :=
  k * ϕ / (1 - ϕ) ^ 3

variable {cap ϕ ψ k ζ μ l r : ℝ}

/-- **The crowding is not negative** on `[0, 1)`. -/
theorem crowding_nonneg (k_nonneg : 0 ≤ k) (ϕ_nonneg : 0 ≤ ϕ) (ϕ_lt_one : ϕ < 1) :
    0 ≤ crowding k ϕ :=
  div_nonneg (mul_nonneg k_nonneg ϕ_nonneg) (pow_nonneg (sub_pos.mpr ϕ_lt_one).le 3)

/-- **The crowding rises with the volume fraction** on `[0, 1)`. -/
theorem crowding_mono (k_nonneg : 0 ≤ k) (ϕ_nonneg : 0 ≤ ϕ) (ϕ_le_ψ : ϕ ≤ ψ) (ψ_lt_one : ψ < 1) :
    crowding k ϕ ≤ crowding k ψ := by
  have open_ψ : 0 < 1 - ψ := sub_pos.mpr ψ_lt_one
  have ψ_nonneg : 0 ≤ ψ := ϕ_nonneg.trans ϕ_le_ψ
  unfold crowding
  gcongr

/-- **The cap bounds the crowding**, however much volume the cells put on a site. -/
theorem crowding_min_le (k_nonneg : 0 ≤ k) (ϕ_nonneg : 0 ≤ ϕ) (cap_nonneg : 0 ≤ cap)
    (cap_lt_one : cap < 1) : crowding k (min ϕ cap) ≤ crowding k cap :=
  crowding_mono k_nonneg (le_min ϕ_nonneg cap_nonneg) (min_le_right _ _) cap_lt_one

/-- **The cap bounds the drag**, along the axis of a cell and across it. -/
theorem crowded_min_le (μ_nonneg : 0 ≤ μ) (l_nonneg : 0 ≤ l) (r_nonneg : 0 ≤ r)
    (k_nonneg : 0 ≤ k) (ϕ_nonneg : 0 ≤ ϕ) (cap_nonneg : 0 ≤ cap) (cap_lt_one : cap < 1) :
    crowdedAlong ζ μ l r (crowding k (min ϕ cap)) ≤ crowdedAlong ζ μ l r (crowding k cap)
      ∧ crowdedAcross ζ μ l r (crowding k (min ϕ cap)) ≤ crowdedAcross ζ μ l r (crowding k cap) :=
  have capped := crowding_min_le k_nonneg ϕ_nonneg cap_nonneg cap_lt_one
  ⟨crowdedAlong_mono μ_nonneg l_nonneg r_nonneg capped,
    crowdedAcross_mono μ_nonneg l_nonneg r_nonneg capped⟩

/-- The crowding at the cap `0.9` with the hindrance `10` is `9000`. -/
theorem crowding_nine_tenths : crowding 10 (9 / 10) = 9000 := by
  norm_num [crowding]

end MicroSimulator
