module

public import MicroSimulator.Flow.Resolved.Divergence /- G, D -/
public import MicroSimulator.Flow.Resolved.Momentum /- A, hold -/
public import MicroSimulator.Flow.Shallow.BrinkmanClosure /- three_mul_cosh_le -/
public import MicroSimulator.Flow.Shallow.FaceFlux /- shallowFaceFlux, shallowConductance -/
public import MicroSimulator.Flow.Shallow.PlanePoiseuille /- planePoiseuille, its flux -/

/-!
# The rise in pressure across a colony

Cells at rest in a channel hold back the fluid that passes them, and the pressure upstream rises. It
is natural to read the rise as the force on the cells, over the cross-section of the channel. How
far that is true depends on the walls.

Take any set `S` of faces that carry flow, such as those between two cross-sections of a channel,
and sum the flow equations over it. Viscosity cancels between two faces of `S`, so it acts only on
the surface of the set, and the pressure is left only at its ends:

  `p · D 1_S = Σ_S (c u - s) + Σ_S hold u + exchange`.

On the left is the fall of the pressure over the set, because `D 1_S` is zero at a site with both
faces in `S`. On the right are the force of the fluid on the cells, whose drag is `c` and source
`s`, the shear on the walls, and the viscous exchange with the faces outside. This is
`pressure_balance`.

The cells therefore raise the pressure by the force on them and by what they add to the shear on the
walls, `pressure_rise`. The second part does not vanish. Cells push the flow toward the walls and
flatten its profile, and a bed that fills the gap between two plates shears them harder than the
empty gap does at the same flux: the rise is at least the drag of the bed,
`brinkmanChannel_drag_le_rise`, and exceeds it by twice the added shear, `brinkmanChannel_rise`.

In shallow flow there is no profile to change. The resistance of the floor and the roof is the same
for every flow of one flux, however the cells spread it across the channel, so the rise is what the
cells add and nothing else, `shallow_pressure_rise`.
-/

@[expose] public section

open Matrix Real

namespace MicroSimulator

/-! ## The balance over a set of faces -/

namespace FluidGrid

variable {g : FluidGrid ℝ} {u u₀ c s : g.shape.Face → ℝ} {p p₀ : g.shape.Sites → ℝ}
  {S : Finset g.shape.Face}

/-- One on the faces of a set, and zero elsewhere. -/
def on (S : Finset g.shape.Face) (x : g.shape.Face) : ℝ :=
  if x ∈ S then 1 else 0

/-- **The gradient of a pressure sums to its fall over the set**, `-Σ_S G p = p · D 1_S`. -/
theorem sum_G_mulVec : ∑ x ∈ S, (g.G *ᵥ p) x = -(p ⬝ᵥ g.D *ᵥ on S) := by
  have picked : ∑ x ∈ S, (g.G *ᵥ p) x = on S ⬝ᵥ g.G *ᵥ p := by
    simp [on, dotProduct, Finset.sum_ite_mem]
  rw [picked, G, neg_mulVec, dotProduct_neg, dotProduct_mulVec, vecMul_transpose, dotProduct_comm]

/-- **The pressure counts only at the ends of a set.** A site whose two faces along every axis are
both in the set, or both outside it, adds nothing to the fall. -/
theorem D_mulVec_on_eq_zero {t : g.shape.Sites} (carried : ∀ x ∈ S, g.carries x)
    (both : ∀ axis, (⟨axis, g.shape.upperFace axis t⟩ : g.shape.Face) ∈ S ↔
      (⟨axis, g.shape.lowerFace axis t⟩ : g.shape.Face) ∈ S) : (g.D *ᵥ on S) t = 0 := by
  have entry : ∀ x : g.shape.Face, g.D t x * on S x = if g.fluid t then
      ((if x.2 = g.shape.upperFace x.1 t then on S x else 0) -
        if x.2 = g.shape.lowerFace x.1 t then on S x else 0) / g.h x.1 else 0 := by
    intro x
    by_cases inside : x ∈ S
    · simp only [D, on, inside, carried x inside, and_true, ↓reduceIte, mul_one]
    · simp [on, inside]
  simp only [mulVec, dotProduct, entry]
  split_ifs
  · rw [Fintype.sum_sigma]
    refine Finset.sum_eq_zero fun axis _ => ?_
    simp [← Finset.sum_div, Finset.sum_sub_distrib, on, both axis]
  · simp

/-- **The balance of momentum over a set of faces.** The fall of the pressure is the force of the
fluid on the cells, the shear on the walls, and the viscous exchange with the faces outside. -/
theorem pressure_balance (carried : ∀ x ∈ S, g.carries x)
    (momentum : ∀ x ∈ S, (g.A c *ᵥ u + g.G *ᵥ p) x = s x) :
    p ⬝ᵥ g.D *ᵥ on S = ∑ x ∈ S, (c x * u x - s x) + ∑ x ∈ S, g.hold x * u x +
      WeightedGraph.exchange g.w S u := by
  have row : ∀ x ∈ S, (WeightedGraph.laplacian g.w *ᵥ u) x + g.hold x * u x + c x * u x +
      (g.G *ᵥ p) x = s x := by
    intro x inside
    simpa [A, add_mulVec, mulVec_diagonal, dragOn, carried x inside] using momentum x inside
  have summed := Finset.sum_congr rfl row
  simp only [Finset.sum_add_distrib] at summed
  rw [sum_G_mulVec, WeightedGraph.sum_laplacian_mulVec_eq_exchange w_symm] at summed
  rw [Finset.sum_sub_distrib]
  linarith

/-- **The rise in pressure across a colony** is the force of the fluid on the cells, what the cells
add to the shear on the walls, and what they add to the exchange with the faces outside. -/
theorem pressure_rise (carried : ∀ x ∈ S, g.carries x)
    (momentum : ∀ x ∈ S, (g.A c *ᵥ u + g.G *ᵥ p) x = s x)
    (momentum₀ : ∀ x ∈ S, (g.A 0 *ᵥ u₀ + g.G *ᵥ p₀) x = 0) :
    (p - p₀) ⬝ᵥ g.D *ᵥ on S = ∑ x ∈ S, (c x * u x - s x) + ∑ x ∈ S, g.hold x * (u x - u₀ x) +
      (WeightedGraph.exchange g.w S u - WeightedGraph.exchange g.w S u₀) := by
  have without := pressure_balance (s := 0) carried momentum₀
  simp only [Pi.zero_apply, zero_mul, sub_zero, Finset.sum_const_zero, zero_add] at without
  rw [sub_dotProduct, pressure_balance carried momentum, without]
  simp only [mul_sub, Finset.sum_sub_distrib]
  ring

end FluidGrid

/-! ## A bed that fills the gap between two plates -/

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

/-- **The momentum balance of a bed between two plates**, per unit area of plate: the pressure
gradient times the gap is the drag of the bed, `μ k² ∫ u`, and the shear on the two plates. -/
theorem brinkmanChannel_balance (μ_ne_zero : μ ≠ 0) (k_ne_zero : k ≠ 0) :
    G * H = μ * k ^ 2 * (∫ y in (0 : ℝ)..H, brinkmanChannel G μ k H y)
      + 2 * brinkmanWallShear G k H := by
  have cosh_ne := (cosh_pos (k * H / 2)).ne'
  rw [integral_brinkmanChannel k_ne_zero]
  unfold brinkmanWallShear
  field_simp
  ring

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
same flux `Q`: the drag of the bed and twice what the bed adds to the shear on a plate. -/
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
drag of the bed per unit area of plate. -/
theorem brinkmanChannel_drag_le_rise (G_nonneg : 0 ≤ G) (μ_pos : 0 < μ) (k_pos : 0 < k)
    (H_pos : 0 < H) :
    μ * k ^ 2 * (∫ y in (0 : ℝ)..H, brinkmanChannel G μ k H y) ≤
      (G - 12 * μ * (∫ y in (0 : ℝ)..H, brinkmanChannel G μ k H y) / H ^ 3) * H := by
  rw [brinkmanChannel_rise μ_pos.ne' k_pos.ne' H_pos.ne']
  have harder := planePoiseuille_wallShear_le_brinkmanWallShear G_nonneg μ_pos k_pos H_pos
  linarith

end Brinkman

/-! ## A run of columns in shallow flow -/

section Shallow

variable {h c₀ H : ℝ} {R : Type*} [Fintype R] {c p p₀ f d : ℕ → R → ℝ} {a b : ℕ}

/-- **The flux through the face above column `i` of row `r`**, in a run of columns along the
axis. -/
noncomputable def shallowRunFlux (h : ℝ) (c p f : ℕ → R → ℝ) (i : ℕ) (r : R) : ℝ :=
  shallowFaceFlux h (c i r) (c (i + 1) r) (p i r) (p (i + 1) r) (f i r) (f (i + 1) r)

/-- **The momentum balance of a run of columns.** The fall of the pressure from the columns of
cross-section `a` to those of cross-section `b`, summed over the rows, is the spacing times the
sum over the faces between of the flux times the mean resistance of its two columns, less the
mean force of their cells. -/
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

/-- **The rise in pressure across a colony, in shallow flow.** Over a run of columns of one
gap, with cells of drag `d` and force `f`, against the empty run that carries the same flux
through every cross-section: the rise in the fall of the pressure, summed over the rows, is the
spacing times the sum over the faces of the flux times the mean added resistance of its two
columns, less the mean force of their cells. The floor and the roof resist the two flows alike,
however the cells spread the flux across the channel, so the rise is what the cells' drag and
force give on the faces of the run, with the two end columns at half weight. -/
theorem shallow_pressure_rise (h_ne_zero : h ≠ 0) (c₀_pos : 0 < c₀) (a_le_b : a ≤ b)
    (d_nonneg : ∀ i r, 0 ≤ d i r)
    (same_flux : ∀ i ∈ Finset.Ico a b,
      ∑ r, shallowRunFlux h (fun i r => shallowConductance c₀ H (d i r)) p f i r =
        ∑ r, shallowRunFlux h (fun _ _ => c₀) p₀ (fun _ _ => 0) i r) :
    ∑ r, ((p a r - p b r) - (p₀ a r - p₀ b r)) =
      h * ∑ i ∈ Finset.Ico a b, ∑ r,
        (shallowRunFlux h (fun i r => shallowConductance c₀ H (d i r)) p f i r
            * (H ^ 2 / (12 * c₀) * ((d i r + d (i + 1) r) / 2))
          - (f i r + f (i + 1) r) / 2) := by
  have with_cells := sum_shallow_drop (p := p) (f := f) h_ne_zero a_le_b
    (c := fun i r => shallowConductance c₀ H (d i r))
    fun i _ r => shallowConductance_pos c₀_pos (d_nonneg i r)
  have without := sum_shallow_drop (p := p₀) (f := fun _ _ => 0) h_ne_zero a_le_b
    (c := fun _ _ => c₀) fun _ _ _ => c₀_pos
  rw [Finset.sum_sub_distrib, with_cells, without, ← mul_sub, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i i_in => ?_
  have empty_face : ∑ r, (shallowRunFlux h (fun _ _ => c₀) p₀ (fun _ _ => 0) i r
      * ((1 / c₀ + 1 / c₀) / 2) - ((0 : ℝ) + 0) / 2) =
      (∑ r, shallowRunFlux h (fun i r => shallowConductance c₀ H (d i r)) p f i r) * (1 / c₀) := by
    rw [same_flux i i_in, Finset.sum_mul]
    exact Finset.sum_congr rfl fun r _ => by ring
  rw [empty_face, Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [one_div_shallowConductance c₀_pos.ne' (d_nonneg i r),
    one_div_shallowConductance c₀_pos.ne' (d_nonneg (i + 1) r)]
  ring

end Shallow

end MicroSimulator
