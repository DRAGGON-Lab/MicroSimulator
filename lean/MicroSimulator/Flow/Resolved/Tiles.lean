module

public import MicroSimulator.Device.Box /- boxRegion -/
public import MicroSimulator.Flow.Resolved.Convergence /- centerOf, middle, dist_placeIn_le -/

/-!
# Sums over a grid and integrals over its region

Each site of a grid fills a box of space, its `tile`. No two tiles meet, so where the tiles of the
fluid sites lie in a region, what a field adds up to over the sites, by volume, is at most its
integral over the region and what it changes over one tile, `sum_sites_le`. Every face that carries
flow is on a side of a fluid site, so the same holds of the faces, up to the six sides of each,
`sum_faces_le`.

In this way a square that is integrable over a device bounds the same square on every fine grid.
-/

@[expose] public section

open MeasureTheory Set
open MicroSimulator.Lattice (Direction)
open scoped unitInterval

namespace MicroSimulator.FluidGrid

variable {g : FluidGrid ℝ} {o : ℝ³}

/-- **The box that a site fills**, on a grid whose lower corner is at `o`. -/
def tile (g : FluidGrid ℝ) (o : ℝ³) (t : g.shape.Sites) : Set ℝ³ :=
  boxRegion (fun a => o a + Lattice.coordinate t a * g.h a)
    fun a => o a + (Lattice.coordinate t a + 1) * g.h a

/-- Its sides are not flat. -/
private theorem tile_ordered (h_pos : ∀ axis, 0 < g.h axis) (t : g.shape.Sites) (a : Fin 3) :
    o a + Lattice.coordinate t a * g.h a < o a + (Lattice.coordinate t a + 1) * g.h a := by
  linarith [h_pos a]

/-- **The places of a site** lie in its box or on the sides of it. -/
theorem placeIn_mem_closure_tile (h_pos : ∀ axis, 0 < g.h axis) (t : g.shape.Sites)
    (θ : Fin 3 → I) : placeIn g.h o (Lattice.coordinate t) θ ∈ closure (g.tile o t) := by
  rw [tile, closure_boxRegion (tile_ordered h_pos t)]
  have low (a : Fin 3) := mul_nonneg (θ a).2.1 (h_pos a).le
  have high (a : Fin 3) := mul_le_of_le_one_left (h_pos a).le (θ a).2.2
  constructor <;> intro a <;> simp only [placeIn, toCoordinates, PiLp.coe_continuousLinearEquiv,
    PiLp.add_apply] <;> linarith [low a, high a]

/-- Two places in one box are no farther apart than its sides together. -/
theorem dist_le_of_mem_closure_tile (h_pos : ∀ axis, 0 < g.h axis) {t : g.shape.Sites} {x y : ℝ³}
    (x_mem : x ∈ closure (g.tile o t)) (y_mem : y ∈ closure (g.tile o t)) :
    dist x y ≤ ∑ axis, g.h axis := by
  rw [tile, closure_boxRegion (tile_ordered h_pos t)] at x_mem y_mem
  have place {x : ℝ³} (x_mem : x ∈ toCoordinates ⁻¹' Icc
      (fun a => o a + Lattice.coordinate t a * g.h a)
      fun a => o a + (Lattice.coordinate t a + 1) * g.h a) :
      ∃ θ, placeIn g.h o (Lattice.coordinate t) θ = x := by
    have low (a : Fin 3) : o a + Lattice.coordinate t a * g.h a ≤ x a := x_mem.1 a
    have high (a : Fin 3) : x a ≤ o a + (Lattice.coordinate t a + 1) * g.h a := x_mem.2 a
    refine ⟨fun a => ⟨(x a - o a - Lattice.coordinate t a * g.h a) / g.h a,
      div_nonneg (by linarith [low a]) (h_pos a).le,
      (div_le_one (h_pos a)).mpr (by linarith [high a])⟩, ?_⟩
    ext a
    have := (h_pos a).ne'
    simp only [placeIn, PiLp.add_apply]
    field_simp
    ring
  obtain ⟨θ, rfl⟩ := place x_mem
  obtain ⟨θ', rfl⟩ := place y_mem
  exact dist_placeIn_le h_pos o _ θ θ'

/-- **The volume of a box** is the product of the spacings. -/
theorem volume_tile (h_pos : ∀ axis, 0 < g.h axis) (t : g.shape.Sites) :
    volume.real (g.tile o t) = ∏ axis, g.h axis := by
  rw [Measure.real, tile, volume_boxRegion, ENNReal.toReal_prod]
  refine Finset.prod_congr rfl fun a _ => ?_
  rw [ENNReal.toReal_ofReal (by linarith [h_pos a])]
  ring

/-- **No two boxes meet.** -/
theorem disjoint_tile (h_pos : ∀ axis, 0 < g.h axis) {t t' : g.shape.Sites} (other : t ≠ t') :
    Disjoint (g.tile o t) (g.tile o t') := by
  refine disjoint_left.mpr fun x x_mem x_mem' => other ?_
  have same (a : Fin 3) : Lattice.coordinate t a = Lattice.coordinate t' a := by
    have one := x_mem a
    have two := x_mem' a
    have first : (Lattice.coordinate t a : ℝ) < Lattice.coordinate t' a + 1 :=
      lt_of_mul_lt_mul_right (by linarith [one.1, two.2]) (h_pos a).le
    have second : (Lattice.coordinate t' a : ℝ) < Lattice.coordinate t a + 1 :=
      lt_of_mul_lt_mul_right (by linarith [two.1, one.2]) (h_pos a).le
    have first' : Lattice.coordinate t a < Lattice.coordinate t' a + 1 := by exact_mod_cast first
    have second' : Lattice.coordinate t' a < Lattice.coordinate t a + 1 := by
      exact_mod_cast second
    omega
  exact Prod.ext (Fin.ext (same 0)) (Prod.ext (Fin.ext (same 1)) (Fin.ext (same 2)))

variable {Ω : Set ℝ³} {f : ℝ³ → ℝ} {η : ℝ}

/-- **A sum over the sites is at most an integral over the region**, and what the field changes over
one site. -/
theorem sum_sites_le (h_pos : ∀ axis, 0 < g.h axis) (inside : ∀ t, g.fluid t → g.tile o t ⊆ Ω)
    (bounded : Bornology.IsBounded Ω) (continuous : ContinuousOn f (closure Ω))
    (nonneg : ∀ x, 0 ≤ f x) (η_nonneg : 0 ≤ η) (near : ∀ x ∈ closure Ω, ∀ y ∈ closure Ω,
      dist x y ≤ ∑ axis, g.h axis → |f x - f y| ≤ η) {p : g.shape.Sites → ℝ³}
    (p_mem : ∀ t, p t ∈ closure (g.tile o t)) :
    (∏ axis, g.h axis) * ∑ t, (if g.fluid t then f (p t) else 0) ≤
      ∫ x in Ω, f x + η ∂volume := by
  have finite : volume Ω ≠ ⊤ := bounded.measure_lt_top.ne
  have integrable : IntegrableOn (fun x => f x + η) Ω :=
    ((continuous.add continuousOn_const).integrableOn_compact
      bounded.isCompact_closure).mono_set subset_closure
  let F : Finset g.shape.Sites := Finset.univ.filter fun t => g.fluid t
  have each (t : g.shape.Sites) (t_mem : t ∈ F) :
      (∏ axis, g.h axis) * f (p t) ≤ ∫ x in g.tile o t, f x + η := by
    have within : g.tile o t ⊆ Ω := inside t (Finset.mem_filter.mp t_mem).2
    have constant : ∫ _ in g.tile o t, f (p t) = (∏ axis, g.h axis) * f (p t) := by
      rw [setIntegral_const, volume_tile h_pos, smul_eq_mul]
    rw [← constant]
    refine setIntegral_mono_on
      (integrableOn_const ((measure_mono within).trans_lt bounded.measure_lt_top).ne)
      (integrable.mono_set within) isOpen_boxRegion.measurableSet fun x x_mem => ?_
    have := (abs_le.mp (near (p t) (closure_mono within (p_mem t)) x
      (subset_closure (within x_mem))
      (dist_le_of_mem_closure_tile h_pos (p_mem t) (subset_closure x_mem)))).2
    linarith
  rw [← Finset.sum_filter, Finset.mul_sum]
  refine (Finset.sum_le_sum each).trans ?_
  rw [← integral_biUnion_finset F (s := g.tile o) (fun t _ => isOpen_boxRegion.measurableSet)
    (fun t _ t' _ other => disjoint_tile h_pos other)
    fun t t_mem => integrable.mono_set (inside t (Finset.mem_filter.mp t_mem).2)]
  refine setIntegral_mono_set integrable (.of_forall fun x => add_nonneg (nonneg x) η_nonneg)
    (.of_forall (iUnion₂_subset fun t t_mem => inside t (Finset.mem_filter.mp t_mem).2))

/-- **The face on a side of a site.** -/
def sideOf (g : FluidGrid ℝ) (t : g.shape.Sites) (d : Direction) : g.shape.Face :=
  ⟨d.1, if d.2 then g.shape.upperFace d.1 t else g.shape.lowerFace d.1 t⟩

/-- **A face that carries flow is on a side of a fluid site**, where no solid stands beside it. -/
theorem exists_side (deep : ∀ axis, 1 < g.shape.dim axis) {x : g.shape.Face} (clear : g.isClear x) :
    ∃ t d, g.fluid t ∧ g.sideOf t d = x := by
  obtain ⟨axis, i⟩ := x
  unfold isClear at clear
  rw [Bool.and_eq_true] at clear
  cases above : g.shape.upperSite axis i with
  | some t =>
    refine ⟨t, (axis, false), by simpa [above] using clear.2, ?_⟩
    simp [sideOf, (Shape.upperSite_eq_some g.shape).mp above]
  | none =>
    cases below : g.shape.lowerSite axis i with
    | some t =>
      refine ⟨t, (axis, true), by simpa [below] using clear.1, ?_⟩
      simp [sideOf, (Shape.lowerSite_eq_some g.shape).mp below]
    | none =>
      exfalso
      have wide := deep axis
      obtain ⟨⟨a, a_lt⟩, ⟨b, b_lt⟩, ⟨e, e_lt⟩⟩ := i
      fin_cases axis <;> simp [Shape.upperSite, Shape.lowerSite, Shape.siteOf, Shape.faceDim,
        Lattice.coordinate, Shape.dim] at above below a_lt b_lt e_lt wide <;> grind

/-- The middle of a side of a site is in the closed box of the site. -/
theorem onFace_sideOf_mem (h_pos : ∀ axis, 0 < g.h axis) (t : g.shape.Sites) (d : Direction)
    (θ : Fin 3 → I) : g.onFace o (g.sideOf t d) θ ∈ closure (g.tile o t) := by
  obtain ⟨axis, _ | _⟩ := d
  · exact placeIn_mem_closure_tile h_pos t _
  · simp only [sideOf, ↓reduceIte, onFace_upperFace]
    exact placeIn_mem_closure_tile h_pos t _

/-- **A sum over the faces is at most six integrals over the region**, and what the field changes
over one site. -/
theorem sum_faces_le (h_pos : ∀ axis, 0 < g.h axis) (deep : ∀ axis, 1 < g.shape.dim axis)
    (clear : ∀ x, g.carries x → g.isClear x) (inside : ∀ t, g.fluid t → g.tile o t ⊆ Ω)
    (bounded : Bornology.IsBounded Ω) (continuous : ContinuousOn f (closure Ω))
    (nonneg : ∀ x, 0 ≤ f x) (η_nonneg : 0 ≤ η) (near : ∀ x ∈ closure Ω, ∀ y ∈ closure Ω,
      dist x y ≤ ∑ axis, g.h axis → |f x - f y| ≤ η) :
    (∏ axis, g.h axis) * ∑ x, (if g.carries x then f (g.onFace o x middle) else 0) ≤
      6 * ∫ x in Ω, f x + η ∂volume := by
  have volume_nonneg : 0 ≤ ∏ axis, g.h axis := Finset.prod_nonneg fun a _ => (h_pos a).le
  have six : ((Fintype.card Direction : ℕ) : ℝ) = 6 := by simp [Direction, Fintype.card_prod]
  let F (x : g.shape.Face) : ℝ := f (g.onFace o x middle)
  have each (x : g.shape.Face) : (if g.carries x then F x else 0) ≤
      ∑ d, ∑ t, if g.fluid t ∧ g.sideOf t d = x then F x else 0 := by
    have rest (d : Direction) (t : g.shape.Sites) :
        0 ≤ if g.fluid t ∧ g.sideOf t d = x then F x else 0 := by
      split_ifs
      exacts [nonneg _, le_rfl]
    split_ifs with carries
    · obtain ⟨t, d, fluid, side⟩ := exists_side deep (clear x carries)
      refine le_trans ?_ (Finset.single_le_sum (fun d _ => Finset.sum_nonneg fun t _ => rest d t)
        (Finset.mem_univ d))
      refine le_trans ?_ (Finset.single_le_sum (fun t _ => rest d t) (Finset.mem_univ t))
      simp [fluid, side]
    · exact Finset.sum_nonneg fun d _ => Finset.sum_nonneg fun t _ => rest d t
  have swapped : ∑ x, ∑ d, ∑ t, (if g.fluid t ∧ g.sideOf t d = x then F x else 0) =
      ∑ d, ∑ t, if g.fluid t then F (g.sideOf t d) else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => ?_
    by_cases fluid : g.fluid t <;> simp [fluid]
  calc _ ≤ (∏ axis, g.h axis) * ∑ d, ∑ t, if g.fluid t then F (g.sideOf t d) else 0 := by
        rw [← swapped]
        exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => each x) volume_nonneg
    _ = ∑ d, (∏ axis, g.h axis) * ∑ t, if g.fluid t then F (g.sideOf t d) else 0 :=
        Finset.mul_sum _ _ _
    _ ≤ ∑ _ : Direction, ∫ x in Ω, f x + η ∂volume := Finset.sum_le_sum fun d _ =>
        sum_sites_le h_pos inside bounded continuous nonneg η_nonneg near
          fun t => onFace_sideOf_mem h_pos t d middle
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, six]

end MicroSimulator.FluidGrid
