module

public import MicroSimulator.Device.Basic /- Device, IsRegular -/
public import Mathlib.Analysis.Convex.Measure /- the sides of a convex set have no volume -/
public import Mathlib.MeasureTheory.Integral.DivergenceTheorem /- the theorem for a box of ℝⁿ -/
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace /- the volume of ℝ³ -/

/-!
# A box is a regular device

`Device` calls a device *regular* when the divergence theorem holds for it,

  `∫_Ω div F = ∫_{∂Ω} ⟪F, n⟫ dA`,

and the balances of `Flow.Stokes.Equation` and `Transport.Equation` over a whole device rest on that
property. This module proves it for a box, the shape of a straight channel.

The *open box* with corners `a < b` is the set of points with `a_i < x_i < b_i` on every axis.
Its boundary is six faces. The face across axis `i` at the coordinate `c` is parametrized by the
two remaining coordinates `y`, and its *area measure* is the Lebesgue measure of `y` carried to
the face. The area measure of the box is the sum of the six. The *outward normal* is `e_i` on the
far face of axis `i` and `-e_i` on the near face.

The proof has two halves.

1. *In coordinates.* Mathlib proves the divergence theorem for a box of `ℝⁿ` as the space of
   functions `Fin n → ℝ`: the integral of the divergence is the sum over the axes of the integral
   of the field's component over the far face less that over the near face. A field on `ℝ³` is
   read in coordinates, where its divergence is the divergence of `Calculus`, its derivative is
   carried by the coordinate map, and its integral over the box is the same, because the
   coordinate map preserves volume.
2. *On the boundary.* The pairing `⟪F, n⟫` integrated against the area measure is a sum over the
   six faces. On the open far face of axis `i` every other coordinate is strictly inside the box,
   so the normal there is exactly `e_i` and the pairing is the component `F_i`; on the near face
   it is `-F_i`. The open face and the closed face differ by their edges, which have no area.

The two halves give the same sum.

The normal is defined at every point of space as a sum over the axes, so that at an edge, where
two faces meet, it is the sum of the two normals. No normal is right there, and the choice does
not matter: the area measure gives the edges no area.
-/

@[expose] public section

open MeasureTheory Set
open scoped RealInnerProductSpace

namespace MicroSimulator

/-- **The coordinates** of a point of `ℝ³`, as a continuous linear equivalence with
`Fin 3 → ℝ`. -/
noncomputable abbrev toCoordinates : ℝ³ ≃L[ℝ] (Fin 3 → ℝ) :=
  PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)

/-- **The open box** with opposite corners `a` and `b`: the points with `a_i < x_i < b_i` on
every axis. -/
def boxRegion (a b : Fin 3 → ℝ) : Set ℝ³ := {x | ∀ i, a i < x i ∧ x i < b i}

variable {a b : Fin 3 → ℝ}

/-- The open box is the product of the open intervals, read in coordinates. -/
theorem boxRegion_eq_preimage :
    boxRegion a b = toCoordinates ⁻¹' (pi univ fun i => Ioo (a i) (b i)) := by
  ext x
  simp [boxRegion, toCoordinates]

/-- The closure of the open box is the closed box. -/
theorem closure_boxRegion (ordered : ∀ i, a i < b i) :
    closure (boxRegion a b) = toCoordinates ⁻¹' Icc a b := by
  have through := (toCoordinates.toHomeomorph.preimage_closure
    (pi univ fun i => Ioo (a i) (b i))).symm
  have closed : closure (pi univ fun i => Ioo (a i) (b i)) = Icc a b := by
    rw [closure_pi_set]
    ext x
    simp [closure_Ioo (ordered _).ne, Pi.le_def]
  rw [boxRegion_eq_preimage]
  exact through.trans (by rw [closed]; rfl)

/-- **The volume of a box** is the product of its sides. -/
theorem volume_boxRegion : volume (boxRegion a b) = ∏ i, ENNReal.ofReal (b i - a i) := by
  have preimage : (WithLp.ofLp : ℝ³ → Fin 3 → ℝ) ⁻¹' pi univ (fun i => Ioo (a i) (b i)) =
      boxRegion a b := by
    ext x
    simp [boxRegion]
  rw [← preimage, (PiLp.volume_preserving_ofLp (Fin 3)).measure_preimage
    (MeasurableSet.univ_pi fun _ => measurableSet_Ioo).nullMeasurableSet, Real.volume_pi_Ioo]

/-- The open box is open. -/
theorem isOpen_boxRegion : IsOpen (boxRegion a b) := by
  rw [boxRegion_eq_preimage]
  exact (isOpen_set_pi finite_univ fun i _ => isOpen_Ioo).preimage toCoordinates.continuous

/-- Its sides have no volume. -/
theorem volume_frontier_boxRegion : volume (frontier (boxRegion a b)) = 0 := by
  have convex : Convex ℝ (boxRegion a b) := by
    rw [boxRegion_eq_preimage]
    exact (convex_pi fun i _ => convex_Ioo _ _).linear_preimage toCoordinates.toLinearMap
  exact convex.addHaar_frontier _

/-- A box is bounded. -/
theorem isBounded_boxRegion (a b : Fin 3 → ℝ) : Bornology.IsBounded (boxRegion a b) := by
  have cube : Bornology.IsBounded (WithLp.ofLp ⁻¹' Icc a b : Set ℝ³) :=
    (PiLp.antilipschitzWith_ofLp 2 fun _ : Fin 3 => ℝ).isBounded_preimage
      (Metric.isBounded_Icc a b)
  exact cube.subset fun x inside => ⟨fun axis => (inside axis).1.le, fun axis => (inside axis).2.le⟩

/-- **The divergence theorem for a box, in coordinates.** The integral of the divergence over the
box is the sum, over the three axes, of the integral of that component of the field over the far
face less its integral over the near face. -/
theorem box_divergence (ordered : ∀ i, a i < b i) (F : ℝ³ → ℝ³)
    (smooth : ContDiffOn ℝ 1 F (boxRegion a b))
    (continuous_F : ContinuousOn F (closure (boxRegion a b)))
    (integrable : IntegrableOn (fun x => div F x) (boxRegion a b)) :
    ∫ x in boxRegion a b, div F x =
      ∑ i : Fin 3,
        ((∫ y in Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
            F (toCoordinates.symm (i.insertNth (b i) y)) i)
          - ∫ y in Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
            F (toCoordinates.symm (i.insertNth (a i) y)) i) := by
  set f : (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun x => toCoordinates (F (toCoordinates.symm x)) with f_def
  set f' : (Fin 3 → ℝ) → (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) := fun x =>
    (toCoordinates : ℝ³ →L[ℝ] (Fin 3 → ℝ)).comp
      ((fderiv ℝ F (toCoordinates.symm x)).comp
        (toCoordinates.symm : (Fin 3 → ℝ) →L[ℝ] ℝ³)) with f'_def
  have open_box : IsOpen (boxRegion a b) := isOpen_boxRegion
  have Hc : ContinuousOn f (Icc a b) := by
    apply toCoordinates.continuous.comp_continuousOn
    apply continuous_F.comp toCoordinates.symm.continuous.continuousOn
    intro x x_in
    rw [closure_boxRegion ordered]
    change toCoordinates (toCoordinates.symm x) ∈ Icc a b
    rw [toCoordinates.apply_symm_apply]
    exact x_in
  have Hd : ∀ x ∈ (pi univ fun i => Ioo (a i) (b i)) \ (∅ : Set (Fin 3 → ℝ)),
      HasFDerivAt f (f' x) x := by
    intro x x_in
    have inside : toCoordinates.symm x ∈ boxRegion a b := by
      rw [boxRegion_eq_preimage]
      simpa using x_in.1
    have differentiable : DifferentiableAt ℝ F (toCoordinates.symm x) :=
      ((smooth.contDiffAt (open_box.mem_nhds inside)).differentiableAt one_ne_zero)
    exact (toCoordinates : ℝ³ →L[ℝ] (Fin 3 → ℝ)).hasFDerivAt.comp x
      (differentiable.hasFDerivAt.comp x (toCoordinates.symm : (Fin 3 → ℝ) →L[ℝ] ℝ³).hasFDerivAt)
  have div_eq : ∀ x, (∑ i, f' x (Pi.single i 1) i) = div F (toCoordinates.symm x) := by
    intro x
    unfold div
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [f'_def, toCoordinates]
  have preserving : MeasurePreserving (toCoordinates.symm : (Fin 3 → ℝ) → ℝ³) :=
    PiLp.volume_preserving_toLp (Fin 3)
  have embedding : MeasurableEmbedding (toCoordinates.symm : (Fin 3 → ℝ) → ℝ³) :=
    toCoordinates.symm.toHomeomorph.measurableEmbedding
  have preimage : (toCoordinates.symm : (Fin 3 → ℝ) → ℝ³) ⁻¹' boxRegion a b =
      pi univ fun i => Ioo (a i) (b i) := by
    ext x
    simp [boxRegion, toCoordinates]
  have transfer : ∀ g : ℝ³ → ℝ, ∫ x in boxRegion a b, g x =
      ∫ y in Icc a b, g (toCoordinates.symm y) := by
    intro g
    rw [← preserving.setIntegral_preimage_emb embedding g (boxRegion a b), preimage]
    exact setIntegral_congr_set Measure.univ_pi_Ioo_ae_eq_Icc
  have Hi : IntegrableOn (fun x => ∑ i, f' x (Pi.single i 1) i) (Icc a b) := by
    simp only [div_eq]
    have moved := (preserving.integrableOn_comp_preimage embedding).mpr integrable
    rw [preimage] at moved
    exact moved.congr_set_ae Measure.univ_pi_Ioo_ae_eq_Icc.symm
  have main := integral_divergence_of_hasFDerivAt_off_countable a b (fun i => (ordered i).le) f f' ∅
    countable_empty Hc Hd Hi
  simp only [div_eq] at main
  rw [transfer, main]
  rfl


/-- **A point of a face.** The point whose coordinate along axis `i` is `c` and whose other two
coordinates are `y`. -/
noncomputable def facePoint (i : Fin 3) (c : ℝ) (y : Fin 2 → ℝ) : ℝ³ :=
  toCoordinates.symm (i.insertNth c y)

/-- **The open face** across axis `i`, in the two coordinates that remain. -/
def openFace (a b : Fin 3 → ℝ) (i : Fin 3) : Set (Fin 2 → ℝ) :=
  pi univ fun j => Ioo (a (i.succAbove j)) (b (i.succAbove j))

/-- **The area measure of a box.** On each of the six faces, the Lebesgue measure of the face's
two coordinates, carried to the face. -/
noncomputable def boxArea (a b : Fin 3 → ℝ) : Measure ℝ³ :=
  ∑ i : Fin 3, (Measure.map (facePoint i (b i)) (volume.restrict (openFace a b i))
    + Measure.map (facePoint i (a i)) (volume.restrict (openFace a b i)))

/-- **The outward normal of a box.** On the far face of axis `j` it is `e_j`, and on the near
face `-e_j`. On an edge, where two faces meet, it is the sum of theirs; the edges have no area. -/
noncomputable def boxNormal (a b : Fin 3 → ℝ) (x : ℝ³) : ℝ³ :=
  ∑ j : Fin 3, ((if x j = b j then (1 : ℝ) else 0) - (if x j = a j then (1 : ℝ) else 0)) •
    EuclideanSpace.single j (1 : ℝ)

/-- A point of a face has the face's coordinate along the face's axis. -/
theorem facePoint_apply_same (i : Fin 3) (c : ℝ) (y : Fin 2 → ℝ) : facePoint i c y i = c := by
  simp [facePoint, toCoordinates]

/-- A point of a face has its two coordinates along the other axes. -/
theorem facePoint_apply_succAbove (i : Fin 3) (c : ℝ) (y : Fin 2 → ℝ) (j : Fin 2) :
    facePoint i c y (i.succAbove j) = y j := by
  simp [facePoint, toCoordinates]

/-- A face is carried into space by a measurable embedding. -/
theorem measurableEmbedding_facePoint (i : Fin 3) (c : ℝ) :
    MeasurableEmbedding (facePoint i c) := by
  have inserted : MeasurableEmbedding (fun y : Fin 2 → ℝ => (i.insertNth c y : Fin 3 → ℝ)) := by
    apply Topology.IsClosedEmbedding.measurableEmbedding
    apply Function.LeftInverse.isClosedEmbedding
      (f := fun p : Fin 3 → ℝ => fun j => p (i.succAbove j))
    · intro y
      funext j
      simp
    · exact continuous_pi fun j => continuous_apply _
    · exact continuous_const.finInsertNth i continuous_id
  exact toCoordinates.symm.toHomeomorph.measurableEmbedding.comp inserted

/-- **Of a rectangle in a side of a box** no more area lies in the boundary than its two edges
span. -/
theorem boxArea_rectangle_le (ordered : ∀ i, a i < b i) {i : Fin 3} {c : ℝ}
    (side : c = a i ∨ c = b i) (low high : Fin 2 → ℝ) :
    boxArea a b {x | x i = c ∧ ∀ j, low j ≤ x (i.succAbove j) ∧ x (i.succAbove j) ≤ high j} ≤
      ∏ j, ENNReal.ofReal (high j - low j) := by
  set S := {x : ℝ³ | x i = c ∧ ∀ j, low j ≤ x (i.succAbove j) ∧ x (i.succAbove j) ≤ high j}
  have on_face (k : Fin 3) (d : ℝ) :
      Measure.map (facePoint k d) (volume.restrict (openFace a b k)) S =
        volume (facePoint k d ⁻¹' S ∩ openFace a b k) := by
    rw [(measurableEmbedding_facePoint k d).map_apply]
    exact Measure.restrict_apply' (MeasurableSet.univ_pi fun _ => measurableSet_Ioo)
  have other {k : Fin 3} (ne : k ≠ i) (d : ℝ) : facePoint k d ⁻¹' S ∩ openFace a b k = ∅ := by
    refine eq_empty_of_forall_notMem fun y ⟨y_mem, inside⟩ => ?_
    obtain ⟨m, rfl⟩ := Fin.exists_succAbove_eq ne.symm
    have on : y m = c := (facePoint_apply_succAbove k d y m).symm.trans y_mem.1
    have between := inside m (mem_univ m)
    rcases side with rfl | rfl
    exacts [between.1.ne' on, between.2.ne on]
  have same (d : ℝ) : volume (facePoint i d ⁻¹' S ∩ openFace a b i) ≤
      ∏ j, ENNReal.ofReal (high j - low j) := by
    rw [← Real.volume_Icc_pi]
    refine measure_mono fun y y_mem => ⟨fun j => ?_, fun j => ?_⟩
    · exact (y_mem.1.2 j).1.trans_eq (facePoint_apply_succAbove i d y j)
    · exact (facePoint_apply_succAbove i d y j).symm.trans_le (y_mem.1.2 j).2
  have beyond {d : ℝ} (ne : d ≠ c) : facePoint i d ⁻¹' S ∩ openFace a b i = ∅ :=
    eq_empty_of_forall_notMem fun y y_mem =>
      ne ((facePoint_apply_same i d y).symm.trans y_mem.1.1)
  rw [boxArea, Measure.finsetSum_apply, Finset.sum_eq_single i (fun k _ ne => by
    rw [Measure.add_apply, on_face, on_face, other ne, other ne, measure_empty, add_zero])
    (by simp), Measure.add_apply, on_face, on_face]
  rcases side with rfl | rfl
  · rw [beyond (ordered i).ne', measure_empty, zero_add]
    exact same _
  · rw [beyond (ordered i).ne, measure_empty, add_zero]
    exact same _

/-- **On an open far face the normal is the unit vector of the face's axis.** -/
theorem inner_boxNormal_front (ordered : ∀ i, a i < b i) (i : Fin 3) {y : Fin 2 → ℝ}
    (y_in : y ∈ openFace a b i) (v : ℝ³) :
    ⟪v, boxNormal a b (facePoint i (b i) y)⟫ = v i := by
  have others : ∀ j, j ≠ i →
      facePoint i (b i) y j ≠ b j ∧ facePoint i (b i) y j ≠ a j := by
    intro j j_ne
    obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq j_ne
    rw [facePoint_apply_succAbove]
    have inside := y_in k (mem_univ k)
    exact ⟨inside.2.ne, inside.1.ne'⟩
  unfold boxNormal
  rw [inner_sum, Finset.sum_eq_single i]
  · rw [facePoint_apply_same]
    simp [(ordered i).ne', EuclideanSpace.inner_single_right]
  · intro j _ j_ne
    simp [(others j j_ne).1, (others j j_ne).2]
  · simp

/-- **On an open near face the normal is the negative unit vector of the face's axis.** -/
theorem inner_boxNormal_back (ordered : ∀ i, a i < b i) (i : Fin 3) {y : Fin 2 → ℝ}
    (y_in : y ∈ openFace a b i) (v : ℝ³) :
    ⟪v, boxNormal a b (facePoint i (a i) y)⟫ = -v i := by
  have others : ∀ j, j ≠ i →
      facePoint i (a i) y j ≠ b j ∧ facePoint i (a i) y j ≠ a j := by
    intro j j_ne
    obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq j_ne
    rw [facePoint_apply_succAbove]
    have inside := y_in k (mem_univ k)
    exact ⟨inside.2.ne, inside.1.ne'⟩
  unfold boxNormal
  rw [inner_sum, Finset.sum_eq_single i]
  · rw [facePoint_apply_same]
    simp [(ordered i).ne, EuclideanSpace.inner_single_right]
  · intro j _ j_ne
    simp [(others j j_ne).1, (others j j_ne).2]
  · simp

/-- A point of a closed face lies in the closed box. -/
theorem facePoint_mem_closure (ordered : ∀ i, a i < b i) (i : Fin 3) {c : ℝ}
    (c_in : c ∈ Icc (a i) (b i)) {y : Fin 2 → ℝ}
    (y_in : y ∈ Icc (a ∘ i.succAbove) (b ∘ i.succAbove)) :
    facePoint i c y ∈ closure (boxRegion a b) := by
  rw [closure_boxRegion ordered]
  change toCoordinates (toCoordinates.symm (i.insertNth c y)) ∈ Icc a b
  rw [toCoordinates.apply_symm_apply]
  exact Fin.insertNth_mem_Icc.mpr ⟨c_in, y_in⟩

/-- A face is carried into space continuously. -/
theorem continuous_facePoint (i : Fin 3) (c : ℝ) : Continuous (facePoint i c) :=
  toCoordinates.symm.continuous.comp (continuous_const.finInsertNth i continuous_id)

/-- **One face of the box.** The field's pairing with the normal can be integrated over the face,
and its integral is the signed integral of the component of the field along the face's axis. -/
theorem face_integral (ordered : ∀ i, a i < b i) (F : ℝ³ → ℝ³)
    (continuous_F : ContinuousOn F (closure (boxRegion a b))) (i : Fin 3) {c : ℝ}
    (c_in : c ∈ Icc (a i) (b i)) (sign : ℝ)
    (normal : ∀ y ∈ openFace a b i, ∀ v : ℝ³,
      ⟪v, boxNormal a b (facePoint i c y)⟫ = sign * v i) :
    Integrable (fun x => ⟪F x, boxNormal a b x⟫)
        (Measure.map (facePoint i c) (volume.restrict (openFace a b i))) ∧
      ∫ x, ⟪F x, boxNormal a b x⟫ ∂Measure.map (facePoint i c) (volume.restrict (openFace a b i)) =
        sign * ∫ y in Icc (a ∘ i.succAbove) (b ∘ i.succAbove), F (facePoint i c y) i := by
  have embedding := measurableEmbedding_facePoint i c
  have measurable_face : MeasurableSet (openFace a b i) :=
    MeasurableSet.univ_pi fun _ => measurableSet_Ioo
  have open_subset : openFace a b i ⊆ Icc (a ∘ i.succAbove) (b ∘ i.succAbove) := by
    intro y y_in
    exact ⟨fun j => (y_in j (mem_univ j)).1.le, fun j => (y_in j (mem_univ j)).2.le⟩
  have continuous_component :
      ContinuousOn (fun y => F (facePoint i c y) i) (Icc (a ∘ i.succAbove) (b ∘ i.succAbove)) := by
    have composed : ContinuousOn (fun y => F (facePoint i c y))
        (Icc (a ∘ i.succAbove) (b ∘ i.succAbove)) :=
      continuous_F.comp (continuous_facePoint i c).continuousOn
        fun y y_in => facePoint_mem_closure ordered i c_in y_in
    exact (EuclideanSpace.proj i : ℝ³ →L[ℝ] ℝ).continuous.comp_continuousOn composed
  have integrable_component : IntegrableOn (fun y => sign * F (facePoint i c y) i)
      (openFace a b i) :=
    ((continuous_component.integrableOn_Icc).mono_set open_subset).const_mul sign
  have on_face : EqOn (fun y => ⟪F (facePoint i c y), boxNormal a b (facePoint i c y)⟫)
      (fun y => sign * F (facePoint i c y) i) (openFace a b i) :=
    fun y y_in => normal y y_in _
  constructor
  · rw [embedding.integrable_map_iff]
    exact integrable_component.congr_fun on_face.symm measurable_face
  · rw [embedding.integral_map, setIntegral_congr_fun measurable_face on_face,
      integral_const_mul]
    congr 1
    exact setIntegral_congr_set Measure.univ_pi_Ioo_ae_eq_Icc

/-- **The flux through the boundary of a box** is the sum, over the three axes, of the integral of
that component of the field over the far face less its integral over the near face. -/
theorem integral_boxArea (ordered : ∀ i, a i < b i) (F : ℝ³ → ℝ³)
    (continuous_F : ContinuousOn F (closure (boxRegion a b))) :
    ∫ x, ⟪F x, boxNormal a b x⟫ ∂boxArea a b =
      ∑ i : Fin 3,
        ((∫ y in Icc (a ∘ i.succAbove) (b ∘ i.succAbove), F (facePoint i (b i) y) i)
          - ∫ y in Icc (a ∘ i.succAbove) (b ∘ i.succAbove), F (facePoint i (a i) y) i) := by
  have front := fun i => face_integral ordered F continuous_F i (right_mem_Icc.mpr (ordered i).le) 1
    fun y y_in v => by rw [inner_boxNormal_front ordered i y_in, one_mul]
  have back := fun i =>
    face_integral ordered F continuous_F i (left_mem_Icc.mpr (ordered i).le) (-1)
    fun y y_in v => by rw [inner_boxNormal_back ordered i y_in, neg_one_mul]
  unfold boxArea
  rw [integral_finsetSum_measure fun i _ => (front i).1.add_measure (back i).1]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_add_measure (front i).1 (back i).1, (front i).2, (back i).2]
  ring

/-- **The divergence theorem for a box**, `∫_Ω div F = ∫_{∂Ω} ⟪F, n⟫ dA`. -/
theorem integral_div_boxRegion (ordered : ∀ i, a i < b i) (F : ℝ³ → ℝ³)
    (smooth : ContDiffOn ℝ 1 F (boxRegion a b))
    (continuous_F : ContinuousOn F (closure (boxRegion a b)))
    (integrable : IntegrableOn (fun x => div F x) (boxRegion a b)) :
    ∫ x in boxRegion a b, div F x =
      ∫ x, ⟪F x, boxNormal a b x⟫ ∂boxArea a b := by
  rw [integral_boxArea ordered F continuous_F,
    box_divergence ordered F smooth continuous_F integrable]
  rfl

/-- **The device of a box**, with its faces' normals and area, and any ports in its boundary. -/
noncomputable def Device.box {σ : Type*} (a b : Fin 3 → ℝ) (port : σ → Set ℝ³)
    (port_subset : ∀ i, port i ⊆ frontier (boxRegion a b)) : Device σ where
  Ω := boxRegion a b
  port := port
  n := boxNormal a b
  area := boxArea a b
  open_Ω := isOpen_boxRegion
  port_subset := port_subset

/-- **A box is a regular device.** The divergence theorem holds for it. -/
theorem Device.isRegular_box {σ : Type*} (ordered : ∀ i, a i < b i) (port : σ → Set ℝ³)
    (port_subset : ∀ i, port i ⊆ frontier (boxRegion a b)) :
    (Device.box a b port port_subset).IsRegular :=
  fun F smooth continuous_F integrable =>
    integral_div_boxRegion ordered F smooth continuous_F integrable

end MicroSimulator
