module

public import Numerics.Notation /- ℝ³ -/
public import MicroSimulator.Mechanics.Scheme.Contact.Rows /- ContactTouch, StepCell -/
public import MicroSimulator.Mechanics.Scheme.Contact.SurfaceDistance /- planeDistance -/
public import Mathlib.Analysis.InnerProductSpace.PiL2 /- EuclideanSpace.inner_single_right -/

/-!
# The faces that hold a cell in

A cell held *inside* a box or a cylinder is not confined through the signed distance of
`SurfaceDistance`. The contact step asks for *every face*, and the kernel then tests each end of
the cell's centerline against each face of the container on its own. A face that an end is near
becomes one touch, and `stepMakeRow` of `Rows` makes each touch a row, so an end in a corner is
held by every wall that meets there. This module states that path as it is computed.

* *A flat face.* Along one axis a container reaches `extent` either side of its center, and a
  point is offset `d` from the center along that axis. The two faces of the axis have the signs
  `-1` and `1`, and the separation of a cell of radius `r` from the face of sign `s` is

    `extent - s d - r`.

  Its normal is `s` times the unit vector of the axis: out of the container, so out of the cell
  and into the wall. The separation is the distance from the point to the face's plane, on the
  inner side, less the radius. The lesser of the two is `extent - |d| - r`.
* *A box* has the six flat faces of its three axes, taken in the order of the axes and, within
  an axis, the negative face first.
* *A cylinder* about the third axis has three faces, in this order: its side, with the
  separation `R - ρ - r` and the normal that points from the axis to the point, and its two
  ends, which are the flat faces of the third axis with the extent `a`. On the axis, where no
  direction is defined, the normal of the side is the first unit vector.
* *What becomes a touch.* A face whose separation is less than the activation margin. Its point
  is the end of the centerline moved by the radius along the normal, and it has no second cell.
  The ends are taken in order, the negative one first, so a box gives at most twelve touches
  and a cylinder at most six. The kernel holds at most twelve.

The theorems say that this agrees with `SurfaceDistance` and that two ends are enough. A point
is in the container exactly when every face's separation plus the radius is not negative. For a
point in the container the least separation over the faces is the clearance less the radius,
which is the separation the kernel's other path would give its one row from the signed distance.
For a point beyond a wall the two differ: each face keeps its own separation, and the signed
distance becomes the distance to the nearest point of the container. Along the centerline the
separation from a flat face is affine and the separation from a cylinder's side is concave, so
no point of the centerline is nearer a face than the nearer of the two ends is, and testing the
ends tests the cell.

A cell kept *outside* a sphere, a box, or a cylinder goes the other way. The kernel finds the
point of the centerline nearest the body. Where that point is an end, each end that is near
enough gets a row of its own; otherwise one row is made from the signed distance there.
For a sphere that point is found exactly: with `Δ` from the start of the centerline to its end
and `w` from the center of the sphere to the start, it is at the parameter

  `-⟪w, Δ⟫ / ⟪Δ, Δ⟫`,

held to `[0, 1]`, and `norm_segmentPoint_sphereParameter_le` proves that no point of the
centerline is nearer the center. For a box and a cylinder the search is approximate: forty
steps of a ternary search on the signed distance, then a comparison with five fixed candidates,
and for a cylinder with up to two more. It is stated here as `searchParameter` and
`cylinderSearchParameter`, and nothing is proved of it.

Where a kernel tests a length against its degeneracy tolerance, this module tests against zero.
The kernel also gives every touch of a container the constraint's whole weight; the contact step
does not read the weight, and it is not stated here.

The engine computes the faces in `external_container_faces`, which `external_evaluate` calls for
a box or a cylinder that holds its cells inside when every face is asked for, the search in
`external_segment_minimum`, and the point of a touch in `external_pair_fill`, in
`cpp/cpu/kernels/external_contacts.hpp`, `cpp/cuda/kernels/external_contacts.cuh`, and
`cpp/metal/kernels/external_contacts.metal`.

The engine asks for every face in `step_wall_data` and makes a touch of each record in
`step_touches_fill`, in `cpp/cpu/kernels/contact_step.hpp`, `cpp/cuda/kernels/contact_step.cuh`,
and `cpp/metal/kernels/contact_step_kernels.metal`.
-/

@[expose] public section

open scoped RealInnerProductSpace

namespace MicroSimulator

open Numerics

section Face

variable {extent d e r t : ℝ} {δ y : ℝ³} {axis : Fin 3} {side : Fin 2}

/-- **The sign of a face**: minus one for the face on the negative side of an axis and one for
the face on the positive side. The engine computes it in `external_container_faces`. -/
def faceSign (side : Fin 2) : ℝ :=
  if side = 0 then -1 else 1

/-- **The separation of a cell from a flat face**, `extent - s d - r`: the container reaches
`extent` along the axis, the point is offset `d` along it, and the cell has the radius `r`. The
engine computes it in `external_container_faces`, for the faces of a box and the ends of a
cylinder. -/
def faceSeparation (extent d r : ℝ) (side : Fin 2) : ℝ :=
  extent - faceSign side * d - r

/-- **The normal of a flat face**, out of the container: the sign of the face along its axis.
The engine computes it in `external_container_faces`. -/
noncomputable def faceNormal (axis : Fin 3) (side : Fin 2) : ℝ³ :=
  EuclideanSpace.single axis (faceSign side)

/-- **The point where a face meets its axis**, in the offset from the container's center. The
engine does not compute it; the face is the plane through it with the face's normal. -/
noncomputable def wallPoint (extent : ℝ) (axis : Fin 3) (side : Fin 2) : ℝ³ :=
  EuclideanSpace.single axis (faceSign side * extent)

/-- The sign of a face squares to one. -/
theorem faceSign_mul_self (side : Fin 2) : faceSign side * faceSign side = 1 := by
  unfold faceSign
  split_ifs <;> norm_num

/-- The separation from the face on the negative side is `extent + d - r`. -/
theorem faceSeparation_zero (extent d r : ℝ) : faceSeparation extent d r 0 = extent + d - r := by
  simp [faceSeparation, faceSign]

/-- The separation from the face on the positive side is `extent - d - r`. -/
theorem faceSeparation_one (extent d r : ℝ) : faceSeparation extent d r 1 = extent - d - r := by
  simp [faceSeparation, faceSign]

/-- **The normal of a flat face is a unit vector.** -/
theorem norm_faceNormal (axis : Fin 3) (side : Fin 2) : ‖faceNormal axis side‖ = 1 := by
  have unit : |faceSign side| = 1 := by
    unfold faceSign
    split_ifs <;> norm_num
  rw [faceNormal, PiLp.norm_single, Real.norm_eq_abs, unit]

/-- **A face's separation is the distance to its plane, less the radius.** The signed distance
of `planeDistance` is taken along the normal out of the container, so it is negative inside. -/
theorem faceSeparation_eq_planeDistance (extent r : ℝ) (δ : ℝ³) (axis : Fin 3) (side : Fin 2) :
    faceSeparation extent (δ axis) r side =
      -planeDistance (wallPoint extent axis side) (faceNormal axis side) δ - r := by
  have square := faceSign_mul_self side
  have along : planeDistance (wallPoint extent axis side) (faceNormal axis side) δ =
      faceSign side * (δ axis - faceSign side * extent) := by
    unfold planeDistance wallPoint faceNormal
    rw [EuclideanSpace.inner_single_right]
    simp
  rw [along]
  unfold faceSeparation
  linear_combination (-extent) * square

/-- **No point of a face's plane is nearer than the separation plus the radius.** -/
theorem faceSeparation_add_le
    (on_face : planeDistance (wallPoint extent axis side) (faceNormal axis side) y = 0) :
    faceSeparation extent (δ axis) r side + r ≤ ‖δ - y‖ := by
  have nearest := abs_planeDistance_le (x := δ) (norm_faceNormal axis side) on_face
  have size := neg_le_abs (planeDistance (wallPoint extent axis side) (faceNormal axis side) δ)
  rw [faceSeparation_eq_planeDistance]
  linarith

/-- **The lesser separation of the two faces of an axis** is `extent - |d| - r`. -/
theorem min_faceSeparation (extent d r : ℝ) :
    min (faceSeparation extent d r 0) (faceSeparation extent d r 1) = extent - |d| - r := by
  rw [faceSeparation_zero, faceSeparation_one]
  rcases le_total 0 d with nonneg | nonpos
  · rw [abs_of_nonneg nonneg, min_eq_right (by linarith)]
  · rw [abs_of_nonpos nonpos, min_eq_left (by linarith)]
    ring

/-- **A point is between the two faces of an axis** exactly when the separation of each, plus
the radius, is not negative. -/
theorem faceSeparation_add_nonneg_iff :
    (∀ side, 0 ≤ faceSeparation extent d r side + r) ↔ |d| ≤ extent := by
  constructor
  · intro between
    have negative := between 0
    have positive := between 1
    rw [faceSeparation_zero] at negative
    rw [faceSeparation_one] at positive
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · intro within side
    obtain ⟨lower, upper⟩ := abs_le.mp within
    fin_cases side
    · change 0 ≤ faceSeparation extent d r 0 + r
      rw [faceSeparation_zero]
      linarith
    · change 0 ≤ faceSeparation extent d r 1 + r
      rw [faceSeparation_one]
      linarith

/-- **Two ends are enough for a flat face.** The separation is affine along a segment, so at
no point of the segment is it less than at the nearer of the two ends. -/
theorem min_faceSeparation_le_segment (t_nonneg : 0 ≤ t) (t_le_one : t ≤ 1) :
    min (faceSeparation extent d r side) (faceSeparation extent e r side) ≤
      faceSeparation extent (d + t * (e - d)) r side := by
  have affine : faceSeparation extent (d + t * (e - d)) r side =
      (1 - t) * faceSeparation extent d r side + t * faceSeparation extent e r side := by
    unfold faceSeparation
    ring
  rw [affine]
  rcases le_total (faceSeparation extent d r side) (faceSeparation extent e r side)
    with first | second
  · rw [min_eq_left first]
    nlinarith [mul_nonneg t_nonneg (sub_nonneg.mpr first)]
  · rw [min_eq_right second]
    nlinarith [mul_nonneg (sub_nonneg.mpr t_le_one) (sub_nonneg.mpr second)]

end Face

section Box

variable {half δ : ℝ³} {r : ℝ}

/-- **The faces of a box**, in the order the kernel takes them: the axes in order and, for
each, the negative face and then the positive. The engine enumerates them in
`external_container_faces`. -/
def boxFaces : List (Fin 3 × Fin 2) :=
  [(0, 0), (0, 1), (1, 0), (1, 1), (2, 0), (2, 1)]

/-- **A point is in a box** exactly when the separation of every face, plus the radius, is not
negative. -/
theorem forall_faceSeparation_add_nonneg_iff :
    (∀ axis side, 0 ≤ faceSeparation (half axis) (δ axis) r side + r) ↔
      ∀ axis, |δ axis| ≤ half axis :=
  forall_congr' fun _ => faceSeparation_add_nonneg_iff

/-- **The least separation over the faces of a box is the clearance less the radius.** -/
theorem boxClearance_sub_eq_min (half δ : ℝ³) (r : ℝ) :
    boxClearance half δ - r =
      min (min (faceSeparation (half 0) (δ 0) r 0) (faceSeparation (half 0) (δ 0) r 1))
        (min (min (faceSeparation (half 1) (δ 1) r 0) (faceSeparation (half 1) (δ 1) r 1))
          (min (faceSeparation (half 2) (δ 2) r 0) (faceSeparation (half 2) (δ 2) r 1))) := by
  rw [min_faceSeparation, min_faceSeparation, min_faceSeparation, min_sub_sub_right,
    min_sub_sub_right]
  rfl

/-- **No face of a box is nearer than the clearance less the radius.** -/
theorem boxClearance_sub_le_faceSeparation (half δ : ℝ³) (r : ℝ) (axis : Fin 3) (side : Fin 2) :
    boxClearance half δ - r ≤ faceSeparation (half axis) (δ axis) r side := by
  have least : boxClearance half δ ≤ half axis - |δ axis| := by
    unfold boxClearance
    fin_cases axis
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (min_le_left _ _)
    · exact (min_le_right _ _).trans (min_le_right _ _)
  have lesser := min_faceSeparation (half axis) (δ axis) r
  have nearer : min (faceSeparation (half axis) (δ axis) r 0)
      (faceSeparation (half axis) (δ axis) r 1) ≤ faceSeparation (half axis) (δ axis) r side := by
    fin_cases side
    · exact min_le_left _ _
    · exact min_le_right _ _
  linarith

/-- **The signed distance to a box**: outside, the distance to the nearest point of the box;
otherwise the negative of the clearance. The engine computes it in `external_surface`, which
tests the distance against its degeneracy tolerance where this tests against zero. -/
noncomputable def boxDistance (half δ : ℝ³) : ℝ :=
  if 0 < ‖δ - boxNearest half δ‖ then ‖δ - boxNearest half δ‖ else -boxClearance half δ

/-- **Inside a box the signed distance is the negative of the clearance.** -/
theorem boxDistance_of_inside (inside : ∀ axis, |δ axis| ≤ half axis) :
    boxDistance half δ = -boxClearance half δ := by
  have held : boxNearest half δ = δ := by
    ext axis
    obtain ⟨lower, upper⟩ := abs_le.mp (inside axis)
    change max (-half axis) (min (half axis) (δ axis)) = δ axis
    rw [min_eq_right upper, max_eq_right lower]
  unfold boxDistance
  simp only [held, sub_self, norm_zero, lt_self_iff_false, ↓reduceIte]

/-- **The two paths agree inside a box.** The separation the kernel takes from the signed
distance where not every face is asked for, `-distance - r`, is the least separation over the
faces. -/
theorem neg_boxDistance_sub_eq_min (inside : ∀ axis, |δ axis| ≤ half axis) (r : ℝ) :
    -boxDistance half δ - r =
      min (min (faceSeparation (half 0) (δ 0) r 0) (faceSeparation (half 0) (δ 0) r 1))
        (min (min (faceSeparation (half 1) (δ 1) r 0) (faceSeparation (half 1) (δ 1) r 1))
          (min (faceSeparation (half 2) (δ 2) r 0) (faceSeparation (half 2) (δ 2) r 1))) := by
  rw [boxDistance_of_inside inside, neg_neg, boxClearance_sub_eq_min]

end Box

section Cylinder

variable {R a r t : ℝ} {δ ε y : ℝ³}

/-- **The separation of a cell from a cylinder's side**, `R - ρ - r`. The engine computes it in
`external_container_faces`. -/
noncomputable def barrelSeparation (R : ℝ) (δ : ℝ³) (r : ℝ) : ℝ :=
  R - ‖planar δ‖ - r

/-- **The part of an offset across a cylinder's axis, as a vector of space.** -/
noncomputable def radialPart (δ : ℝ³) : ℝ³ :=
  WithLp.toLp 2 ![δ 0, δ 1, 0]

/-- **The normal of a cylinder's side**, from the axis to the point; on the axis, the first unit
vector. The engine computes it in `external_container_faces`, which tests the distance from the
axis against its degeneracy tolerance where this tests against zero. -/
noncomputable def barrelNormal (δ : ℝ³) : ℝ³ :=
  if 0 < ‖planar δ‖ then (1 / ‖planar δ‖) • radialPart δ else EuclideanSpace.single 0 1

/-- The part across the axis is as long in space as in the plane. -/
theorem norm_radialPart (δ : ℝ³) : ‖radialPart δ‖ = ‖planar δ‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, Fin.sum_univ_three, Fin.sum_univ_two]
  simp [radialPart, planar]

/-- **The normal of a cylinder's side is a unit vector.** -/
theorem norm_barrelNormal (δ : ℝ³) : ‖barrelNormal δ‖ = 1 := by
  unfold barrelNormal
  split_ifs with off_axis
  · rw [norm_smul, norm_radialPart, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr off_axis),
      one_div, inv_mul_cancel₀ off_axis.ne']
  · rw [PiLp.norm_single, norm_one]

/-- **The separation from the side is the negative of the radial excess, less the radius.** -/
theorem barrelSeparation_eq (R : ℝ) (δ : ℝ³) (r : ℝ) :
    barrelSeparation R δ r = -radialExcess R δ - r := by
  unfold barrelSeparation radialExcess
  ring

/-- **A point is within a cylinder's side** exactly when the separation of the side, plus the
radius, is not negative. -/
theorem barrelSeparation_add_nonneg_iff : 0 ≤ barrelSeparation R δ r + r ↔ ‖planar δ‖ ≤ R := by
  unfold barrelSeparation
  constructor <;> intro bound <;> linarith

/-- **No point of a cylinder's side is nearer than the separation plus the radius.** -/
theorem barrelSeparation_add_le (on_side : ‖planar y‖ = R) :
    barrelSeparation R δ r + r ≤ ‖δ - y‖ := by
  have triangle := norm_sub_norm_le (planar y) (planar δ)
  rw [norm_sub_rev, ← planar_sub] at triangle
  have across := norm_planar_le (δ - y)
  unfold barrelSeparation
  linarith

/-- The part across the axis of a point of a segment. -/
theorem planar_segment (δ ε : ℝ³) (t : ℝ) :
    planar (δ + t • (ε - δ)) = (1 - t) • planar δ + t • planar ε := by
  ext i
  fin_cases i <;> simp [planar] <;> ring

/-- **Two ends are enough for a cylinder's side.** The distance from the axis is convex along a
segment, so at no point of the segment is the separation less than at the nearer of the ends. -/
theorem min_barrelSeparation_le_segment (t_nonneg : 0 ≤ t) (t_le_one : t ≤ 1) :
    min (barrelSeparation R δ r) (barrelSeparation R ε r) ≤
      barrelSeparation R (δ + t • (ε - δ)) r := by
  have convex : ‖planar (δ + t • (ε - δ))‖ ≤ (1 - t) * ‖planar δ‖ + t * ‖planar ε‖ := by
    have triangle := norm_add_le ((1 - t) • planar δ) (t • planar ε)
    rwa [← planar_segment, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr t_le_one), abs_of_nonneg t_nonneg] at triangle
  unfold barrelSeparation
  rcases le_total ‖planar ε‖ ‖planar δ‖ with first | second
  · rw [min_eq_left (by linarith)]
    nlinarith [mul_nonneg t_nonneg (sub_nonneg.mpr first)]
  · rw [min_eq_right (by linarith)]
    nlinarith [mul_nonneg (sub_nonneg.mpr t_le_one) (sub_nonneg.mpr second)]

/-- **The two paths agree inside a cylinder.** The separation the kernel takes from the signed
distance where not every face is asked for, `-distance - r`, is the least separation over the
side and the two ends. -/
theorem neg_cylinderDistance_sub_eq_min (inside_side : radialExcess R δ ≤ 0)
    (inside_ends : axialExcess a δ ≤ 0) (r : ℝ) :
    -cylinderDistance R a δ - r =
      min (barrelSeparation R δ r)
        (min (faceSeparation a (δ 2) r 0) (faceSeparation a (δ 2) r 1)) := by
  have not_side : ¬ 0 < radialExcess R δ := not_lt.mpr inside_side
  have not_end : ¬ 0 < axialExcess a δ := not_lt.mpr inside_ends
  rw [min_faceSeparation, barrelSeparation_eq]
  unfold cylinderDistance
  simp only [not_side, not_end, false_and, ↓reduceIte]
  unfold axialExcess
  rcases le_total (radialExcess R δ) (|δ 2| - a) with ends_nearer | side_nearer
  · rw [max_eq_right ends_nearer, min_eq_right (by linarith)]
    ring
  · rw [max_eq_left side_nearer, min_eq_left (by linarith)]

end Cylinder

section Touches

variable {κ : Type*} {cell : κ} {endpoint normal origin half negative positive : ℝ³}
  {r margin separation R a : ℝ} {faces : List (ℝ × ℝ³)} {touch : ContactTouch κ}

/-- **The negative end of a cell's centerline**, `x - (l / 2) p`. The engine computes it in
`external_evaluate`. -/
noncomputable def StepCell.negativeEnd (cell : StepCell) : ℝ³ :=
  cell.x - (cell.l * (1 / 2)) • cell.p

/-- **The positive end of a cell's centerline**, `x + (l / 2) p`. The engine computes it in
`external_evaluate`. -/
noncomputable def StepCell.positiveEnd (cell : StepCell) : ℝ³ :=
  cell.x + (cell.l * (1 / 2)) • cell.p

/-- **The touch of a cell and a wall**: its point is the point of the centerline moved by the
radius along the normal, and it has no second cell. The engine computes the point in
`external_pair_fill` and the touch in `step_touches_fill`. -/
def wallTouch (cell : κ) (endpoint normal : ℝ³) (r separation : ℝ) : ContactTouch κ where
  point := endpoint + r • normal
  separation := separation
  normal := normal
  first := cell
  second := none

/-- **The touches of one end with a list of faces**, each face given as its separation and its
normal: one touch for every face whose separation is less than the activation margin, in the
order of the faces. The engine computes it in `external_container_faces`. -/
noncomputable def faceTouches (cell : κ) (endpoint : ℝ³) (r margin : ℝ)
    (faces : List (ℝ × ℝ³)) : List (ContactTouch κ) :=
  faces.filterMap fun face =>
    if face.1 < margin then some (wallTouch cell endpoint face.2 r face.1) else none

/-- **The touches of one end with the faces of a box** of center `origin` and half extents
`half`. The engine computes it in `external_container_faces`. -/
noncomputable def boxFaceTouches (cell : κ) (origin half : ℝ³) (r margin : ℝ)
    (endpoint : ℝ³) : List (ContactTouch κ) :=
  faceTouches cell endpoint r margin
    (boxFaces.map fun face =>
      (faceSeparation (half face.1) ((endpoint - origin) face.1) r face.2,
        faceNormal face.1 face.2))

/-- **The touches of one end with the faces of a cylinder** of center `origin`, radius `R`, and
half height `a`: the side, then the negative end, then the positive end. The engine computes it
in `external_container_faces`. -/
noncomputable def cylinderFaceTouches (cell : κ) (origin : ℝ³) (R a r margin : ℝ)
    (endpoint : ℝ³) : List (ContactTouch κ) :=
  faceTouches cell endpoint r margin
    [(barrelSeparation R (endpoint - origin) r, barrelNormal (endpoint - origin)),
      (faceSeparation a ((endpoint - origin) 2) r 0, faceNormal 2 0),
      (faceSeparation a ((endpoint - origin) 2) r 1, faceNormal 2 1)]

/-- **The touches of a cell with a box that holds it**: those of the negative end, then those
of the positive end. The engine computes it as `external_container_faces`. -/
noncomputable def boxContainerFaces (cell : κ) (origin half : ℝ³) (r margin : ℝ)
    (negative positive : ℝ³) : List (ContactTouch κ) :=
  boxFaceTouches cell origin half r margin negative ++
    boxFaceTouches cell origin half r margin positive

/-- **The touches of a cell with a cylinder that holds it**: those of the negative end, then
those of the positive end. The engine computes it as `external_container_faces`. -/
noncomputable def cylinderContainerFaces (cell : κ) (origin : ℝ³) (R a r margin : ℝ)
    (negative positive : ℝ³) : List (ContactTouch κ) :=
  cylinderFaceTouches cell origin R a r margin negative ++
    cylinderFaceTouches cell origin R a r margin positive

/-- **The point of the centerline behind a touch**: `stepMakeRow` steps back from the touch's
point by the radius along the normal, and reaches the end the touch was made at. -/
theorem wallTouch_point_sub :
    (wallTouch cell endpoint normal r separation).point -
      r • (wallTouch cell endpoint normal r separation).normal = endpoint :=
  add_sub_cancel_right endpoint (r • normal)

/-- **What the touches of an end are**: one for each face nearer than the margin. -/
theorem mem_faceTouches :
    touch ∈ faceTouches cell endpoint r margin faces ↔
      ∃ face ∈ faces, face.1 < margin ∧ wallTouch cell endpoint face.2 r face.1 = touch := by
  unfold faceTouches
  rw [List.mem_filterMap]
  refine exists_congr fun face => and_congr_right fun _ => ?_
  split_ifs with near
  · simp [near]
  · simp [near]

/-- **Every touch of a container is nearer than the activation margin.** -/
theorem separation_lt_of_mem_faceTouches
    (found : touch ∈ faceTouches cell endpoint r margin faces) : touch.separation < margin := by
  obtain ⟨face, _, near, made⟩ := mem_faceTouches.mp found
  rw [← made]
  exact near

/-- **Every touch of a container is with a wall**: it has no second cell. -/
theorem second_eq_none_of_mem_faceTouches
    (found : touch ∈ faceTouches cell endpoint r margin faces) : touch.second = none := by
  obtain ⟨face, _, _, made⟩ := mem_faceTouches.mp found
  rw [← made]
  rfl

/-- An end makes at most one touch for each face. -/
theorem length_faceTouches_le (cell : κ) (endpoint : ℝ³) (r margin : ℝ) (faces : List (ℝ × ℝ³)) :
    (faceTouches cell endpoint r margin faces).length ≤ faces.length :=
  List.length_filterMap_le _ _

/-- **An end no face is near makes no touch.** -/
theorem faceTouches_eq_nil (clear : ∀ face ∈ faces, margin ≤ face.1) :
    faceTouches cell endpoint r margin faces = [] := by
  rw [List.eq_nil_iff_forall_not_mem]
  intro touch found
  obtain ⟨face, listed, near, _⟩ := mem_faceTouches.mp found
  exact absurd near (not_lt.mpr (clear face listed))

/-- **An end clear of a box's walls makes no touch**: where the clearance less the radius is at
least the activation margin. -/
theorem boxFaceTouches_eq_nil (clear : margin ≤ boxClearance half (endpoint - origin) - r) :
    boxFaceTouches cell origin half r margin endpoint = [] := by
  apply faceTouches_eq_nil
  intro face listed
  obtain ⟨⟨axis, side⟩, _, made⟩ := List.mem_map.mp listed
  rw [← made]
  exact clear.trans (boxClearance_sub_le_faceSeparation half (endpoint - origin) r axis side)

/-- **A box gives a cell at most twelve touches**, which is what the kernel holds for a pair. -/
theorem length_boxContainerFaces_le (cell : κ) (origin half : ℝ³) (r margin : ℝ)
    (negative positive : ℝ³) :
    (boxContainerFaces cell origin half r margin negative positive).length ≤ 12 := by
  have first := length_faceTouches_le cell negative r margin
    (boxFaces.map fun face =>
      (faceSeparation (half face.1) ((negative - origin) face.1) r face.2,
        faceNormal face.1 face.2))
  have second := length_faceTouches_le cell positive r margin
    (boxFaces.map fun face =>
      (faceSeparation (half face.1) ((positive - origin) face.1) r face.2,
        faceNormal face.1 face.2))
  rw [List.length_map] at first second
  have six : boxFaces.length = 6 := rfl
  unfold boxContainerFaces boxFaceTouches
  rw [List.length_append]
  linarith

/-- **A cylinder gives a cell at most six touches.** -/
theorem length_cylinderContainerFaces_le (cell : κ) (origin : ℝ³) (R a r margin : ℝ)
    (negative positive : ℝ³) :
    (cylinderContainerFaces cell origin R a r margin negative positive).length ≤ 6 := by
  have first := length_faceTouches_le cell negative r margin
    [(barrelSeparation R (negative - origin) r, barrelNormal (negative - origin)),
      (faceSeparation a ((negative - origin) 2) r 0, faceNormal 2 0),
      (faceSeparation a ((negative - origin) 2) r 1, faceNormal 2 1)]
  have second := length_faceTouches_le cell positive r margin
    [(barrelSeparation R (positive - origin) r, barrelNormal (positive - origin)),
      (faceSeparation a ((positive - origin) 2) r 0, faceNormal 2 0),
      (faceSeparation a ((positive - origin) 2) r 1, faceNormal 2 1)]
  rw [List.length_cons, List.length_cons, List.length_cons, List.length_nil] at first second
  unfold cylinderContainerFaces cylinderFaceTouches
  rw [List.length_append]
  linarith

end Touches

section SegmentMinimum

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {start finish center : E}
  {R s : ℝ}

/-- **The point of a segment at a parameter**, `start + t (finish - start)`. The engine
computes it in `external_segment_minimum`. -/
def segmentPoint (start finish : E) (t : ℝ) : E :=
  start + t • (finish - start)

/-- **The parameter of the point of a segment nearest a sphere's center**,
`-⟪start - center, Δ⟫ / ⟪Δ, Δ⟫` held to `[0, 1]`, and zero for a segment of no length. The engine
computes it in `external_segment_minimum`, which tests the squared length against the square of
its degeneracy tolerance where this tests against zero. -/
noncomputable def sphereParameter (start finish center : E) : ℝ :=
  if 0 < ⟪finish - start, finish - start⟫ then
    min (max (-⟪start - center, finish - start⟫ / ⟪finish - start, finish - start⟫) 0) 1
  else 0

/-- The parameter of the nearest point is not negative. -/
theorem sphereParameter_nonneg (start finish center : E) :
    0 ≤ sphereParameter start finish center := by
  unfold sphereParameter
  split_ifs
  · exact le_min (le_max_right _ _) zero_le_one
  · exact le_rfl

/-- The parameter of the nearest point is at most one. -/
theorem sphereParameter_le_one (start finish center : E) :
    sphereParameter start finish center ≤ 1 := by
  unfold sphereParameter
  split_ifs
  · exact min_le_right _ _
  · exact zero_le_one

/-- **The search along the centerline is exact for a sphere.** No point of the segment is
nearer the center than the point the kernel takes. -/
theorem norm_segmentPoint_sphereParameter_le (s_nonneg : 0 ≤ s) (s_le_one : s ≤ 1) :
    ‖segmentPoint start finish (sphereParameter start finish center) - center‖ ≤
      ‖segmentPoint start finish s - center‖ := by
  by_cases long : 0 < ⟪finish - start, finish - start⟫
  · have expand : ∀ t : ℝ, ‖segmentPoint start finish t - center‖ ^ 2 =
        ‖start - center‖ ^ 2 + 2 * t * ⟪start - center, finish - start⟫ +
          t ^ 2 * ⟪finish - start, finish - start⟫ := by
      intro t
      have split : segmentPoint start finish t - center =
          (start - center) + t • (finish - start) := by
        unfold segmentPoint
        abel
      rw [split, norm_add_sq_real, inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs,
        sq_abs, real_inner_self_eq_norm_sq]
      ring
    have parameter : sphereParameter start finish center =
        min (max (-⟪start - center, finish - start⟫ / ⟪finish - start, finish - start⟫) 0) 1 := by
      simp only [sphereParameter, long, ↓reduceIte]
    generalize ⟪start - center, finish - start⟫ = c at expand parameter
    generalize ⟪finish - start, finish - start⟫ = D at expand parameter long
    have along : c = -(-c / D * D) := by
      field_simp
    generalize -c / D = u at parameter along
    have least : (min (max u 0) 1) ^ 2 - 2 * (min (max u 0) 1) * u ≤ s ^ 2 - 2 * s * u := by
      rcases le_total u 0 with before | after
      · rw [max_eq_right before, min_eq_left zero_le_one]
        nlinarith [mul_nonneg s_nonneg (neg_nonneg.mpr before), sq_nonneg s]
      · rcases le_total u 1 with within | beyond
        · rw [max_eq_left after, min_eq_left within]
          nlinarith [sq_nonneg (s - u)]
        · rw [max_eq_left after, min_eq_right beyond]
          nlinarith [mul_nonneg (sub_nonneg.mpr s_le_one)
            (show (0 : ℝ) ≤ 2 * u - 1 - s by linarith)]
    refine le_of_sq_le_sq ?_ (norm_nonneg _)
    rw [expand, expand, parameter, along]
    nlinarith [mul_le_mul_of_nonneg_left least long.le]
  · have no_length : finish - start = 0 := by
      have nonneg := real_inner_self_nonneg (x := finish - start)
      exact inner_self_eq_zero.mp (le_antisymm (not_lt.mp long) nonneg)
    simp [segmentPoint, no_length]

/-- **The search is exact for a sphere, as a signed distance.** -/
theorem sphereDistance_segmentPoint_sphereParameter_le (R : ℝ) (s_nonneg : 0 ≤ s)
    (s_le_one : s ≤ 1) :
    sphereDistance center R (segmentPoint start finish (sphereParameter start finish center)) ≤
      sphereDistance center R (segmentPoint start finish s) :=
  sub_le_sub_right (norm_segmentPoint_sphereParameter_le s_nonneg s_le_one) R

end SegmentMinimum

section Search

/-- **One step of the ternary search** on a function of the parameter: the bracket loses its
upper third where the function is less at the first of its two inner points, its lower third
where it is less at the second, and both where the two are equal. The engine computes it in
`external_segment_minimum`. -/
noncomputable def ternaryStep (f : ℝ → ℝ) (bracket : ℝ × ℝ) : ℝ × ℝ :=
  if f (bracket.1 + (bracket.2 - bracket.1) / 3) < f (bracket.2 - (bracket.2 - bracket.1) / 3) then
    (bracket.1, bracket.2 - (bracket.2 - bracket.1) / 3)
  else if
      f (bracket.2 - (bracket.2 - bracket.1) / 3) < f (bracket.1 + (bracket.2 - bracket.1) / 3) then
    (bracket.1 + (bracket.2 - bracket.1) / 3, bracket.2)
  else (bracket.1 + (bracket.2 - bracket.1) / 3, bracket.2 - (bracket.2 - bracket.1) / 3)

/-- **The bracket the ternary search ends with**: forty steps from the whole segment. The
engine computes it in `external_segment_minimum`. -/
noncomputable def ternaryBracket (f : ℝ → ℝ) : ℝ × ℝ :=
  Nat.iterate (ternaryStep f) 40 (0, 1)

/-- **The parameter the search takes for a box**: the start of the segment, unless the function
is strictly less at one of five candidates taken in order, which are the end, the middle, and
the lower end, the middle, and the upper end of the bracket. It is approximate: the function
need not be least there. The engine computes it in `external_segment_minimum`. -/
noncomputable def searchParameter (f : ℝ → ℝ) : ℝ :=
  [1, 1 / 2, (ternaryBracket f).1, ((ternaryBracket f).1 + (ternaryBracket f).2) * (1 / 2),
    (ternaryBracket f).2].foldl (fun best candidate => if f candidate < f best then candidate
      else best) 0

/-- **The two further candidates of a cylinder**, each held to `[0, 1]`: where the segment
crosses the cylinder's mid-plane, if it rises at all, and where it comes nearest the axis, if it
moves across the axis at all. The engine computes them in `external_segment_minimum`, which
tests against its degeneracy tolerance where this tests against zero. -/
noncomputable def cylinderCandidates (origin start finish : ℝ³) : List ℝ :=
  (if 0 < |(finish - start) 2| then
      [min (max ((origin 2 - start 2) / (finish - start) 2) 0) 1]
    else []) ++
    if 0 < (finish - start) 0 * (finish - start) 0 + (finish - start) 1 * (finish - start) 1 then
      [min (max (-((start 0 - origin 0) * (finish - start) 0 +
        (start 1 - origin 1) * (finish - start) 1) /
          ((finish - start) 0 * (finish - start) 0 + (finish - start) 1 * (finish - start) 1))
        0) 1]
    else []

/-- **The parameter the search takes for a cylinder**: that of `searchParameter`, unless the
function is no greater at one of the cylinder's further candidates, taken in order. It is
approximate. The engine computes it in `external_segment_minimum`. -/
noncomputable def cylinderSearchParameter (f : ℝ → ℝ) (origin start finish : ℝ³) : ℝ :=
  (cylinderCandidates origin start finish).foldl
    (fun best candidate => if f candidate ≤ f best then candidate else best) (searchParameter f)

/-- **The parameter of the point of a segment taken as nearest a box** of center `origin` and
half extents `half`. It is approximate. The engine computes it as `external_segment_minimum`. -/
noncomputable def boxSegmentMinimum (origin half start finish : ℝ³) : ℝ :=
  searchParameter fun t => boxDistance half (segmentPoint start finish t - origin)

/-- **The parameter of the point of a segment taken as nearest a cylinder** of center `origin`,
radius `R`, and half height `a`. It is approximate. The engine computes it as
`external_segment_minimum`. -/
noncomputable def cylinderSegmentMinimum (origin : ℝ³) (R a : ℝ) (start finish : ℝ³) : ℝ :=
  cylinderSearchParameter (fun t => cylinderDistance R a (segmentPoint start finish t - origin))
    origin start finish

end Search

end MicroSimulator
