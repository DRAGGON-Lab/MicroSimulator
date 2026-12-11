import MicroSimulator.Mechanics.Scheme.Contact.ContainerFaces

/-!
# The faces that hold a cell in

The faces of a box and of a cylinder, the touches they give a cell, and the search along a
centerline, used from outside the library.
-/

open MicroSimulator Numerics
open scoped RealInnerProductSpace

/-- The sign of a face squares to one. -/
example (side : Fin 2) : faceSign side * faceSign side = 1 :=
  faceSign_mul_self side

/-- The separation from the face on the negative side. -/
example (extent d r : ℝ) : faceSeparation extent d r 0 = extent + d - r :=
  faceSeparation_zero extent d r

/-- The separation from the face on the positive side. -/
example (extent d r : ℝ) : faceSeparation extent d r 1 = extent - d - r :=
  faceSeparation_one extent d r

/-- The normal of a flat face is a unit vector. -/
example (axis : Fin 3) (side : Fin 2) : ‖faceNormal axis side‖ = 1 :=
  norm_faceNormal axis side

/-- A face's separation is the distance to its plane, less the radius. -/
example (extent r : ℝ) (δ : ℝ³) (axis : Fin 3) (side : Fin 2) :
    faceSeparation extent (δ axis) r side =
      -planeDistance (wallPoint extent axis side) (faceNormal axis side) δ - r :=
  faceSeparation_eq_planeDistance extent r δ axis side

/-- No point of a face's plane is nearer than the separation plus the radius. -/
example (extent r : ℝ) (δ y : ℝ³) (axis : Fin 3) (side : Fin 2)
    (on_face : planeDistance (wallPoint extent axis side) (faceNormal axis side) y = 0) :
    faceSeparation extent (δ axis) r side + r ≤ ‖δ - y‖ :=
  faceSeparation_add_le on_face

/-- The lesser separation of the two faces of an axis. -/
example (extent d r : ℝ) :
    min (faceSeparation extent d r 0) (faceSeparation extent d r 1) = extent - |d| - r :=
  min_faceSeparation extent d r

/-- A point is between the two faces of an axis exactly when neither is crossed. -/
example (extent d r : ℝ) : (∀ side, 0 ≤ faceSeparation extent d r side + r) ↔ |d| ≤ extent :=
  faceSeparation_add_nonneg_iff

/-- Two ends are enough for a flat face. -/
example (extent d e r t : ℝ) (side : Fin 2) (t_nonneg : 0 ≤ t) (t_le_one : t ≤ 1) :
    min (faceSeparation extent d r side) (faceSeparation extent e r side) ≤
      faceSeparation extent (d + t * (e - d)) r side :=
  min_faceSeparation_le_segment t_nonneg t_le_one

/-- A point is in a box exactly when no face is crossed. -/
example (half δ : ℝ³) (r : ℝ) :
    (∀ axis side, 0 ≤ faceSeparation (half axis) (δ axis) r side + r) ↔
      ∀ axis, |δ axis| ≤ half axis :=
  forall_faceSeparation_add_nonneg_iff

/-- The least separation over the faces of a box is the clearance less the radius. -/
example (half δ : ℝ³) (r : ℝ) :
    boxClearance half δ - r =
      min (min (faceSeparation (half 0) (δ 0) r 0) (faceSeparation (half 0) (δ 0) r 1))
        (min (min (faceSeparation (half 1) (δ 1) r 0) (faceSeparation (half 1) (δ 1) r 1))
          (min (faceSeparation (half 2) (δ 2) r 0) (faceSeparation (half 2) (δ 2) r 1))) :=
  boxClearance_sub_eq_min half δ r

/-- No face of a box is nearer than the clearance less the radius. -/
example (half δ : ℝ³) (r : ℝ) (axis : Fin 3) (side : Fin 2) :
    boxClearance half δ - r ≤ faceSeparation (half axis) (δ axis) r side :=
  boxClearance_sub_le_faceSeparation half δ r axis side

/-- Inside a box the signed distance is the negative of the clearance. -/
example (half δ : ℝ³) (inside : ∀ axis, |δ axis| ≤ half axis) :
    boxDistance half δ = -boxClearance half δ :=
  boxDistance_of_inside inside

/-- The two paths agree inside a box. -/
example (half δ : ℝ³) (inside : ∀ axis, |δ axis| ≤ half axis) (r : ℝ) :
    -boxDistance half δ - r =
      min (min (faceSeparation (half 0) (δ 0) r 0) (faceSeparation (half 0) (δ 0) r 1))
        (min (min (faceSeparation (half 1) (δ 1) r 0) (faceSeparation (half 1) (δ 1) r 1))
          (min (faceSeparation (half 2) (δ 2) r 0) (faceSeparation (half 2) (δ 2) r 1))) :=
  neg_boxDistance_sub_eq_min inside r

/-- The part across the axis is as long in space as in the plane. -/
example (δ : ℝ³) : ‖radialPart δ‖ = ‖planar δ‖ :=
  norm_radialPart δ

/-- The normal of a cylinder's side is a unit vector. -/
example (δ : ℝ³) : ‖barrelNormal δ‖ = 1 :=
  norm_barrelNormal δ

/-- The separation from the side is the negative of the radial excess, less the radius. -/
example (R : ℝ) (δ : ℝ³) (r : ℝ) : barrelSeparation R δ r = -radialExcess R δ - r :=
  barrelSeparation_eq R δ r

/-- A point is within a cylinder's side exactly when the side is not crossed. -/
example (R r : ℝ) (δ : ℝ³) : 0 ≤ barrelSeparation R δ r + r ↔ ‖planar δ‖ ≤ R :=
  barrelSeparation_add_nonneg_iff

/-- No point of a cylinder's side is nearer than the separation plus the radius. -/
example (R r : ℝ) (δ y : ℝ³) (on_side : ‖planar y‖ = R) :
    barrelSeparation R δ r + r ≤ ‖δ - y‖ :=
  barrelSeparation_add_le on_side

/-- The part across the axis of a point of a segment. -/
example (δ ε : ℝ³) (t : ℝ) : planar (δ + t • (ε - δ)) = (1 - t) • planar δ + t • planar ε :=
  planar_segment δ ε t

/-- Two ends are enough for a cylinder's side. -/
example (R r t : ℝ) (δ ε : ℝ³) (t_nonneg : 0 ≤ t) (t_le_one : t ≤ 1) :
    min (barrelSeparation R δ r) (barrelSeparation R ε r) ≤
      barrelSeparation R (δ + t • (ε - δ)) r :=
  min_barrelSeparation_le_segment t_nonneg t_le_one

/-- The two paths agree inside a cylinder. -/
example (R a : ℝ) (δ : ℝ³) (inside_side : radialExcess R δ ≤ 0)
    (inside_ends : axialExcess a δ ≤ 0) (r : ℝ) :
    -cylinderDistance R a δ - r =
      min (barrelSeparation R δ r)
        (min (faceSeparation a (δ 2) r 0) (faceSeparation a (δ 2) r 1)) :=
  neg_cylinderDistance_sub_eq_min inside_side inside_ends r

/-- Stepping back from a touch's point by the radius reaches the end it was made at. -/
example {κ : Type*} (cell : κ) (endpoint normal : ℝ³) (r separation : ℝ) :
    (wallTouch cell endpoint normal r separation).point -
      r • (wallTouch cell endpoint normal r separation).normal = endpoint :=
  wallTouch_point_sub

/-- The touches of an end are one for each face nearer than the margin. -/
example {κ : Type*} (cell : κ) (endpoint : ℝ³) (r margin : ℝ) (faces : List (ℝ × ℝ³))
    (touch : ContactTouch κ) :
    touch ∈ faceTouches cell endpoint r margin faces ↔
      ∃ face ∈ faces, face.1 < margin ∧ wallTouch cell endpoint face.2 r face.1 = touch :=
  mem_faceTouches

/-- Every touch of a container is nearer than the activation margin. -/
example {κ : Type*} (cell : κ) (endpoint : ℝ³) (r margin : ℝ) (faces : List (ℝ × ℝ³))
    (touch : ContactTouch κ) (found : touch ∈ faceTouches cell endpoint r margin faces) :
    touch.separation < margin :=
  separation_lt_of_mem_faceTouches found

/-- Every touch of a container is with a wall. -/
example {κ : Type*} (cell : κ) (endpoint : ℝ³) (r margin : ℝ) (faces : List (ℝ × ℝ³))
    (touch : ContactTouch κ) (found : touch ∈ faceTouches cell endpoint r margin faces) :
    touch.second = none :=
  second_eq_none_of_mem_faceTouches found

/-- An end makes at most one touch for each face. -/
example {κ : Type*} (cell : κ) (endpoint : ℝ³) (r margin : ℝ) (faces : List (ℝ × ℝ³)) :
    (faceTouches cell endpoint r margin faces).length ≤ faces.length :=
  length_faceTouches_le cell endpoint r margin faces

/-- An end no face is near makes no touch. -/
example {κ : Type*} (cell : κ) (endpoint : ℝ³) (r margin : ℝ) (faces : List (ℝ × ℝ³))
    (clear : ∀ face ∈ faces, margin ≤ face.1) :
    faceTouches cell endpoint r margin faces = [] :=
  faceTouches_eq_nil clear

/-- An end clear of a box's walls makes no touch. -/
example {κ : Type*} (cell : κ) (origin half endpoint : ℝ³) (r margin : ℝ)
    (clear : margin ≤ boxClearance half (endpoint - origin) - r) :
    boxFaceTouches cell origin half r margin endpoint = [] :=
  boxFaceTouches_eq_nil clear

/-- A box gives a cell at most twelve touches. -/
example {κ : Type*} (cell : κ) (origin half : ℝ³) (r margin : ℝ) (negative positive : ℝ³) :
    (boxContainerFaces cell origin half r margin negative positive).length ≤ 12 :=
  length_boxContainerFaces_le cell origin half r margin negative positive

/-- A cylinder gives a cell at most six touches. -/
example {κ : Type*} (cell : κ) (origin : ℝ³) (R a r margin : ℝ) (negative positive : ℝ³) :
    (cylinderContainerFaces cell origin R a r margin negative positive).length ≤ 6 :=
  length_cylinderContainerFaces_le cell origin R a r margin negative positive

/-- A touch of a container makes a row whose offset is its separation, held to the recovery
limit. -/
example {κ : Type*} (cell : κ) (endpoint normal : ℝ³) (r separation : ℝ)
    (cells : κ → StepCell) (wall contact recovery : ℝ) :
    (stepMakeRow (wallTouch cell endpoint normal r separation) cells wall contact recovery).offset =
      max separation (-recovery) :=
  stepMakeRow_offset

/-- The parameter of the nearest point of a segment to a sphere's center is in `[0, 1]`. -/
example {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (start finish center : E) :
    0 ≤ sphereParameter start finish center ∧ sphereParameter start finish center ≤ 1 :=
  ⟨sphereParameter_nonneg start finish center, sphereParameter_le_one start finish center⟩

/-- The search along the centerline is exact for a sphere. -/
example {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (start finish center : E)
    (s : ℝ) (s_nonneg : 0 ≤ s) (s_le_one : s ≤ 1) :
    ‖segmentPoint start finish (sphereParameter start finish center) - center‖ ≤
      ‖segmentPoint start finish s - center‖ :=
  norm_segmentPoint_sphereParameter_le s_nonneg s_le_one

/-- The search is exact for a sphere, as a signed distance. -/
example {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (start finish center : E)
    (R s : ℝ) (s_nonneg : 0 ≤ s) (s_le_one : s ≤ 1) :
    sphereDistance center R (segmentPoint start finish (sphereParameter start finish center)) ≤
      sphereDistance center R (segmentPoint start finish s) :=
  sphereDistance_segmentPoint_sphereParameter_le R s_nonneg s_le_one
