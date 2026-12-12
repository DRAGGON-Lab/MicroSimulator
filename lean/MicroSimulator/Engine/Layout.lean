module

public import Mathlib.Data.Fintype.Prod /- Fintype (Fin 3 × Bool) -/
public import Mathlib.Logic.Equiv.Defs /- ≃ -/
public import Mathlib.Logic.Function.Basic /- Function.update -/
public import Mathlib.Tactic.FinCases /- fin_cases -/

/-!
# The layout of the engine's grid

The engine's grid is a rectangular *lattice* of `nx × ny × nz` sites. Its flow solvers keep one
velocity on each *face* between two sites and on each face of the grid's boundary, so the faces
that carry the velocity component along an axis form a lattice of their own, one longer along
that axis. The lattice of the `x` faces of a `4 × 3 × 2` grid is `5 × 3 × 2`.

The kernels do not see lattices. They see flat buffers: one value a site, in the order

  `site(x, y, z) = (x ny + y) nz + z`,

and one value a face, the `x` faces first, then the `y` faces, then the `z` faces, each in the
same order over its own lattice. This module states that order, as `site_index` and `face_index`
compute it in `cpp/metal/kernels/flow_grid.metal` and `cpp/cuda/kernels/flow_grid.cuh`, and
`FlowGridLayout` in `cpp/core/flow_grid.hpp`, and proves that the face index of a face can be
read back to the face, so that a flat buffer and a field on the faces are the same data.

A *step* on a lattice goes one site up or down along an axis, where there is a site to step to.
Steps can be retraced, which is why the operators built from them are symmetric. The kernels
also name a site or a face by its three coordinates, and step between coordinates with no regard
to the lattice, as `stepUp` and `stepDown`; a coordinate read back to a site, `siteOf`, is a
site only inside the grid.

A face of the component along an axis stands between two sites along that axis: the site below
it, one coordinate lower, and the site above it, at the face's own coordinates, as `lowerSite`
and `upperSite`. Read from the site, the face at its own coordinates is its lower face along the
axis, and the face one higher its upper face, as `lowerFace` and `upperFace`; the site is above
the one and below the other, and beyond each lies the step from the site along the axis.

A site's six neighbors are kept in the kernels' order of `directions`, along `x`, `y`, and `z` in
turn, down and then up, as six *slots*, and a step in a direction is retraced by a step in its
`reverse`.

Every definition here can be evaluated, so the oracle that runs the specification uses the same
layout as the proofs about it.
-/

@[expose] public section

namespace MicroSimulator

/-- **The lattice** of `nx × ny × nz` sites. -/
abbrev Lattice (nx ny nz : ℕ) : Type :=
  Fin nx × Fin ny × Fin nz

/-- **A step along a line** of `n` sites, up or down, where there is a site to step to. -/
def finShift {n : ℕ} (i : Fin n) (up : Bool) : Option (Fin n) :=
  if up then (if h : i.val + 1 < n then some ⟨i.val + 1, h⟩ else none)
  else (if h : 0 < i.val then some ⟨i.val - 1, by omega⟩ else none)

/-- A step up lands one site higher, and a step down one site lower. -/
theorem finShift_eq_some {n : ℕ} {i j : Fin n} {up : Bool} :
    finShift i up = some j ↔ if up then j.val = i.val + 1 else j.val + 1 = i.val := by
  unfold finShift
  cases up
  · simp only [Bool.false_eq_true, ↓reduceIte]
    split_ifs with h
    · simp only [Option.some.injEq, Fin.ext_iff]
      omega
    · simp only [false_iff]
      omega
  · simp only [↓reduceIte]
    split_ifs with h
    · simp only [Option.some.injEq, Fin.ext_iff]
      omega
    · simp only [false_iff]
      have := j.isLt
      omega

/-- A step can be retraced: stepping up from `i` reaches `j` exactly when stepping down from `j`
reaches `i`. -/
theorem finShift_symm {n : ℕ} {i j : Fin n} {up : Bool} :
    finShift i up = some j ↔ finShift j (!up) = some i := by
  rw [finShift_eq_some, finShift_eq_some]
  cases up <;> simp <;> omega

namespace Lattice

variable {nx ny nz : ℕ}

/-- **A step on the lattice** along an axis, up or down, where there is a site to step to. -/
def shift (i : Lattice nx ny nz) (axis : Fin 3) (up : Bool) : Option (Lattice nx ny nz) :=
  match axis with
  | 0 => (finShift i.1 up).map fun k => (k, i.2.1, i.2.2)
  | 1 => (finShift i.2.1 up).map fun k => (i.1, k, i.2.2)
  | 2 => (finShift i.2.2 up).map fun k => (i.1, i.2.1, k)

/-- A step on the lattice can be retraced. -/
theorem shift_symm {i j : Lattice nx ny nz} {axis : Fin 3} {up : Bool} :
    shift i axis up = some j ↔ shift j axis (!up) = some i := by
  obtain ⟨i0, i1, i2⟩ := i
  obtain ⟨j0, j1, j2⟩ := j
  fin_cases axis <;>
    simp only [shift, Option.map_eq_some_iff, Prod.mk.injEq] <;>
    constructor
  all_goals first
    | (rintro ⟨k, moved, rfl, rfl, rfl⟩
       exact ⟨_, finShift_symm.mp moved, rfl, rfl, rfl⟩)
    | (rintro ⟨k, moved, rfl, rfl, rfl⟩
       exact ⟨_, finShift_symm.mpr moved, rfl, rfl, rfl⟩)

/-- **The six directions** of a step: an axis, and up or down. -/
abbrev Direction : Type := Fin 3 × Bool

/-- **The six directions in the kernels' order**: along each axis in turn, down and then up. -/
def directions : List Direction :=
  [(0, false), (0, true), (1, false), (1, true), (2, false), (2, true)]

/-- Every direction is among the kernels' six. -/
theorem mem_directions (d : Direction) : d ∈ directions := by
  revert d
  decide

/-- **The slot of a direction** among a site's six neighbors: `2 a` along the axis `a`, and one
more for the direction up, in the kernels' order of `directions`. -/
def slot (d : Direction) : ℕ :=
  2 * d.1.val + if d.2 then 1 else 0

/-- The slot of a direction is one of the six. -/
theorem slot_lt (d : Direction) : slot d < 6 := by
  revert d
  decide

/-- **The reverse of a direction**: along the same axis, the other way. A step can be retraced
by a step in the reverse direction. -/
def reverse (d : Direction) : Direction :=
  (d.1, !d.2)

/-- Reversing a direction twice gives it back. -/
theorem reverse_reverse (d : Direction) : reverse (reverse d) = d := by
  simp [reverse]

/-- **The three axes in the kernels' order**: `x`, then `y`, then `z`. -/
def axes : List (Fin 3) := [0, 1, 2]

/-- **The coordinates of a point** of a lattice, along each axis. -/
def coordinate {nx ny nz : ℕ} (i : Lattice nx ny nz) : Fin 3 → ℕ
  | 0 => i.1.val
  | 1 => i.2.1.val
  | 2 => i.2.2.val

/-- **The sites of the grid along an axis**, for the lattice of the faces of one velocity
component: one fewer than the faces along the component's own axis, and as many as the faces
across it. -/
def siteCount (nx ny nz : ℕ) (component axis : Fin 3) : ℕ :=
  let faceCount : ℕ := match axis with
    | 0 => nx
    | 1 => ny
    | 2 => nz
  if axis = component then faceCount - 1 else faceCount

end Lattice

/-- **A step up** from a face or a site, to the next along an axis. -/
def stepUp (face : Fin 3 → ℕ) (axis : Fin 3) : Fin 3 → ℕ :=
  Function.update face axis (face axis + 1)

/-- **A step down** from a face or a site, to the one before it along an axis. -/
def stepDown (face : Fin 3 → ℕ) (axis : Fin 3) : Fin 3 → ℕ :=
  Function.update face axis (face axis - 1)

section Steps

variable (face : Fin 3 → ℕ) (axis : Fin 3)

/-- A step up raises the coordinate of its axis by one. -/
@[simp]
theorem stepUp_apply_self : stepUp face axis axis = face axis + 1 := by
  simp [stepUp]

/-- A step leaves the coordinates of the other axes alone. -/
@[simp]
theorem stepUp_apply_of_ne {other : Fin 3} (differ : other ≠ axis) :
    stepUp face axis other = face other := by
  simp [stepUp, differ]

/-- A step down lowers the coordinate of its axis by one. -/
@[simp]
theorem stepDown_apply_self : stepDown face axis axis = face axis - 1 := by
  simp [stepDown]

/-- A step leaves the coordinates of the other axes alone. -/
@[simp]
theorem stepDown_apply_of_ne {other : Fin 3} (differ : other ≠ axis) :
    stepDown face axis other = face other := by
  simp [stepDown, differ]

/-- A step up is undone by a step down. -/
@[simp]
theorem stepDown_stepUp : stepDown (stepUp face axis) axis = face := by
  simp [stepUp, stepDown]

variable {face axis} in
/-- A step down is undone by a step up, where there is a face below. -/
theorem stepUp_stepDown (below : 0 < face axis) : stepUp (stepDown face axis) axis = face := by
  simp [stepUp, stepDown, Nat.sub_add_cancel below]

variable {face axis} in
/-- Steps along two axes commute: down one, down another and up the first is down the other. -/
theorem stepUp_stepDown_stepDown {other : Fin 3} (differ : axis ≠ other) (below : 0 < face axis) :
    stepUp (stepDown (stepDown face axis) other) axis = stepDown face other := by
  funext k
  by_cases at_axis : k = axis
  · subst at_axis
    rw [stepUp_apply_self, stepDown_apply_of_ne _ _ differ, stepDown_apply_self,
      stepDown_apply_of_ne _ _ differ, Nat.sub_add_cancel below]
  · rw [stepUp_apply_of_ne _ _ at_axis]
    by_cases at_other : k = other
    · subst at_other
      rw [stepDown_apply_self, stepDown_apply_self, stepDown_apply_of_ne _ _ at_axis]
    · rw [stepDown_apply_of_ne _ _ at_other, stepDown_apply_of_ne _ _ at_other,
        stepDown_apply_of_ne _ _ at_axis]

end Steps

/-- **The shape of a grid**: its number of sites along each axis, as `dimensions` in
`FlowGridParameters`. -/
structure Shape where
  /-- the sites along `x` -/
  nx : ℕ
  /-- the sites along `y` -/
  ny : ℕ
  /-- the sites along `z` -/
  nz : ℕ
deriving DecidableEq, Repr

namespace Shape

variable (s : Shape)

/-- **The sites along an axis.** -/
def dim (axis : Fin 3) : ℕ :=
  match axis with
  | 0 => s.nx
  | 1 => s.ny
  | 2 => s.nz

/-- **The sites of the grid.** -/
abbrev Sites : Type := Lattice s.nx s.ny s.nz

/-- **The number of sites.** -/
def siteTotal : ℕ := s.nx * s.ny * s.nz

/-- **The flat index of a site**, `(x ny + y) nz + z`, as `site_index` computes it. -/
def siteIndex (i : s.Sites) : ℕ :=
  (i.1.val * s.ny + i.2.1.val) * s.nz + i.2.2.val

/-- **The site at a flat index**, as `site_coordinate` reads it. -/
def siteAt (k : ℕ) : Option s.Sites :=
  let z := k % s.nz
  let rest := k / s.nz
  let y := rest % s.ny
  let x := rest / s.ny
  if hx : x < s.nx then
    if hy : y < s.ny then
      if hz : z < s.nz then some (⟨x, hx⟩, ⟨y, hy⟩, ⟨z, hz⟩) else none
    else none
  else none

/-- **A site is read back from its flat index.** -/
theorem siteAt_siteIndex (i : s.Sites) : s.siteAt (s.siteIndex i) = some i := by
  obtain ⟨⟨a, a_lt⟩, ⟨b, b_lt⟩, ⟨c, c_lt⟩⟩ := i
  have z_pos : 0 < s.nz := by omega
  have y_pos : 0 < s.ny := by omega
  have div_z : ((a * s.ny + b) * s.nz + c) / s.nz = a * s.ny + b := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ z_pos, Nat.div_eq_of_lt c_lt, Nat.zero_add]
  have mod_z : ((a * s.ny + b) * s.nz + c) % s.nz = c := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt c_lt]
  have div_y : (a * s.ny + b) / s.ny = a := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ y_pos, Nat.div_eq_of_lt b_lt, Nat.zero_add]
  have mod_y : (a * s.ny + b) % s.ny = b := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt b_lt]
  simp only [siteAt, siteIndex, div_z, mod_z, div_y, mod_y, a_lt, b_lt, c_lt, ↓reduceDIte]

/-- **The flat index of a site is below the number of sites.** -/
theorem siteIndex_lt (i : s.Sites) : s.siteIndex i < s.siteTotal := by
  obtain ⟨⟨a, a_lt⟩, ⟨b, b_lt⟩, ⟨c, c_lt⟩⟩ := i
  unfold siteIndex siteTotal
  have row : a * s.ny + b < s.nx * s.ny :=
    calc a * s.ny + b < a * s.ny + s.ny := by omega
      _ = (a + 1) * s.ny := by rw [Nat.succ_mul]
      _ ≤ s.nx * s.ny := Nat.mul_le_mul_right _ a_lt
  calc (a * s.ny + b) * s.nz + c < (a * s.ny + b) * s.nz + s.nz := by omega
    _ = (a * s.ny + b + 1) * s.nz := by rw [Nat.succ_mul]
    _ ≤ s.nx * s.ny * s.nz := Nat.mul_le_mul_right _ row

/-- **The faces along an axis** of the lattice of one velocity component: one more than the
sites along the component's own axis, and as many as the sites across it. -/
def faceDim (component axis : Fin 3) : ℕ :=
  s.dim axis + if axis = component then 1 else 0

/-- **The faces of one velocity component**, a lattice of their own. -/
abbrev Faces (component : Fin 3) : Type :=
  Lattice (s.faceDim component 0) (s.faceDim component 1) (s.faceDim component 2)

/-- **The number of faces** of one velocity component, as `face_counts`. -/
def faceCount (component : Fin 3) : ℕ :=
  s.faceDim component 0 * s.faceDim component 1 * s.faceDim component 2

/-- **Where the faces of a component begin** in a buffer of faces, as `face_offsets`: the `x`
faces first, then the `y` faces, then the `z` faces. -/
def faceOffset (component : Fin 3) : ℕ :=
  match component with
  | 0 => 0
  | 1 => s.faceCount 0
  | 2 => s.faceCount 0 + s.faceCount 1

/-- **The number of faces** of all three components, as `total_face_count`. -/
def faceTotal : ℕ := s.faceCount 0 + s.faceCount 1 + s.faceCount 2

/-- **The flat index of a face**, as `face_index` computes it: the component's offset, then the
face's place in its own lattice in the order of the sites. -/
def faceIndex (component : Fin 3) (i : s.Faces component) : ℕ :=
  s.faceOffset component +
    (i.1.val * s.faceDim component 1 + i.2.1.val) * s.faceDim component 2 + i.2.2.val

/-- **The face at a place in its component's lattice**, read from the offset within the
component, as `face_coordinate` reads it. -/
def faceOfLocal (component : Fin 3) (k : ℕ) : Option (s.Faces component) :=
  let z := k % s.faceDim component 2
  let rest := k / s.faceDim component 2
  let y := rest % s.faceDim component 1
  let x := rest / s.faceDim component 1
  if hx : x < s.faceDim component 0 then
    if hy : y < s.faceDim component 1 then
      if hz : z < s.faceDim component 2 then some (⟨x, hx⟩, ⟨y, hy⟩, ⟨z, hz⟩) else none
    else none
  else none

/-- **The face at a flat index**, as `face_coordinate` reads it: the component whose faces hold
the index, and the face within them. -/
def faceAt (k : ℕ) : Option ((component : Fin 3) × s.Faces component) :=
  if k < s.faceOffset 1 then (s.faceOfLocal 0 k).map fun i => ⟨0, i⟩
  else if k < s.faceOffset 2 then (s.faceOfLocal 1 (k - s.faceOffset 1)).map fun i => ⟨1, i⟩
  else (s.faceOfLocal 2 (k - s.faceOffset 2)).map fun i => ⟨2, i⟩

/-- The place of a face in its own lattice is below the number of its component's faces. -/
theorem local_lt (component : Fin 3) (i : s.Faces component) :
    (i.1.val * s.faceDim component 1 + i.2.1.val) * s.faceDim component 2 + i.2.2.val <
      s.faceCount component := by
  obtain ⟨⟨a, a_lt⟩, ⟨b, b_lt⟩, ⟨c, c_lt⟩⟩ := i
  unfold faceCount
  have row : a * s.faceDim component 1 + b < s.faceDim component 0 * s.faceDim component 1 :=
    calc a * s.faceDim component 1 + b
        < a * s.faceDim component 1 + s.faceDim component 1 := by omega
      _ = (a + 1) * s.faceDim component 1 := by rw [Nat.succ_mul]
      _ ≤ s.faceDim component 0 * s.faceDim component 1 := Nat.mul_le_mul_right _ a_lt
  calc (a * s.faceDim component 1 + b) * s.faceDim component 2 + c
      < (a * s.faceDim component 1 + b) * s.faceDim component 2 + s.faceDim component 2 := by
        omega
    _ = (a * s.faceDim component 1 + b + 1) * s.faceDim component 2 := by rw [Nat.succ_mul]
    _ ≤ s.faceDim component 0 * s.faceDim component 1 * s.faceDim component 2 :=
        Nat.mul_le_mul_right _ row

/-- **A face is read back from its place in its own lattice.** -/
theorem faceOfLocal_local (component : Fin 3) (i : s.Faces component) :
    s.faceOfLocal component
        ((i.1.val * s.faceDim component 1 + i.2.1.val) * s.faceDim component 2 + i.2.2.val) =
      some i := by
  obtain ⟨⟨a, a_lt⟩, ⟨b, b_lt⟩, ⟨c, c_lt⟩⟩ := i
  have z_pos : 0 < s.faceDim component 2 := by omega
  have y_pos : 0 < s.faceDim component 1 := by omega
  have div_z : ((a * s.faceDim component 1 + b) * s.faceDim component 2 + c) /
      s.faceDim component 2 = a * s.faceDim component 1 + b := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ z_pos, Nat.div_eq_of_lt c_lt, Nat.zero_add]
  have mod_z : ((a * s.faceDim component 1 + b) * s.faceDim component 2 + c) %
      s.faceDim component 2 = c := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt c_lt]
  have div_y : (a * s.faceDim component 1 + b) / s.faceDim component 1 = a := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ y_pos, Nat.div_eq_of_lt b_lt, Nat.zero_add]
  have mod_y : (a * s.faceDim component 1 + b) % s.faceDim component 1 = b := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt b_lt]
  simp only [faceOfLocal, div_z, mod_z, div_y, mod_y, a_lt, b_lt, c_lt, ↓reduceDIte]

/-- **A face is read back from its flat index**, so the flat index of a face names it alone and
a buffer of faces holds one value for each face. -/
theorem faceAt_faceIndex (component : Fin 3) (i : s.Faces component) :
    s.faceAt (s.faceIndex component i) = some ⟨component, i⟩ := by
  have below := s.local_lt component i
  revert i below
  unfold faceAt faceIndex
  match component with
  | 0 =>
    intro i below
    simp only [faceOffset, Nat.zero_add, below, ↓reduceIte, faceOfLocal_local, Option.map_some]
  | 1 =>
    intro i below
    have not_first : ¬ (s.faceCount 0 + ((i.1.val * s.faceDim 1 1 + i.2.1.val) * s.faceDim 1 2
        + i.2.2.val) < s.faceCount 0) := by omega
    have second : s.faceCount 0 + ((i.1.val * s.faceDim 1 1 + i.2.1.val) * s.faceDim 1 2 +
        i.2.2.val) < s.faceCount 0 + s.faceCount 1 := by omega
    simp only [faceOffset, Nat.add_assoc, not_first, second, ↓reduceIte,
      Nat.add_sub_cancel_left, faceOfLocal_local, Option.map_some]
  | 2 =>
    intro i below
    have not_first : ¬ (s.faceCount 0 + (s.faceCount 1 + ((i.1.val * s.faceDim 2 1 + i.2.1.val)
        * s.faceDim 2 2 + i.2.2.val)) < s.faceCount 0) := by omega
    have not_second : ¬ (s.faceCount 0 + (s.faceCount 1 + ((i.1.val * s.faceDim 2 1 +
        i.2.1.val) * s.faceDim 2 2 + i.2.2.val)) < s.faceCount 0 + s.faceCount 1) := by omega
    have back : s.faceCount 0 + (s.faceCount 1 + ((i.1.val * s.faceDim 2 1 + i.2.1.val) *
        s.faceDim 2 2 + i.2.2.val)) - (s.faceCount 0 + s.faceCount 1) =
        (i.1.val * s.faceDim 2 1 + i.2.1.val) * s.faceDim 2 2 + i.2.2.val := by omega
    simp only [faceOffset, Nat.add_assoc, not_first, not_second, ↓reduceIte]
    rw [back, faceOfLocal_local]
    rfl

/-- **The flat index of a face is below the number of faces.** -/
theorem faceIndex_lt (component : Fin 3) (i : s.Faces component) :
    s.faceIndex component i < s.faceTotal := by
  have below := s.local_lt component i
  revert i below
  unfold faceIndex faceTotal
  match component with
  | 0 => intro i below; simp only [faceOffset]; omega
  | 1 => intro i below; simp only [faceOffset]; omega
  | 2 => intro i below; simp only [faceOffset]; omega

/-- **Along a face's own axis there is one site fewer than faces**, and across it as many. So
the axes along which the face lattice of a component is one site deep are those along which the
grid is. -/
theorem siteCount_faceDim (component axis : Fin 3) :
    Lattice.siteCount (s.faceDim component 0) (s.faceDim component 1) (s.faceDim component 2)
      component axis = s.dim axis := by
  fin_cases component <;> fin_cases axis <;> simp [Lattice.siteCount, faceDim, dim]


/-- **The site at three coordinates**, if they lie in the grid. -/
def siteOf (coordinate : Fin 3 → ℕ) : Option s.Sites :=
  if inX : coordinate 0 < s.nx then
    if inY : coordinate 1 < s.ny then
      if inZ : coordinate 2 < s.nz then some (⟨_, inX⟩, ⟨_, inY⟩, ⟨_, inZ⟩) else none
    else none
  else none

/-- **The site below a face**, one coordinate lower along the face's own axis, as `has_lower`
and `lower_coordinate`; none at the lower end of the grid. -/
def lowerSite (component : Fin 3) (i : s.Faces component) : Option s.Sites :=
  if 0 < Lattice.coordinate i component then
    s.siteOf fun axis =>
      if axis = component then Lattice.coordinate i axis - 1 else Lattice.coordinate i axis
  else none

/-- **The site above a face**, at the face's own coordinates, as `has_upper`; none at the upper
end of the grid. -/
def upperSite (component : Fin 3) (i : s.Faces component) : Option s.Sites :=
  if Lattice.coordinate i component < s.dim component then s.siteOf (Lattice.coordinate i)
  else none

/-- **The lower face of a site** along an axis: the face of that axis's lattice with the site's
own coordinates, as `face_index(component, coordinate)`. -/
def lowerFace (component : Fin 3) (i : s.Sites) : s.Faces component :=
  (⟨i.1.val, Nat.lt_add_right _ i.1.isLt⟩, ⟨i.2.1.val, Nat.lt_add_right _ i.2.1.isLt⟩,
    ⟨i.2.2.val, Nat.lt_add_right _ i.2.2.isLt⟩)

/-- **The upper face of a site** along an axis: one more along the axis than the lower face, as
`face_index(component, upper)` with `upper[component] += 1`. -/
def upperFace (component : Fin 3) (i : s.Sites) : s.Faces component :=
  (⟨i.1.val + (if (0 : Fin 3) = component then 1 else 0), Nat.add_lt_add_right i.1.isLt _⟩,
    ⟨i.2.1.val + (if (1 : Fin 3) = component then 1 else 0), Nat.add_lt_add_right i.2.1.isLt _⟩,
    ⟨i.2.2.val + (if (2 : Fin 3) = component then 1 else 0), Nat.add_lt_add_right i.2.2.isLt _⟩)

/-- **The face of a site** along an axis: its upper face where `up` holds, and its lower face
otherwise. -/
def siteFace (component : Fin 3) (i : s.Sites) (up : Bool) : s.Faces component :=
  if up then s.upperFace component i else s.lowerFace component i

section Faces

variable {s} (x : Fin s.nx) (y : Fin s.ny) (z : Fin s.nz)

/-- The lower `x` face of a site has the site's coordinates. -/
theorem lowerFace_zero : s.lowerFace 0 (x, y, z) = ((x.castSucc, y, z) : s.Faces 0) := by
  refine Prod.ext (Fin.ext ?_) (Prod.ext (Fin.ext ?_) (Fin.ext ?_)) <;> simp [lowerFace]

/-- The upper `x` face of a site is one more along `x`. -/
theorem upperFace_zero : s.upperFace 0 (x, y, z) = ((x.succ, y, z) : s.Faces 0) := by
  refine Prod.ext (Fin.ext ?_) (Prod.ext (Fin.ext ?_) (Fin.ext ?_)) <;> simp [upperFace]

/-- The lower `y` face of a site has the site's coordinates. -/
theorem lowerFace_one : s.lowerFace 1 (x, y, z) = ((x, y.castSucc, z) : s.Faces 1) := by
  refine Prod.ext (Fin.ext ?_) (Prod.ext (Fin.ext ?_) (Fin.ext ?_)) <;> simp [lowerFace]

/-- The upper `y` face of a site is one more along `y`. -/
theorem upperFace_one : s.upperFace 1 (x, y, z) = ((x, y.succ, z) : s.Faces 1) := by
  refine Prod.ext (Fin.ext ?_) (Prod.ext (Fin.ext ?_) (Fin.ext ?_)) <;> simp [upperFace]

/-- The lower `z` face of a site has the site's coordinates. -/
theorem lowerFace_two : s.lowerFace 2 (x, y, z) = ((x, y, z.castSucc) : s.Faces 2) := by
  refine Prod.ext (Fin.ext ?_) (Prod.ext (Fin.ext ?_) (Fin.ext ?_)) <;> simp [lowerFace]

/-- The upper `z` face of a site is one more along `z`. -/
theorem upperFace_two : s.upperFace 2 (x, y, z) = ((x, y, z.succ) : s.Faces 2) := by
  refine Prod.ext (Fin.ext ?_) (Prod.ext (Fin.ext ?_) (Fin.ext ?_)) <;> simp [upperFace]

end Faces

section SitesOfFaces

variable (component : Fin 3) (t : s.Sites)

/-- **A site is above its lower face.** -/
theorem upperSite_lowerFace : s.upperSite component (s.lowerFace component t) = some t := by
  obtain ⟨⟨a, a_lt⟩, ⟨b, b_lt⟩, ⟨e, e_lt⟩⟩ := t
  fin_cases component <;> simp [upperSite, lowerFace, siteOf, Lattice.coordinate, dim, a_lt, b_lt,
    e_lt]

/-- **A site is below its upper face.** -/
theorem lowerSite_upperFace : s.lowerSite component (s.upperFace component t) = some t := by
  obtain ⟨⟨a, a_lt⟩, ⟨b, b_lt⟩, ⟨e, e_lt⟩⟩ := t
  fin_cases component <;> simp [lowerSite, upperFace, siteOf, Lattice.coordinate, a_lt, b_lt, e_lt]

/-- **Below a site's lower face is the step down** from the site. -/
theorem lowerSite_lowerFace :
    s.lowerSite component (s.lowerFace component t) = Lattice.shift t component false := by
  obtain ⟨⟨a, a_lt⟩, ⟨b, b_lt⟩, ⟨e, e_lt⟩⟩ := t
  fin_cases component
  · by_cases pos : 0 < a
    · simp [lowerSite, lowerFace, siteOf, Lattice.coordinate, b_lt, e_lt, Lattice.shift, finShift,
        pos]
      omega
    · simp [lowerSite, lowerFace, Lattice.coordinate, Lattice.shift, finShift, pos]
  · by_cases pos : 0 < b
    · simp [lowerSite, lowerFace, siteOf, Lattice.coordinate, a_lt, e_lt, Lattice.shift, finShift,
        pos]
      omega
    · simp [lowerSite, lowerFace, Lattice.coordinate, Lattice.shift, finShift, pos]
  · by_cases pos : 0 < e
    · simp [lowerSite, lowerFace, siteOf, Lattice.coordinate, a_lt, b_lt, Lattice.shift, finShift,
        pos]
      omega
    · simp [lowerSite, lowerFace, Lattice.coordinate, Lattice.shift, finShift, pos]

/-- **Above a site's upper face is the step up** from the site. -/
theorem upperSite_upperFace :
    s.upperSite component (s.upperFace component t) = Lattice.shift t component true := by
  obtain ⟨⟨a, a_lt⟩, ⟨b, b_lt⟩, ⟨e, e_lt⟩⟩ := t
  fin_cases component <;> simp [upperSite, upperFace, siteOf, Lattice.coordinate, dim, a_lt, b_lt,
    e_lt, Lattice.shift, finShift]

end SitesOfFaces

/-- **The faces of the `x` component**, indexed with their place along `x` first. -/
def facesX : s.Faces 0 ≃ Fin (s.nx + 1) × (Fin s.ny × Fin s.nz) where
  toFun i := (Fin.cast (by simp [faceDim, dim]) i.1, Fin.cast (by simp [faceDim, dim]) i.2.1,
    Fin.cast (by simp [faceDim, dim]) i.2.2)
  invFun f := (Fin.cast (by simp [faceDim, dim]) f.1, Fin.cast (by simp [faceDim, dim]) f.2.1,
    Fin.cast (by simp [faceDim, dim]) f.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

/-- **The faces of the `y` component**, indexed with their place along `y` first. -/
def facesY : s.Faces 1 ≃ Fin (s.ny + 1) × (Fin s.nx × Fin s.nz) where
  toFun i := (Fin.cast (by simp [faceDim, dim]) i.2.1, Fin.cast (by simp [faceDim, dim]) i.1,
    Fin.cast (by simp [faceDim, dim]) i.2.2)
  invFun f := (Fin.cast (by simp [faceDim, dim]) f.2.1, Fin.cast (by simp [faceDim, dim]) f.1,
    Fin.cast (by simp [faceDim, dim]) f.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

/-- **The faces of the `z` component**, indexed with their place along `z` first. -/
def facesZ : s.Faces 2 ≃ Fin (s.nz + 1) × (Fin s.nx × Fin s.ny) where
  toFun i := (Fin.cast (by simp [faceDim, dim]) i.2.2, Fin.cast (by simp [faceDim, dim]) i.1,
    Fin.cast (by simp [faceDim, dim]) i.2.1)
  invFun f := (Fin.cast (by simp [faceDim, dim]) f.2.1, Fin.cast (by simp [faceDim, dim]) f.2.2,
    Fin.cast (by simp [faceDim, dim]) f.1)
  left_inv _ := rfl
  right_inv _ := rfl

/-- An `x` face read from its place along `x` first is the face at the same coordinates. -/
@[simp]
theorem facesX_symm_apply (f : Fin (s.nx + 1) × (Fin s.ny × Fin s.nz)) :
    s.facesX.symm f = ((f.1, f.2.1, f.2.2) : s.Faces 0) :=
  rfl

/-- A `y` face read from its place along `y` first is the face at the same coordinates. -/
@[simp]
theorem facesY_symm_apply (f : Fin (s.ny + 1) × (Fin s.nx × Fin s.nz)) :
    s.facesY.symm f = ((f.2.1, f.1, f.2.2) : s.Faces 1) :=
  rfl

/-- A `z` face read from its place along `z` first is the face at the same coordinates. -/
@[simp]
theorem facesZ_symm_apply (f : Fin (s.nz + 1) × (Fin s.nx × Fin s.ny)) :
    s.facesZ.symm f = ((f.2.1, f.2.2, f.1) : s.Faces 2) :=
  rfl

end Shape

end MicroSimulator
