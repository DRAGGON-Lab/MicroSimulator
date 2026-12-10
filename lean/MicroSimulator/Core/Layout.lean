module

public import Mathlib.Data.Fintype.Prod /- Fintype (Fin 3 × Bool) -/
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
Steps can be retraced, which is why the operators built from them are symmetric.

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

end Shape

end MicroSimulator
