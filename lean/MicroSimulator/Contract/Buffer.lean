module

public import MicroSimulator.Spec.Flow.Grid /- FaceField, SiteField -/

/-!
# Buffers

A kernel reads and writes flat buffers in the layout of `Layout`: one value a face, one value a
site, or one value a face and then one value a site. A system that holds unknowns at some sites
alone has buffers over its *active* sites, one value an active site or six, one a slot; a kernel
of cells has `width` values a cell; and a list holds as many values as it is long. A
specification is stated on fields. This module turns each into the other and proves that a field
is read back from its buffer at the flat index of every face, every site, every active site,
every cell, and every entry of a list, so a specification on buffers is the specification on
fields.
-/

@[expose] public section

namespace MicroSimulator

namespace Contract

open Spec.Flow _root_.MicroSimulator.Lattice

/-- **A buffer as a field on the faces**: the value at a face is the value at its flat index. -/
def faceField {α : Type*} [Inhabited α] (s : Shape) (buffer : Array α) : FaceField s α :=
  fun component i => buffer[s.faceIndex component i]!

/-- **A field on the faces as a buffer**, one value at each flat index, and the default where no
face has the index. -/
def faceBuffer {α : Type*} [Inhabited α] (s : Shape) (field : FaceField s α) : Array α :=
  Array.ofFn fun k : Fin s.faceTotal =>
    match s.faceAt k.val with
    | some ⟨component, i⟩ => field component i
    | none => default

/-- **A field is read back from its buffer** at the flat index of every face. -/
theorem faceBuffer_faceIndex {α : Type*} [Inhabited α] (s : Shape) (field : FaceField s α)
    (component : Fin 3) (i : s.Faces component) :
    (faceBuffer s field)[s.faceIndex component i]! = field component i := by
  have below := s.faceIndex_lt component i
  unfold faceBuffer
  rw [getElem!_pos (Array.ofFn _) _ (by simpa using below), Array.getElem_ofFn,
    s.faceAt_faceIndex]

/-- **A buffer as a field on the sites**: the value at a site is the value at its flat index. -/
def siteField {α : Type*} [Inhabited α] (s : Shape) (buffer : Array α) : SiteField s α :=
  fun i => buffer[s.siteIndex i]!

/-- **A field on the sites as a buffer**, one value at each flat index. -/
def siteBuffer {α : Type*} [Inhabited α] (s : Shape) (field : SiteField s α) : Array α :=
  Array.ofFn fun k : Fin s.siteTotal =>
    match s.siteAt k.val with
    | some i => field i
    | none => default

/-- **A field is read back from its buffer** at the flat index of every site. -/
theorem siteBuffer_siteIndex {α : Type*} [Inhabited α] (s : Shape) (field : SiteField s α)
    (i : s.Sites) : (siteBuffer s field)[s.siteIndex i]! = field i := by
  have below := s.siteIndex_lt i
  unfold siteBuffer
  rw [getElem!_pos (Array.ofFn _) _ (by simpa using below), Array.getElem_ofFn, s.siteAt_siteIndex]

/-- **A buffer of faces and then sites as a field on the sites**: the value at a site is the
value at the number of faces plus its flat index. -/
def siteFieldAfterFaces {α : Type*} [Inhabited α] (s : Shape) (buffer : Array α) :
    SiteField s α :=
  fun i => buffer[s.faceTotal + s.siteIndex i]!

/-- **A field on the faces and one on the sites as one buffer**, the faces first. -/
def faceSiteBuffer {α : Type*} [Inhabited α] (s : Shape) (faces : FaceField s α)
    (sites : SiteField s α) : Array α :=
  faceBuffer s faces ++ siteBuffer s sites

/-- **The faces are read back** from a buffer of faces and then sites, at the flat index of every
face. -/
theorem faceSiteBuffer_faceIndex {α : Type*} [Inhabited α] (s : Shape) (faces : FaceField s α)
    (sites : SiteField s α) (component : Fin 3) (i : s.Faces component) :
    (faceSiteBuffer s faces sites)[s.faceIndex component i]! = faces component i := by
  have below : s.faceIndex component i < (faceBuffer s faces).size := by
    simpa [faceBuffer] using s.faceIndex_lt component i
  unfold faceSiteBuffer
  rw [getElem!_pos _ _ (by simp only [Array.size_append]; omega), Array.getElem_append_left below,
    ← getElem!_pos, faceBuffer_faceIndex]

/-- **The sites are read back** from a buffer of faces and then sites, at the number of faces
plus the flat index of every site. -/
theorem siteFieldAfterFaces_faceSiteBuffer {α : Type*} [Inhabited α] (s : Shape)
    (faces : FaceField s α) (sites : SiteField s α) (i : s.Sites) :
    siteFieldAfterFaces s (faceSiteBuffer s faces sites) i = sites i := by
  have size_faces : (faceBuffer s faces).size = s.faceTotal := by simp [faceBuffer]
  have below : s.siteIndex i < (siteBuffer s sites).size := by
    simpa [siteBuffer] using s.siteIndex_lt i
  unfold siteFieldAfterFaces faceSiteBuffer
  rw [getElem!_pos _ _ (by simp only [Array.size_append]; omega),
    Array.getElem_append_right (by omega)]
  simp only [size_faces, Nat.add_sub_cancel_left]
  rw [← getElem!_pos, siteBuffer_siteIndex]

/-! ## Active sites -/

/-- **A buffer as a field on the active sites**: the value at an active site is the value at its
place. -/
def activeField {α : Type*} [Inhabited α] (n : ℕ) (buffer : Array α) : Fin n → α :=
  fun i => buffer[i.val]!

/-- **A buffer as a field on the slots of the active sites**: the value in a direction at an
active site is the value at six times its place plus the slot of the direction. -/
def slotField {α : Type*} [Inhabited α] (n : ℕ) (buffer : Array α) : Fin n → Direction → α :=
  fun i d => buffer[6 * i.val + slot d]!

/-- **A field on the active sites as a buffer**, one value at each place. -/
def activeBuffer {α : Type*} (n : ℕ) (field : Fin n → α) : Array α :=
  Array.ofFn field

/-- **A field is read back from its buffer** at the place of every active site. -/
theorem activeBuffer_index {α : Type*} [Inhabited α] {n : ℕ} (field : Fin n → α) (i : Fin n) :
    (activeBuffer n field)[i.val]! = field i := by
  unfold activeBuffer
  rw [getElem!_pos (Array.ofFn field) i.val (by simp), Array.getElem_ofFn]

/-! ## Lists and cells -/

/-- **A list as a buffer**: a function of an index as a buffer of `n` values. -/
def indexBuffer {K : Type*} (n : ℕ) (f : ℕ → K) : Array K :=
  Array.ofFn fun k : Fin n => f k

/-- **A function is read back from its buffer** at every index below its length. -/
theorem indexBuffer_getElem {K : Type*} [Inhabited K] {n k : ℕ} (f : ℕ → K) (k_lt : k < n) :
    (indexBuffer n f)[k]! = f k := by
  unfold indexBuffer
  rw [getElem!_pos _ _ (by simpa using k_lt), Array.getElem_ofFn]

/-- **A buffer of cells**, `width` values a cell, the cells in order. -/
def cellBuffer {α : Type*} (cells width : ℕ) (value : ℕ → Fin width → α) : Array α :=
  Array.ofFn fun k : Fin (cells * width) =>
    value (k.val / width) ⟨k.val % width, Nat.mod_lt _ (Nat.pos_of_mul_pos_left
      (Nat.lt_of_le_of_lt (Nat.zero_le _) k.isLt))⟩

/-- **A value is read back from a buffer of cells** at `width` times its cell plus its place. -/
theorem cellBuffer_index {α : Type*} [Inhabited α] {cells width : ℕ}
    (value : ℕ → Fin width → α) {cell : ℕ} (below : cell < cells) (place : Fin width) :
    (cellBuffer cells width value)[cell * width + place.val]! = value cell place := by
  have width_pos : 0 < width := Nat.lt_of_le_of_lt (Nat.zero_le _) place.isLt
  have index_lt : cell * width + place.val < cells * width := by
    calc cell * width + place.val < cell * width + width := by omega
      _ = (cell + 1) * width := by rw [Nat.succ_mul]
      _ ≤ cells * width := Nat.mul_le_mul_right _ below
  unfold cellBuffer
  rw [getElem!_pos _ _ (by simpa using index_lt), Array.getElem_ofFn]
  have quotient : (cell * width + place.val) / width = cell := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ width_pos, Nat.div_eq_of_lt place.isLt,
      Nat.zero_add]
  have remainder : (cell * width + place.val) % width = place.val := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt place.isLt]
  simp only [quotient, remainder]

end Contract

end MicroSimulator
