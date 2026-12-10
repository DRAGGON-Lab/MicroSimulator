module

public import MicroSimulator.Spec.Flow.Grid /- FaceField, SiteField -/

/-!
# Buffers

A kernel reads and writes flat buffers in the layout of `Layout`: one value a face, or one value
a site. A specification is stated on fields. This module turns each into the other and proves
that a field is read back from its buffer at the flat index of every face and every site, so a
specification on buffers is the specification on fields.
-/

@[expose] public section

namespace MicroSimulator

namespace Contract

open Spec.Flow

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

end Contract

end MicroSimulator
