module

public import MicroSimulator.Engine.Buffer /- faceField, faceBuffer, siteField, siteBuffer -/
public import MicroSimulator.Flow.Kernels.Drift.Rates.Contract /- Rounded -/
public import MicroSimulator.Engine.Contract /- KernelContract -/
public import MicroSimulator.Flow.Kernels.Resolved.Assembly.Spec /-
Flow.Kernels.Resolved.Assembly.Spec -/

/-!
# The contract of the assembly of the resolved flow system

The constructor of `ResolvedFlowSystem` returns the masks, drag, and weights of
`Flow.Kernels.Resolved.Assembly.Spec` for the grid, the solid sites, the stated distances of the
walls, the drag of the sites and of their cells, the inertia, and the faces a boundary opens. It is
host code that every backend shares: the CPU, Metal, and CUDA solvers each hand their kernels the
arrays of one assembly. So the contract names the CPU's function only.

*The masks* `fluid`, `exists`, and `active` are exact, and their bound is zero.

*The arithmetic.* The drag of a face is computed in binary32: the drag of a site and of its cells
summed, the sum of those beside the face, its quotient by their count, one or two, which is exact,
and the inertia added. The wall drag and the weight are computed in binary64, from binary32
distances and spacings, and each is rounded once to binary32 at the end, the wall drag before it
is added to the drag. The constants `0.1`, `1.5`, `0.5`, `2`, and `6` are binary64; `0.1` is not
exact, and its rounding is counted as one, the quotient `1 / 10` of the specification.

Every operation in binary64 rounds by at most `2⁻⁵³ < 2⁻²⁴`, so the contract counts every rounding
in either format as one of binary32, by the rules of `Rounded`: the specification is evaluated
over `Rounded`, and each value that is not exact takes one rounding more for its conversion to
binary32. That count is no smaller than the roundings of the engine's path.

*The decisions.* A distance is interpolated at a point half a spacing from a site's center along
one axis and on whole sites along the others, so the weights of the interpolation are `0`, `½`,
or `1`, each product of a weight and a binary32 distance is exact in binary64, and the
interpolation is one correctly rounded sum of at most two exact terms. Its sign is therefore the
sign of the exact value, and the tests of `here`, `next`, and `beyond` against zero take the
specification's branch. The tests of a reach against `0.1` and `1.5` compare rounded values: the
oracle refuses a case in which the exact value is within `2⁻⁴⁰` of its threshold, relative to the
threshold, where the engine's rounding, at most a few units of `2⁻⁵³`, could take the other
branch. A corner whose weight is zero is passed over exactly.

*The roundings.* By the rules of `Rounded`, every input exact:

* an interpolated distance takes at most `1`; the difference `here - next` `2`, the ratio
  `0 + 2 · 2 + 1 = 6`, and `1 + next / (next - beyond)` `7`, so a reach takes at most `7`;
* a term of the wall drag: `1 / θ` `2 · 7 + 1 = 15`, less the hold `16`, times `1 / h²`, which
  takes at most `3`, `20`; six terms summed from zero `25`, and the conversion `26`; the mean drag
  takes `3`, and the drag of the face `27`;
* a factor of a weight: between walls the span takes `8`, its cube `26`, `6 a b` `16`, the
  quotient `26 + 2 · 16 + 1 = 59`; beside one wall `32`; the product of two factors `119`, and the
  conversion `120`.

So the contract allows `k = 27` for the drag and `k = 120` for the weight, `γ_k ≈ 7.2 · 10⁻⁶` in
binary32. With each value the oracle writes the bound and the count of roundings of its own path;
a value the counting finds exact has a count of zero, and the function must return it exactly. A
face that carries no flow has drag zero and weight one, exactly.
-/

@[expose] public section

namespace MicroSimulator

open Numerics

namespace Flow.Kernels

open Engine

open Flow.Kernels Engine

/-- **The inputs of the assembly**, as the constructor of `ResolvedFlowSystem` is handed them:
the solid sites, whether the grid states the distance of its walls and that distance at each
site, the drag of each site and of its cells, the inertia, and the faces the boundary opens. -/
structure AssemblyBuffers (K : Type*) where
  /-- `obstacles`, whether each site is solid -/
  obstacles : Array Bool
  /-- whether the grid states the distance of its walls -/
  stated : Bool
  /-- `wall_distance`, the distance of each site's center from the nearest wall -/
  wallDistance : Array K
  /-- `drag`, the drag of each site -/
  drag : Array K
  /-- the drag of the cells in each site -/
  cellDrag : Array K
  /-- `inertia`, what a step adds to the drag of every face that carries flow -/
  inertia : K
  /-- `open`, the exterior faces the boundary opens -/
  opened : Array Bool

namespace AssemblyBuffers

variable {K : Type*} [Inhabited K] (s : Shape) (buffers : AssemblyBuffers K)

/-- **The assembly the buffers describe.** -/
def assembly : Assembly K s where
  solid := siteField s buffers.obstacles
  wallDistance := if buffers.stated then some (siteField s buffers.wallDistance) else none
  drag := siteField s buffers.drag
  cellDrag := siteField s buffers.cellDrag
  inertia := buffers.inertia
  opened := faceField s buffers.opened

/-- **The buffers mapped** value by value into another arithmetic. -/
def map {L : Type*} (f : K → L) : AssemblyBuffers L where
  obstacles := buffers.obstacles
  stated := buffers.stated
  wallDistance := buffers.wallDistance.map f
  drag := buffers.drag.map f
  cellDrag := buffers.cellDrag.map f
  inertia := f buffers.inertia
  opened := buffers.opened

end AssemblyBuffers

section Masks

variable {K : Type*} [Inhabited K] (grid : Grid K) (buffers : AssemblyBuffers K)

/-- **The fluid sites on flat buffers.** -/
def assemblyFluidBuffer : Array Bool :=
  siteBuffer grid.shape (buffers.assembly grid.shape).fluid

/-- **The faces that exist on flat buffers.** -/
def assemblyPresentBuffer : Array Bool :=
  faceBuffer grid.shape (buffers.assembly grid.shape).present

/-- **The faces that carry flow on flat buffers.** -/
def assemblyActiveBuffer : Array Bool :=
  faceBuffer grid.shape (buffers.assembly grid.shape).active

/-- **On buffers the fluid sites are the specification's**, at the flat index of every site. -/
theorem assemblyFluidBuffer_siteIndex (i : grid.shape.Sites) :
    (assemblyFluidBuffer grid buffers)[grid.shape.siteIndex i]! =
      (buffers.assembly grid.shape).fluid i :=
  siteBuffer_siteIndex _ _ i

/-- **On buffers the faces that exist are the specification's**, at the flat index of every
face. -/
theorem assemblyPresentBuffer_faceIndex (component : Fin 3) (i : grid.shape.Faces component) :
    (assemblyPresentBuffer grid buffers)[grid.shape.faceIndex component i]! =
      (buffers.assembly grid.shape).present component i :=
  faceBuffer_faceIndex _ _ component i

/-- **On buffers the faces that carry flow are the specification's**, at the flat index of every
face. -/
theorem assemblyActiveBuffer_faceIndex (component : Fin 3) (i : grid.shape.Faces component) :
    (assemblyActiveBuffer grid buffers)[grid.shape.faceIndex component i]! =
      (buffers.assembly grid.shape).active component i :=
  faceBuffer_faceIndex _ _ component i

end Masks

section Values

variable {K : Type*} [Add K] [Sub K] [Mul K] [Div K] [Zero K] [One K] [NatCast K] [LT K] [LE K]
  [DecidableRel (α := K) (· < ·)] [DecidableRel (α := K) (· ≤ ·)] [Inhabited K]
  (grid : Grid K) (buffers : AssemblyBuffers K)

/-- **The drag of the faces on flat buffers.** -/
def assemblyDragBuffer : Array K :=
  faceBuffer grid.shape (Assembly.faceDrag grid (buffers.assembly grid.shape))

/-- **The weights of the faces on flat buffers.** -/
def assemblyWeightBuffer : Array K :=
  faceBuffer grid.shape (buffers.assembly grid.shape).fluxWeight

/-- **On buffers the drag is the specification's**, at the flat index of every face. -/
theorem assemblyDragBuffer_faceIndex (component : Fin 3) (i : grid.shape.Faces component) :
    (assemblyDragBuffer grid buffers)[grid.shape.faceIndex component i]! =
      Assembly.faceDrag grid (buffers.assembly grid.shape) component i :=
  faceBuffer_faceIndex _ _ component i

/-- **On buffers the weight is the specification's**, at the flat index of every face. -/
theorem assemblyWeightBuffer_faceIndex (component : Fin 3) (i : grid.shape.Faces component) :
    (assemblyWeightBuffer grid buffers)[grid.shape.faceIndex component i]! =
      (buffers.assembly grid.shape).fluxWeight component i :=
  faceBuffer_faceIndex _ _ component i

end Values

/-- **A value converted to binary32**: one rounding more, unless the counting finds it exact. -/
def Rounded.toBinary32 (r : Rounded) : Rounded :=
  if r.exact then r else { r with roundings := r.roundings + 1 }

/-- **The grid over `Rounded`**, each spacing an input. -/
def roundedGrid (grid : Grid ℚ) : Grid Rounded :=
  ⟨grid.shape, fun axis => Rounded.input (grid.spacing axis)⟩

/-- **The drag of the faces over `Rounded`**, the wall drag converted to binary32 where the grid
states the distance of its walls. -/
def roundedFaceDrag (grid : Grid ℚ) (buffers : AssemblyBuffers ℚ) : Array Rounded :=
  let rounded := assemblyDragBuffer (roundedGrid grid) (buffers.map Rounded.input)
  if buffers.stated then rounded.map Rounded.toBinary32 else rounded

/-- **The weights of the faces over `Rounded`**, converted to binary32. -/
def roundedFluxWeight (grid : Grid ℚ) (buffers : AssemblyBuffers ℚ) : Array Rounded :=
  (assemblyWeightBuffer (roundedGrid grid) (buffers.map Rounded.input)).map Rounded.toBinary32

/-- **The bound of a mask**: zero, so the mask must be exact. -/
def maskBound (values : Array Bool) : Array ℚ :=
  values.map fun _ => 0

/-- **The contract of the assembly.** Host code that every backend shares, which the CPU computes
in binary32 and binary64 and returns in binary32. -/
def assemblyContract : KernelContract where
  kernel := "resolved_flow_assembly"
  specification := ``MicroSimulator.Flow.Kernels.Assembly
  sources := [⟨"cpu", "cpp/core/flow_resolved_system.hpp", "ResolvedFlowSystem", 24⟩]
  arguments := [
    ⟨"obstacles", .sites, .u8⟩, ⟨"stated", .scalar, .u8⟩, ⟨"wall_distance", .sites, .f32⟩,
    ⟨"drag", .sites, .f32⟩, ⟨"cell_drag", .sites, .f32⟩, ⟨"inertia", .scalar, .f32⟩,
    ⟨"open", .faces, .u8⟩]
  outputs := [⟨"fluid", .sites, 0⟩, ⟨"exists", .faces, 0⟩, ⟨"active", .faces, 0⟩,
    ⟨"face_drag", .faces, 27⟩, ⟨"flux_weight", .faces, 120⟩]

end Flow.Kernels

end MicroSimulator
