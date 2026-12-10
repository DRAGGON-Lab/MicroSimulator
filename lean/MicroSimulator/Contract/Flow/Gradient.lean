module

public import MicroSimulator.Contract.Buffer /- faceBuffer, siteField -/
public import MicroSimulator.Contract.Kernel /- KernelContract -/
public import MicroSimulator.Spec.Flow.Gradient /- Spec.Flow.gradient -/
public import Mathlib.Algebra.Order.Ring.Rat /- |q| on ℚ -/

/-!
# The contract of the pressure gradient

`resolved_flow_gradient` returns `Spec.Flow.gradient` at every face. On a face that carries flow
the value is the difference of two masked pressures over the spacing of the face's own axis,

  `(p_above - p_below) / h`.

Reading a side and masking it is exact. The difference is one rounding. The kernels divide by
the spacing they are handed, `spacing` in `FlowGridParameters` on the GPU and the layout's
binary32 spacing widened to binary64 on the CPU, not by a quantity the host computes from it, so
no rounding of the host's enters.

The division is one rounding on the CPU and on CUDA, which compiles without fast math. Metal
compiles the resolved flow library in `cpp/metal/metal_flow.mm` with the default options, which
are fast math, and there the Metal Shading Language guarantees a quotient only to 2.5 units in
the last place, for a divisor between `2⁻¹²⁶` and `2¹²⁶`. A unit in the last place of `q` is at
most `2u |q|`, so the quotient's error is at most `5u |q|`, the error of five roundings. The
contract allows the six roundings of the least exact backend,

  `k = 6`,

against the bound

  `B = (|p_above| + |p_below|) / |h|`,

the sum of the magnitudes of the two terms `p_above / h` and `p_below / h`. Fast math also
flushes subnormal results to zero, which no fixture value is near. A face that carries no flow
returns zero, and its bound is zero: the kernel must return zero exactly; so does a face both of
whose sides read zero.
-/

@[expose] public section

namespace MicroSimulator

namespace Contract

open Spec.Flow

/-- **The buffers of the pressure gradient**, as `resolved_flow_gradient` is handed them: the
pressure and the fluid mask of each site, in the layout of `Layout`, and which faces carry
flow. -/
structure GradientBuffers (K : Type*) where
  /-- `pressure`, the pressure of each site -/
  pressure : Array K
  /-- `fluid`, whether each site is fluid -/
  fluid : Array Bool
  /-- `active`, whether each face carries flow -/
  active : Array Bool

section Gradient

variable {K : Type*} [Sub K] [Div K] [Zero K] [Inhabited K]

/-- **The pressure gradient on flat buffers**: `Spec.Flow.gradient` at the face of each flat
index. -/
def gradientBuffer (grid : Grid K) (buffers : GradientBuffers K) : Array K :=
  faceBuffer grid.shape fun component i =>
    gradient grid (siteField grid.shape buffers.pressure) (siteField grid.shape buffers.fluid)
      (faceField grid.shape buffers.active) component i

/-- **On buffers the gradient is the specification**: at the flat index of a face it is
`Spec.Flow.gradient` at that face, of the fields the buffers hold. -/
theorem gradientBuffer_faceIndex (grid : Grid K) (buffers : GradientBuffers K)
    (component : Fin 3) (i : grid.shape.Faces component) :
    (gradientBuffer grid buffers)[grid.shape.faceIndex component i]! =
      gradient grid (siteField grid.shape buffers.pressure) (siteField grid.shape buffers.fluid)
        (faceField grid.shape buffers.active) component i :=
  faceBuffer_faceIndex _ _ component i

end Gradient

/-- **The bound of the pressure gradient at a face**, `B = (|p_above| + |p_below|) / |h|`, and
zero on a face that carries no flow. -/
def gradientBound (grid : Grid ℚ) (pressure : SiteField grid.shape ℚ)
    (fluid : SiteField grid.shape Bool) (active : FaceField grid.shape Bool) (component : Fin 3)
    (i : grid.shape.Faces component) : ℚ :=
  if active component i then
    (|sidePressure grid pressure fluid (grid.shape.upperSite component i)| +
        |sidePressure grid pressure fluid (grid.shape.lowerSite component i)|) /
      |grid.spacing component|
  else 0

/-- **The bound of the pressure gradient on flat buffers.** -/
def gradientBoundBuffer (grid : Grid ℚ) (buffers : GradientBuffers ℚ) : Array ℚ :=
  faceBuffer grid.shape fun component i =>
    gradientBound grid (siteField grid.shape buffers.pressure) (siteField grid.shape buffers.fluid)
      (faceField grid.shape buffers.active) component i

/-- **The contract of the pressure gradient.** The CPU computes it in binary64 from inputs exact
in binary32, and the GPU backends in binary32. -/
def gradientContract : KernelContract where
  kernel := "resolved_flow_gradient"
  specification := "MicroSimulator.Spec.Flow.gradient"
  sources := [
    ⟨"cpu", "cpp/core/flow_resolved_system.hpp", "resolved_gradient", 53⟩,
    ⟨"metal", "cpp/metal/kernels/flow.metal", "resolved_flow_gradient", 24⟩,
    ⟨"cuda", "cpp/cuda/kernels/flow.cu", "resolved_flow_gradient", 24⟩]
  arguments := [
    ⟨"pressure", .sites, .f32⟩, ⟨"fluid", .sites, .u8⟩, ⟨"active", .faces, .u8⟩]
  outputs := [⟨"gradient", .faces, 6⟩]

end Contract

end MicroSimulator
