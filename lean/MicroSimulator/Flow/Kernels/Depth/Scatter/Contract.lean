module

public import MicroSimulator.Engine.Buffer /- siteBuffer, siteBuffer_siteIndex, activeField -/
public import MicroSimulator.Engine.Contract /- KernelContract -/
public import MicroSimulator.Flow.Kernels.Depth.Scatter.Spec /- Flow.Kernels.depthScatter -/
public import Mathlib.Algebra.Order.Ring.Rat /- |q| on ℚ -/

/-!
# The contract of the scatter of the depth-averaged pressure

The scatter of the depth-averaged pressure, `depth_flow_scatter` across the engine, returns
`Flow.Kernels.depthScatter` at every site. It reads two buffers over the active sites: the pressure,
one value a site, and the flat index of the site each active site is. Each backend has its own
function: `scatter_depth_pressure` in `cpp/core/flow_depth_system.hpp` on the CPU, the kernel
`depth_flow_scatter` on CUDA, and `scatter_depth_pressure` in `cpp/metal/metal_flow.mm` on
Metal's host. The CPU fills its result with zeros, CUDA's solve clears the buffer before the
kernel writes the active sites, and Metal's solve writes into a new buffer, which Metal fills
with zeros; each probe does the same.

## Roundings

The scatter moves values and computes nothing, so each output takes no rounding,

  `k = 0`,

and must be exact on every backend. The CPU and CUDA move binary64 values. Metal moves pairs of
binary32 words, which the probe reads as the binary64 sum of the words; the fixture's pressures
are exact as a pair, a leading word and a trailing word that is not zero, so the test sees
whether both words move. With `k = 0` the precision does not enter the tolerance; the contract
states binary64 for the CPU and CUDA and `p = 45` for Metal's pairs, as the depth-averaged
operator does. The bound is the magnitude of the value,

  `B = |p|`.
-/

@[expose] public section

namespace MicroSimulator

namespace Flow.Kernels

open Engine

open Flow.Kernels Engine

/-- **The buffers of the scatter**, as `depth_flow_scatter` is handed them: the pressure of each
active site, and the flat index of the site each is. -/
structure DepthScatterBuffers (K : Type*) where
  /-- `active`, the pressure of each active site -/
  active : Array K
  /-- `sites`, the flat index of the site each active site is -/
  sites : Array ℕ

section DepthScatter

variable {K : Type*} [Zero K] [Inhabited K]

/-- **The scatter on flat buffers**: `Flow.Kernels.depthScatter` at the site of each flat index,
over as many active sites as the pressure holds. -/
def depthScatterBuffer (s : Shape) (buffers : DepthScatterBuffers K) : Array K :=
  let n := buffers.active.size
  siteBuffer s (depthScatter s (activeField n buffers.active) (activeField n buffers.sites))

/-- **On buffers the scatter is the specification**: at the flat index of a site it is
`Flow.Kernels.depthScatter` at that site, of the fields the buffers hold. -/
theorem depthScatterBuffer_siteIndex (s : Shape) (buffers : DepthScatterBuffers K)
    (site : s.Sites) :
    (depthScatterBuffer s buffers)[s.siteIndex site]! =
      depthScatter s (activeField buffers.active.size buffers.active)
        (activeField buffers.active.size buffers.sites) site :=
  siteBuffer_siteIndex _ _ site

end DepthScatter

/-- **The bound of the scatter on flat buffers**, `B = |p|` at every site. -/
def depthScatterBoundBuffer (s : Shape) (buffers : DepthScatterBuffers ℚ) : Array ℚ :=
  (depthScatterBuffer s buffers).map fun value => |value|

/-- **The contract of the scatter.** It moves values, so every backend must be exact. -/
def depthScatterContract : KernelContract where
  kernel := "depth_flow_scatter"
  specification := ``MicroSimulator.Flow.Kernels.depthScatter
  sources := [
    ⟨"cpu", "cpp/core/flow_depth_system.hpp", "scatter_depth_pressure", 53⟩,
    ⟨"metal", "cpp/metal/metal_flow.mm", "scatter_depth_pressure", 45⟩,
    ⟨"cuda", "cpp/cuda/kernels/flow_depth.cu", "depth_flow_scatter", 53⟩]
  arguments := [⟨"active", .activeSites, .f64⟩, ⟨"sites", .activeSites, .u32⟩]
  outputs := [⟨"pressure", .sites, 0⟩]

end Flow.Kernels

end MicroSimulator
