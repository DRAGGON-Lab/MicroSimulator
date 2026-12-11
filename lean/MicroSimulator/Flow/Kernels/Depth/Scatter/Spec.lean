module

public import MicroSimulator.Engine.Grid /- SiteField -/

/-!
# The scatter of the depth-averaged pressure

The depth-averaged solver solves for one pressure at each *active* site, the sites whose pressure
the system determines, numbered in ascending order of the site. The velocity is reconstructed
from a pressure at every site of the grid, so the solved pressures are first *scattered* onto the
grid. This module specifies what the scatter must return at each site, from what it is handed:
the pressure of each active site, and the flat index of the site each active site is.

A site that an active site names holds that active site's pressure; every other site holds zero.
The kernels write each active site's pressure to the site it names, in ascending order of the
active site on the CPU and all at once on the GPU, into a buffer that is zero beforehand. Where
two active sites name the same site the result would depend on that order; the definition takes
the last, as the CPU does, and `Flow.Kernels.Depth.Scatter.Bridge` proves that where the active
sites name distinct sites, as the assembly's ascending numbering guarantees, each site holds the
pressure of the one active site that names it, whatever the order.

The engine computes it as `scatter_depth_pressure` in `cpp/core/flow_depth_system.hpp` on the CPU,
as `depth_flow_scatter` in `cpp/cuda/kernels/flow_depth.cu` into a buffer the host clears, and as
`scatter_depth_pressure` in `cpp/metal/metal_flow.mm` on Metal's host, into a new buffer, which
Metal fills with zeros, of pairs of binary32 words.
-/

@[expose] public section

namespace MicroSimulator

namespace Flow.Kernels

open Engine

variable {K : Type*} [Zero K] (s : Shape) {n : ℕ} (active : Fin n → K) (sites : Fin n → ℕ)

/-- **The active site that a site of the grid is**: the last active site that names its flat
index, if any does. -/
def activeAt (site : s.Sites) : Option (Fin n) :=
  (List.finRange n).reverse.find? fun i => sites i = s.siteIndex site

/-- **The scattered pressure at a site**: the pressure of the active site it is, and zero at a
site no active site names. -/
def depthScatter (site : s.Sites) : K :=
  match activeAt s sites site with
  | some i => active i
  | none => 0

end Flow.Kernels

end MicroSimulator
