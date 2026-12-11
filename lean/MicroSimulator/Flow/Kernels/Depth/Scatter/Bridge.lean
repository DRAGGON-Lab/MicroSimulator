module

public import MicroSimulator.Flow.Kernels.Depth.Scatter.Spec /- Flow.Kernels.depthScatter -/

/-!
# The scatter of the specification puts each pressure at its site

`Flow.Kernels.depthScatter` specifies the scatter of the depth-averaged pressure over any
arithmetic: each active site's pressure written to the site it names, and zero at every other
site, the last active site winning where two name the same site. The reconstruction of the
velocity relies on two things of it, which this module proves:

* where the active sites name distinct sites, each site an active site names holds that active
  site's pressure, so the order in which the kernels write does not matter;
* a site no active site names holds zero, the pressure of a site the system does not determine.

The assembly of `DepthAveragedFlowSystem` in `cpp/core/flow_depth_system.hpp` numbers the active
sites in ascending order of the site, so they name distinct sites.
-/

@[expose] public section

namespace MicroSimulator

namespace Flow.Kernels

open Engine

open Flow.Kernels Engine

variable {K : Type*} [Zero K] (s : Shape) {n : ℕ} (active : Fin n → K) {sites : Fin n → ℕ}

/-- **A site is the active site that names it**, where the active sites name distinct sites. -/
theorem activeAt_eq_some (distinct : Function.Injective sites) {i : Fin n} {site : s.Sites}
    (names : sites i = s.siteIndex site) : activeAt s sites site = some i := by
  unfold activeAt
  cases found : (List.finRange n).reverse.find? (fun j => sites j = s.siteIndex site) with
  | none =>
    rw [List.find?_eq_none] at found
    exact absurd (by simpa using names) (found i (by simp))
  | some j =>
    have named : sites j = s.siteIndex site := by simpa using List.find?_some found
    rw [distinct (named.trans names.symm)]

/-- **A site no active site names is none of them.** -/
theorem activeAt_eq_none {site : s.Sites} (unnamed : ∀ i, sites i ≠ s.siteIndex site) :
    activeAt s sites site = none := by
  unfold activeAt
  rw [List.find?_eq_none]
  intro i _
  simpa using unnamed i

/-- **Each active site's pressure is at its site**, where the active sites name distinct sites,
whatever the order in which they are written. -/
theorem depthScatter_of_names (distinct : Function.Injective sites) {i : Fin n} {site : s.Sites}
    (names : sites i = s.siteIndex site) : depthScatter s active sites site = active i := by
  simp only [depthScatter, activeAt_eq_some s distinct names]

/-- **A site no active site names holds zero.** -/
theorem depthScatter_of_unnamed {site : s.Sites} (unnamed : ∀ i, sites i ≠ s.siteIndex site) :
    depthScatter s active sites site = 0 := by
  simp only [depthScatter, activeAt_eq_none s unnamed]

end Flow.Kernels

end MicroSimulator
