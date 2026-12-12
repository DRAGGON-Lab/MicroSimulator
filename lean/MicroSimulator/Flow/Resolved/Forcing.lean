module

public import MicroSimulator.Flow.Resolved.Divergence /- G -/
public import Mathlib.Basic.Real.Basic /- ℝ -/

/-!
# The forcing

Two things drive the flow: the pressures held beyond the open faces at the edge of the grid, and the
force the cells exert on the fluid.

The solver seeks the pressure as a correction to one it knows already, since a small correction
loses fewer digits than a large pressure. The gradient of the known part moves to the right side of
the momentum balance, so the force on a face is the fall of the known pressure across it, with the
pressure held beyond the edge where the face has no site, and the mean force of the cells in the
fluid sites beside it. `force_eq` shows that the known pressure changes nothing: the correction
solves the equations with it exactly where the whole pressure solves them without.
-/

@[expose] public section

open Matrix

namespace MicroSimulator.FluidGrid

/-- **The force on a face** that carries flow, from a known pressure `p` at the sites, the pressure
`held` beyond each face at the edge of the grid, and the force `pushes` of the cells in each site
along each axis. -/
def force {K : Type*} [Zero K] [Add K] [Sub K] [Div K] [OfNat K 2] (g : FluidGrid K)
    (p : g.shape.Sites → K) (held : g.shape.Face → K) (pushes : Fin 3 → g.shape.Sites → K)
    (x : g.shape.Face) : K :=
  if g.carries x then
    ((g.shape.lowerSite x.1 x.2).elim (held x) p - (g.shape.upperSite x.1 x.2).elim (held x) p) /
      g.h x.1 + g.meanBeside (pushes x.1) x
  else 0

/-- **A known pressure enters as minus its gradient.** -/
theorem force_eq (g : FluidGrid ℝ) (p : g.shape.Sites → ℝ) (held : g.shape.Face → ℝ)
    (pushes : Fin 3 → g.shape.Sites → ℝ) {x : g.shape.Face} (carries : g.carries x)
    (clear : g.isClear x) :
    g.force p held pushes x = g.force 0 held pushes x - (g.G *ᵥ p) x := by
  rw [G_mulVec g p carries, force, force, ite_eq_left carries, ite_eq_left carries]
  unfold isClear at clear
  revert clear
  cases g.shape.lowerSite x.1 x.2 <;> cases g.shape.upperSite x.1 x.2 <;>
    intro clear <;> simp_all [pressureAt, Option.filter] <;> ring

section Examples

variable (g : FluidGrid ℚ)

/-- **The force on each face**, worked out on a grid. -/
def forceOf (name : String) (p : g.shape.Sites → ℚ) (pushes : Fin 3 → g.shape.Sites → ℚ) :
    Example :=
  let held (x : g.shape.Face) : ℚ := scatter 37 x.1 x.2 / 8 - 2
  g.worked name [("known pressure", .sites p), ("held pressure", .faces held),
      ("push along x", .sites (pushes 0)), ("push along y", .sites (pushes 1)),
      ("push along z", .sites (pushes 2))]
    [("force", .ofFaces (g.rounded.force (p ·) (held ·) (pushes · ·)))]

/-- **The worked examples of the forcing**: on each grid with a known pressure and cells, and on one
without either. -/
def forceExamples : List Example :=
  examples.map (fun (name, g) =>
      g.forceOf name g.pressure fun axis t => scatter 31 (axis + 5) t / 8 - 2) ++
    [channelWithPosts.forceOf "no known pressure" 0 fun axis t => scatter 31 (axis + 5) t / 8 - 2,
      channelWithPosts.forceOf "no cells" channelWithPosts.pressure 0]

end Examples

end MicroSimulator.FluidGrid
