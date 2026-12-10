module

public import MicroSimulator.Spec.Flow.Grid /- Grid, FaceField, SiteField -/

/-!
# The wall shear stress

The resolved solver reports, for every site, the largest shear stress a wall exerts on the
fluid of that site. This module specifies what the kernel must return at each site, from what it
is handed: the velocity of every face, which sites are fluid, which axes are periodic, the
viscosity `μ`, the distance `reach` of each site's center from a solid wall, and the grid.

The velocity at a site's center is the mean of the two faces of each component that bound it,

  `c_k = ½ (u_k⁻ + u_k⁺)`.

Along each axis of the grid that is more than one site deep, and in each direction along it,
down and then up, the site may face a *wall*: a neighbor that is solid, or, at the end of the
grid along an axis that is not periodic, an exterior face whose velocity is zero. A wall along
the axis `n` exerts the stress

  `2 μ √(Σ_{t ≠ n} c_t²) / h_n`,

the tangential velocity falling to zero half a spacing from the center. Where the wall is a
solid neighbor and the site states a positive `reach`, it exerts instead

  `μ √(c_0² + c_1² + c_2²) / reach`,

the whole velocity falling to zero over that distance. The value is the largest stress of a
wall, and zero where no wall stands beside the site, and on a solid site.

The square root is an argument, `root`, since the arithmetics the definition serves do not share
one: over `ℝ` it is `Real.sqrt`, and over `ℚ` the oracle evaluates it with `Rat.sqrt`, which is
the square root exactly on the squares of rationals. `Theory.Flow.WallShear` proves the properties
the kernel is relied on for, and that the evaluation over `ℚ` is the one over `ℝ` wherever every
argument of the root is such a square.

The definition follows the kernels' order of operations: the sums of squares in the order of the
components, the factor `2 μ` before the root, the quotient last, and the directions in the
kernels' order. The engine computes it as `resolved_flow_wall_shear` in
`cpp/metal/kernels/flow.metal` and `cpp/cuda/kernels/flow.cu`, and as `site_wall_shear` in
`cpp/core/flow_resolved_system.hpp` on the CPU.
-/

@[expose] public section

namespace MicroSimulator

namespace Spec.Flow

open _root_.MicroSimulator.Lattice

/-- A coordinate of a site, moved one face up where `up` holds along the component's axis, is a
coordinate of a face of that component. -/
theorem siteFace_lt {n : ℕ} (k : Fin n) (up : Bool) (along : Prop) [Decidable along] :
    k.val + (if up = true ∧ along then 1 else 0) < n + if along then 1 else 0 := by
  have := k.isLt
  split_ifs <;> simp_all; omega

/-- **The face of a site** of one velocity component: the face below the site along the
component's axis, or above it where `up` holds, as `face_index` of the site's coordinate or of
the coordinate one higher. -/
def siteFace (s : Shape) (component : Fin 3) (i : s.Sites) (up : Bool) : s.Faces component :=
  (⟨_, siteFace_lt i.1 up (0 = component)⟩, ⟨_, siteFace_lt i.2.1 up (1 = component)⟩,
    ⟨_, siteFace_lt i.2.2 up (2 = component)⟩)

variable {K : Type*} [Add K] [Mul K] [Div K] [Zero K] [One K] [Max K] [LT K] [DecidableEq K]
  [DecidableRel (α := K) (· < ·)]

variable (grid : Grid K) (root : K → K) (velocity : FaceField grid.shape K)
  (fluid : SiteField grid.shape Bool) (periodic : Fin 3 → Bool) (viscosity : K)
  (reach : SiteField grid.shape K)

/-- **One half**, `0.5` of the kernels, as `1 / (1 + 1)`. -/
def half : K := 1 / (1 + 1)

/-- **The velocity at a site's center** along one component: the mean of the face below the site
and the face above it, `½ (u⁻ + u⁺)`. -/
def center (i : grid.shape.Sites) (component : Fin 3) : K :=
  half * (velocity component (siteFace grid.shape component i false) +
    velocity component (siteFace grid.shape component i true))

/-- **The square of the tangential velocity** at a site, for a wall along `normal`: the sum of
the squares of the other components, in the order of the components, from zero. -/
def tangentialSquare (i : grid.shape.Sites) (normal : Fin 3) : K :=
  ([0, 1, 2] : List (Fin 3)).foldl (fun square tangent =>
    if tangent = normal then square
    else square + center grid velocity i tangent * center grid velocity i tangent) 0

/-- **The square of the whole velocity** at a site, `c_0² + c_1² + c_2²`, in that order. -/
def wholeSquare (i : grid.shape.Sites) : K :=
  center grid velocity i 0 * center grid velocity i 0 +
    center grid velocity i 1 * center grid velocity i 1 +
    center grid velocity i 2 * center grid velocity i 2

/-- **Whether a wall stands beside a site in a direction**: the neighbor is solid, or there is no
neighbor, the axis is not periodic, and the exterior face carries no velocity. -/
def isWall (i : grid.shape.Sites) (d : Direction) : Bool :=
  match shift i d.1 d.2 with
  | some j => !fluid j
  | none => !periodic d.1 && decide (velocity d.1 (siteFace grid.shape d.1 i d.2) = 0)

/-- **The stress of a wall** beside a site in a direction: `μ √(c²) / reach` where the wall is a
solid neighbor and `reach` is positive, and `2 μ √(c_t²) / h` of the tangential velocity
otherwise. -/
def wallStress (i : grid.shape.Sites) (d : Direction) : K :=
  if (shift i d.1 d.2).isSome = true ∧ 0 < reach i then
    viscosity * root (wholeSquare grid velocity i) / reach i
  else (1 + 1) * viscosity * root (tangentialSquare grid velocity i d.1) / grid.spacing d.1

/-- **What one direction makes of the largest stress** so far: nothing along an axis one site
deep or where no wall stands, and otherwise the larger of it and the wall's stress. -/
def shearStep (i : grid.shape.Sites) (largest : K) (d : Direction) : K :=
  if grid.shape.dim d.1 = 1 then largest
  else if isWall grid velocity fluid periodic i d then
    max largest (wallStress grid root velocity viscosity reach i d)
  else largest

/-- **The wall shear stress at a site.** On a fluid site, the largest stress of a wall beside it,
over the directions in the kernels' order from zero; zero on a solid site. -/
def wallShear (i : grid.shape.Sites) : K :=
  if fluid i then
    directions.foldl (shearStep grid root velocity fluid periodic viscosity reach i) 0
  else 0

end Spec.Flow

end MicroSimulator
