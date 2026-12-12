module

public import MicroSimulator.Grid.Examples /- FluidGrid, the example grids -/
public import MicroSimulator.Transport.Limiter /- vanLeerFaceValue -/

/-!
# Convection

A fluid with density carries its own momentum along, which adds the term `∇·(u u)` to the balance of
momentum. On the grid each face stands in a *control volume*, the box that reaches halfway to the
next face on every side, and the term is what the flow carries out of that box, over its size.

Through the *side* between a face `x` and the next face `y` along an axis the flow carries the flux
`a φ`.

* `a` is the velocity that carries, along the axis. Along the faces' own axis it is the mean of the
  two velocities. Across it, it is the mean of the velocities of the faces that span the side, one
  above each site beside `x`.
* `φ` is the velocity carried. It is the upwind one of `u x` and `u y`, corrected toward the other
  by the limiter of `Transport.Limiter`, so it lies between the two.

A side across the axis carries nothing where a wall stands between `x` and `y`, and neither does one
at the edge of the grid. At the edge along the axis the fluid comes in or goes out at the face's own
velocity, and the flux is `u x ^ 2`.

The flux through a side leaves one control volume and enters the next, so convection moves momentum
and makes none: along a row of faces the fluxes cancel but for those at its ends, `sum_fluxes`. A
uniform stream that conserves volume is not accelerated, `convection_of_uniform`.
-/

@[expose] public section

namespace MicroSimulator.FluidGrid

section Definitions

variable {K : Type*} [Zero K] [Add K] [Sub K] [Mul K] [Div K] [OfNat K 2] [LT K] [DecidableLT K]
  [LE K] [DecidableLE K] (g : FluidGrid K) (u : g.shape.Face → K)

/-- **The velocity that carries** momentum through the side between `x` and the next face `y`. -/
def carrier (x y : g.shape.Face) (axis : Fin 3) : K :=
  if axis = x.1 then (u x + u y) / 2
  else match g.shape.lowerSite x.1 x.2, g.shape.upperSite x.1 x.2 with
    | some s, some t =>
      (u ⟨axis, g.shape.upperFace axis s⟩ + u ⟨axis, g.shape.upperFace axis t⟩) / 2
    | some t, none | none, some t => u ⟨axis, g.shape.upperFace axis t⟩
    | none, none => 0

/-- **The velocity one step beyond a face**, or the face's own where a wall or the edge of the grid
stands there. -/
def beyond (x : g.shape.Face) (d : Lattice.Direction) : K :=
  match Shape.step x d with
  | some z => if d.1 = x.1 ∨ g.touchesFluid z then u z else u x
  | none => u x

/-- **The momentum flux** through the side between `x` and the next face `y` along an axis. -/
def sideFlux (x y : g.shape.Face) (axis : Fin 3) : K :=
  let a := g.carrier u x y axis
  if axis = x.1 ∨ (g.touchesFluid x ∧ g.touchesFluid y) then
    a * if 0 ≤ a then vanLeerFaceValue (u x) (u y) (g.beyond u x (axis, false))
      else vanLeerFaceValue (u y) (u x) (g.beyond u y (axis, true))
  else 0

/-- **The flux through the edge of the grid** beside a face. -/
def edgeFlux (x : g.shape.Face) (axis : Fin 3) : K :=
  if axis = x.1 then u x * u x else 0

/-- **The flux through the upper side** of a face's control volume. -/
def fluxAbove (x : g.shape.Face) (axis : Fin 3) : K :=
  match Shape.step x (axis, true) with
  | some y => g.sideFlux u x y axis
  | none => g.edgeFlux u x axis

/-- **The flux through the lower side** of a face's control volume. -/
def fluxBelow (x : g.shape.Face) (axis : Fin 3) : K :=
  match Shape.step x (axis, false) with
  | some y => g.sideFlux u y x axis
  | none => g.edgeFlux u x axis

/-- **What the flow carries out along an axis**, over the spacing. An axis one site deep is passed
over. -/
def convectionAlong (x : g.shape.Face) (axis : Fin 3) : K :=
  if g.shape.dim axis = 1 then 0 else (g.fluxAbove u x axis - g.fluxBelow u x axis) / g.h axis

/-- **The convection of momentum**, `∇·(u u)`, on the faces that carry flow. -/
def convection (x : g.shape.Face) : K :=
  if g.carries x then
    g.convectionAlong u x 0 + g.convectionAlong u x 1 + g.convectionAlong u x 2
  else 0

end Definitions

section Theorems

variable {g : FluidGrid ℝ} {u : g.shape.Face → ℝ}

/-- **The side above a face is the side below the next**, and carries the same flux for both. -/
theorem fluxAbove_eq_fluxBelow {x y : g.shape.Face} {axis : Fin 3}
    (next : Shape.step x (axis, true) = some y) : g.fluxAbove u x axis = g.fluxBelow u y axis := by
  have back : Shape.step y (axis, false) = some x := Shape.step_symm.mp next
  simp only [fluxAbove, fluxBelow, next, back]

/-- **Along a row of faces the fluxes cancel but for those at its ends.** -/
theorem sum_fluxes {n : ℕ} (row : ℕ → g.shape.Face) {axis : Fin 3}
    (next : ∀ i < n, Shape.step (row i) (axis, true) = some (row (i + 1))) :
    ∑ i ∈ Finset.range (n + 1), (g.fluxAbove u (row i) axis - g.fluxBelow u (row i) axis) =
      g.fluxAbove u (row n) axis - g.fluxBelow u (row 0) axis := by
  induction n with
  | zero => simp
  | succ n previous =>
    rw [Finset.sum_range_succ, previous fun i i_lt => next i (by omega),
      fluxAbove_eq_fluxBelow (next n (by omega))]
    ring

/-- **The velocity carried lies between those of the two faces.** -/
theorem sideFlux_eq_carrier_mul {x y : g.shape.Face} {axis : Fin 3}
    (no_wall : axis = x.1 ∨ (g.touchesFluid x ∧ g.touchesFluid y)) :
    ∃ φ ∈ Set.uIcc (u x) (u y), g.sideFlux u x y axis = g.carrier u x y axis * φ := by
  simp only [sideFlux, no_wall, ↓reduceIte]
  split_ifs
  · exact ⟨_, vanLeerFaceValue_mem_uIcc, rfl⟩
  · exact ⟨_, Set.uIcc_comm (u x) (u y) ▸ vanLeerFaceValue_mem_uIcc, rfl⟩

/-- **Two faces of one velocity pass it on as it is.** -/
theorem sideFlux_of_eq {x y : g.shape.Face} {axis : Fin 3}
    (no_wall : axis = x.1 ∨ (g.touchesFluid x ∧ g.touchesFluid y)) (same : u y = u x) :
    g.sideFlux u x y axis = g.carrier u x y axis * u x := by
  obtain ⟨φ, between, flux⟩ := sideFlux_eq_carrier_mul (u := u) no_wall
  rw [same, Set.uIcc_self] at between
  rw [flux, Set.mem_singleton_iff.mp between]

/-- **A uniform stream that conserves volume is not accelerated.** Where a face has a next face on
every side, with no wall between and with its own velocity, the convection vanishes as soon as the
velocities that carry it have no divergence over its control volume. -/
theorem convection_of_uniform {x : g.shape.Face} {above below : Fin 3 → g.shape.Face}
    (next : ∀ axis, Shape.step x (axis, true) = some (above axis))
    (previous : ∀ axis, Shape.step x (axis, false) = some (below axis))
    (fluid : g.touchesFluid x ∧ ∀ axis, g.touchesFluid (above axis) ∧ g.touchesFluid (below axis))
    (uniform : ∀ axis, u (above axis) = u x ∧ u (below axis) = u x)
    (deep : ∀ axis, g.shape.dim axis ≠ 1)
    (conserves : ∑ axis, (g.carrier u x (above axis) axis - g.carrier u (below axis) x axis) /
      g.h axis = 0) : g.convection u x = 0 := by
  have along : ∀ axis, g.convectionAlong u x axis =
      (g.carrier u x (above axis) axis - g.carrier u (below axis) x axis) / g.h axis * u x := by
    intro axis
    simp only [convectionAlong, deep, ↓reduceIte, fluxAbove, fluxBelow, next, previous]
    rw [sideFlux_of_eq (.inr ⟨fluid.1, (fluid.2 axis).1⟩) (uniform axis).1,
      sideFlux_of_eq (.inr ⟨(fluid.2 axis).2, fluid.1⟩) (uniform axis).2.symm, (uniform axis).2]
    ring
  rw [Fin.sum_univ_three] at conserves
  simp only [convection, along]
  split_ifs
  · linear_combination u x * conserves
  · rfl

end Theorems

section Examples

/-- **`∇·(u u)`**, worked out on a grid. -/
def convectionOf (g : FluidGrid ℚ) (name : String)
    (u : g.shape.Face → ℚ) : Example :=
  g.worked name [("velocity", .faces u)]
    [("convection", .ofFaces (g.rounded.convection fun x => u x))]

/-- **The worked examples of convection**: a flow on each grid, and past the posts a stream that
runs one way and then the other. Beside a post the stream meets the limiter with no face beyond. -/
def convectionExamples : List Example :=
  examples.map (fun (name, g) => g.convectionOf name g.velocity) ++
    [channelWithPosts.convectionOf "a stream past the posts" channelWithPosts.stream,
      channelWithPosts.convectionOf "the stream reversed" fun x => -channelWithPosts.stream x]

end Examples

end MicroSimulator.FluidGrid
