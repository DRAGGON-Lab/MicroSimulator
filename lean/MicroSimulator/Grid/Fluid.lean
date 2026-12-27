module

public import MicroSimulator.Grid.Faces /- Shape, Face -/

/-!
# The fluid on a grid

A device fills some sites of the grid with fluid and the rest with solid. Between two fluid sites
fluid crosses their face, and a port lets it cross a face at the edge of the grid. The faces that
*carry flow* hold the unknown velocities, and the velocity of every other face is zero.
-/

@[expose] public section

namespace MicroSimulator

/-- **The fluid on a grid**: which sites are fluid, and which faces carry flow. -/
structure FluidGrid (K : Type*) where
  /-- the number of sites along each axis -/
  shape : Shape
  /-- `h`, the spacing of each axis -/
  h : Fin 3 → K
  /-- whether a site is fluid -/
  fluid : shape.Sites → Bool
  /-- whether a face carries flow -/
  carries : shape.Face → Bool

namespace FluidGrid

/-- **The fluid around solid sites.** A face between two sites carries flow where both are fluid,
and a face at the edge of the grid where it is `opened` and the site beside it is fluid. -/
def around {K : Type*} (shape : Shape) (h : Fin 3 → K) (solid : shape.Sites → Bool)
    (opened : shape.Face → Bool) : FluidGrid K where
  shape := shape
  h := h
  fluid t := !solid t
  carries x := match shape.lowerSite x.1 x.2, shape.upperSite x.1 x.2 with
    | some below, some above => !solid below && !solid above
    | some t, none | none, some t => opened x && !solid t
    | none, none => false

variable {K : Type*} (g : FluidGrid K)

/-- **Whether a face touches fluid**: whether a site beside it is fluid. A face that touches none is
inside a solid. -/
def touchesFluid (x : g.shape.Face) : Bool :=
  (g.shape.lowerSite x.1 x.2).any g.fluid || (g.shape.upperSite x.1 x.2).any g.fluid

/-- **Whether no solid stands beside a face.** -/
def isClear (x : g.shape.Face) : Bool :=
  (g.shape.lowerSite x.1 x.2).all g.fluid && (g.shape.upperSite x.1 x.2).all g.fluid

/-- **The mean over the fluid sites beside a face** of a field on the sites. -/
def meanBeside [Zero K] [Add K] [Div K] [OfNat K 2] (f : g.shape.Sites → K)
    (x : g.shape.Face) : K :=
  match (g.shape.lowerSite x.1 x.2).filter g.fluid, (g.shape.upperSite x.1 x.2).filter g.fluid with
  | some below, some above => (f below + f above) / 2
  | some t, none | none, some t => f t
  | none, none => 0

/-- **Half of a field from each fluid site beside a face**, which is what the two half sites between
the face and their centers hold. At an open edge there is one alone. -/
def halvesBeside [Zero K] [Add K] [Div K] [OfNat K 2] (f : g.shape.Sites → K)
    (x : g.shape.Face) : K :=
  (((g.shape.lowerSite x.1 x.2).filter g.fluid).elim 0 f +
    ((g.shape.upperSite x.1 x.2).filter g.fluid).elim 0 f) / 2

end FluidGrid

end MicroSimulator
