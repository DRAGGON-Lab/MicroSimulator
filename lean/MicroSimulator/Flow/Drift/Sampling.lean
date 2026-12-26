module

public import MicroSimulator.Grid.Fluid /- FluidGrid -/
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic /- integrals of powers -/

/-!
# The flow around a cell

The flow is known on the faces of the grid, and a cell is anywhere. The velocity at a site is the
mean of those on its two faces along each axis, and between sites it is interpolated, so that along
each axis a site has a share that falls in a straight line from one at the site to zero at the sites
beside it. From the outermost sites to the edge of the lattice, half a spacing on, the velocity
stays what it is there.

A cell of radius `r` does not feel the velocity at a point. It feels the mean around its center,
weighted by a tent that falls along each axis to zero at the distance `5/2 r`, the kernel
`Kernel.tent` of the coupled model. A site therefore weighs, along each axis, the integral of the
tent times the share of the site, `siteWeight`. Both are straight lines between a few places, so
Simpson's rule gives the integral exactly, `halfMoment_eq_integral`. Solid sites have no velocity to
give, and the weights of the fluid sites are divided by their sum.

The derivative along an axis is the difference of the means one radius to either side, over the
distance between them. At a point the velocity itself may have no limit as a grid is refined, such
as at the corner of a wall. The mean has one.
-/

@[expose] public section

namespace MicroSimulator

section Weights

variable {K : Type*} [Zero K] [One K] [Add K] [Sub K] [Mul K] [Div K] [NatCast K] [OfNat K 2]
  [LT K] [DecidableLT K]

/-- **The integral of a tent times a line**, `∫ (1 - |t| / q) (v + s t) dt` from `a` to `b`, by
Simpson's rule. The tent has its center at zero, which does not lie between the two. -/
def halfMoment (a b q v s : K) : K :=
  let at_ (t : K) := (1 - (if t < 0 then 0 - t else t) / q) * (v + s * t)
  if a < b then
    (b - a) * (at_ a + ((4 : ℕ) : K) * at_ ((a + b) / 2) + at_ b) / ((6 : ℕ) : K)
  else 0

/-- **The integral of a tent times a line** over the part from `a` to `b` that the tent reaches. -/
def moment (a b q v s : K) : K :=
  let greater (x y : K) := if x < y then y else x
  let lesser (x y : K) := if x < y then x else y
  halfMoment (greater a (0 - q)) (lesser b 0) q v s + halfMoment (greater a 0) (lesser b q) q v s

/-- **What a site weighs along an axis** of `n` sites in a tent about the coordinate `c` that
reaches `q` to either side, both in spacings. -/
def siteWeight (n i : ℕ) (c q : K) : K :=
  let site := (i : K) - c
  (if i = 0 then moment (site - 1 / 2) site q 1 0 else moment (site - 1) site q (1 - site) 1) +
    if i + 1 = n then moment site (site + 1 / 2) q 1 0
    else moment site (site + 1) q (1 + site) (0 - 1)

/-- **The weights of the sites along an axis.** The flow is the same everywhere along an axis one
site deep. -/
def axisWeights (n : ℕ) (c q : K) : List (ℕ × K) :=
  if n = 1 then [(0, 1)] else (List.range n).map fun i => (i, siteWeight n i c q)

namespace FluidGrid

variable (g : FluidGrid K)

/-- **The place at which a cell is taken to be**, in spacings from the first site: its own, or the
edge of the lattice where it has left it. -/
def seatOf (origin x : Fin 3 → K) (axis : Fin 3) : K :=
  let low := origin axis - 1 / 2 * g.h axis
  let high := origin axis + ((g.shape.dim axis : K) - 1 / 2) * g.h axis
  let inside := if x axis < low then low else if high < x axis then high else x axis
  (inside - origin axis) / g.h axis

/-- **The fluid sites around a cell** of radius `r` and their weights, in the tent about the place
`c`, given in spacings from the first site. -/
def fluidAround (r : K) (c : Fin 3 → K) : List (g.shape.Sites × K) :=
  let along (axis : Fin 3) :=
    axisWeights (g.shape.dim axis) (c axis) (((5 : ℕ) : K) / 2 * r / g.h axis)
  let sites := (along 0).flatMap fun a => (along 1).flatMap fun b => (along 2).map fun c =>
    (g.shape.siteOf fun | 0 => a.1 | 1 => b.1 | 2 => c.1, a.2 * b.2 * c.2)
  sites.filterMap fun (site, weight) =>
    (site.filter g.fluid).bind fun t => if 0 < weight then some (t, weight) else none

/-- **The mean velocity over weighted sites**, from the velocities on the faces; zero over none. -/
def meanVelocity (u : g.shape.Face → K) (sites : List (g.shape.Sites × K)) (axis : Fin 3) : K :=
  (sites.map fun (t, weight) => (u ⟨axis, g.shape.lowerFace axis t⟩ +
    u ⟨axis, g.shape.upperFace axis t⟩) / 2 * weight).sum / (sites.map (·.2)).sum

/-- **The velocity that a cell feels**, of radius `r` at the point `x`, for a grid whose first site
is at `origin`. -/
def velocityAt (origin : Fin 3 → K) (u : g.shape.Face → K) (r : K) (x : Fin 3 → K) :
    Fin 3 → K :=
  match g.fluidAround r (g.seatOf origin x) with
  | [] => fun _ => 0
  | sites => g.meanVelocity u sites

/-- **The velocity gradient that a cell feels**: the derivative of each component along each axis,
from the means one radius to either side. It is zero along an axis one site deep, and where one of
the two has no fluid site. -/
def gradientAt (origin : Fin 3 → K) (u : g.shape.Face → K) (r : K) (x : Fin 3 → K)
    (component axis : Fin 3) : K :=
  if g.shape.dim axis = 1 then 0
  else
    let c := g.seatOf origin x
    let beside (up : Bool) : List (g.shape.Sites × K) := g.fluidAround r fun i =>
      if i = axis then (if up then c i + r / g.h i else c i - r / g.h i) else c i
    match beside true, beside false with
    | [], _ => 0
    | _, [] => 0
    | above, below =>
      (g.meanVelocity u above component - g.meanVelocity u below component) / (2 * r)

end FluidGrid

end Weights

/-- **Simpson's rule gives the integral of a tent times a line**, on either side of its center. -/
theorem halfMoment_eq_integral {a b q : ℝ} (v s : ℝ) (le : a ≤ b) (side : 0 ≤ a ∨ b ≤ 0) :
    halfMoment a b q v s = ∫ t in a..b, (1 - |t| / q) * (v + s * t) := by
  -- on one side of its center the tent is a line as well
  have quadratic (e : ℝ) : ∫ t in a..b, (1 - e * t / q) * (v + s * t) =
      (b - a) * ((1 - e * a / q) * (v + s * a) +
        4 * ((1 - e * ((a + b) / 2) / q) * (v + s * ((a + b) / 2))) +
          (1 - e * b / q) * (v + s * b)) / 6 := by
    have expand : (fun t : ℝ => (1 - e * t / q) * (v + s * t)) =
        fun t => v + (s - e * v / q) * t - e * s / q * t ^ 2 := by
      funext t
      ring
    rw [expand, intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_add
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, integral_id, integral_pow,
      intervalIntegral.integral_const, smul_eq_mul]
    push_cast
    ring
  have size (t : ℝ) : (if t < 0 then 0 - t else t) = |t| := by
    split_ifs with negative
    · rw [abs_of_neg negative, zero_sub]
    · rw [abs_of_nonneg (not_lt.mp negative)]
  rcases le.eq_or_lt with rfl | lt
  · simp [halfMoment]
  simp only [halfMoment, size, ite_eq_left lt, Nat.cast_ofNat]
  rcases side with right | left
  · rw [abs_of_nonneg right, abs_of_nonneg (right.trans le),
      abs_of_nonneg (by linarith : 0 ≤ (a + b) / 2)]
    refine Eq.trans ?_ ((quadratic 1).symm.trans
      (intervalIntegral.integral_congr fun t t_mem => ?_))
    · ring
    · rw [Set.uIcc_of_le le] at t_mem
      simp only [one_mul, abs_of_nonneg (right.trans t_mem.1)]
  · rw [abs_of_nonpos left, abs_of_nonpos (le.trans left),
      abs_of_nonpos (by linarith : (a + b) / 2 ≤ 0)]
    refine Eq.trans ?_ ((quadratic (-1)).symm.trans
      (intervalIntegral.integral_congr fun t t_mem => ?_))
    · ring
    · rw [Set.uIcc_of_le le] at t_mem
      simp only [neg_mul, one_mul, abs_of_nonpos (t_mem.2.trans left)]

end MicroSimulator
