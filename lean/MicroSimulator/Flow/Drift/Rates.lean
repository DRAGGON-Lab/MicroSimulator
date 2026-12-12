module

public import MicroSimulator.Flow.Drift.Jeffery /- jefferyRate, shapeFactor -/
public import MicroSimulator.Flow.Drift.Sampling /- velocityAt, gradientAt -/
public import MicroSimulator.Grid.Examples /- scatter -/
public import Mathlib.Analysis.CStarAlgebra.Matrix /- Matrix.toEuclideanCLM -/
public import Mathlib.LinearAlgebra.CrossProduct /- a ⨯₃ b -/

/-!
# The drift of a free cell

A cell that nothing holds is carried by the flow. Its center `x` moves with the velocity `u` of the
fluid, and its axis `p` turns at Jeffery's rate,

  `dx/dt = u(x)`,   `dp/dt = Ω p + λ (E p - ⟪p, E p⟫ p)`.

A rod of centerline `L` and radius `r` turns as the spheroid of its aspect ratio, `(L + 2r) / 2r`,
whose shape factor `λ` is zero for a sphere and stays below one, `rodShape_mem`.

Over a step `Δt` both are taken at the *midpoint*: the cell moves for half a step at the velocity
and the rate where it stands, and the velocity and the rate found there serve the whole step. In a
flow that is linear in space the step is exact to second order, `midpointStep_affine`. The axis at
the midpoint is made a unit vector again, since Jeffery's equation keeps it one.

The contacts between cells need the turning as an angular velocity. For a unit axis that turns at
the rate `d` across itself it is `p ⨯ d`, `cross_cross_self_of_perp`. An axis without a direction
has no drift.
-/

@[expose] public section

open scoped RealInnerProductSpace
open ContinuousLinearMap (adjoint)
open Matrix

namespace MicroSimulator

section Definitions

variable {K : Type*} [Zero K] [One K] [Add K] [Sub K] [Mul K] [Div K] [OfNat K 2]

/-- **The sum over the three axes** of the products of two vectors. -/
def dotThree (a b : Fin 3 → K) : K := a 0 * b 0 + a 1 * b 1 + a 2 * b 2

/-- **The cross product.** -/
def crossThree (a b : Fin 3 → K) : Fin 3 → K
  | 0 => a 1 * b 2 - a 2 * b 1
  | 1 => a 2 * b 0 - a 0 * b 2
  | 2 => a 0 * b 1 - a 1 * b 0

/-- **The rate at which an axis turns** in a velocity gradient `G`, whose entry `G i j` is the
derivative of component `i` along axis `j`. -/
def turningRate (lam : K) (G : Fin 3 → Fin 3 → K) (p : Fin 3 → K) : Fin 3 → K :=
  let along i := dotThree (G i) p
  let across i := dotThree (fun j => G j i) p
  let strain i := (along i + across i) / 2
  fun i => (along i - across i) / 2 + lam * (strain i - p i * dotThree p strain)

/-- **The shape factor of a rod** of centerline `L` and radius `r`. -/
def rodShape (L r : K) : K :=
  let aspect := (L + 2 * r) / (2 * r)
  (aspect * aspect - 1) / (aspect * aspect + 1)

/-- **The unit vector along a vector**, or zero where it has no direction. -/
def unitVector [LT K] [DecidableLT K] (root : K → K) (v : Fin 3 → K) : Fin 3 → K :=
  let length := root (dotThree v v)
  fun i => if 0 < length then v i / length else 0

/-- **One midpoint step** of a point that the velocity field `u` carries. -/
def midpoint (u : (Fin 3 → K) → Fin 3 → K) (Δt : K) (x : Fin 3 → K) : Fin 3 → K :=
  fun i => x i + u x i * (Δt / 2)

/-- **The velocity and the angular velocity of a cell** over a step, for a velocity field `u` and
its gradient `G`; none where the axis has no direction. -/
def driftRates [LT K] [DecidableLT K] (root : K → K) (u : (Fin 3 → K) → Fin 3 → K)
    (G : (Fin 3 → K) → Fin 3 → Fin 3 → K) (Δt L r : K) (x p : Fin 3 → K) :
    Option ((Fin 3 → K) × (Fin 3 → K)) :=
  let middle := midpoint u Δt x
  let turned i := p i + turningRate (rodShape L r) (G x) p i * (Δt / 2)
  let d := turningRate (rodShape L r) (G middle) (unitVector root turned)
  if 0 < dotThree turned turned then
    some (u middle, crossThree p d)
  else none

end Definitions

/-- **The turning rate is Jeffery's.** -/
theorem turningRate_eq_jefferyRate (a : ℝ) (G : Matrix (Fin 3) (Fin 3) ℝ) (p : Fin 3 → ℝ) :
    WithLp.toLp 2 (turningRate (shapeFactor a) G p) =
      jefferyRate a (toEuclideanCLM (𝕜 := ℝ) G) (WithLp.toLp 2 p) := by
  have transposed : adjoint (toEuclideanCLM (𝕜 := ℝ) G) = toEuclideanCLM (𝕜 := ℝ) Gᵀ := by
    rw [← ContinuousLinearMap.star_eq_adjoint, ← map_star, star_eq_conjTranspose,
      conjTranspose_eq_transpose_of_trivial]
  ext i
  fin_cases i <;>
  · simp [jefferyRate, rotationRate, strainRate, transposed, turningRate, dotThree,
      PiLp.inner_apply, Fin.sum_univ_three, mulVec, dotProduct, transpose_apply]
    ring

/-- **The shape factor of a rod is that of the spheroid of its aspect ratio.** -/
theorem rodShape_eq (L r : ℝ) : rodShape L r = shapeFactor ((L + 2 * r) / (2 * r)) := by
  simp only [rodShape, shapeFactor, sq]

/-- **The shape factor of a rod lies in `[0, 1)`.** -/
theorem rodShape_mem {L r : ℝ} (L_nonneg : 0 ≤ L) (r_pos : 0 < r) :
    rodShape L r ∈ Set.Ico 0 1 := by
  have aspect_ge_one : 1 ≤ (L + 2 * r) / (2 * r) := by
    rw [one_le_div (by positivity)]
    linarith
  simp only [rodShape]
  constructor
  · exact div_nonneg (by nlinarith) (by positivity)
  · rw [div_lt_one (by positivity)]
    linarith

/-- **A sphere has no shape factor.** -/
theorem rodShape_sphere {r : ℝ} (r_pos : 0 < r) : rodShape 0 r = 0 := by
  have aspect_one : (0 + 2 * r) / (2 * r) = 1 := by
    rw [zero_add]
    exact div_self (by positivity)
  simp only [rodShape, aspect_one]
  norm_num

/-- **In a flow linear in space a midpoint step is exact to second order.** -/
theorem midpointStep_affine (A : Matrix (Fin 3) (Fin 3) ℝ) (c x : Fin 3 → ℝ) (Δt : ℝ) :
    let u := fun y => A *ᵥ y + c
    x + Δt • u (midpoint u Δt x) = x + Δt • (A *ᵥ x + c) + (Δt ^ 2 / 2) • A *ᵥ (A *ᵥ x + c) := by
  have half : midpoint (fun y => A *ᵥ y + c) Δt x = x + (Δt / 2) • (A *ᵥ x + c) := by
    funext i
    simp only [midpoint, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  simp only [half, mulVec_add, mulVec_smul]
  module

/-- **A vector with a direction gives a unit vector.** -/
theorem dotThree_unitVector {v : Fin 3 → ℝ} (directed : 0 < dotThree v v) :
    dotThree (unitVector Real.sqrt v) (unitVector Real.sqrt v) = 1 := by
  have length_pos := Real.sqrt_pos.mpr directed
  have square := Real.mul_self_sqrt directed.le
  have scaled : dotThree (unitVector Real.sqrt v) (unitVector Real.sqrt v) =
      dotThree v v / (√(dotThree v v) * √(dotThree v v)) := by
    simp only [unitVector, length_pos, ↓reduceIte]
    generalize √(dotThree v v) = length at length_pos
    simp only [dotThree]
    field_simp
  rw [scaled, square, div_self directed.ne']

/-- **The cross product is Mathlib's.** -/
theorem crossThree_eq (a b : Fin 3 → ℝ) : crossThree a b = a ⨯₃ b := by
  ext i
  fin_cases i <;> simp [crossThree, cross_apply]

/-- A unit axis `p` turning at a rate `d` across it rotates at the angular velocity `p ⨯ d`:
that rotation turns the axis at `d`. -/
theorem cross_cross_self_of_perp {p d : Fin 3 → ℝ} (unit_p : p ⬝ᵥ p = 1) (perp : p ⬝ᵥ d = 0) :
    (p ⨯₃ d) ⨯₃ p = d := by
  simp only [dotProduct, Fin.sum_univ_three] at unit_p perp
  ext i
  fin_cases i
  · simp only [cross_apply, Fin.isValue, Fin.zero_eta, cons_val_one, cons_val_zero, cons_val]
    linear_combination d 0 * unit_p - p 0 * perp
  · simp only [cross_apply, Fin.isValue, Fin.mk_one, cons_val_one, cons_val_zero, cons_val]
    linear_combination d 1 * unit_p - p 1 * perp
  · simp only [cross_apply, Fin.isValue, Fin.reduceFinMk, cons_val_one, cons_val_zero, cons_val]
    linear_combination d 2 * unit_p - p 2 * perp

namespace FluidGrid

/-- **A cell of an example.** -/
structure DriftingCell where
  /-- the center -/
  x : Fin 3 → ℚ
  /-- the axis -/
  p : Fin 3 → ℚ
  /-- the length of the centerline -/
  L : ℚ
  /-- the radius -/
  r : ℚ
  /-- whether the cell is held in place -/
  held : Bool := false

/-- **The drift of cells**, worked out on a grid. A cell that is held has none. -/
def driftOf (g : FluidGrid ℚ) (name : String) (origin : Fin 3 → ℚ) (u : g.shape.Face → ℚ)
    (Δt : ℚ) (cells : List DriftingCell) : Example :=
  let floor (a : Rounded) : ℕ := ⌊a.value⌋₊
  let rates (cell : DriftingCell) : List Rounded :=
    let found := driftRates Rounded.sqrt (g.rounded.velocityAt floor (origin ·) (u ·))
      (g.rounded.gradientAt floor (origin ·) (u ·)) Δt cell.L cell.r (cell.x ·) (cell.p ·)
    match if cell.held then none else found with
    | some (v, w) => [v 0, v 1, v 2, w 0, w 1, w 2]
    | none => List.replicate 6 0
  { name := name, shape := g.shape, h := g.h
    inputs := [("solid", .sites (indicator fun t => !g.fluid t)), ("velocity", .faces u),
      ("first site, x", .number (origin 0)), ("first site, y", .number (origin 1)),
      ("first site, z", .number (origin 2)), ("step", .number Δt),
      ("held", .list (cells.map fun cell => if cell.held then 1 else 0)),
      ("centers and lengths", .list (cells.flatMap fun c => [c.x 0, c.x 1, c.x 2, c.L])),
      ("axes and radii", .list (cells.flatMap fun c => [c.p 0, c.p 1, c.p 2, c.r]))]
    answers := [("velocity and angular velocity", .ofList (cells.flatMap rates))] }

/-- **The worked examples of the drift.** Where the velocity varies from face to face the step is
zero, so that the cells are sampled where they stand. The shears have a step, and the axes in them
are chosen so that the square roots at the midpoint are rational. -/
def driftExamples : List Example :=
  let varied {s : Shape} (x : s.Face) : ℚ := scatter 41 x.1 x.2 / 8 - 5 / 2
  let shear {s : Shape} (x : s.Face) : ℚ :=
    ![3 / 4 * Lattice.coordinate x.2 1, 1 / 2, 1 / 4] x.1
  let crossShear {s : Shape} (x : s.Face) : ℚ :=
    ![1 / 2, 15 / 32 * Lattice.coordinate x.2 0, 1 / 4] x.1
  let box := device ⟨4, 3, 3⟩ ![1 / 2, 1, 1 / 4] fun _ _ _ => false
  let channel := device ⟨5, 4, 2⟩ ![1 / 2, 1 / 2, 1] fun x y z =>
    (x == 2 && (y == 1 || y == 2)) || ((x == 4 || x == 1) && y == 3 && z == 1)
  let layer := device ⟨3, 6, 1⟩ ![1 / 2, 1, 2] fun _ _ _ => false
  let posts := device ⟨8, 6, 1⟩ ![1 / 2, 1, 2] fun x y _ =>
    (x == 4 && (y == 1 || y == 3)) || (x == 6 && y == 3)
  let across := device ⟨6, 8, 1⟩ ![1, 1 / 2, 2] fun _ _ _ => false
  [box.driftOf "no solid, no step" ![1 / 4, -1 / 2, 0] varied 0 [
      { x := ![7 / 8, 1 / 2, 1 / 8], p := ![0, 0, 1], L := 3, r := 1 / 2, held := true },
      { x := ![9 / 8, 1 / 4, 5 / 16], p := ![1, 0, 0], L := 3 / 2, r := 1 / 4 },
      { x := ![-1 / 2, 3 / 4, 3 / 8], p := ![3 / 8, 1 / 2, 0], L := 1, r := 1 / 2 },
      { x := ![3, 5 / 2, 1], p := ![0, -3 / 4, 1], L := 5 / 2, r := 1 / 4 },
      { x := ![5 / 4, 0, 1 / 4], p := ![0, 1, 0], L := 0, r := 1 / 2 },
      { x := ![1, 1, 1 / 4], p := ![0, 0, 0], L := 1, r := 1 / 2 },
      { x := ![1 / 2, -1, -1 / 2], p := ![0, 0, -1], L := 7 / 4, r := 1 / 8 }],
    channel.driftOf "beside solids, no step" ![0, 0, 1 / 2] varied 0 [
      { x := ![3 / 4, 5 / 8, 3 / 4], p := ![0, 1, 0], L := 2, r := 1 / 4 },
      { x := ![1, 3 / 4, 1 / 2], p := ![1, 0, 0], L := 1, r := 1 / 2 },
      { x := ![15 / 8, 11 / 8, 5 / 4], p := ![0, 0, 1], L := 1 / 2, r := 1 / 4 },
      { x := ![1 / 4, 1 / 4, 1], p := ![-3 / 8, 0, 1 / 2], L := 3, r := 1 / 2 },
      { x := ![9 / 8, 1, 3 / 2], p := ![0, -1, 0], L := 1, r := 1 / 4 },
      { x := ![3 / 4, 5 / 4, 3 / 2], p := ![0, 0, 1], L := 1, r := 1 / 4 }],
    layer.driftOf "a shear" 0 shear 4 [
      { x := ![1 / 2, 2, 0], p := ![1, 0, 0], L := 0, r := 1 / 2 },
      { x := ![1 / 4, 3, 1], p := ![0, 1, 0], L := 0, r := 1 / 4 },
      { x := ![3 / 4, -1 / 2, 1 / 2], p := ![1, 0, 0], L := 3 / 2, r := 1 / 4 },
      { x := ![1 / 4, -1 / 2, 0], p := ![0, 1, 0], L := 1, r := 1 / 2 },
      { x := ![1 / 2, 3, -1], p := ![0, 0, 1], L := 1, r := 1 / 4 },
      { x := ![5 / 4, 11 / 2, 0], p := ![0, -1, 0], L := 2, r := 1 / 2 }],
    posts.driftOf "a shear past posts" 0 shear 4 [
      { x := ![1 / 4, 1, 0], p := ![1, 0, 0], L := 0, r := 1 / 2 },
      { x := ![2, -1 / 2, 0], p := ![1, 0, 0], L := 3 / 2, r := 1 / 4 },
      { x := ![3 / 4, 3 / 2, 0], p := ![0, 1, 0], L := 0, r := 1 / 2 }],
    across.driftOf "a shear along the other axis" 0 crossShear 4 [
      { x := ![3 / 2, 1 / 2, 0], p := ![1, 0, 0], L := 1, r := 1 / 2 }]]

end FluidGrid

end MicroSimulator
