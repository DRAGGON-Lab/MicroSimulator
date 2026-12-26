module

public import MicroSimulator.Cells.Division /- axisAcross -/
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic /- integral_const -/
public import Mathlib.Analysis.SpecialFunctions.Sqrt /- HasDerivAt.sqrt -/

/-!
# Matrix

The cells of a biofilm live in a *matrix* of polymers that they shed. It is a soft solid that takes
up space, holds the cells together and moves as they push it, and it is held here as *particles*:
spheres of one radius `ρ` that take part in contact as cells do and do not grow.

## How many

A cell of biomass `B` sheds matrix at the rate `κ B`. Over a step `Δt` this is `x = κ B Δt / b`
particles of biomass `b`, which is seldom a whole number. The cell sheds `⌊x + u⌋` of them, with `u`
drawn evenly from `[0, 1)`. That is one of the two whole numbers about `x`, and `x` on average
(`integral_shedCount`), so no cell has to remember what it still owes.

## Where

A particle starts where it touches the cell, with its center at the distance `R = r + ρ` from the
cell's centerline. Those places make a capsule of radius `R`. Let `h` be the height of the center
along the axis, `e` how far that is beyond the end of the centerline, and `q` a unit vector across
the axis. The center lies at

  `x + h p + w q`, with `w = √(R² - e²)`.

Its distance from the centerline is `R` at every height (`shedOffset_dist`), and no point of the
centerline is nearer (`shedOffset_dist_le`).

Archimedes found that a slice of a sphere has the area of the same slice of the cylinder around it.
For a capsule it follows that the area at a height is `2πR` per unit of height from one tip to the
other, over the cylinder and the caps alike (`band_eq`). So a height drawn evenly between the tips
and a direction drawn evenly around the axis give every part of the surface its share.
-/

@[expose] public section

open scoped RealInnerProductSpace

namespace MicroSimulator

/-- **How many particles** a cell sheds that owes `x`, for a number `u` drawn from `[0, 1)`. -/
def shedCount {K : Type*} [Ring K] [LinearOrder K] [FloorRing K] (x u : K) : ℤ := ⌊x + u⌋

/-- An integral sees only the inside of its interval. -/
theorem integral_of_inside {f : ℝ → ℝ} {a b c : ℝ} (a_le : a ≤ b)
    (inside : ∀ u ∈ Set.Ioo a b, f u = c) : ∫ u in a..b, f u = (b - a) * c := by
  rw [intervalIntegral.integral_of_le a_le, MeasureTheory.integral_Ioc_eq_integral_Ioo,
    MeasureTheory.setIntegral_congr_fun measurableSet_Ioo inside]
  simp [a_le]

/-- **A cell sheds `x` particles on average.** -/
theorem integral_shedCount (x : ℝ) : ∫ u in (0 : ℝ)..1, (shedCount x u : ℝ) = x := by
  set f := Int.fract x with f_eq
  have f_nonneg : 0 ≤ f := Int.fract_nonneg x
  have f_lt : f < 1 := Int.fract_lt_one x
  have whole : (⌊x⌋ : ℝ) + f = x := Int.floor_add_fract x
  have below : ∀ u ∈ Set.Ioo 0 (1 - f), (shedCount x u : ℝ) = ⌊x⌋ := by
    intro u inside
    have : ⌊x + u⌋ = ⌊x⌋ := Int.floor_eq_iff.mpr ⟨by linarith [inside.1], by linarith [inside.2]⟩
    simp [shedCount, this]
  have above : ∀ u ∈ Set.Ioo (1 - f) 1, (shedCount x u : ℝ) = ⌊x⌋ + 1 := by
    intro u inside
    have : ⌊x + u⌋ = ⌊x⌋ + 1 := Int.floor_eq_iff.mpr
      ⟨by push_cast; linarith [inside.1], by push_cast; linarith [inside.2]⟩
    simp [shedCount, this]
  have first : ∫ u in (0 : ℝ)..(1 - f), (shedCount x u : ℝ) = (1 - f) * ⌊x⌋ := by
    rw [integral_of_inside (by linarith) below, sub_zero]
  have second : ∫ u in (1 - f)..(1 : ℝ), (shedCount x u : ℝ) = f * (⌊x⌋ + 1) := by
    rw [integral_of_inside (by linarith) above, sub_sub_cancel]
  have measured : ∀ a b : ℝ,
      IntervalIntegrable (fun u => (shedCount x u : ℝ)) MeasureTheory.volume a b := fun a b =>
    Monotone.intervalIntegrable fun s t le => by
      exact_mod_cast Int.floor_le_floor (by linarith)
  rw [← intervalIntegral.integral_add_adjacent_intervals (measured 0 (1 - f)) (measured _ 1),
    first, second]
  linarith

section Place

/-- **The height** along the axis at which a particle starts, between the tips of a capsule of
centerline `l` and radius `R`, for a number `u` drawn from `[0, 1)`. -/
def shedHeight {K : Type*} [Field K] (l R u : K) : K := (2 * u - 1) * (l / 2 + R)

/-- **How far a height lies beyond the end of the centerline.** -/
def beyond {K : Type*} [Field K] [LinearOrder K] (l h : K) : K := max (|h| - l / 2) 0

variable {K : Type*} [Add K] [Sub K] [Mul K]

/-- **How far from the axis** a particle starts, `e` beyond the end of the centerline. -/
def shedReach (root : K → K) (R e : K) : K := root (R * R - e * e)

/-- **Where a particle starts**, from the cell's center, in coordinates: `h p + w q`. -/
def shedOffset (root : K → K) (R h e : K) (p q : Fin 3 → K) : Fin 3 → K := fun i =>
  h * p i + shedReach root R e * q i

end Place

variable {l R h : ℝ} {p q : ℝ³}

/-- The height of the point of the centerline nearest to a particle. -/
noncomputable def shedFoot (l h : ℝ) : ℝ := max (-(l / 2)) (min h (l / 2))

/-- The foot and what lies beyond it make up the height. -/
theorem sq_sub_shedFoot (l_nonneg : 0 ≤ l) (h : ℝ) :
    (h - shedFoot l h) ^ 2 = beyond l h ^ 2 := by
  unfold shedFoot beyond
  rcases le_total h (-(l / 2)) with low | low
  · rw [min_eq_left (by linarith), max_eq_left low, abs_of_nonpos (by linarith),
      max_eq_left (by linarith)]
    ring
  · rcases le_total h (l / 2) with high | high
    · rw [min_eq_left high, max_eq_right low, sub_self,
        max_eq_right (by linarith [abs_le.mpr ⟨low, high⟩])]
    · rw [min_eq_right high, max_eq_right (by linarith), abs_of_nonneg (by linarith),
        max_eq_left (by linarith)]

/-- The distance of a particle from a point of the axis. -/
theorem norm_shedOffset_sub_sq (unit_p : ‖p‖ = 1) (unit_q : ‖q‖ = 1) (across : ⟪q, p⟫ = 0)
    (within : beyond l h ≤ R) (s : ℝ) :
    ‖h • p + shedReach Real.sqrt R (beyond l h) • q - s • p‖ ^ 2 =
      (h - s) ^ 2 + (R ^ 2 - beyond l h ^ 2) := by
  have nonneg : 0 ≤ beyond l h := le_max_right _ _
  have split : h • p + shedReach Real.sqrt R (beyond l h) • q - s • p =
      (h - s) • p + shedReach Real.sqrt R (beyond l h) • q := by module
  have crossed : ⟪(h - s) • p, shedReach Real.sqrt R (beyond l h) • q⟫ = 0 := by
    rw [real_inner_smul_left, real_inner_smul_right, real_inner_comm, across]
    ring
  rw [split, norm_add_sq_real, crossed, norm_smul, norm_smul, unit_p, unit_q, mul_one, mul_one,
    Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, shedReach,
    Real.sq_sqrt (by nlinarith)]
  ring

/-- **A particle starts where it touches its cell**: its center is at the distance `R` from a point
of the centerline. -/
theorem shedOffset_dist (unit_p : ‖p‖ = 1) (unit_q : ‖q‖ = 1) (across : ⟪q, p⟫ = 0)
    (l_nonneg : 0 ≤ l) (R_pos : 0 < R) (within : beyond l h ≤ R) :
    ‖h • p + shedReach Real.sqrt R (beyond l h) • q - shedFoot l h • p‖ = R := by
  have squared := norm_shedOffset_sub_sq unit_p unit_q across within (shedFoot l h)
  rw [sq_sub_shedFoot l_nonneg] at squared
  exact (sq_eq_sq₀ (norm_nonneg _) R_pos.le).mp (by linarith)

/-- **No point of the centerline is nearer.** -/
theorem shedOffset_dist_le (unit_p : ‖p‖ = 1) (unit_q : ‖q‖ = 1) (across : ⟪q, p⟫ = 0)
    (within : beyond l h ≤ R) {s : ℝ} (on : |s| ≤ l / 2) :
    R ≤ ‖h • p + shedReach Real.sqrt R (beyond l h) • q - s • p‖ := by
  have squared := norm_shedOffset_sub_sq unit_p unit_q across within s
  have far : beyond l h ≤ |h - s| := by
    refine max_le ?_ (abs_nonneg _)
    linarith [abs_sub_abs_le_abs_sub h s]
  have nonneg : 0 ≤ beyond l h := le_max_right _ _
  have more : beyond l h ^ 2 ≤ (h - s) ^ 2 := by
    rw [← sq_abs (h - s)]
    gcongr
  exact le_of_sq_le_sq (by linarith) (norm_nonneg _)

/-- **Every band of the capsule has the area `2πR` per unit of height.** Over a cap the surface lies
at `w = √(R² - e²)` from the axis, and a band of it is longer than it is high by `√(1 + w'²)`. The
two make up for each other, and leave what the cylinder has. -/
theorem band_eq (R_pos : 0 < R) {e : ℝ} (inside : |e| < R) :
    HasDerivAt (fun e => √(R ^ 2 - e ^ 2)) (-e / √(R ^ 2 - e ^ 2)) e ∧
      √(R ^ 2 - e ^ 2) * √(1 + (-e / √(R ^ 2 - e ^ 2)) ^ 2) = R := by
  have left : 0 < R ^ 2 - e ^ 2 := by
    have := sq_lt_sq' (by linarith [(abs_lt.mp inside).1]) (abs_lt.mp inside).2
    linarith
  constructor
  · have inner : HasDerivAt (fun e : ℝ => R ^ 2 - e ^ 2) (-(2 * e)) e := by
      simpa using (hasDerivAt_pow 2 e).const_sub (R ^ 2)
    refine (inner.sqrt left.ne').congr_deriv ?_
    field_simp
  · rw [← Real.sqrt_mul left.le, div_pow, Real.sq_sqrt left.le,
      show (R ^ 2 - e ^ 2) * (1 + (-e) ^ 2 / (R ^ 2 - e ^ 2)) = R ^ 2 by field_simp; ring]
    exact Real.sqrt_sq R_pos.le

/-- **The worked examples of shedding**: particles that start beside a rod, over its end and at its
very tip, and one that a sphere sheds. The counts are those of cells that owe less than one particle
and more than one. -/
def sheddingExamples : List Example :=
  let shed (name : String) (x along : Fin 3 → ℚ) (l r ρ share u v : ℚ) (d : Fin 3 → ℚ) : Example :=
    let p := unitVector Rounded.sqrt (along ·)
    let q := axisAcross Rounded.sqrt p (d ·)
    let h := shedHeight l (r + ρ) v
    let offset := shedOffset Rounded.sqrt ((r + ρ : ℚ) : Rounded) (h : Rounded)
      ((beyond l h : ℚ) : Rounded) p q
    let owed := share * (r ^ 2 * (l + 2 * r)) / (2 * ρ ^ 3)
    let three (w : Fin 3 → ℚ) := [w 0, w 1, w 2]
    { name := name, shape := ⟨1, 1, 1⟩, h := ![1, 1, 1]
      inputs := [("center", .list (three x)), ("axis", .list (three along)), ("length", .number l),
        ("radius", .number r), ("particle radius", .number ρ), ("share shed", .number share),
        ("count draw", .number u), ("height draw", .number v), ("way draw", .list (three d))]
      answers := [("count", .known (.list [(shedCount owed u : ℚ)])),
        ("place", .ofList ((List.finRange 3).map fun i => (x i : Rounded) + offset i))] }
  [shed "beside a rod" ![1, -1 / 2, 1 / 4] ![3, 4, 0] 3 (1 / 2) (1 / 4) (1 / 64) (5 / 8) (5 / 8)
      ![0, 0, -2],
    shed "over the end of a rod" ![0, 1 / 4, 0] ![0, 0, 1] (3 / 2) (1 / 2) (3 / 4) (3 / 4) (1 / 4)
      (7 / 8) ![3, 4, 7],
    shed "at the tip of a rod" ![1 / 2, 0, 0] ![1, 0, 0] 2 (1 / 2) (1 / 2) (3 / 2) (3 / 4) 0
      ![1, 3, 4],
    shed "from a sphere" ![0, 0, 3] ![0, 1, 0] 0 (3 / 4) (1 / 2) (1 / 16) (7 / 8) (1 / 2)
      ![-5, 2, 12]]

end MicroSimulator
