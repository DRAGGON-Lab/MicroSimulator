module

public import MicroSimulator.Cells.Rod /- Rod, B, capsuleVolume, lowerTip, upperTip -/
public import MicroSimulator.Foundations.Coordinates /- dotThree, unitVector -/
public import MicroSimulator.Example /- Example -/

/-!
# Division

*Division* replaces a rod with two daughters end to end along its axis. The daughters' outer
tips sit where the parent's were and their inner caps touch, so the two new caps take `2r` from
the parent's centerline, and what is left is shared by a fraction `α` strictly between zero and
one:

  `l₁ = α(l - 2r)`,   `l₂ = (1 - α)(l - 2r)`.

Both daughters keep the parent's radius and axis. A parent whose centerline is shorter than `2r`
has no room for the two caps and cannot divide.

Since `l₁ + l₂ = l - 2r`, the full lengths satisfy `L₁ + L₂ = L`, and with one radius that is

  `B₁ + B₂ = B`

for every fraction `α`. The capsule volume is not conserved: the daughters displace `(2/3)πr³`
less than their parent, because two caps have appeared. This is why the balances of nutrient
against growth are stated in biomass.

## The axis of a daughter

A rod's daughters keep its axis, and the colony they found is a chain until something turns them. A
coccus divides when its centerline has just the length of the two new caps, so its daughters are
spheres, which have no axis of their own, and the next division may go another way. A daughter may
therefore be given a new axis `q`, drawn from a vector `d` that points every way alike:

* *any* way, `q = d / ‖d‖`;
* *across* the parent's axis, `q = (d - ⟪d, p⟫ p) / ‖d - ⟪d, p⟫ p‖`, which is how cocci that divide
  in alternating planes form squares and cubes of cells.

A turn about the center changes neither a daughter's biomass nor, for a sphere, the space it fills.
The centers of the daughters are `l/2 + r` apart (`norm_x_second_sub_x_first`), which is the
distance `2r` of two spheres that touch where the parent was as long as its new caps.
-/

@[expose] public section

open Real

namespace MicroSimulator

section Definitions

variable {K : Type*} [Zero K] [Add K] [Sub K] [Mul K] [Div K] [OfNat K 2]

/-- **The length of a daughter**, `α(l - 2r)`, for its share `α` of the available centerline. -/
def daughterLength (α l r : K) : K := α * (l - 2 * r)

/-- **How far the center of a daughter** of length `l'` lies from that of its parent of length `l`,
`(l - l') / 2`. -/
def daughterShift (l l' : K) : K := (l - l') / 2

/-- **An axis across** the axis `p`, drawn from the vector `d`. -/
def axisAcross [LT K] [DecidableLT K] (root : K → K) (p d : Fin 3 → K) : Fin 3 → K :=
  unitVector root fun i => d i - dotThree d p * p i

end Definitions

/-- **Division.** The data of a division of `parent`: the fraction `α` of the available
centerline that the first daughter receives. -/
structure Division (parent : Rod) where
  /-- `α`, the fraction of the available centerline that the first daughter receives -/
  α : ℝ
  /-- `0 < α` -/
  α_pos : 0 < α
  /-- `α < 1` -/
  α_lt_one : α < 1
  /-- the parent's centerline has room for the two new caps, `2r ≤ l` -/
  long_enough : 2 * parent.r ≤ parent.l

namespace Division

variable {parent : Rod} (division : Division parent)

/-- **The first daughter**, with `l₁ = α(l - 2r)`, whose lower tip is the parent's. -/
noncomputable def first : Rod where
  x := parent.lowerTip +
    ((daughterLength division.α parent.l parent.r + 2 * parent.r) / 2) • parent.p
  p := parent.p
  l := daughterLength division.α parent.l parent.r
  r := parent.r
  unit_p := parent.unit_p
  l_nonneg := mul_nonneg division.α_pos.le (sub_nonneg.mpr division.long_enough)
  r_pos := parent.r_pos

/-- **The second daughter**, with `l₂ = (1 - α)(l - 2r)`, whose upper tip is the parent's. -/
noncomputable def second : Rod where
  x := parent.upperTip -
    ((daughterLength (1 - division.α) parent.l parent.r + 2 * parent.r) / 2) • parent.p
  p := parent.p
  l := daughterLength (1 - division.α) parent.l parent.r
  r := parent.r
  unit_p := parent.unit_p
  l_nonneg :=
    mul_nonneg (sub_nonneg.mpr division.α_lt_one.le) (sub_nonneg.mpr division.long_enough)
  r_pos := parent.r_pos

/-- The daughters' centerlines share what the two new caps leave, `l₁ + l₂ = l - 2r`. -/
theorem l_first_add_l_second :
    division.first.l + division.second.l = parent.l - 2 * parent.r := by
  change division.α * (parent.l - 2 * parent.r) + (1 - division.α) * (parent.l - 2 * parent.r) = _
  ring

/-- The daughters' full lengths add up to the parent's, `L₁ + L₂ = L`. -/
theorem L_first_add_L_second : division.first.L + division.second.L = parent.L := by
  change division.α * (parent.l - 2 * parent.r) + 2 * parent.r +
    ((1 - division.α) * (parent.l - 2 * parent.r) + 2 * parent.r) = parent.l + 2 * parent.r
  ring

/-- **Division conserves biomass**, `B₁ + B₂ = B`, for every fraction `α`. -/
theorem B_first_add_B_second : division.first.B + division.second.B = parent.B := by
  change π * parent.r ^ 2 * (division.α * (parent.l - 2 * parent.r) + 2 * parent.r) +
    π * parent.r ^ 2 * ((1 - division.α) * (parent.l - 2 * parent.r) + 2 * parent.r) =
    π * parent.r ^ 2 * (parent.l + 2 * parent.r)
  ring

/-- **Division does not conserve capsule volume.** The daughters displace `(2/3)πr³` less than
their parent. -/
theorem capsuleVolume_first_add_second :
    division.first.capsuleVolume + division.second.capsuleVolume =
      parent.capsuleVolume - 2 / 3 * π * parent.r ^ 3 := by
  change π * parent.r ^ 2 * (division.α * (parent.l - 2 * parent.r)) + 4 / 3 * π * parent.r ^ 3 +
    (π * parent.r ^ 2 * ((1 - division.α) * (parent.l - 2 * parent.r)) +
      4 / 3 * π * parent.r ^ 3) =
    π * parent.r ^ 2 * parent.l + 4 / 3 * π * parent.r ^ 3 - 2 / 3 * π * parent.r ^ 3
  ring

/-- The first daughter's lower tip is the parent's. -/
theorem lowerTip_first : division.first.lowerTip = parent.lowerTip := by
  change parent.lowerTip +
      ((division.α * (parent.l - 2 * parent.r) + 2 * parent.r) / 2) • parent.p -
      ((division.α * (parent.l - 2 * parent.r) + 2 * parent.r) / 2) • parent.p = parent.lowerTip
  abel

/-- The second daughter's upper tip is the parent's. -/
theorem upperTip_second : division.second.upperTip = parent.upperTip := by
  change parent.upperTip -
      (((1 - division.α) * (parent.l - 2 * parent.r) + 2 * parent.r) / 2) • parent.p +
      (((1 - division.α) * (parent.l - 2 * parent.r) + 2 * parent.r) / 2) • parent.p =
    parent.upperTip
  abel

/-- **The daughters touch.** The first daughter's upper tip is the second daughter's lower tip,
so the two fill the parent end to end with neither a gap nor an overlap. -/
theorem upperTip_first_eq_lowerTip_second :
    division.first.upperTip = division.second.lowerTip := by
  change parent.x - ((parent.l + 2 * parent.r) / 2) • parent.p +
      ((division.α * (parent.l - 2 * parent.r) + 2 * parent.r) / 2) • parent.p +
      ((division.α * (parent.l - 2 * parent.r) + 2 * parent.r) / 2) • parent.p =
    parent.x + ((parent.l + 2 * parent.r) / 2) • parent.p -
      (((1 - division.α) * (parent.l - 2 * parent.r) + 2 * parent.r) / 2) • parent.p -
      (((1 - division.α) * (parent.l - 2 * parent.r) + 2 * parent.r) / 2) • parent.p
  module

/-- **The first daughter's center** lies behind the parent's by `(l - l₁) / 2`. -/
theorem x_first :
    division.first.x = parent.x - daughterShift parent.l division.first.l • parent.p := by
  change parent.x - ((parent.l + 2 * parent.r) / 2) • parent.p +
      ((division.first.l + 2 * parent.r) / 2) • parent.p = _
  unfold daughterShift
  module

/-- **The second daughter's center** lies ahead of the parent's by `(l - l₂) / 2`. -/
theorem x_second :
    division.second.x = parent.x + daughterShift parent.l division.second.l • parent.p := by
  change parent.x + ((parent.l + 2 * parent.r) / 2) • parent.p -
      ((division.second.l + 2 * parent.r) / 2) • parent.p = _
  unfold daughterShift
  module

/-- **The daughters' centers are `l/2 + r` apart**, for every fraction `α`. Where the parent was as
long as its two new caps that is `2r`, and the daughters are spheres that touch however they are
turned. -/
theorem norm_x_second_sub_x_first :
    ‖division.second.x - division.first.x‖ = parent.l / 2 + parent.r := by
  have shared := division.l_first_add_l_second
  have apart : division.second.x - division.first.x = (parent.l / 2 + parent.r) • parent.p := by
    rw [division.x_first, division.x_second, daughterShift, daughterShift,
      show division.second.l = parent.l - 2 * parent.r - division.first.l by linarith]
    module
  have l_nonneg := parent.l_nonneg
  have r_pos := parent.r_pos
  rw [apart, norm_smul, parent.unit_p, mul_one, Real.norm_of_nonneg (by positivity)]

end Division

/-- **An axis across another is across it**, `⟪q, p⟫ = 0`, whatever it is drawn from. -/
theorem dotThree_axisAcross {p : Fin 3 → ℝ} (unit_p : dotThree p p = 1) (d : Fin 3 → ℝ) :
    dotThree (axisAcross Real.sqrt p d) p = 0 := by
  have across : dotThree (fun i => d i - dotThree d p * p i) p = 0 := by
    have expanded : dotThree (fun i => d i - dotThree d p * p i) p =
        dotThree d p - dotThree d p * dotThree p p := by
      simp only [dotThree]
      ring
    rw [expanded, unit_p, mul_one, sub_self]
  simp only [axisAcross, unitVector]
  split_ifs
  · simp only [dotThree] at across ⊢
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, ← add_div, across,
      zero_div]
  · simp [dotThree]

/-- **The worked examples of division**: an uneven division of a rod whose daughters keep its axis,
a coccus that divides into two spheres of new axes drawn across its own, and one whose daughters
may point any way. -/
def divisionExamples : List Example :=
  let divided (name : String) (x along : Fin 3 → ℚ) (l r α : ℚ) (way : ℚ) (d₁ d₂ : Fin 3 → ℚ)
      (axis : (Fin 3 → Rounded) → (Fin 3 → Rounded) → Fin 3 → Rounded) : Example :=
    let p := unitVector Rounded.sqrt (along ·)
    let l₁ := daughterLength (α : Rounded) l r
    let l₂ := daughterLength ((1 : Rounded) - α) l r
    let place (l' : Rounded) (side : ℚ) : List Rounded := (List.finRange 3).map fun i =>
      (x i : Rounded) + (side : Rounded) * (daughterShift (l : Rounded) l' * p i)
    let three (v : Fin 3 → ℚ) := [v 0, v 1, v 2]
    let pointed (d : Fin 3 → ℚ) : List Rounded := (List.finRange 3).map (axis p (d ·))
    { name := name, shape := ⟨1, 1, 1⟩, h := ![1, 1, 1]
      inputs := [("center", .list (three x)), ("axis", .list (three along)), ("length", .number l),
        ("radius", .number r), ("fraction", .number α), ("way", .number way),
        ("draws", .list (three d₁ ++ three d₂))]
      answers := [("lengths", .ofList [l₁, l₂]),
        ("centers", .ofList (place l₁ (-1) ++ place l₂ 1)),
        ("axes", .ofList (pointed d₁ ++ pointed d₂))] }
  [divided "a rod that divides unevenly" ![1, -1 / 2, 1 / 4] ![3, 4, 0] (7 / 2) (1 / 2) (3 / 8) 0
      ![1, 0, 0] ![0, 1, 0] fun p _ => p,
    divided "a coccus that divides across its last division"
      ![1 / 2, 0, 3 / 4] ![3, 4, 0] (9 / 8) (1 / 2)
      (1 / 2) 1 ![-9, 13, 20] ![4, -3, 0] (axisAcross Rounded.sqrt),
    divided "a coccus that divides any way" ![0, 1, -1 / 4] ![0, 0, 1] 1 (1 / 2) (1 / 2) 2
      ![2, 3, 6] ![-1, 2, -2] fun _ => unitVector Rounded.sqrt]

end MicroSimulator
