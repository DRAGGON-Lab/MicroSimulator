module

public import MicroSimulator.Cells.Rod /- Rod, B, capsuleVolume, lowerTip, upperTip -/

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
-/

@[expose] public section

open Real

namespace MicroSimulator

open Numerics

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
  x := parent.lowerTip + ((division.α * (parent.l - 2 * parent.r) + 2 * parent.r) / 2) • parent.p
  p := parent.p
  l := division.α * (parent.l - 2 * parent.r)
  r := parent.r
  unit_p := parent.unit_p
  l_nonneg := mul_nonneg division.α_pos.le (sub_nonneg.mpr division.long_enough)
  r_pos := parent.r_pos

/-- **The second daughter**, with `l₂ = (1 - α)(l - 2r)`, whose upper tip is the parent's. -/
noncomputable def second : Rod where
  x := parent.upperTip -
    (((1 - division.α) * (parent.l - 2 * parent.r) + 2 * parent.r) / 2) • parent.p
  p := parent.p
  l := (1 - division.α) * (parent.l - 2 * parent.r)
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

end Division

end MicroSimulator
