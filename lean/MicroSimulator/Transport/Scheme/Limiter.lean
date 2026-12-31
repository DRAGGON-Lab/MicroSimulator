module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic /- ℝ as an ordered field -/
public import Mathlib.Order.Interval.Set.UnorderedInterval /- Set.uIcc -/

/-!
# The van Leer increment

Flow carries a solute from one site of the grid to the next through the face they share. The
*upwind* scheme gives the face the concentration `c_U` of the site the flow comes from. The
*limited* scheme of van Leer (1974) adds a correction built from three sites along the flow: the
upwind site `c_U`, the downwind site `c_D`, and the site two upwind, `c_UU`. With

  `r = (c_U - c_UU) / (c_D - c_U)`,   `ψ(r) = (r + |r|) / (1 + |r|)`,

the face takes the concentration

  `c_f = c_U + ½ ψ(r) (c_D - c_U)`.

The second term is the *van Leer increment*. Writing `behind = c_U - c_UU` and
`ahead = c_D - c_U` for the two differences, the increment is

  `behind · ahead / (behind + ahead)`  when `behind · ahead > 0`,  and `0` otherwise,

a form with no ratio `r`, so that nothing divides by a difference that may vanish.

Three properties make the scheme safe to use.

1. At an extremum, where the two differences disagree in sign, the increment is zero and the face
   keeps its upwind value.
2. The face value lies between `c_U` and `c_D`, so the scheme creates no new extremum.
3. In a field that is nowhere negative, the face value is at most `2 c_U`. A limited face can
   therefore carry up to twice what an upwind face carries, which is why the stability bound of
   the explicit time step counts advection twice under this scheme.
-/

@[expose] public section

namespace MicroSimulator

/-- **The van Leer limiter** (van Leer 1974), `ψ(r) = (r + |r|) / (1 + |r|)`. -/
noncomputable def vanLeerLimiter (r : ℝ) : ℝ :=
  (r + |r|) / (1 + |r|)

section Definitions

variable {K : Type*} [Zero K] [Add K] [Sub K] [Mul K] [Div K] [LT K] [DecidableLT K]

/-- **The van Leer increment** (van Leer 1974). What the limited scheme adds to the upwind value at
a face, from the values `upwind` and `downwind` of the face and `far`, two sites upwind. -/
def vanLeerIncrement (upwind downwind far : K) : K :=
  if 0 < (upwind - far) * (downwind - upwind) then
    (upwind - far) * (downwind - upwind) / ((upwind - far) + (downwind - upwind))
  else 0

/-- **The limited face value**, `c_f = c_U + ½ ψ(r) (c_D - c_U)`. -/
def vanLeerFaceValue (upwind downwind far : K) : K :=
  upwind + vanLeerIncrement upwind downwind far

end Definitions

variable {upwind downwind far r : ℝ}

/-- The limiter is not negative. -/
theorem vanLeerLimiter_nonneg : 0 ≤ vanLeerLimiter r := by
  have abs_nonneg := abs_nonneg r
  have neg_abs_le := neg_abs_le r
  unfold vanLeerLimiter
  exact div_nonneg (by linarith) (by linarith)

/-- **The limiter stays below two.** -/
theorem vanLeerLimiter_lt_two : vanLeerLimiter r < 2 := by
  have abs_nonneg := abs_nonneg r
  have le_abs := le_abs_self r
  unfold vanLeerLimiter
  rw [div_lt_iff₀ (by linarith)]
  linarith

/-- The limiter vanishes where its argument is not positive. -/
theorem vanLeerLimiter_of_nonpos (r_nonpos : r ≤ 0) : vanLeerLimiter r = 0 := by
  unfold vanLeerLimiter
  rw [abs_of_nonpos r_nonpos]
  simp

/-- **Zero at an extremum.** Where the differences behind and ahead of the upwind site disagree
in sign, or one of them vanishes, the increment is zero. -/
theorem vanLeerIncrement_of_extremum
    (extremum : (upwind - far) * (downwind - upwind) ≤ 0) :
    vanLeerIncrement upwind downwind far = 0 := by
  unfold vanLeerIncrement
  simp only [not_lt.mpr extremum, ↓reduceIte]

/-- **Where the differences agree in sign**, the increment is their product over their sum. -/
theorem vanLeerIncrement_of_same_sign
    (same_sign : 0 < (upwind - far) * (downwind - upwind)) :
    vanLeerIncrement upwind downwind far =
      (upwind - far) * (downwind - upwind) / ((upwind - far) + (downwind - upwind)) := by
  unfold vanLeerIncrement
  simp only [same_sign, ↓reduceIte]

/-- **The increment is the limited slope**, `½ ψ(r) (c_D - c_U)` with
`r = (c_U - c_UU) / (c_D - c_U)`, wherever that ratio exists. -/
theorem vanLeerIncrement_eq_limiter (ahead_ne_zero : downwind - upwind ≠ 0) :
    vanLeerIncrement upwind downwind far =
      1 / 2 * vanLeerLimiter ((upwind - far) / (downwind - upwind)) * (downwind - upwind) := by
  by_cases same_sign : 0 < (upwind - far) * (downwind - upwind)
  · rw [vanLeerIncrement_of_same_sign same_sign]
    set behind := upwind - far with behind_def
    set ahead := downwind - upwind with ahead_def
    have ratio_pos : 0 < behind / ahead := by
      have ahead_sq_pos : 0 < ahead ^ 2 := by positivity
      have ratio_eq : behind / ahead = behind * ahead / ahead ^ 2 := by
        field_simp
      rw [ratio_eq]
      exact div_pos same_sign ahead_sq_pos
    have sum_ne_zero : behind + ahead ≠ 0 := by
      intro sum_zero
      have behind_eq : behind = -ahead := by linarith
      rw [behind_eq] at same_sign
      nlinarith [sq_nonneg ahead]
    have sum_ne_zero' : ahead + behind ≠ 0 := by rwa [add_comm]
    unfold vanLeerLimiter
    rw [abs_of_pos ratio_pos]
    field_simp
    ring
  · rw [vanLeerIncrement_of_extremum (not_lt.mp same_sign)]
    set behind := upwind - far with behind_def
    set ahead := downwind - upwind with ahead_def
    have ratio_nonpos : behind / ahead ≤ 0 := by
      have ahead_sq_pos : 0 < ahead ^ 2 := by positivity
      have ratio_eq : behind / ahead = behind * ahead / ahead ^ 2 := by
        field_simp
      rw [ratio_eq]
      exact div_nonpos_of_nonpos_of_nonneg (not_lt.mp same_sign) ahead_sq_pos.le
    rw [vanLeerLimiter_of_nonpos ratio_nonpos]
    ring

/-- **No new extremum.** The limited face value lies between the upwind and downwind
concentrations. -/
theorem vanLeerFaceValue_mem_uIcc :
    vanLeerFaceValue upwind downwind far ∈ Set.uIcc upwind downwind := by
  unfold vanLeerFaceValue
  by_cases same_sign : 0 < (upwind - far) * (downwind - upwind)
  · rw [vanLeerIncrement_of_same_sign same_sign]
    set behind := upwind - far with behind_def
    set ahead := downwind - upwind with ahead_def
    rcases (mul_pos_iff.mp same_sign) with ⟨behind_pos, ahead_pos⟩ | ⟨behind_neg, ahead_neg⟩
    · have increment_nonneg : 0 ≤ behind * ahead / (behind + ahead) := by positivity
      have increment_le : behind * ahead / (behind + ahead) ≤ ahead := by
        rw [div_le_iff₀ (by linarith)]
        nlinarith
      rw [Set.mem_uIcc]
      left
      constructor <;> linarith
    · have sum_neg : behind + ahead < 0 := by linarith
      have increment_nonpos : behind * ahead / (behind + ahead) ≤ 0 :=
        div_nonpos_of_nonneg_of_nonpos same_sign.le sum_neg.le
      have le_increment : ahead ≤ behind * ahead / (behind + ahead) := by
        rw [le_div_iff_of_neg sum_neg]
        nlinarith
      rw [Set.mem_uIcc]
      right
      constructor <;> linarith
  · rw [vanLeerIncrement_of_extremum (not_lt.mp same_sign), add_zero]
    exact Set.left_mem_uIcc

/-- **A greatest site gives its own value.** Where neither the site ahead nor the one behind has a
greater concentration, the face carries the upwind one. -/
theorem vanLeerFaceValue_of_greatest (ahead : downwind ≤ upwind) (behind : far ≤ upwind) :
    vanLeerFaceValue upwind downwind far = upwind := by
  rw [vanLeerFaceValue, vanLeerIncrement_of_extremum
    (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr behind) (sub_nonpos.mpr ahead)), add_zero]

/-- **A limited face carries at most twice the upwind value.** In a field that is nowhere
negative, `c_f ≤ 2 c_U`. -/
theorem vanLeerFaceValue_le_two_mul (upwind_nonneg : 0 ≤ upwind) (far_nonneg : 0 ≤ far) :
    vanLeerFaceValue upwind downwind far ≤ 2 * upwind := by
  unfold vanLeerFaceValue
  by_cases same_sign : 0 < (upwind - far) * (downwind - upwind)
  · rw [vanLeerIncrement_of_same_sign same_sign]
    set behind := upwind - far with behind_def
    set ahead := downwind - upwind with ahead_def
    rcases (mul_pos_iff.mp same_sign) with ⟨behind_pos, ahead_pos⟩ | ⟨behind_neg, ahead_neg⟩
    · have increment_le : behind * ahead / (behind + ahead) ≤ behind := by
        rw [div_le_iff₀ (by linarith)]
        nlinarith
      linarith
    · have sum_neg : behind + ahead < 0 := by linarith
      have increment_nonpos : behind * ahead / (behind + ahead) ≤ 0 :=
        div_nonpos_of_nonneg_of_nonpos same_sign.le sum_neg.le
      linarith
  · rw [vanLeerIncrement_of_extremum (not_lt.mp same_sign)]
    linarith

end MicroSimulator
