module

public import Mathlib.Analysis.SpecialFunctions.Exp /- Real.exp -/
public import Mathlib.Analysis.Convex.Function /- ConcaveOn -/
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic /- ∫ t in 0..F, f t -/

/-!
# Load response

A cell pressed along its axis grows more slowly. The *load response* `f` is the factor, between
zero and one, by which an axial load `F ≥ 0` multiplies the nominal elongation rate. A heavier
load never gives faster growth, so `f` does not increase.

Three responses are provided.

* *None.* `f(F) = 1`: elongation ignores load.
* *Linear.* `f` is one up to a free load `F_free` and falls in a straight line to zero at a stall
  load `F_stall`,

    `f(F) = max(0, min(1, (F_stall - F) / (F_stall - F_free)))`.

  Elongation stops exactly at and beyond the stall load.
* *Exponential.* `f(F) = e^{-sF}` for a sensitivity `s ≥ 0`. This response never reaches zero, so
  a cell in a closed space goes on elongating slowly however large its load.

Growth under load follows Weady and colleagues (2024). No measurement gives the law by which the
elongation of a bacterium falls with load, so the response is a choice a model states.

The *potential* of a response is `W(F) = ∫₀^F f`. Because `f` does not increase, `W` is concave,
which is what makes the energy of `Complementarity` convex.
-/

@[expose] public section

open Real

namespace MicroSimulator

/-- **Load responses** (Weady et al. 2024). The factor `f(F)` by which an axial load `F ≥ 0`
multiplies a cell's nominal elongation rate: between zero and one, and never increasing. -/
structure LoadResponse where
  /-- `f(F)`, the factor on the elongation rate at load `F` -/
  toFun : ℝ → ℝ
  /-- a heavier load never gives faster growth -/
  antitone : AntitoneOn toFun (Set.Ici 0)
  /-- load never reverses growth, `0 ≤ f(F)` -/
  nonneg : ∀ F, 0 ≤ F → 0 ≤ toFun F
  /-- load never speeds growth, `f(F) ≤ 1` -/
  le_one : ∀ F, 0 ≤ F → toFun F ≤ 1

attribute [coe] LoadResponse.toFun

/-- A response `f` can be applied to a load `F` and written `f F`. -/
instance : CoeFun LoadResponse fun _ => ℝ → ℝ :=
  ⟨LoadResponse.toFun⟩

namespace LoadResponse

/-- **No response**, `f(F) = 1`: elongation ignores load. -/
def none : LoadResponse where
  toFun _ := 1
  antitone := antitoneOn_const
  nonneg _ _ := zero_le_one
  le_one _ _ := le_rfl

/-- **The factor of the linear response**, `max(0, min(1, (F_stall - F) / (F_stall - F_free)))`. -/
def linearFactor {K : Type*} [Zero K] [One K] [Sub K] [Div K] [Max K] [Min K]
    (F_free F_stall F : K) : K :=
  max 0 (min 1 ((F_stall - F) / (F_stall - F_free)))

/-- **The linear response.** One up to the free load `F_free`, falling in a straight line to zero
at the stall load `F_stall`. -/
noncomputable def linear (F_free F_stall : ℝ) (free_lt_stall : F_free < F_stall) :
    LoadResponse where
  toFun := linearFactor F_free F_stall
  antitone := by
    intro F _ F' _ F_le_F'
    have range_pos : 0 < F_stall - F_free := sub_pos.mpr free_lt_stall
    have ratio_le : (F_stall - F') / (F_stall - F_free) ≤ (F_stall - F) / (F_stall - F_free) :=
      div_le_div_of_nonneg_right (by linarith) range_pos.le
    exact max_le_max le_rfl (min_le_min le_rfl ratio_le)
  nonneg _ _ := le_max_left _ _
  le_one _ _ := max_le zero_le_one (min_le_left _ _)

/-- **The exponential response**, `f(F) = e^{-sF}` for a sensitivity `s ≥ 0`. -/
noncomputable def exponential (s : ℝ) (s_nonneg : 0 ≤ s) : LoadResponse where
  toFun F := exp (-(s * F))
  antitone := by
    intro F _ F' _ F_le_F'
    exact exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left F_le_F' s_nonneg))
  nonneg _ _ := (exp_pos _).le
  le_one F F_nonneg := exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg s_nonneg F_nonneg))

/-- **The potential** of a response, `W(F) = ∫₀^F f`. -/
noncomputable def W (f : LoadResponse) (F : ℝ) : ℝ :=
  ∫ t in 0..F, f t

variable {F_free F_stall s F : ℝ}

/-- **Elongation stops exactly at and beyond the stall load.** -/
theorem linear_eq_zero_iff (free_lt_stall : F_free < F_stall) :
    linear F_free F_stall free_lt_stall F = 0 ↔ F_stall ≤ F := by
  have range_pos : 0 < F_stall - F_free := sub_pos.mpr free_lt_stall
  change max 0 (min 1 ((F_stall - F) / (F_stall - F_free))) = 0 ↔ F_stall ≤ F
  rw [max_eq_left_iff, min_le_iff]
  constructor
  · rintro (one_le_zero | ratio_le_zero)
    · exact absurd one_le_zero (by norm_num)
    · have numerator_nonpos : F_stall - F ≤ 0 := by
        by_contra numerator_pos
        exact absurd ratio_le_zero (not_le.mpr (div_pos (not_le.mp numerator_pos) range_pos))
      linarith
  · intro stall_le_F
    exact Or.inr (div_nonpos_of_nonpos_of_nonneg (by linarith) range_pos.le)

/-- **Up to the free load, elongation is unhindered.** -/
theorem linear_eq_one (free_lt_stall : F_free < F_stall) (F_le_free : F ≤ F_free) :
    linear F_free F_stall free_lt_stall F = 1 := by
  have range_pos : 0 < F_stall - F_free := sub_pos.mpr free_lt_stall
  have one_le_ratio : 1 ≤ (F_stall - F) / (F_stall - F_free) := by
    rw [le_div_iff₀ range_pos]
    linarith
  change max 0 (min 1 ((F_stall - F) / (F_stall - F_free))) = 1
  rw [min_eq_left one_le_ratio, max_eq_right zero_le_one]

/-- **The exponential response never stalls.** -/
theorem exponential_pos (s_nonneg : 0 ≤ s) : 0 < exponential s s_nonneg F :=
  exp_pos _

/-- A response can be integrated between any two loads. -/
theorem intervalIntegrable (f : LoadResponse) {F F' : ℝ} (F_nonneg : 0 ≤ F)
    (F'_nonneg : 0 ≤ F') : IntervalIntegrable f MeasureTheory.volume F F' := by
  apply AntitoneOn.intervalIntegrable
  apply f.antitone.mono
  intro t t_between
  exact (le_min F_nonneg F'_nonneg).trans t_between.1

/-- The potential rises between two loads by the integral of the response between them. -/
theorem W_sub_W (f : LoadResponse) {F F' : ℝ} (F_nonneg : 0 ≤ F) (F'_nonneg : 0 ≤ F') :
    f.W F' - f.W F = ∫ t in F..F', f t :=
  intervalIntegral.integral_interval_sub_left (f.intervalIntegrable le_rfl F'_nonneg)
    (f.intervalIntegrable le_rfl F_nonneg)

/-- **The potential lies below its tangents**, `W(F') ≤ W(F) + f(F) (F' - F)`. Past `F` the
response is at most `f(F)`, and before `F` it is at least `f(F)`. -/
theorem W_le_tangent (f : LoadResponse) {F F' : ℝ} (F_nonneg : 0 ≤ F) (F'_nonneg : 0 ≤ F') :
    f.W F' ≤ f.W F + f F * (F' - F) := by
  have rise := f.W_sub_W F_nonneg F'_nonneg
  have rise_le : ∫ t in F..F', f t ≤ f F * (F' - F) := by
    rcases le_or_gt F F' with F_le_F' | F'_lt_F
    · have bound : ∫ t in F..F', f t ≤ ∫ _ in F..F', f F :=
        intervalIntegral.integral_mono_on F_le_F' (f.intervalIntegrable F_nonneg F'_nonneg)
          intervalIntegrable_const
          fun t t_between => f.antitone F_nonneg (F_nonneg.trans t_between.1) t_between.1
      rw [intervalIntegral.integral_const, smul_eq_mul] at bound
      linarith
    · have bound : ∫ _ in F'..F, f F ≤ ∫ t in F'..F, f t :=
        intervalIntegral.integral_mono_on F'_lt_F.le intervalIntegrable_const
          (f.intervalIntegrable F'_nonneg F_nonneg)
          fun t t_between => f.antitone (F'_nonneg.trans t_between.1) F_nonneg t_between.2
      rw [intervalIntegral.integral_const, smul_eq_mul] at bound
      rw [intervalIntegral.integral_symm]
      linarith
  linarith

/-- The potential starts at zero. -/
theorem W_zero (f : LoadResponse) : f.W 0 = 0 :=
  intervalIntegral.integral_same

/-- **The potential is at most the load**, `W(F) ≤ F`, because a response is at most one. -/
theorem W_le_self (f : LoadResponse) {F : ℝ} (F_nonneg : 0 ≤ F) : f.W F ≤ F := by
  have tangent := f.W_le_tangent le_rfl F_nonneg
  have at_most_one := f.le_one 0 le_rfl
  rw [f.W_zero] at tangent
  nlinarith

/-- **The potential is continuous.** It changes by at most the change in load. -/
theorem continuousOn_W (f : LoadResponse) : ContinuousOn f.W (Set.Ici 0) := by
  have lipschitz : LipschitzOnWith 1 f.W (Set.Ici 0) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro F F_nonneg F' F'_nonneg
    have F_nonneg : 0 ≤ F := F_nonneg
    have F'_nonneg : 0 ≤ F' := F'_nonneg
    have tangent := f.W_le_tangent F_nonneg F'_nonneg
    have tangent' := f.W_le_tangent F'_nonneg F_nonneg
    have response_nonneg := f.nonneg F F_nonneg
    have response_le := f.le_one F F_nonneg
    have response_nonneg' := f.nonneg F' F'_nonneg
    have response_le' := f.le_one F' F'_nonneg
    rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul, abs_le]
    rcases le_total F F' with F_le | F'_le
    · rw [abs_of_nonpos (by linarith)]
      constructor <;> nlinarith
    · rw [abs_of_nonneg (by linarith)]
      constructor <;> nlinarith
  exact lipschitz.continuousOn

/-- **The potential is concave.** A function that lies below each of its tangents is concave. -/
theorem concaveOn_W (f : LoadResponse) : ConcaveOn ℝ (Set.Ici 0) f.W := by
  refine ⟨convex_Ici 0, ?_⟩
  intro F F_nonneg F' F'_nonneg a b a_nonneg b_nonneg sum_one
  have F_nonneg : 0 ≤ F := F_nonneg
  have F'_nonneg : 0 ≤ F' := F'_nonneg
  have between_nonneg : 0 ≤ a * F + b * F' := by positivity
  have tangent := f.W_le_tangent between_nonneg F_nonneg
  have tangent' := f.W_le_tangent between_nonneg F'_nonneg
  have scaled := mul_le_mul_of_nonneg_left tangent a_nonneg
  have scaled' := mul_le_mul_of_nonneg_left tangent' b_nonneg
  have b_eq : b = 1 - a := by linarith
  simp only [smul_eq_mul]
  subst b_eq
  nlinarith

/-! ## Axial forces of either sign

Forces along a cell may pull as well as push, and their sum `F` may have either sign. A cell under
a net pull carries no compression, so what its growth responds to is the *load* `max(F, 0)`. -/

/-- **The potential of an axial force** of either sign: `W` where it presses, and `f(0) F` where it
pulls, since a cell that is pulled grows as one without load. Its derivative is `f(max(F, 0))`. -/
noncomputable def potential (f : LoadResponse) (F : ℝ) : ℝ :=
  f.W (max F 0) + f 0 * min F 0

/-- **The potential of an axial force lies below its tangents**,
`P(F') ≤ P(F) + f(max(F, 0)) (F' - F)`. -/
theorem potential_le_tangent (f : LoadResponse) (F F' : ℝ) :
    f.potential F' ≤ f.potential F + f (max F 0) * (F' - F) := by
  have pressed := f.W_le_tangent (le_max_right F 0) (le_max_right F' 0)
  have pulled : f 0 * (min F' 0 - min F 0) ≤ f (max F 0) * (min F' 0 - min F 0) := by
    rcases le_total 0 F with F_nonneg | F_nonpos
    · rw [min_eq_right F_nonneg, sub_zero]
      exact mul_le_mul_of_nonpos_right
        (f.antitone Set.self_mem_Ici (le_max_right F 0) (le_max_right F 0)) (min_le_right F' 0)
    · rw [max_eq_right F_nonpos]
  have split : F' - F = (max F' 0 - max F 0) + (min F' 0 - min F 0) := by
    linarith [max_add_min F 0, max_add_min F' 0]
  unfold potential
  rw [split, mul_add]
  linarith

/-- **The potential is at most `f(0) F`**, its tangent at no force. -/
theorem potential_le (f : LoadResponse) (F : ℝ) : f.potential F ≤ f 0 * F := by
  have tangent := f.potential_le_tangent 0 F
  simpa [potential, f.W_zero] using tangent

/-- The potential of an axial force is continuous. -/
theorem continuous_potential (f : LoadResponse) : Continuous f.potential := by
  unfold potential
  exact (f.continuousOn_W.comp_continuous (continuous_id.max continuous_const)
    fun F => le_max_right F 0).add (continuous_const.mul (continuous_id.min continuous_const))

end LoadResponse

end MicroSimulator
