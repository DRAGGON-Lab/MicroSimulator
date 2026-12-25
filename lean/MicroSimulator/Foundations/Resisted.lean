module

public import Mathlib.Analysis.InnerProductSpace.LaxMilgram /- IsCoercive -/
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic /- complete subspaces -/
public import MicroSimulator.Foundations.Lipschitz /- IsLipschitzWithin -/

/-!
# Motion against a resistance

A fluid among cells, driven by a force `f` and held back by a resistance `B`, moves at the velocity
`u` at which the two balance. If it is not free to move in every way, they balance for the ways in
which it is. Those form a subspace `K`, and `u` differs by one of them from a velocity `v` that is
given:

  `u - v ∈ K`,   and   `⟪B u, w⟫ = ⟪f, w⟫` for every `w` in `K`.

A speed that is stated at a port is such a `v`, and `K` then holds the flows that carry nothing
through the port.

`Resisted B K v f u` says this. If the resistance takes energy from every motion, at least
`c ‖w‖²` for a `c > 0`, then there is one such velocity, `existsUnique_resisted`. It is bounded by
the force and the given velocity, `Resisted.norm_le`, and it changes little where the resistance,
the force, and the given velocity do, `Resisted.norm_sub_le`. The resistance need not be symmetric.
So where these three follow something else, such as where the cells are, the velocity follows it as
well, `Resisted.isLipschitzWithin`.
-/

@[expose] public section

open scoped RealInnerProductSpace

namespace MicroSimulator

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- **The velocity `u` balances the force `f` against the resistance `B`** in the ways that `K`
leaves free, and is `v` in the others. -/
structure Resisted (B : H →L[ℝ] H) (K : Submodule ℝ H) (v f u : H) : Prop where
  /-- the velocity is the given one but for a motion that is free -/
  sub_mem : u - v ∈ K
  /-- the force and the resistance do the same work on each free motion -/
  balance : ∀ w ∈ K, ⟪B u, w⟫ = ⟪f, w⟫

namespace Resisted

variable {B B' : H →L[ℝ] H} {K : Submodule ℝ H} {v v' f f' u u' : H} {c : ℝ}

/-- **The velocity depends continuously on what sets it.** -/
theorem norm_sub_le (c_pos : 0 < c) (resists : ∀ w ∈ K, c * ‖w‖ ^ 2 ≤ ⟪B w, w⟫)
    (now : Resisted B K v f u) (other : Resisted B' K v' f' u') :
    ‖u - u'‖ ≤ (‖f - f'‖ + ‖B - B'‖ * ‖u'‖ + ‖B‖ * ‖v - v'‖) / c + ‖v - v'‖ := by
  set w := (u - u') - (v - v') with w_eq
  have w_mem : w ∈ K := by
    rw [w_eq, sub_sub_sub_comm]
    exact K.sub_mem now.sub_mem other.sub_mem
  have work : ⟪B w, w⟫ = ⟪f - f' - (B - B') u' - B (v - v'), w⟫ := by
    have balance := now.balance w w_mem
    have balance' := other.balance w w_mem
    simp only [w_eq, map_sub, inner_sub_left, sub_apply] at balance balance' ⊢
    linarith
  have least := resists w w_mem
  have most : ⟪B w, w⟫ ≤ (‖f - f'‖ + ‖B - B'‖ * ‖u'‖ + ‖B‖ * ‖v - v'‖) * ‖w‖ := by
    rw [work]
    refine (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    exact (_root_.norm_sub_le _ _).trans (add_le_add ((_root_.norm_sub_le _ _).trans
      (add_le_add le_rfl ((B - B').le_opNorm _))) (B.le_opNorm _))
  have short : ‖w‖ ≤ (‖f - f'‖ + ‖B - B'‖ * ‖u'‖ + ‖B‖ * ‖v - v'‖) / c := by
    rw [le_div_iff₀ c_pos]
    rcases (norm_nonneg w).eq_or_lt with still | moves
    · rw [← still, zero_mul]
      positivity
    · nlinarith
  calc ‖u - u'‖ = ‖w + (v - v')‖ := by rw [w_eq, sub_add_cancel]
    _ ≤ _ := (norm_add_le _ _).trans (add_le_add short le_rfl)

/-- **The velocity is bounded** by the force and the given velocity. -/
theorem norm_le (c_pos : 0 < c) (resists : ∀ w ∈ K, c * ‖w‖ ^ 2 ≤ ⟪B w, w⟫)
    (now : Resisted B K v f u) : ‖u‖ ≤ (‖f‖ + ‖B‖ * ‖v‖) / c + ‖v‖ := by
  have still : Resisted B K 0 0 0 := ⟨by simp, by simp⟩
  simpa using now.norm_sub_le c_pos resists still

/-- **There is one such velocity.** -/
theorem _root_.MicroSimulator.existsUnique_resisted [CompleteSpace K] (c_pos : 0 < c)
    (resists : ∀ w ∈ K, c * ‖w‖ ^ 2 ≤ ⟪B w, w⟫) (v f : H) : ∃! u, Resisted B K v f u := by
  let form : K →L[ℝ] K →L[ℝ] ℝ :=
    (innerSL ℝ).bilinearComp (B.comp K.subtypeL) K.subtypeL
  have coercive : IsCoercive form := ⟨c, c_pos, fun w => by
    have := resists w w.2
    simpa [form, pow_two, mul_assoc] using this⟩
  let load : K →L[ℝ] ℝ := (innerSL ℝ (f - B v)).comp K.subtypeL
  let answer : K := (InnerProductSpace.toDual ℝ K).symm load
  let w : K := coercive.continuousLinearEquivOfBilin.symm answer
  have solves (z : K) : ⟪B w, (z : H)⟫ = ⟪f - B v, (z : H)⟫ := by
    have value := coercive.continuousLinearEquivOfBilin_apply w z
    rw [ContinuousLinearEquiv.apply_symm_apply, InnerProductSpace.toDual_symm_apply] at value
    exact value.symm
  refine ⟨v + w, ⟨by simp, fun z z_mem => ?_⟩, fun u other => ?_⟩
  · have := solves ⟨z, z_mem⟩
    rw [inner_sub_left] at this
    rw [map_add, inner_add_left]
    linarith
  · have now : Resisted B K v f (v + w) := ⟨by simp, fun z z_mem => by
      have := solves ⟨z, z_mem⟩
      rw [inner_sub_left] at this
      rw [map_add, inner_add_left]
      linarith⟩
    have near := other.norm_sub_le c_pos resists now
    simp only [sub_self, norm_zero, zero_mul, mul_zero, add_zero, zero_div] at near
    exact sub_eq_zero.mp (norm_le_zero_iff.mp near)

/-- **The velocity follows what the resistance, the force, and the given velocity follow.** One
`c > 0` bounds from below what each resistance takes. -/
theorem isLipschitzWithin {E : Type*} [NormedAddCommGroup E] {B : E → H →L[ℝ] H} {v f u : E → H}
    {R : ℝ} (c_pos : 0 < c) (resists : ∀ x, ∀ w ∈ K, c * ‖w‖ ^ 2 ≤ ⟪B x w, w⟫)
    (now : ∀ x, Resisted (B x) K (v x) (f x) (u x)) (hB : IsLipschitzWithin R B)
    (hv : IsLipschitzWithin R v) (hf : IsLipschitzWithin R f) : IsLipschitzWithin R u := by
  obtain ⟨b, b_nonneg, B_le⟩ := hB.exists_le
  obtain ⟨V, V_nonneg, v_le⟩ := hv.exists_le
  obtain ⟨N, N_nonneg, f_le⟩ := hf.exists_le
  obtain ⟨β, β_nonneg, B_near⟩ := hB
  obtain ⟨ν, ν_nonneg, v_near⟩ := hv
  obtain ⟨φ, φ_nonneg, f_near⟩ := hf
  let U := (N + b * V) / c + V
  refine ⟨(φ + β * U + b * ν) / c + ν, by positivity, fun x y x_le y_le => ?_⟩
  have u_le : ‖u y‖ ≤ U := ((now y).norm_le c_pos (resists y)).trans (by
    simp only [U]
    gcongr
    exacts [f_le y y_le, B_le y y_le, v_le y y_le, v_le y y_le])
  calc ‖u x - u y‖ ≤ (‖f x - f y‖ + ‖B x - B y‖ * ‖u y‖ + ‖B x‖ * ‖v x - v y‖) / c + ‖v x - v y‖ :=
        (now x).norm_sub_le c_pos (resists x) (now y)
    _ ≤ (φ * ‖x - y‖ + β * ‖x - y‖ * U + b * (ν * ‖x - y‖)) / c + ν * ‖x - y‖ := by
        gcongr
        exacts [f_near x y x_le y_le, B_near x y x_le y_le, B_le x x_le, v_near x y x_le y_le,
          v_near x y x_le y_le]
    _ = _ := by ring

end Resisted

end MicroSimulator
