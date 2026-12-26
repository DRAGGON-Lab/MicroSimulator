module

public import Mathlib.Analysis.InnerProductSpace.LaxMilgram /- IsCoercive -/
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic /- complete subspaces -/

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
well, `Resisted.locallyLipschitz`. Against one resistance it is linear in the force and the given
velocity together, `resistedMotion`.
-/

@[expose] public section

open Topology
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

/-- Combinations of what sets the velocity give the same combination of it. -/
theorem combine (now : Resisted B K v f u) (other : Resisted B K v' f' u') (a b : ℝ) :
    Resisted B K (a • v + b • v') (a • f + b • f') (a • u + b • u') where
  sub_mem := by
    have := K.add_mem (K.smul_mem a now.sub_mem) (K.smul_mem b other.sub_mem)
    convert this using 1
    module
  balance w w_mem := by
    simp only [map_add, map_smul, inner_add_left, real_inner_smul_left, now.balance w w_mem,
      other.balance w w_mem]

variable (B K) in
/-- **The velocity that a given velocity and a force set** against one resistance, which is linear
in the two. -/
noncomputable def _root_.MicroSimulator.resistedMotion [CompleteSpace K] (c_pos : 0 < c)
    (resists : ∀ w ∈ K, c * ‖w‖ ^ 2 ≤ ⟪B w, w⟫) : H × H →L[ℝ] H :=
  have one (p : H × H) := existsUnique_resisted c_pos resists p.1 p.2
  LinearMap.mkContinuous
    { toFun := fun p => (one p).choose
      map_add' := fun p q => (one (p + q)).unique (one (p + q)).choose_spec.1 (by
        simpa using (one p).choose_spec.1.combine (one q).choose_spec.1 1 1)
      map_smul' := fun a p => (one (a • p)).unique (one (a • p)).choose_spec.1 (by
        simpa using (one p).choose_spec.1.combine (one p).choose_spec.1 a 0) }
    ((1 + ‖B‖) / c + 1) fun p => by
      refine ((one p).choose_spec.1.norm_le c_pos resists).trans ?_
      have first := norm_fst_le p
      have second := norm_snd_le p
      calc (‖p.2‖ + ‖B‖ * ‖p.1‖) / c + ‖p.1‖ ≤ (‖p‖ + ‖B‖ * ‖p‖) / c + ‖p‖ := by gcongr
        _ = _ := by ring

/-- It is that velocity. -/
theorem _root_.MicroSimulator.resisted_resistedMotion [CompleteSpace K] (c_pos : 0 < c)
    (resists : ∀ w ∈ K, c * ‖w‖ ^ 2 ≤ ⟪B w, w⟫) (p : H × H) :
    Resisted B K p.1 p.2 (resistedMotion B K c_pos resists p) :=
  (existsUnique_resisted c_pos resists p.1 p.2).choose_spec.1

/-- **The velocity follows what the resistance, the force, and the given velocity follow.** One
`c > 0` bounds from below what each resistance takes. -/
theorem locallyLipschitz {X : Type*} [PseudoMetricSpace X] {B : X → H →L[ℝ] H} {v f u : X → H}
    (c_pos : 0 < c) (resists : ∀ x, ∀ w ∈ K, c * ‖w‖ ^ 2 ≤ ⟪B x w, w⟫)
    (now : ∀ x, Resisted (B x) K (v x) (f x) (u x)) (hB : LocallyLipschitz B)
    (hv : LocallyLipschitz v) (hf : LocallyLipschitz f) : LocallyLipschitz u := by
  intro x₀
  obtain ⟨β, s₁, s₁_mem, B_near⟩ := hB x₀
  obtain ⟨ν, s₂, s₂_mem, v_near⟩ := hv x₀
  obtain ⟨φ, s₃, s₃_mem, f_near⟩ := hf x₀
  have near {g : X → ℝ} (hg : Continuous g) : ∀ᶠ x in 𝓝 x₀, g x < g x₀ + 1 :=
    hg.continuousAt.eventually_lt_const (lt_add_one _)
  set b := ‖B x₀‖ + 1
  set V := ‖v x₀‖ + 1
  set N := ‖f x₀‖ + 1
  set U := (N + b * V) / c + V
  have L_nonneg : 0 ≤ (φ + β * U + b * ν) / c + ν := by positivity
  refine ⟨((φ + β * U + b * ν) / c + ν).toNNReal, _, Filter.inter_mem (Filter.inter_mem s₁_mem
    (Filter.inter_mem s₂_mem s₃_mem)) ((near hB.continuous.norm).and
      ((near hv.continuous.norm).and (near hf.continuous.norm))), ?_⟩
  refine LipschitzOnWith.of_dist_le_mul fun x x_mem y y_mem => ?_
  obtain ⟨⟨x₁, x₂, x₃⟩, B_le, -, -⟩ := x_mem
  obtain ⟨⟨y₁, y₂, y₃⟩, B_le', v_le', f_le'⟩ := y_mem
  have u_le : ‖u y‖ ≤ U := by
    refine ((now y).norm_le c_pos (resists y)).trans ?_
    simp only [U]
    gcongr
  have B_near := B_near.dist_le_mul x x₁ y y₁
  have v_near := v_near.dist_le_mul x x₂ y y₂
  have f_near := f_near.dist_le_mul x x₃ y y₃
  rw [dist_eq_norm] at B_near v_near f_near
  rw [dist_eq_norm, Real.coe_toNNReal _ L_nonneg]
  calc ‖u x - u y‖ ≤ (‖f x - f y‖ + ‖B x - B y‖ * ‖u y‖ + ‖B x‖ * ‖v x - v y‖) / c + ‖v x - v y‖ :=
        (now x).norm_sub_le c_pos (resists x) (now y)
    _ ≤ (φ * dist x y + β * dist x y * U + b * (ν * dist x y)) / c + ν * dist x y := by
        gcongr
    _ = _ := by ring

end Resisted

end MicroSimulator
