module

public import MicroSimulator.Flow.Stokes.Smoothed /- exists_linear_near, exists_near_wall -/
public import MicroSimulator.Flow.Stokes.Viscous /- IsTestVelocity.add, const_smul -/

/-!
# Test velocities blended with others

The flow of a run brings in through a port what the port states, which changes in time. A test
velocity that is compared with it must bring in the same, so it changes too. It is one test velocity
and a little of each of finitely many others, `blend`. What a fine grid makes of a test velocity it
makes of all these blends at once: they change like their derivatives over one distance,
`Blend.exists_linear_near`, and vanish within one distance of the walls,
`Blend.exists_near_wall`.
-/

@[expose] public section

open Filter Topology Set
open scoped ContDiff

namespace MicroSimulator

variable {ι F : Type*} [Fintype ι] [NormedAddCommGroup F] [NormedSpace ℝ F] {φ : ℝ³ → F}
  {w : ι → ℝ³ → F}

/-- **A field blended with others**, of which it takes the shares `a`. -/
noncomputable def blend (φ : ℝ³ → F) (w : ι → ℝ³ → F) (a : ι → ℝ) : ℝ³ → F :=
  φ + ∑ j, a j • w j

namespace Blend

/-- Its value at a place. -/
theorem blend_apply (a : ι → ℝ) (x : ℝ³) : blend φ w a x = φ x + ∑ j, a j • w j x := by
  simp [blend]

omit [Fintype ι] in
/-- What holds up to some distance for each of finitely many holds up to one distance for all. -/
private theorem exists_common [Finite ι] {Q : ι → ℝ → Prop}
    (less : ∀ j δ δ', δ' ≤ δ → Q j δ → Q j δ') (each : ∀ j, ∃ δ > 0, Q j δ) :
    ∃ δ > 0, ∀ j, Q j δ := by
  choose δ δ_pos holds using each
  have all : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ j, r ≤ δ j := eventually_all.mpr fun j =>
    (eventually_le_nhds (δ_pos j)).filter_mono nhdsWithin_le_nhds
  obtain ⟨r, r_le, r_pos⟩ := (all.and self_mem_nhdsWithin).exists
  exact ⟨r, r_pos, fun j => less j _ _ (r_le j) (holds j)⟩

section Smooth

variable (smooth_φ : ContDiff ℝ 1 φ) (smooth_w : ∀ j, ContDiff ℝ 1 (w j))
include smooth_φ smooth_w

/-- A blend of smooth velocities is smooth. -/
theorem contDiff (a : ι → ℝ) : ContDiff ℝ 1 (blend φ w a) := by
  have rest : ContDiff ℝ 1 fun x => ∑ j, a j • w j x :=
    ContDiff.sum fun j _ => (smooth_w j).const_smul (a j)
  have same : blend φ w a = fun x => φ x + ∑ j, a j • w j x := funext (blend_apply a)
  exact same ▸ smooth_φ.add rest

/-- Its derivative is blended of theirs. -/
theorem fderiv_blend (a : ι → ℝ) (x : ℝ³) :
    fderiv ℝ (blend φ w a) x = fderiv ℝ φ x + ∑ j, a j • fderiv ℝ (w j) x := by
  have each (j : ι) : HasFDerivAt (a j • w j) (a j • fderiv ℝ (w j) x) x :=
    ((smooth_w j).differentiable one_ne_zero x).hasFDerivAt.const_smul (a j)
  exact ((smooth_φ.differentiable one_ne_zero x).hasFDerivAt.add
    (HasFDerivAt.sum fun j _ => each j)).fderiv

/-- **Blends change like their derivatives** over one short distance. -/
theorem exists_linear_near (compact_φ : HasCompactSupport φ)
    (compact_w : ∀ j, HasCompactSupport (w j)) {η : ℝ} (η_pos : 0 < η) :
    ∃ δ > 0, ∀ a : ι → ℝ, ‖a‖ ≤ 1 → ∀ x y z, dist y x ≤ δ → dist z x ≤ δ →
      ‖blend φ w a z - blend φ w a y - fderiv ℝ (blend φ w a) x (z - y)‖ ≤ η * ‖z - y‖ := by
  let θ : ℝ := η / (1 + Fintype.card ι)
  have θ_pos : 0 < θ := by positivity
  obtain ⟨δ₁, δ₁_pos, near₁⟩ := MicroSimulator.exists_linear_near smooth_φ compact_φ θ_pos
  obtain ⟨δ₂, δ₂_pos, near₂⟩ := exists_common (Q := fun j δ => ∀ x y z, dist y x ≤ δ →
    dist z x ≤ δ → ‖w j z - w j y - fderiv ℝ (w j) x (z - y)‖ ≤ θ * ‖z - y‖)
    (fun j δ δ' le holds x y z y_near z_near =>
      holds x y z (y_near.trans le) (z_near.trans le))
    fun j => MicroSimulator.exists_linear_near (smooth_w j) (compact_w j) θ_pos
  refine ⟨min δ₁ δ₂, by positivity, fun a a_le x y z y_near z_near => ?_⟩
  have split : blend φ w a z - blend φ w a y - fderiv ℝ (blend φ w a) x (z - y) =
      (φ z - φ y - fderiv ℝ φ x (z - y)) +
        ∑ j, a j • (w j z - w j y - fderiv ℝ (w j) x (z - y)) := by
    simp only [blend_apply, fderiv_blend smooth_φ smooth_w, _root_.add_apply, _root_.sum_apply,
      _root_.smul_apply, smul_sub, Finset.sum_sub_distrib]
    abel
  rw [split]
  refine (norm_add_le _ _).trans ((add_le_add (near₁ x y z (y_near.trans (min_le_left _ _))
    (z_near.trans (min_le_left _ _))) ((norm_sum_le _ _).trans (Finset.sum_le_card_nsmul _ _
      (θ * ‖z - y‖) fun j _ => ?_))).trans_eq ?_)
  · rw [norm_smul]
    refine (mul_le_mul ((norm_le_pi_norm a j).trans a_le) (near₂ j x y z
      (y_near.trans (min_le_right _ _)) (z_near.trans (min_le_right _ _))) (norm_nonneg _)
        zero_le_one).trans_eq (one_mul _)
  · rw [Finset.card_univ, nsmul_eq_mul]
    simp only [θ]
    field_simp

/-- **They change little** over one short distance. -/
theorem exists_norm_sub_le (compact_φ : HasCompactSupport φ)
    (compact_w : ∀ j, HasCompactSupport (w j)) {η : ℝ} (η_pos : 0 < η) :
    ∃ δ > 0, ∀ a : ι → ℝ, ‖a‖ ≤ 1 → ∀ x y, dist x y ≤ δ →
      ‖blend φ w a x - blend φ w a y‖ ≤ η := by
  let θ : ℝ := η / (1 + Fintype.card ι)
  have θ_pos : 0 < θ := by positivity
  obtain ⟨δ₁, δ₁_pos, near₁⟩ := MicroSimulator.exists_norm_sub_le smooth_φ compact_φ θ_pos
  obtain ⟨δ₂, δ₂_pos, near₂⟩ := exists_common (Q := fun j δ => ∀ x y, dist x y ≤ δ →
    ‖w j x - w j y‖ ≤ θ) (fun j δ δ' le holds x y near => holds x y (near.trans le)) fun j =>
      (MicroSimulator.exists_norm_sub_le (smooth_w j) (compact_w j) θ_pos).imp fun δ holds =>
        ⟨holds.1, fun x y near => (holds.2 x y near).1⟩
  refine ⟨min δ₁ δ₂, by positivity, fun a a_le x y near => ?_⟩
  have split : blend φ w a x - blend φ w a y = (φ x - φ y) + ∑ j, a j • (w j x - w j y) := by
    simp only [blend_apply, smul_sub, Finset.sum_sub_distrib]
    abel
  rw [split]
  refine (norm_add_le _ _).trans ((add_le_add (near₁ x y (near.trans (min_le_left _ _))).1
    ((norm_sum_le _ _).trans (Finset.sum_le_card_nsmul _ _ θ fun j _ => ?_))).trans_eq ?_)
  · rw [norm_smul]
    exact (mul_le_mul ((norm_le_pi_norm a j).trans a_le) (near₂ j x y
      (near.trans (min_le_right _ _))) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  · rw [Finset.card_univ, nsmul_eq_mul]
    simp only [θ]
    field_simp

end Smooth

variable {φ : ℝ³ → ℝ³} {w : ι → ℝ³ → ℝ³}

/-- The gradient of a blend of velocities is blended of theirs. -/
theorem velocityGradient_blend (smooth_φ : ContDiff ℝ 1 φ) (smooth_w : ∀ j, ContDiff ℝ 1 (w j))
    (a : ι → ℝ) (x : ℝ³) : velocityGradient (blend φ w a) x =
      velocityGradient φ x + ∑ j, a j • velocityGradient (w j) x := by
  refine PiLp.ext fun k => ?_
  simp [velocityGradient, fderiv_blend smooth_φ smooth_w, _root_.sum_apply]

variable {σ : Type*} {device : Device σ} (test_φ : device.IsTestVelocity φ)
  (test_w : ∀ j, device.IsTestVelocity (w j))
include test_φ test_w

/-- **A blend of test velocities** is one. -/
theorem isTestVelocity (a : ι → ℝ) : device.IsTestVelocity (blend φ w a) :=
  test_φ.add (Finset.sum_induction (fun j => a j • w j) device.IsTestVelocity
    (fun _ _ => .add) .zero fun j _ => (test_w j).const_smul (a j))

/-- **Blends are nothing near the walls**, within one distance everywhere. -/
theorem exists_near_wall : ∃ ρ > 0, ∀ a : ι → ℝ, ∀ x ∈ closure device.wall, ∀ y, dist y x < ρ →
    blend φ w a y = 0 ∧ fderiv ℝ (blend φ w a) y = 0 := by
  obtain ⟨ρ₁, ρ₁_pos, near₁⟩ := test_φ.exists_near_wall
  obtain ⟨ρ₂, ρ₂_pos, near₂⟩ := exists_common (Q := fun j ρ => ∀ x ∈ closure device.wall,
    ∀ y, dist y x < ρ → w j y = 0 ∧ fderiv ℝ (w j) y = 0)
    (fun j ρ ρ' le holds x x_mem y near => holds x x_mem y (near.trans_le le))
    fun j => (test_w j).exists_near_wall
  refine ⟨min ρ₁ ρ₂, by positivity, fun a x x_mem y near => ?_⟩
  obtain ⟨value₁, slope₁⟩ := near₁ x x_mem y (near.trans_le (min_le_left _ _))
  have rest (j : ι) := near₂ j x x_mem y (near.trans_le (min_le_right _ _))
  rw [blend_apply, fderiv_blend (test_φ.smooth.of_le (by simp)) fun j =>
    (test_w j).smooth.of_le (by simp)]
  constructor
  · rw [value₁, zero_add]
    exact Finset.sum_eq_zero fun j _ => by rw [(rest j).1, smul_zero (a j)]
  · rw [slope₁, zero_add]
    have none (j : ι) : a j • fderiv ℝ (w j) y = 0 := by
      rw [(rest j).2]
      ext
      simp
    exact Finset.sum_eq_zero fun j _ => none j

/-- Its motion is blended of theirs. -/
theorem toMotion_blend (a : ι → ℝ) : (isTestVelocity test_φ test_w a).toMotion =
    test_φ.toMotion + ∑ j, a j • (test_w j).toMotion := by
  classical
  have rest (s : Finset ι) : ∃ test : device.IsTestVelocity (∑ j ∈ s, a j • w j),
      test.toMotion = ∑ j ∈ s, a j • (test_w j).toMotion := by
    induction s using Finset.induction_on with
    | empty => exact ⟨.zero, Device.IsTestVelocity.toMotion_zero⟩
    | insert j s j_notMem hyp =>
      obtain ⟨test, test_eq⟩ := hyp
      simp only [Finset.sum_insert j_notMem]
      have scaled := (test_w j).const_smul (a j)
      exact ⟨scaled.add test, by
        rw [scaled.toMotion_add test, (test_w j).toMotion_const_smul, test_eq]⟩
  obtain ⟨test, test_eq⟩ := rest Finset.univ
  exact (test_φ.toMotion_add test).trans (congrArg _ test_eq)

end Blend

/-! ### Families of test velocities -/

/-- **Test velocities that share their bounds**: one height for all, one distance over which none of
them changes much, and one distance from the walls within which none of them moves. -/
structure Device.IsTestFamily {σ : Type*} (device : Device σ) (Φ : Set (ℝ³ → ℝ³)) : Prop where
  /-- each is a test velocity -/
  test : ∀ φ ∈ Φ, device.IsTestVelocity φ
  /-- no speed is greater than one bound -/
  bounded : ∃ A ≥ 0, ∀ φ ∈ Φ, ∀ x, ‖φ x‖ ≤ A
  /-- over one distance they all change little -/
  steady : ∀ η > 0, ∃ δ > 0, ∀ φ ∈ Φ, ∀ x y, dist x y ≤ δ → ‖φ x - φ y‖ ≤ η
  /-- within one distance of the walls they are all nothing -/
  still : ∃ ρ > 0, ∀ φ ∈ Φ, ∀ x ∈ closure device.wall, ∀ y, dist y x < ρ →
    φ y = 0 ∧ fderiv ℝ φ y = 0

namespace Device.IsTestFamily

variable {σ : Type*} {device : Device σ} {Φ Φ' : Set (ℝ³ → ℝ³)}

/-- The family without members. -/
theorem empty : device.IsTestFamily ∅ :=
  ⟨nofun, ⟨0, le_rfl, nofun⟩, fun _ _ => ⟨1, one_pos, nofun⟩, ⟨1, one_pos, nofun⟩⟩

/-- Two families make one. -/
theorem union (family : device.IsTestFamily Φ) (family' : device.IsTestFamily Φ') :
    device.IsTestFamily (Φ ∪ Φ') := by
  refine ⟨fun φ φ_mem => φ_mem.elim (family.test φ) (family'.test φ), ?_, fun η η_pos => ?_, ?_⟩
  · obtain ⟨A, A_nonneg, le⟩ := family.bounded
    obtain ⟨A', -, le'⟩ := family'.bounded
    exact ⟨max A A', le_max_of_le_left A_nonneg, fun φ φ_mem x => φ_mem.elim
      (fun φ_mem => (le φ φ_mem x).trans (le_max_left _ _))
        fun φ_mem => (le' φ φ_mem x).trans (le_max_right _ _)⟩
  · obtain ⟨δ, δ_pos, near⟩ := family.steady η η_pos
    obtain ⟨δ', δ'_pos, near'⟩ := family'.steady η η_pos
    exact ⟨min δ δ', by positivity, fun φ φ_mem x y close => φ_mem.elim
      (fun φ_mem => near φ φ_mem x y (close.trans (min_le_left _ _)))
        fun φ_mem => near' φ φ_mem x y (close.trans (min_le_right _ _))⟩
  · obtain ⟨ρ, ρ_pos, still⟩ := family.still
    obtain ⟨ρ', ρ'_pos, still'⟩ := family'.still
    exact ⟨min ρ ρ', by positivity, fun φ φ_mem x x_mem y close => φ_mem.elim
      (fun φ_mem => still φ φ_mem x x_mem y (close.trans_le (min_le_left _ _)))
        fun φ_mem => still' φ φ_mem x x_mem y (close.trans_le (min_le_right _ _))⟩

/-- **The blends of a velocity with small shares of others** are a family. -/
theorem blends {ι : Type*} [Fintype ι] {φ : ℝ³ → ℝ³} {w : ι → ℝ³ → ℝ³}
    (test_φ : device.IsTestVelocity φ) (test_w : ∀ j, device.IsTestVelocity (w j)) :
    device.IsTestFamily {ψ | ∃ a : ι → ℝ, ‖a‖ ≤ 1 ∧ ψ = blend φ w a} := by
  refine ⟨?_, ?_, fun η η_pos => ?_, ?_⟩
  · rintro _ ⟨a, -, rfl⟩
    exact Blend.isTestVelocity test_φ test_w a
  · obtain ⟨A, A_le⟩ := test_φ.compact.exists_bound_of_continuous test_φ.smooth.continuous
    choose B B_le using fun j =>
      (test_w j).compact.exists_bound_of_continuous (test_w j).smooth.continuous
    have B_nonneg (j : ι) : 0 ≤ B j := (norm_nonneg _).trans (B_le j 0)
    refine ⟨A + ∑ j, B j, add_nonneg ((norm_nonneg _).trans (A_le 0))
      (Finset.sum_nonneg fun j _ => B_nonneg j), ?_⟩
    rintro _ ⟨a, a_le, rfl⟩ x
    rw [Blend.blend_apply]
    refine (norm_add_le _ _).trans (add_le_add (A_le x) ((norm_sum_le _ _).trans
      (Finset.sum_le_sum fun j _ => ?_)))
    rw [norm_smul]
    exact (mul_le_mul ((norm_le_pi_norm a j).trans a_le) (B_le j x) (norm_nonneg _)
      zero_le_one).trans_eq (one_mul _)
  · obtain ⟨δ, δ_pos, near⟩ := Blend.exists_norm_sub_le (test_φ.smooth.of_le (by simp))
      (fun j => (test_w j).smooth.of_le (by simp)) test_φ.compact (fun j => (test_w j).compact)
        η_pos
    refine ⟨δ, δ_pos, ?_⟩
    rintro _ ⟨a, a_le, rfl⟩
    exact near a a_le
  · obtain ⟨ρ, ρ_pos, still⟩ := Blend.exists_near_wall test_φ test_w
    refine ⟨ρ, ρ_pos, ?_⟩
    rintro _ ⟨a, -, rfl⟩
    exact still a

end Device.IsTestFamily

end MicroSimulator
