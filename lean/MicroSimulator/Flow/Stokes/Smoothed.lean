module

public import Mathlib.Topology.MetricSpace.Thickening /- a compact set keeps its distance -/
public import MicroSimulator.Flow.Stokes.Sheltered /- continuous_velocityGradient -/

/-!
# Smooth fields near a flow

Near an edge where two walls meet the slopes of a flow may have no bound, so the flow is not smooth
up to the walls. Yet smooth fields come near it. We take three of them: a test velocity `φ`, a
stress `S`, and a pressure `π`, which are smooth on all of space, `Smoothed`. The stress stands for
the gradient of the velocity, and it is a field of its own. The velocity `φ` vanishes near the
walls, where the flow pulls hardest, and `S` need not.

Two numbers say how far such fields are from a flow in which the drag is `d` and the force `s`. One
is how far `S` is from the gradient of `φ`. The other is by how much they fail the balance

  `d φ + ∇π - div S = s`,

their `imbalance`. Both are measured by the integral of the square over the device. If both are
small, `φ` is near the flow. The stress has a divergence here, though the gradient of the flow need
not have a square-integrable one.

A smooth field that vanishes far away changes like its derivative over a short distance, and one
distance serves everywhere, `exists_linear_near`. Such a field is also uniform near a closed port
and near the walls, `Smoothed.exists_near_port` and `Device.IsTestVelocity.exists_near_wall`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ContDiff Gradient RealInnerProductSpace

namespace MicroSimulator

/-! ### Smooth fields that vanish far away -/

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℝ³ → F}

/-- **One distance serves everywhere**, over which a smooth field that vanishes far away, and its
derivative, change by at most `η`. -/
theorem exists_norm_sub_le (smooth : ContDiff ℝ 1 f) (compact : HasCompactSupport f) {η : ℝ}
    (η_pos : 0 < η) : ∃ δ > 0, ∀ x y, dist x y ≤ δ →
      ‖f x - f y‖ ≤ η ∧ ‖fderiv ℝ f x - fderiv ℝ f y‖ ≤ η := by
  obtain ⟨δ₁, δ₁_pos, near⟩ := Metric.uniformContinuous_iff_le.mp
    (compact.uniformContinuous_of_continuous smooth.continuous) η η_pos
  obtain ⟨δ₂, δ₂_pos, near'⟩ := Metric.uniformContinuous_iff_le.mp
    ((compact.fderiv (𝕜 := ℝ)).uniformContinuous_of_continuous
      (smooth.continuous_fderiv one_ne_zero)) η η_pos
  refine ⟨min δ₁ δ₂, by positivity, fun x y close => ⟨?_, ?_⟩⟩
  · rw [← dist_eq_norm]
    exact near (close.trans (min_le_left _ _))
  · rw [← dist_eq_norm]
    exact near' (close.trans (min_le_right _ _))

/-- **Such a field changes like its derivative** over a short distance, wherever that is. -/
theorem exists_linear_near (smooth : ContDiff ℝ 1 f) (compact : HasCompactSupport f) {η : ℝ}
    (η_pos : 0 < η) : ∃ δ > 0, ∀ x y z, dist y x ≤ δ → dist z x ≤ δ →
      ‖f z - f y - fderiv ℝ f x (z - y)‖ ≤ η * ‖z - y‖ := by
  obtain ⟨δ, δ_pos, near⟩ := exists_norm_sub_le smooth compact η_pos
  exact ⟨δ, δ_pos, fun x y z y_mem z_mem => Convex.norm_image_sub_le_of_norm_fderiv_le'
    (s := Metric.closedBall x δ) (fun w _ => smooth.differentiable one_ne_zero w)
    (fun w w_mem => (near w x w_mem).2) (convex_closedBall x δ) y_mem z_mem⟩

/-! ### Smooth fields for a flow -/

/-- **The divergence of a stress**, whose rows are what pulls along each axis. -/
noncomputable def stressDiv (S : ℝ³ → VelocityGradient) (x : ℝ³) : ℝ³ :=
  ∑ j, fderiv ℝ S x (EuclideanSpace.single j 1) j

/-- **By how much smooth fields fail the balance** with the drag `d` and the force `s`. -/
noncomputable def imbalance (d : ℝ³ → ℝ) (s φ : ℝ³ → ℝ³) (S : ℝ³ → VelocityGradient) (π : ℝ³ → ℝ)
    (x : ℝ³) : ℝ³ :=
  d x • φ x + ∇ π x - stressDiv S x - s x

namespace Device

variable {σ : Type*} {device : Device σ}

variable (device) in
/-- **A test stress**, in a device whose ports lie across the axes `axis`. It is smooth, and near a
port it does not pull on the fluid along the axis of the port. -/
structure IsTestStress (axis : σ → Fin 3) (S : ℝ³ → VelocityGradient) : Prop where
  /-- the stress is smooth -/
  smooth : ContDiff ℝ ∞ S
  /-- it vanishes far away -/
  compact : HasCompactSupport S
  /-- it does not pull through a port -/
  free : ∀ i, ∀ x ∈ device.port i, ∀ᶠ y in 𝓝 x, S y (axis i) (axis i) = 0

variable (device) in
/-- **Smooth fields for a flow** in a device whose ports lie across the axes `axis` and hold the
pressures `P`: a velocity, a stress, and a pressure. The velocity clings to the walls, and nothing
pushes the fluid through a port but the pressure there. -/
structure Smoothed (axis : σ → Fin 3) (P : σ → ℝ) (φ : ℝ³ → ℝ³) (S : ℝ³ → VelocityGradient)
    (π : ℝ³ → ℝ) : Prop where
  /-- the velocity is a test velocity -/
  test : device.IsTestVelocity φ
  /-- the stress is a test stress -/
  stress : device.IsTestStress axis S
  /-- the pressure stands at that of each port near it -/
  pressure : device.untied.IsTestSolute P π

variable (device) in
/-- **Ports that lie across the axes** `axis`: the normal of each is along its axis, wherever it
does not touch a wall. At an edge that a port shares with a wall the normal may be any. -/
def LiesAcross (axis : σ → Fin 3) : Prop :=
  ∀ i, ∀ x ∈ device.port i, x ∉ closure device.wall →
    ∃ k : ℝ, (EuclideanSpace.single (axis i) 1 : ℝ³) = k • device.n x

/-- A test velocity is nothing at a wall. -/
theorem IsTestVelocity.eq_zero {φ : ℝ³ → ℝ³} (test : device.IsTestVelocity φ) {x : ℝ³}
    (walled : x ∈ closure device.wall) : φ x = 0 :=
  image_eq_zero_of_notMem_tsupport fun near => disjoint_left.mp test.no_slip near walled

/-- A test velocity runs along the axis of a port. -/
theorem IsTestVelocity.apply_eq_zero {axis : σ → Fin 3} {φ : ℝ³ → ℝ³}
    (test : device.IsTestVelocity φ)
    (lies : device.LiesAcross axis) {i : σ} {x : ℝ³} (x_mem : x ∈ device.port i) {a : Fin 3}
    (ne : a ≠ axis i) : φ x a = 0 := by
  by_cases walled : x ∈ closure device.wall
  · simp [test.eq_zero walled]
  obtain ⟨k, k_eq⟩ := lies i x x_mem walled
  obtain ⟨e, e_eq⟩ := test.normal i x x_mem
  have along := congrArg (· a) k_eq
  have unit := congrArg (· (axis i)) k_eq
  have k_ne : k ≠ 0 := by
    rintro rfl
    simp at unit
  have level : device.n x a = 0 := by simpa [ne, k_ne] using along
  rw [e_eq, PiLp.smul_apply, level, smul_zero]

/-- **What holds near each place of a compact port holds near the port**, at one distance for
all, if finitely many are open. -/
theorem exists_near_port (few : {i | (device.port i).Nonempty}.Finite)
    (closed : ∀ i, IsCompact (device.port i)) {Q : σ → ℝ³ → Prop}
    (near : ∀ i, ∀ x ∈ device.port i, ∀ᶠ y in 𝓝 x, Q i y) :
    ∃ ρ > 0, ∀ i, ∀ x ∈ device.port i, ∀ y, dist y x < ρ → Q i y := by
  have each (i : σ) : ∃ ρ > 0, ∀ x ∈ device.port i, ∀ y, dist y x < ρ → Q i y := by
    have there : {y | Q i y} ∈ 𝓝ˢ (device.port i) := mem_nhdsSet_iff_forall.mpr (near i)
    obtain ⟨ρ, ρ_pos, within⟩ := (Metric.hasBasis_nhdsSet_thickening (closed i)).mem_iff.mp there
    exact ⟨ρ, ρ_pos, fun x x_mem y close =>
      within (Metric.mem_thickening_iff.mpr ⟨x, x_mem, close⟩)⟩
  choose ρ ρ_pos within using each
  have mem {i : σ} {x : ℝ³} (x_mem : x ∈ device.port i) : i ∈ few.toFinset := by
    simpa using ⟨x, x_mem⟩
  rcases few.toFinset.eq_empty_or_nonempty with none | some
  · exact ⟨1, one_pos, fun i x x_mem => by simpa [none] using mem x_mem⟩
  · exact ⟨few.toFinset.inf' some ρ, (Finset.lt_inf'_iff _).mpr fun i _ => ρ_pos i,
      fun i x x_mem y close =>
        within i x x_mem y (close.trans_le (Finset.inf'_le _ (mem x_mem)))⟩

/-- **A test velocity is nothing near the walls**, within one distance everywhere. -/
theorem IsTestVelocity.exists_near_wall {φ : ℝ³ → ℝ³} (test : device.IsTestVelocity φ) :
    ∃ ρ > 0, ∀ x ∈ closure device.wall, ∀ y, dist y x < ρ → φ y = 0 ∧ fderiv ℝ φ y = 0 := by
  obtain ⟨ρ, ρ_pos, apart⟩ := test.no_slip.exists_thickenings test.compact isClosed_closure
  refine ⟨ρ, ρ_pos, fun x x_mem y close => ?_⟩
  have outside : y ∉ tsupport φ := fun y_mem =>
    disjoint_left.mp apart (Metric.self_subset_thickening ρ_pos _ y_mem)
      (Metric.mem_thickening_iff.mpr ⟨x, x_mem, close⟩)
  have still : φ =ᶠ[𝓝 y] fun _ => 0 := notMem_tsupport_iff_eventuallyEq.mp outside
  exact ⟨still.eq_of_nhds, by rw [still.fderiv_eq, fderiv_fun_const, Pi.zero_apply]⟩

end Device

end MicroSimulator
