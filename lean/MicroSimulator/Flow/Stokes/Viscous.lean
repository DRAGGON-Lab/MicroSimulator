module

public import Mathlib.Analysis.InnerProductSpace.Adjoint /- adjoint -/
public import MicroSimulator.Flow.Steady.Driven /- Resistance.Admits -/
public import MicroSimulator.Flow.Stokes.Sheltered /- integral_sq_le, integral_inner_gradient -/
public import MicroSimulator.Flow.Stokes.Tube /- Tube, integral_inner_gradient_of_div -/

/-!
# What viscosity resists

In a flow that is resolved over the depth of a device the fluid clings to every wall, and viscosity
resists its shear. A motion is a velocity together with its gradient, and those that the device
admits are the limits of test velocities, `Device.clinging`: smooth fields that vanish near the
walls, cross the ports along their normals, and are not compressed. Viscosity `μ` takes the energy
`μ ∫ ‖∇u‖²` from each.

Between a floor and a ceiling this is at least a multiple of the energy of the motion itself, by
Poincaré's inequality, `norm_sq_le_of_mem_clinging`. So viscosity is a `Resistance`,
`Resistance.viscous`, and all that holds of one holds here: the ports drive one steady motion, and
one among any cells. The balance `μ ∫ ⟪∇u, ∇φ⟫ = ∫ ⟪f, φ⟫` against every test velocity is the weak
form of the Stokes equations.

A port that states a speed needs a way for the fluid. In a resolved flow that is a tube to another
port, `exists_motion_of_tube`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ContDiff Gradient RealInnerProductSpace

namespace MicroSimulator.Device

variable {σ : Type*} {device : Device σ}

/-- **The energy of a field** that is nothing outside the fluid is that in the fluid. -/
theorem norm_sq_eq_setIntegral {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {E : Lp F 2 device.volume} {f : ℝ³ → F} (same : E =ᵐ[device.volume] device.Ω.indicator f) :
    ‖E‖ ^ 2 = ∫ x in device.Ω, ‖f x‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  have square : (fun x => ⟪E x, E x⟫) =ᵐ[device.volume]
      device.Ω.indicator fun x => ‖f x‖ ^ 2 := by
    filter_upwards [same] with x x_eq
    rw [x_eq, real_inner_self_eq_norm_sq]
    by_cases x_mem : x ∈ device.Ω <;> simp [x_mem]
  rw [integral_congr_ae square,
    device.integral_volume fun x x_notMem => indicator_of_notMem x_notMem _]
  exact setIntegral_congr_fun device.open_Ω.measurableSet fun x x_mem => indicator_of_mem x_mem _

/-! ### Test velocities as motions -/

namespace IsTestVelocity

variable {φ φ' : ℝ³ → ℝ³}

/-- Test velocities add. -/
theorem add (test : device.IsTestVelocity φ) (test' : device.IsTestVelocity φ') :
    device.IsTestVelocity (φ + φ') where
  smooth := test.smooth.add test'.smooth
  compact := test.compact.add test'.compact
  no_slip := (test.no_slip.union_left test'.no_slip).mono_left (tsupport_add φ φ')
  incompressible x x_mem := by
    refine (div_add (test.smooth.differentiable (by simp) x)
      (test'.smooth.differentiable (by simp) x)).trans ?_
    rw [test.incompressible x x_mem, test'.incompressible x x_mem, add_zero]
  normal i x x_mem := by
    obtain ⟨c, c_eq⟩ := test.normal i x x_mem
    obtain ⟨c', c'_eq⟩ := test'.normal i x x_mem
    exact ⟨c + c', by rw [Pi.add_apply, c_eq, c'_eq, add_smul]⟩

/-- So do their multiples. -/
theorem const_smul (a : ℝ) (test : device.IsTestVelocity φ) :
    device.IsTestVelocity (a • φ) where
  smooth := test.smooth.const_smul a
  compact := test.compact.smul_left (f := fun _ => a)
  no_slip := test.no_slip.mono_left (closure_mono (Function.support_const_smul_subset a φ))
  incompressible x x_mem := by
    refine (div_const_smul a (test.smooth.differentiable (by simp) x)).trans ?_
    rw [test.incompressible x x_mem, mul_zero]
  normal i x x_mem := by
    obtain ⟨c, c_eq⟩ := test.normal i x x_mem
    exact ⟨a * c, by rw [Pi.smul_apply, c_eq, mul_smul]⟩

/-- Fluid at rest clings to the walls. -/
theorem zero : device.IsTestVelocity 0 where
  smooth := contDiff_const
  compact := .zero
  no_slip := by simp
  incompressible x _ := by simp [div]
  normal _ _ _ := ⟨0, by simp⟩

/-- A smooth field in the fluid, which is nothing in the reservoirs, can be measured by its
energy. -/
theorem memLp_indicator {F : Type*} [NormedAddCommGroup F] {f : ℝ³ → F}
    (continuous : Continuous f) (compact : HasCompactSupport f) :
    MemLp (device.Ω.indicator f) 2 device.volume :=
  (continuous.memLp_of_hasCompactSupport compact).indicator
    device.open_Ω.measurableSet.nullMeasurableSet

/-- A test velocity has a finite energy. -/
theorem memLp (test : device.IsTestVelocity φ) : MemLp (device.Ω.indicator φ) 2 device.volume :=
  memLp_indicator test.smooth.continuous test.compact

/-- So has its gradient. -/
theorem memLp_gradient (test : device.IsTestVelocity φ) :
    MemLp (device.Ω.indicator (velocityGradient φ)) 2 device.volume :=
  memLp_indicator (continuous_velocityGradient (test.smooth.of_le (by simp)))
    (hasCompactSupport_velocityGradient test.compact)

/-- **A test velocity as a motion.** The liquid in a reservoir is still. -/
noncomputable def toMotion (test : device.IsTestVelocity φ) : device.VelocityField :=
  WithLp.toLp 2 (test.memLp.toLp, test.memLp_gradient.toLp)

/-- Its velocity. -/
theorem coeFn_fst (test : device.IsTestVelocity φ) :
    test.toMotion.fst =ᵐ[device.volume] device.Ω.indicator φ := test.memLp.coeFn_toLp

/-- Its gradient. -/
theorem coeFn_snd (test : device.IsTestVelocity φ) :
    test.toMotion.snd =ᵐ[device.volume] device.Ω.indicator (velocityGradient φ) :=
  test.memLp_gradient.coeFn_toLp

/-- What it does to the slope of a field. -/
theorem inner_slope (test : device.IsTestVelocity φ) {level : σ → ℝ} {ψ : ℝ³ → ℝ}
    (field : device.untied.IsTestSolute level ψ) :
    ⟪test.toMotion.fst, field.pair.snd⟫ = ∫ x in device.Ω, ⟪φ x, ∇ ψ x⟫ := by
  refine (field.inner_slope (device := device.untied) _).trans ?_
  have same : (fun x => ⟪test.toMotion.fst x, ∇ ψ x⟫) =ᵐ[device.volume]
      device.Ω.indicator fun x => ⟪φ x, ∇ ψ x⟫ := by
    filter_upwards [test.coeFn_fst] with x x_eq
    rw [x_eq]
    by_cases x_mem : x ∈ device.Ω <;> simp [x_mem]
  refine (integral_congr_ae same).trans ?_
  rw [device.integral_volume fun x x_notMem => indicator_of_notMem x_notMem _]
  exact setIntegral_congr_fun device.open_Ω.measurableSet fun x x_mem => indicator_of_mem x_mem _

/-- **It is a flow**: as much fluid leaves as enters. -/
theorem fst_mem_flow (test : device.IsTestVelocity φ) :
    test.toMotion.fst ∈ device.boundedFlows.topologicalClosure := by
  obtain ⟨U, U_le⟩ := test.compact.exists_bound_of_continuous test.smooth.continuous
  refine mem_flow (U := U) ?_ fun ψ field => ?_
  · filter_upwards [test.coeFn_fst] with x x_eq
    rw [x_eq]
    exact (norm_indicator_le_norm_self φ x).trans (U_le x)
  · rw [← field.inner_slope (device := device.untied), test.inner_slope field]
    refine test.integral_inner_gradient field.smooth fun i x x_mem => ?_
    obtain ⟨ρ, at_port⟩ := field.at_port
    exact (eventually_nhdsSet_iff_forall.mp (at_port i) x x_mem).mono fun y y_eq => y_eq

end IsTestVelocity

/-! ### Motions that cling to the walls -/

/-- Fluid at rest is the motion that is zero. -/
theorem IsTestVelocity.toMotion_zero :
    (IsTestVelocity.zero (device := device)).toMotion = 0 := by
  refine WithLp.ofLp_injective 2 (Prod.ext (Lp.ext ?_) (Lp.ext ?_))
  · refine EventuallyEq.trans ?_ (Lp.coeFn_zero _ _ _).symm
    filter_upwards [(IsTestVelocity.zero (device := device)).coeFn_fst] with x x_eq
    exact x_eq.trans (by simp)
  · refine EventuallyEq.trans ?_ (Lp.coeFn_zero _ _ _).symm
    filter_upwards [(IsTestVelocity.zero (device := device)).coeFn_snd] with x x_eq
    refine x_eq.trans (indicator_apply_eq_zero.mpr fun _ => ?_)
    ext
    simp [velocityGradient]

/-- The motions of test velocities add. -/
theorem IsTestVelocity.toMotion_add {φ φ' : ℝ³ → ℝ³} (test : device.IsTestVelocity φ)
    (test' : device.IsTestVelocity φ') :
    (test.add test').toMotion = test.toMotion + test'.toMotion := by
  refine WithLp.ofLp_injective 2 (Prod.ext (Lp.ext ?_) (Lp.ext ?_))
  · filter_upwards [Lp.coeFn_add test.toMotion.fst test'.toMotion.fst, test.coeFn_fst,
      test'.coeFn_fst, (test.add test').coeFn_fst] with x sum first second whole
    refine whole.trans (Eq.trans ?_ sum.symm)
    rw [Pi.add_apply, first, second, indicator_add']
    rfl
  · filter_upwards [Lp.coeFn_add test.toMotion.snd test'.toMotion.snd, test.coeFn_snd,
      test'.coeFn_snd, (test.add test').coeFn_snd] with x sum first second whole
    refine whole.trans (Eq.trans ?_ sum.symm)
    have split : velocityGradient (φ + φ') = velocityGradient φ + velocityGradient φ' := by
      funext y
      ext j : 1
      simp [velocityGradient, fderiv_add (test.smooth.differentiable (by simp) y)
        (test'.smooth.differentiable (by simp) y)]
    rw [Pi.add_apply, first, second, split, indicator_add']
    rfl

/-- So do their multiples. -/
theorem IsTestVelocity.toMotion_const_smul {φ : ℝ³ → ℝ³} (a : ℝ)
    (test : device.IsTestVelocity φ) :
    (test.const_smul a).toMotion = a • test.toMotion := by
  refine WithLp.ofLp_injective 2 (Prod.ext (Lp.ext ?_) (Lp.ext ?_))
  · filter_upwards [Lp.coeFn_smul a test.toMotion.fst, test.coeFn_fst,
      (test.const_smul a).coeFn_fst] with x scaled first whole
    refine whole.trans (Eq.trans ?_ scaled.symm)
    rw [Pi.smul_apply, first]
    exact indicator_const_smul_apply device.Ω a φ x
  · filter_upwards [Lp.coeFn_smul a test.toMotion.snd, test.coeFn_snd,
      (test.const_smul a).coeFn_snd] with x scaled first whole
    refine whole.trans (Eq.trans ?_ scaled.symm)
    have split : velocityGradient (a • φ) = a • velocityGradient φ := by
      funext y
      ext j : 1
      simp [velocityGradient, fderiv_const_smul (test.smooth.differentiable (by simp) y)]
    rw [Pi.smul_apply, first, split]
    exact indicator_const_smul_apply device.Ω a (velocityGradient φ) x

variable (device) in
/-- **The motions of test velocities**, each with its gradient. -/
noncomputable def testMotions : Submodule ℝ device.VelocityField where
  carrier := {U | ∃ (φ : ℝ³ → ℝ³) (test : device.IsTestVelocity φ), U = test.toMotion}
  zero_mem' := ⟨0, .zero, IsTestVelocity.toMotion_zero.symm⟩
  add_mem' := by
    rintro _ _ ⟨φ, test, rfl⟩ ⟨φ', test', rfl⟩
    exact ⟨φ + φ', test.add test', (test.toMotion_add test').symm⟩
  smul_mem' := by
    rintro a _ ⟨φ, test, rfl⟩
    exact ⟨a • φ, test.const_smul a, (test.toMotion_const_smul a).symm⟩

variable (device) in
/-- **The motions that cling to the walls** of a device: limits of test velocities. -/
noncomputable def clinging : Submodule ℝ device.VelocityField :=
  device.testMotions.topologicalClosure

/-- A test velocity is such a motion. -/
theorem IsTestVelocity.toMotion_mem {φ : ℝ³ → ℝ³} (test : device.IsTestVelocity φ) :
    test.toMotion ∈ device.clinging :=
  Submodule.le_topologicalClosure _ ⟨φ, test, rfl⟩

/-- What holds of test velocities and is kept by limits holds of every such motion. -/
theorem clinging_induction {P : device.VelocityField → Prop} (closed : IsClosed {U | P U})
    (smooth : ∀ φ (test : device.IsTestVelocity φ), P test.toMotion) {U : device.VelocityField}
    (U_mem : U ∈ device.clinging) : P U := by
  refine closed.closure_subset_iff.mpr ?_ U_mem
  rintro _ ⟨φ, test, rfl⟩
  exact smooth φ test

/-- **The velocity of such a motion is a flow.** -/
theorem fst_mem_flow_of_mem_clinging {U : device.VelocityField} (U_mem : U ∈ device.clinging) :
    U.fst ∈ device.boundedFlows.topologicalClosure :=
  clinging_induction ((Submodule.isClosed_topologicalClosure _).preimage pace.continuous)
    (fun _ test => test.fst_mem_flow) U_mem

/-- **The gradient of a motion bounds the motion**, between a floor and a ceiling. -/
theorem norm_sq_le_of_mem_clinging {a b : ℝ} (between : device.Between a b)
    {U : device.VelocityField} (U_mem : U ∈ device.clinging) :
    ‖U‖ ^ 2 ≤ ((2 * (b - a)) ^ 2 + 1) * ‖U.snd‖ ^ 2 := by
  have closed : IsClosed {U : device.VelocityField |
      ‖U‖ ^ 2 ≤ ((2 * (b - a)) ^ 2 + 1) * ‖U.snd‖ ^ 2} := by
    have slope : Continuous fun U : device.VelocityField => U.snd := WithLp.continuous_snd 2 _ _
    exact isClosed_le (continuous_norm.pow 2) (continuous_const.mul (slope.norm.pow 2))
  refine clinging_induction closed (fun φ test => ?_) U_mem
  have energy := between.integral_sq_le test
  have first : ‖test.toMotion.fst‖ ^ 2 = ∫ x in device.Ω, ‖φ x‖ ^ 2 :=
    norm_sq_eq_setIntegral test.coeFn_fst
  have second : ‖test.toMotion.snd‖ ^ 2 = ∫ x in device.Ω, ‖velocityGradient φ x‖ ^ 2 :=
    norm_sq_eq_setIntegral test.coeFn_snd
  rw [← first, ← second] at energy
  rw [WithLp.prod_norm_sq_eq_of_L2]
  linarith

/-! ### A tube from port to port -/

variable (device) in
/-- **A place where a tube leaves a device** along the axis `k`, from the place `p'` in the fluid to
the place `p` outside. The sleeve of the two is clear of the walls, and any port that it crosses
lies across that axis. -/
structure Mouth (r : ℝ) (k : Fin 3) (p p' : ℝ³) : Prop where
  /-- the two places lie along the axis -/
  along : ∀ j, j ≠ k → p' j = p j
  /-- there is room between the walls -/
  clear : Disjoint (sleeve r p p') (closure device.wall)
  /-- the ports lie across the axis -/
  normal : ∀ l, ∀ x ∈ device.port l, x ∈ sleeve r p p' →
    ∃ c : ℝ, (EuclideanSpace.single k 1 : ℝ³) = c • device.n x
  /-- the cube about `p` is outside -/
  outside : Disjoint (sleeve r p p) device.Ω

/-- What stays in a set vanishes near every place outside. -/
private theorem eq_zero_of_tsupport {φ : ℝ³ → ℝ³} {W : Set ℝ³} (inside : tsupport φ ⊆ W) {x : ℝ³}
    (x_notMem : x ∉ W) : φ x = 0 :=
  image_eq_zero_of_notMem_tsupport fun x_mem => x_notMem (inside x_mem)

/-- **A tube from one port to another is a motion** that enters by the first and leaves by the
second. It makes of a field, which stands at some level in each port, the difference of the two.
Here some such field stands at the levels of the two ports wherever the tube is outside. -/
theorem exists_motion_of_tube {r : ℝ} (r_pos : 0 < r) {k k' : Fin 3} {p p' q q' : ℝ³}
    (mouth : device.Mouth r k p p') (way : Tube r device.Ω p' q')
    (mouth' : device.Mouth r k' q q') {i j : σ}
    (fields : ∀ level : σ → ℝ, ∃ ψ, device.untied.IsTestSolute level ψ ∧
      (∀ x ∈ sleeve r p p' \ device.Ω, ψ =ᶠ[𝓝 x] fun _ => level i) ∧
        ∀ x ∈ sleeve r q q' \ device.Ω, ψ =ᶠ[𝓝 x] fun _ => level j) :
    ∃ U ∈ device.clinging, ∀ level, ∀ c ∈ device.untied.solutes level,
      ⟪c.snd, U.fst⟫ = level j - level i := by
  obtain ⟨φ, smooth, compact, inside, turns⟩ := way
  have wall_outside : Disjoint device.Ω (closure device.wall) := by
    refine Disjoint.closure_right (disjoint_left.mpr fun x x_mem on => ?_) device.open_Ω
    have on := on.1
    rw [device.open_Ω.frontier_eq] at on
    exact on.2 x_mem
  have jet_support (k : Fin 3) (p q : ℝ³) (along : ∀ j, j ≠ k → q j = p j) :
      tsupport (jet r k p q) ⊆ sleeve r p q :=
    closure_minimal (fun x some => by
      by_contra x_notMem
      exact some (jet_eq_zero r_pos along x_notMem)) (isCompact_sleeve r p q).isClosed
  have along' : ∀ j, j ≠ k' → q j = q' j := fun j ne => (mouth'.along j ne).symm
  have first := jet_support k p p' mouth.along
  have last : tsupport (jet r k' q' q) ⊆ sleeve r q q' := by
    rw [sleeve_comm]
    exact jet_support k' q' q along'
  have jet_compact {k : Fin 3} {p q a b : ℝ³} (within : tsupport (jet r k p q) ⊆ sleeve r a b) :
      HasCompactSupport (jet r k p q) :=
    (isCompact_sleeve r a b).of_isClosed_subset (isClosed_tsupport _) within
  let whole : ℝ³ → ℝ³ := jet r k p p' + φ + jet r k' q' q
  have whole_smooth : ContDiff ℝ ∞ whole :=
    ((contDiff_jet k p p').add smooth).add (contDiff_jet k' q' q)
  have whole_compact : HasCompactSupport whole :=
    ((jet_compact first).add compact).add (jet_compact last)
  have whole_turns (x) : div whole x = source r p x - source r q x := by
    refine (div_add (((contDiff_jet k p p').add smooth).differentiable (by simp) x)
      ((contDiff_jet k' q' q).differentiable (by simp) x)).trans ?_
    have before := div_add ((contDiff_jet (r := r) k p p').differentiable (by simp) x)
      (smooth.differentiable (by simp) x)
    refine (congrArg₂ (· + ·) before (div_jet along' x)).trans ?_
    rw [div_jet mouth.along, turns]
    ring
  have test : device.IsTestVelocity whole :=
    { smooth := whole_smooth
      compact := whole_compact
      no_slip := by
        refine Disjoint.mono_left ((tsupport_add _ _).trans
          (union_subset_union_left _ (tsupport_add _ _))) ?_
        exact ((mouth.clear.mono_left first).union_left
          (wall_outside.mono_left inside)).union_left (mouth'.clear.mono_left last)
      incompressible := fun x x_mem => by
        rw [whole_turns, source_eq_zero r_pos fun near => disjoint_left.mp mouth.outside near x_mem,
          source_eq_zero r_pos fun near => disjoint_left.mp mouth'.outside near x_mem, sub_zero]
      normal := fun l x x_mem => by
        have outside : x ∉ device.Ω := by
          have on := device.port_subset l x_mem
          rw [device.open_Ω.frontier_eq] at on
          exact on.2
        have crosses {k : Fin 3} {p q a b : ℝ³} (within : tsupport (jet r k p q) ⊆ sleeve r a b)
            (normal : x ∈ sleeve r a b →
              ∃ c : ℝ, (EuclideanSpace.single k 1 : ℝ³) = c • device.n x) :
            ∃ c : ℝ, jet r k p q x = c • device.n x := by
          by_cases near : x ∈ sleeve r a b
          · obtain ⟨c, c_eq⟩ := normal near
            exact ⟨_, by rw [jet, c_eq, smul_smul]⟩
          · exact ⟨0, by rw [zero_smul]; exact eq_zero_of_tsupport within near⟩
        obtain ⟨c, c_eq⟩ := crosses first (mouth.normal l x x_mem)
        obtain ⟨c', c'_eq⟩ := crosses last (mouth'.normal l x x_mem)
        refine ⟨c + c', ?_⟩
        change jet r k p p' x + φ x + jet r k' q' q x = _
        rw [c_eq, c'_eq, eq_zero_of_tsupport inside outside, add_zero, add_smul] }
  refine ⟨test.toMotion, test.toMotion_mem, fun level c c_mem => ?_⟩
  obtain ⟨ψ, field, near, near'⟩ := fields level
  refine (inner_slope_eq c_mem field.pair_mem ⟨_, test.fst_mem_flow⟩).trans ?_
  rw [real_inner_comm, test.inner_slope field]
  -- outside of the device the tube meets no slope
  have none : ∀ x ∉ device.Ω, ⟪whole x, ∇ ψ x⟫ = 0 := fun x x_notMem => by
    have level_slope {v : ℝ} (same : ψ =ᶠ[𝓝 x] fun _ => v) : ∇ ψ x = 0 := by
      exact same.gradient.eq_of_nhds.trans (gradient_const x v)
    by_cases x_first : x ∈ sleeve r p p'
    · rw [level_slope (near x ⟨x_first, x_notMem⟩), inner_zero_right]
    by_cases x_last : x ∈ sleeve r q q'
    · rw [level_slope (near' x ⟨x_last, x_notMem⟩), inner_zero_right]
    have still : whole x = 0 := by
      change jet r k p p' x + φ x + jet r k' q' q x = 0
      rw [eq_zero_of_tsupport first x_first, eq_zero_of_tsupport inside x_notMem,
        eq_zero_of_tsupport last x_last, add_zero, add_zero]
    rw [still, inner_zero_left]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero none]
  refine integral_inner_gradient_of_div r_pos whole_smooth whole_compact whole_turns field.smooth
    (fun x x_mem => ?_) fun x x_mem => ?_
  · exact (near x ⟨sleeve_self_subset r p p' x_mem,
      fun inside => disjoint_left.mp mouth.outside x_mem inside⟩).self_of_nhds
  · exact (near' x ⟨sleeve_self_subset r q q' x_mem,
      fun inside => disjoint_left.mp mouth'.outside x_mem inside⟩).self_of_nhds

/-! ### Viscosity -/

namespace Resistance

/-- **The resistance of viscosity** `μ` to a flow that clings to the walls of a device between a
floor and a ceiling: `⟪R U, W⟫ = μ ∫ ⟪∇u, ∇w⟫`. -/
noncomputable def viscous {μ : ℝ} (μ_pos : 0 < μ) {a b : ℝ} (between : device.Between a b) :
    Resistance device :=
  let slope := WithLp.sndL 2 ℝ (Lp ℝ³ 2 device.volume) (Lp VelocityGradient 2 device.volume)
  { free := device.clinging
    isClosed_free := Submodule.isClosed_topologicalClosure _
    flows := fun _ U_mem => fst_mem_flow_of_mem_clinging U_mem
    op := μ • (ContinuousLinearMap.adjoint slope).comp slope
    least := μ / ((2 * (b - a)) ^ 2 + 1)
    least_pos := by positivity
    least_le := fun U U_mem => by
      have value : ⟪(μ • (ContinuousLinearMap.adjoint slope).comp slope) U, U⟫ =
          μ * ‖U.snd‖ ^ 2 := by
        rw [smul_apply, real_inner_smul_left, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.adjoint_inner_left, real_inner_self_eq_norm_sq]
        rfl
      rw [value, div_mul_eq_mul_div, div_le_iff₀ (by positivity), mul_assoc, mul_comm (‖U.snd‖ ^ 2)]
      exact mul_le_mul_of_nonneg_left (norm_sq_le_of_mem_clinging between U_mem) μ_pos.le }

/-- **What viscosity does** to one motion along another. -/
theorem inner_viscous {μ : ℝ} (μ_pos : 0 < μ) {a b : ℝ} (between : device.Between a b)
    (U W : device.VelocityField) :
    ⟪(viscous μ_pos between).op U, W⟫ = μ * ⟪U.snd, W.snd⟫ := by
  refine (real_inner_smul_left _ _ _).trans (congrArg (μ * ·) ?_)
  exact ContinuousLinearMap.adjoint_inner_left _ _ _

end Resistance

end MicroSimulator.Device
