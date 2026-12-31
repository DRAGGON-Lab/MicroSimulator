module

public import MicroSimulator.Coupling.Corners.SmoothFlux /- exists_near, exists_flux_near -/
public import MicroSimulator.Foundations.Hats /- hat -/
public import MicroSimulator.Transport.Evolution.WeakBlocks /- IsCutInto -/
public import MicroSimulator.Transport.Signals.Bounded /- isClosed_abs_le, push, IsWeakLaw -/

/-!
# A smooth course near a signal at corners

The gradient of a signal may be unbounded at a corner, and in time the signal has a rate only in the
sense of integrals. A scheme cannot be compared with such a signal place by place. This module finds
something smooth to compare it with: finitely many fields `ψ a` with weights in time `θ a`, and
finitely many fluxes `Q b` with shares `β b`,

  `φ(t) = ∑ θ a (t) ψ a`,   `Q(t) = ∑ β b (t) Q b`,

such that `φ` is near the signal at each time, with its gradient near in the mean square over the
time, `Q` is near the flux of the signal, and `∂φ/∂t + div Q` is near what is made of the signal,
`exists_isNear`. The field `φ` stands exactly at the levels in the ports, each flux vanishes near
the walls, and `φ` is bounded however near it is.

Since the fields and fluxes are finitely many, a grid that is fine enough for each of them is fine
enough for all times.

The time is cut into blocks, and in each block the signal less a field that stands at the levels of
the ports obeys a steady balance, whose flux smooth ones come near. Between the ends of a block the
course goes along a line.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ContDiff Gradient NNReal RealInnerProductSpace

namespace MicroSimulator.Device

variable {σ : Type*} {device : Device σ}

/-- **Smooth courses**: finitely many test fields with weights in time, and finitely many test
fluxes with shares. -/
structure SmoothCourse (device : Device σ) (ι κ : Type*) where
  /-- the fields -/
  field : ι → ℝ³ → ℝ
  /-- the levels at which they stand in the ports -/
  stand : ι → σ → ℝ
  /-- their weights in time -/
  weight : ι → ℝ → ℝ
  /-- the fluxes -/
  flux : κ → ℝ³ → ℝ³
  /-- their shares in time -/
  share : κ → ℝ → ℝ
  /-- the fields are test fields -/
  test : ∀ a, device.IsTestSolute (stand a) (field a)
  /-- the fluxes are test fluxes -/
  testFlux : ∀ b, device.IsTestFlux (flux b)
  /-- the weights change at a bounded rate -/
  lipschitz : ∃ L, ∀ a, LipschitzWith L (weight a)
  /-- the shares can be measured -/
  measurable : ∀ b, Measurable (share b)
  /-- they are shares -/
  share_mem : ∀ b t, share b t ∈ Icc (0 : ℝ) 1

namespace SmoothCourse

variable {ι κ : Type*} [Fintype ι] [Fintype κ] (course : device.SmoothCourse ι κ)

/-- The value of the course at a time and a place. -/
noncomputable def value (t : ℝ) (x : ℝ³) : ℝ := ∑ a, course.weight a t * course.field a x

/-- **The state of the course**, with its gradient. -/
noncomputable def state (t : ℝ) : device.SoluteField :=
  ∑ a, course.weight a t • (course.test a).pair

/-- **The rate of the course**, with nothing for a gradient. -/
noncomputable def rate (t : ℝ) : device.SoluteField :=
  ∑ a, deriv (course.weight a) t • WithLp.toLp 2 ((course.test a).pair.fst, 0)

/-- **The flux of the course**, with its divergence. -/
noncomputable def current (t : ℝ) : device.SoluteField :=
  ∑ b, course.share b t • (course.testFlux b).pair

/-- **A course is near a signal** `p` driven by `E`, within `κ`, and at most `B`. What drives it is
what is made less what runs over, with the flux. -/
structure IsNear (level : ℝ → σ → ℝ) (T B : ℝ) (p E : ℝ → device.SoluteField) (ε : ℝ) : Prop where
  /-- the course stands at the levels in the ports -/
  at_level : ∀ t ∈ Icc 0 T, ∑ a, course.weight a t • course.stand a = level t
  /-- it is bounded -/
  value_le : ∀ t ∈ Icc 0 T, ∀ x, |course.value t x| ≤ B
  /-- it is near the signal at each time -/
  near : ∀ t ∈ Icc 0 T, ‖(course.state t - p t).fst‖ ≤ ε
  /-- with its gradient it is near in the mean square -/
  near_slope : ∫ t in 0..T, ‖course.state t - p t‖ ^ 2 ≤ ε
  /-- its rate and its flux are near what drives the signal -/
  near_drive : ∫ t in 0..T, ‖course.rate t + course.current t - E t‖ ^ 2 ≤ ε

omit [Fintype κ] in
/-- The state is continuous in time. -/
theorem continuous_state : Continuous course.state := by
  obtain ⟨L, lipschitz⟩ := course.lipschitz
  exact continuous_finsetSum _ fun a _ => (lipschitz a).continuous.smul continuous_const

/-- The rate and the flux are square-integrable over any time. -/
theorem memLp_drive (T : ℝ) : MemLp (fun t => course.rate t + course.current t) 2
    (MeasureTheory.volume.restrict (Icc 0 T)) := by
  obtain ⟨L, lipschitz⟩ := course.lipschitz
  have weighted {θ : ℝ → ℝ} (measurable : Measurable θ) {C : ℝ} (le : ∀ t, |θ t| ≤ C)
      (W : device.SoluteField) :
      MemLp (fun t => θ t • W) 2 (MeasureTheory.volume.restrict (Icc 0 T)) :=
    .of_bound (measurable.aestronglyMeasurable.smul_const W) (C * ‖W‖) (.of_forall fun t => by
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_right (le t) (norm_nonneg W))
  exact (memLp_finsetSum _ fun a _ => weighted (measurable_deriv _)
    (fun t => norm_deriv_le_of_lipschitz (lipschitz a)) _).add
      (memLp_finsetSum _ fun b _ => weighted (course.measurable b) (C := 1)
        (fun t => abs_le.mpr ⟨by linarith [(course.share_mem b t).1], (course.share_mem b t).2⟩) _)

end SmoothCourse

variable (device) in
/-- **The value of a field**, with nothing for a gradient. -/
noncomputable def flat : device.SoluteField →L[ℝ] device.SoluteField :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ (Lp ℝ 2 device.volume)
    (Lp ℝ³ 2 device.volume)).symm.toContinuousLinearMap.comp
      ((ContinuousLinearMap.inl ℝ _ _).comp device.fieldValue)

/-- It is as large as the value. -/
theorem norm_flat (W : device.SoluteField) : ‖device.flat W‖ = ‖W.fst‖ :=
  WithLp.norm_toLp_fst 2 _ _ W.fst

/-- It is no larger than the field. -/
theorem norm_flat_le (W : device.SoluteField) : ‖device.flat W‖ ≤ ‖W‖ :=
  (norm_flat W).trans_le (WithLp.norm_fst_le _ W)

/-- What a field makes of the value of another. -/
theorem inner_flat (W φ : device.SoluteField) : ⟪device.flat W, φ⟫ = ⟪W.fst, φ.fst⟫ := by
  change ⟪W.fst, φ.fst⟫ + ⟪(0 : Lp ℝ³ 2 device.volume), φ.snd⟫ = _
  rw [inner_zero_left, add_zero]

/-- It has no slope in the reservoirs. -/
theorem flat_mem_levelFields (W : device.SoluteField) : device.flat W ∈ device.levelFields :=
  mem_levelFields.mpr (ae_mono (Measure.le_add_left le_rfl) (Lp.coeFn_zero _ _ _))

/-- **The fields that are zero in the ports and at most `B`** are a closed, convex set. -/
private theorem isClosed_and_convex_bounded [IsFiniteMeasure device.volume] (B : ℝ) :
    IsClosed {W : device.SoluteField | W ∈ device.differences ∧
      ∀ᵐ x ∂device.volume, |W.fst x| ≤ B} ∧ Convex ℝ {W : device.SoluteField |
        W ∈ device.differences ∧ ∀ᵐ x ∂device.volume, |W.fst x| ≤ B} := by
  constructor
  · exact (isClosed_closure (s := {c : device.SoluteField | _})).inter
      ((isClosed_abs_le B).preimage (WithLp.continuous_fst 2 _ _))
  · rintro W ⟨W_mem, W_le⟩ W' ⟨W'_mem, W'_le⟩ a b a_nonneg b_nonneg one
    refine ⟨device.differences.add_mem (device.differences.smul_mem a W_mem)
      (device.differences.smul_mem b W'_mem), ?_⟩
    filter_upwards [W_le, W'_le, Lp.coeFn_add (a • W.fst) (b • W'.fst), Lp.coeFn_smul a W.fst,
      Lp.coeFn_smul b W'.fst] with x le le' sum first second
    refine (congrArg abs sum).trans_le ?_
    rw [Pi.add_apply, first, second, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg a_nonneg, abs_of_nonneg b_nonneg]
    calc a * |W.fst x| + b * |W'.fst x| ≤ a * B + b * B := by gcongr
      _ = B := by rw [← add_mul, one, one_mul]

/-- **What a field at the levels leaves of a signal**: it is zero in the ports, and it is driven by
what drives the signal less the rate of the levels. -/
private theorem integrates_rest {ι : Type*} [Fintype ι] {level : ℝ → ι → ℝ} {C : ℝ≥0}
    (lipschitz : ∀ i, LipschitzWith C fun t => level t i) {T : ℝ} {p E : ℝ → device.SoluteField}
    (law : IsWeakLaw device.value T (fun t => (p t).fst) fun t => device.push (E t))
    (χ : ι → device.SoluteField) {φ : device.SoluteField} (φ_mem : φ ∈ device.differences) :
    Integrates T (fun t => ⟪device.flat (p t - ∑ i, level t i • χ i), φ⟫) fun t =>
      ⟪E t - ∑ i, deriv (fun t => level t i) t • device.flat (χ i), φ⟫ := by
  have each (i : ι) : Integrates T (fun t => level t i * -⟪device.flat (χ i), φ⟫) fun t =>
      deriv (fun t => level t i) t * -⟪device.flat (χ i), φ⟫ := by
    have course (t : ℝ) : AbsolutelyContinuousOnInterval (fun t => level t i) 0 t :=
      (lipschitz i).lipschitzOnWith.absolutelyContinuousOnInterval
    have line : Integrates T (fun t => level t i) (deriv fun t => level t i) :=
      ⟨(course T).intervalIntegrable_deriv, fun t _ => by
        rw [(course t).integral_deriv_eq_sub, add_sub_cancel]⟩
    exact line.map (ContinuousLinearMap.mul ℝ ℝ |>.flip (-⟪device.flat (χ i), φ⟫))
  have signal := law.weak ⟨φ, φ_mem⟩
  have both := signal.add (.sum Finset.univ fun i _ => each i)
  have drive (t : ℝ) : device.push (E t) ⟨φ, φ_mem⟩ = ⟪E t, φ⟫ := rfl
  have value (t : ℝ) : ⟪(p t).fst, device.value ⟨φ, φ_mem⟩⟫ = ⟪device.flat (p t), φ⟫ :=
    (inner_flat _ _).symm
  simp only [drive, value] at both
  simpa only [map_sub, map_sum, map_smul, inner_sub_left, sum_inner, real_inner_smul_left,
    mul_neg, Finset.sum_neg_distrib, ← sub_eq_add_neg] using both

/-- **A smooth course comes as near as desired to a signal** in a tight device, and it
is no larger than some `B`, however near it is. The levels change at a bounded rate, and the
signal is bounded. Only finitely many ports have a level. -/
theorem IsTight.exists_isNear [IsFiniteMeasure device.volume] (tight : device.IsTight)
    (apart : device.reservoirs.AreApart)
    (allowed : ∀ level, (device.solutes level).Nonempty) {level : ℝ → σ → ℝ} {C : ℝ≥0}
    (lipschitz : ∀ i, LipschitzWith C fun t => level t i) {numbers : Finset σ}
    (unused : ∀ i ∉ numbers, ∀ t, level t i = 0) {T M : ℝ} (T_pos : 0 < T)
    {p E : ℝ → device.SoluteField} (p_square : MemLp p 2 (MeasureTheory.volume.restrict (Icc 0 T)))
    (E_square : MemLp E 2 (MeasureTheory.volume.restrict (Icc 0 T)))
    (p_mem : ∀ᵐ t, t ∈ Icc 0 T → p t ∈ device.solutes (level t))
    (p_le : ∀ t ∈ Icc 0 T, ∀ᵐ x ∂device.volume, |(p t).fst x| ≤ M)
    (E_level : ∀ᵐ t, t ∈ Icc 0 T → E t ∈ device.levelFields)
    (law : IsWeakLaw device.value T (fun t => (p t).fst) fun t => device.push (E t)) :
    ∃ B, ∀ ε > 0, ∃ N, ∃ course : device.SmoothCourse (Fin (N + 1) ⊕ numbers) (Fin N),
      course.IsNear level T B p E ε := by
  classical
  -- a field for each port
  have some (i : numbers) : ∃ χ, device.IsTestSolute (Pi.single i.1 1) χ := by
    obtain ⟨_, φ, test, -⟩ := closure_nonempty_iff.mp (allowed (Pi.single i.1 1))
    exact ⟨φ, test⟩
  choose χ χ_test using some
  choose X X_le using fun i => (χ_test i).compact.exists_bound_of_continuous
    (χ_test i).smooth.continuous
  have X_nonneg (i : numbers) : 0 ≤ X i := (norm_nonneg _).trans (X_le i 0)
  choose A A_le using fun i : numbers => isCompact_Icc.exists_bound_of_continuousOn (s := Icc 0 T)
    (lipschitz i.1).continuous.continuousOn
  let H : ℝ := ∑ i, A i * X i
  let B : ℝ := max 0 (M + H)
  have A_nonneg (i : numbers) : 0 ≤ A i := (norm_nonneg _).trans (A_le i 0 ⟨le_rfl, T_pos.le⟩)
  have H_nonneg : 0 ≤ H := Finset.sum_nonneg fun i _ => mul_nonneg (A_nonneg i) (X_nonneg i)
  have held_le (t : ℝ) (t_mem : t ∈ Icc 0 T) (x : ℝ³) : |∑ i : numbers, level t i * χ i x| ≤ H := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [abs_mul]
    exact mul_le_mul (A_le i t t_mem) (X_le i x) (abs_nonneg _) (A_nonneg i)
  let held (t : ℝ) : device.SoluteField := ∑ i : numbers, level t i • (χ_test i).pair
  let push (t : ℝ) : device.SoluteField :=
    ∑ i : numbers, deriv (fun t => level t i) t • device.flat (χ_test i).pair
  have held_continuous : Continuous held := continuous_finsetSum _ fun i _ =>
    (lipschitz i).continuous.smul continuous_const
  have at_level (t : ℝ) : ∑ i : numbers, level t i • (Pi.single i.1 1 : σ → ℝ) = level t := by
    funext j
    rw [Finset.sum_coe_sort numbers fun i => level t i • (Pi.single i 1 : σ → ℝ)]
    by_cases j_mem : j ∈ numbers <;>
      simp [Finset.sum_apply, Pi.single_apply, j_mem, unused]
  have held_mem (t : ℝ) : held t ∈ device.solutes (level t) := by
    have sums (F : Finset numbers) : ∑ i ∈ F, level t i • (χ_test i).pair ∈
        device.solutes (∑ i ∈ F, level t i • Pi.single i.1 1) := by
      induction F using Finset.induction_on with
      | empty =>
        rw [Finset.sum_empty, Finset.sum_empty]
        exact device.differences.zero_mem
      | insert i F i_notMem known =>
        rw [Finset.sum_insert i_notMem, Finset.sum_insert i_notMem]
        simpa using combine_mem (χ_test i).pair_mem known (level t i) 1
    exact at_level t ▸ sums Finset.univ
  have held_value (t : ℝ) : (held t).fst =ᵐ[device.volume] fun x =>
      ∑ i : numbers, level t i * χ i x := by
    have split : (held t).fst = ∑ i : numbers, level t i • (χ_test i).pair.fst := by
      have := map_sum device.fieldValue (fun i : numbers => level t i • (χ_test i).pair) Finset.univ
      simp only [map_smul] at this
      exact this
    have each : ∀ᵐ x ∂device.volume, ∀ i : numbers, (level t i • (χ_test i).pair.fst) x =
        level t i * χ i x := ae_all_iff.mpr fun i => by
      filter_upwards [Lp.coeFn_smul (level t i) (χ_test i).pair.fst, (χ_test i).memLp.coeFn_toLp]
        with x scaled same
      rw [scaled, Pi.smul_apply, smul_eq_mul]
      exact congrArg (level t i * ·) same
    rw [split]
    filter_upwards [each, Lp.coeFn_finsetSum Finset.univ fun i : numbers =>
      level t i • (χ_test i).pair.fst] with x each sum
    rw [sum, Finset.sum_apply]
    exact Finset.sum_congr rfl fun i _ => each i
  have push_square : MemLp push 2 (MeasureTheory.volume.restrict (Icc 0 T)) :=
    memLp_finsetSum _ fun i _ => .of_bound
      ((measurable_deriv _).aestronglyMeasurable.smul_const _)
        (C * ‖device.flat (χ_test i).pair‖) (.of_forall fun t => by
          rw [norm_smul]
          exact mul_le_mul_of_nonneg_right (norm_deriv_le_of_lipschitz (lipschitz i))
            (norm_nonneg _))
  -- what is left of the signal
  let w (t : ℝ) : device.SoluteField := p t - held t
  let r (t : ℝ) : device.SoluteField := E t - push t
  have w_square : MemLp w 2 (MeasureTheory.volume.restrict (Icc 0 T)) := by
    refine p_square.sub ?_
    obtain ⟨L, L_le⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc 0 T)
      held_continuous.continuousOn
    exact .of_bound held_continuous.aestronglyMeasurable L
      ((ae_restrict_mem measurableSet_Icc).mono L_le)
  have w_continuous : ContinuousOn (fun t => device.flat (w t)) (Icc 0 T) := by
    have inside : ContinuousOn (fun t => WithLp.toLp 2 ((p t).fst, (0 : Lp ℝ³ 2 device.volume)))
        (Icc 0 T) :=
      (WithLp.prod_continuous_toLp 2 _ _).comp_continuousOn
        (law.continuousOn.prodMk continuousOn_const)
    refine (inside.sub (device.flat.continuous.comp held_continuous).continuousOn).congr
      fun t _ => ?_
    exact map_sub device.flat (p t) (held t)
  have w_mem : ∀ᵐ t, t ∈ Icc 0 T → w t ∈ {W : device.SoluteField | W ∈ device.differences ∧
      ∀ᵐ x ∂device.volume, |W.fst x| ≤ B} := by
    filter_upwards [p_mem] with t inside t_mem
    refine ⟨?_, ?_⟩
    · have := sub_mem (inside t_mem) (held_mem t)
      rwa [sub_self] at this
    · filter_upwards [p_le t t_mem, held_value t, Lp.coeFn_sub (p t).fst (held t).fst]
        with x le same split
      refine (congrArg abs split).trans_le ?_
      rw [Pi.sub_apply, same]
      exact ((abs_sub _ _).trans (add_le_add le (held_le t t_mem x))).trans (le_max_right _ _)
  obtain ⟨closed, convex⟩ := isClosed_and_convex_bounded (device := device) B
  obtain ⟨K, K_nonneg, near_field⟩ := tight.exists_near apart
  refine ⟨K * B + H, fun ε ε_pos => ?_⟩
  let e : ℝ := min (ε / 2) (√(ε / (16 * T)))
  have e_pos : 0 < e := by positivity
  have e_sq : 16 * T * e ^ 2 ≤ ε := by
    have := pow_le_pow_left₀ e_pos.le (min_le_right (ε / 2) (√(ε / (16 * T)))) 2
    rw [Real.sq_sqrt (by positivity), le_div_iff₀ (by positivity)] at this
    linarith
  have r_level : ∀ᵐ t, t ∈ Icc 0 T → r t ∈ device.levelFields := by
    filter_upwards [E_level] with t E_mem t_mem
    exact device.levelFields.sub_mem (E_mem t_mem) (Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (flat_mem_levelFields _))
  obtain ⟨N, N_one, v, R, blocks, R_level⟩ := exists_isCutInto (P := device.flat) (κ := ε / 8)
    T_pos w_square
    (E_square.sub push_square) w_continuous
    (fun φ φ_mem => integrates_rest (fun i : numbers => lipschitz i) law
      (fun i => (χ_test i).pair) φ_mem) convex closed
      w_mem isClosed_levelFields r_level (by positivity)
  have N_pos : (0 : ℝ) < N := by exact_mod_cast N_one
  let h : ℝ := T / N
  have h_pos : 0 < h := by positivity
  have h_inv : h⁻¹ = N / T := inv_div _ _
  -- smooth fields near the states, and smooth fluxes near those of the blocks
  let e' : ℝ := min e (h * e / 2)
  have e'_pos : 0 < e' := by positivity
  have fields (k : ℕ) : ∃ (φ : ℝ³ → ℝ) (test : device.IsTestSolute 0 φ),
      k ≤ N → ‖test.pair - v k‖ ≤ e' ∧ ∀ x, |φ x| ≤ K * B := by
    have known {W : device.SoluteField} (W_mem : W ∈ device.differences) :=
      near_field (fun Q test => IsTestFlux.inner_eq_zero apart test W_mem)
        (solutes_subset_levelFields apart 0 W_mem) e'_pos
    by_cases k_le : k ≤ N
    · obtain ⟨φ, test, near, no_larger⟩ := known (blocks.mem k k_le).1
      exact ⟨φ, test, fun _ =>
        ⟨near.le, no_larger B (le_max_left _ _) (blocks.mem k k_le).2⟩⟩
    · obtain ⟨φ, test, -⟩ := known device.differences.zero_mem
      exact ⟨φ, test, fun le => absurd le k_le⟩
  choose φ φ_test φ_near using fields
  have fluxes (k : Fin N) : ∃ (Q : ℝ³ → ℝ³) (test : device.IsTestFlux Q),
      ‖test.pair - (R k - (N / T : ℝ) • (device.flat (v (k + 1)) - device.flat (v k)))‖ < e :=
    tight.exists_flux_near apart (device.levelFields.sub_mem (R_level k k.2)
      (Submodule.smul_mem _ _ (device.levelFields.sub_mem (flat_mem_levelFields _)
        (flat_mem_levelFields _)))) (blocks.law k k.2) e_pos
  choose Q Q_test Q_near using fluxes
  let course : device.SmoothCourse (Fin (N + 1) ⊕ numbers) (Fin N) :=
    { field := Sum.elim (fun k => φ k) χ
      stand := Sum.elim (fun _ => 0) fun i => Pi.single i.1 1
      weight := Sum.elim (fun k => hat h k) fun i t => level t i.1
      flux := Q
      share := fun k => (Ico (h * k) (h * (k + 1))).indicator 1
      test := by
        rintro (k | i)
        exacts [φ_test k, χ_test i]
      testFlux := Q_test
      lipschitz := by
        refine ⟨max |h⁻¹|.toNNReal C, ?_⟩
        rintro (k | i)
        exacts [(lipschitzWith_hat h k).weaken (le_max_left _ _),
          (lipschitz i).weaken (le_max_right _ _)]
      measurable := fun k => measurable_one.indicator measurableSet_Ico
      share_mem := fun k t => by
        by_cases t_mem : t ∈ Ico (h * k) (h * (k + 1)) <;> simp [t_mem] }
  have state_eq {k : ℕ} (k_lt : k < N) {t : ℝ} (t_mem : t ∈ Icc (h * k) (h * (k + 1))) :
      course.state t = ((1 - (t / h - k)) • (φ_test k).pair +
        (t / h - k) • (φ_test (k + 1)).pair) + held t := by
    refine (Fintype.sum_sum_type _).trans (congrArg (· + held t) ?_)
    exact sum_hat_smul h_pos k_lt t_mem fun j => (φ_test j).pair
  have rate_eq {k : ℕ} (k_lt : k < N) {t : ℝ} (t_mem : t ∈ Ioo (h * k) (h * (k + 1))) :
      course.rate t = h⁻¹ • (device.flat (φ_test (k + 1)).pair - device.flat (φ_test k).pair) +
        push t := by
    refine (Fintype.sum_sum_type _).trans (congrArg (· + push t) ?_)
    exact sum_deriv_hat_smul h_pos k_lt t_mem fun j => device.flat (φ_test j).pair
  have current_eq {k : ℕ} (k_lt : k < N) {t : ℝ} (t_mem : t ∈ Ioo (h * k) (h * (k + 1))) :
      course.current t = (Q_test ⟨k, k_lt⟩).pair := by
    refine (Finset.sum_eq_single (⟨k, k_lt⟩ : Fin N) (fun j _ other => ?_) (by simp)).trans ?_
    · have outside : t ∉ Ico (h * (j : ℕ)) (h * ((j : ℕ) + 1)) := by
        intro ⟨low, high⟩
        have one : (j : ℝ) < k + 1 := lt_of_mul_lt_mul_left (low.trans_lt t_mem.2) h_pos.le
        have two : (k : ℝ) < j + 1 := lt_of_mul_lt_mul_left (t_mem.1.trans high) h_pos.le
        have one' : (j : ℕ) < k + 1 := by exact_mod_cast one
        have two' : k < (j : ℕ) + 1 := by exact_mod_cast two
        exact other (Fin.ext (show (j : ℕ) = k by omega))
      simp [course, outside]
    · simp [course, Ioo_subset_Ico_self t_mem]
  -- within a block the part of the way is a share
  have part_mem {k : ℕ} {t : ℝ} (t_mem : t ∈ Icc (h * k) (h * (k + 1))) :
      t / h - k ∈ Icc (0 : ℝ) 1 :=
    ⟨sub_nonneg.mpr ((le_div_iff₀ h_pos).mpr (by linarith [t_mem.1])),
      sub_le_iff_le_add'.mpr ((div_le_iff₀ h_pos).mpr (by linarith [t_mem.2]))⟩
  have between {θ : ℝ} (θ_mem : θ ∈ Icc (0 : ℝ) 1) {a b c : ℝ} (a_le : a ≤ c) (b_le : b ≤ c) :
      (1 - θ) * a + θ * b ≤ c := by
    nlinarith [mul_nonneg (sub_nonneg.mpr θ_mem.2) (sub_nonneg.mpr a_le),
      mul_nonneg θ_mem.1 (sub_nonneg.mpr b_le)]
  have rest_eq {k : ℕ} (k_lt : k < N) {t : ℝ} (t_mem : t ∈ Icc (h * k) (h * (k + 1))) :
      course.state t - p t = ((1 - (t / h - k)) • ((φ_test k).pair - v k) +
        (t / h - k) • ((φ_test (k + 1)).pair - v (k + 1))) +
          ((1 - (t / h - k)) • (v k - w t) + (t / h - k) • (v (k + 1) - w t)) := by
    rw [state_eq k_lt t_mem]
    simp only [w]
    module
  have mixed {θ : ℝ} (θ_mem : θ ∈ Icc (0 : ℝ) 1) (a b : device.SoluteField) :
      ‖(1 - θ) • a + θ • b‖ ≤ (1 - θ) * ‖a‖ + θ * ‖b‖ := by
    refine (norm_add_le _ _).trans_eq ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr θ_mem.2),
      Real.norm_of_nonneg θ_mem.1]
  have smooth_part {k : ℕ} (k_lt : k < N) {t : ℝ} (t_mem : t ∈ Icc (h * k) (h * (k + 1))) :
      ‖(1 - (t / h - k)) • ((φ_test k).pair - v k) +
        (t / h - k) • ((φ_test (k + 1)).pair - v (k + 1))‖ ≤ e :=
    (mixed (part_mem t_mem) _ _).trans (between (part_mem t_mem)
      ((φ_near k k_lt.le).1.trans (min_le_left _ _))
        ((φ_near (k + 1) k_lt).1.trans (min_le_left _ _)))
  refine ⟨N, course, fun t _ => ?_, fun t t_mem x => ?_, fun t t_mem => ?_, ?_, ?_⟩
  · refine (Fintype.sum_sum_type _).trans ((congrArg (· + _) ?_).trans
      ((zero_add _).trans (at_level t)))
    exact Finset.sum_eq_zero fun k _ => smul_zero _
  · obtain ⟨k, k_lt, inside⟩ := exists_block T_pos N_one t_mem
    have split : course.value t x =
        ((1 - (t / h - k)) * φ k x + (t / h - k) * φ (k + 1) x) +
          ∑ i : numbers, level t i * χ i x := by
      refine (Fintype.sum_sum_type _).trans (congrArg (· + ∑ i : numbers,
        level t i * χ i x) ?_)
      exact sum_hat_smul h_pos k_lt inside fun j => φ j x
    rw [split]
    refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans ?_) (held_le t t_mem x))
    have θ_mem := part_mem inside
    rw [abs_mul, abs_mul, abs_of_nonneg θ_mem.1, abs_of_nonneg (sub_nonneg.mpr θ_mem.2)]
    exact between θ_mem ((φ_near k k_lt.le).2 x) ((φ_near (k + 1) k_lt).2 x)
  · obtain ⟨k, k_lt, inside⟩ := exists_block T_pos N_one t_mem
    rw [← norm_flat, rest_eq k_lt inside, map_add]
    have rough : ‖device.flat ((1 - (t / h - k)) • (v k - w t) +
        (t / h - k) • (v (k + 1) - w t))‖ ≤ ε / 8 := by
      rw [map_add, map_smul, map_smul, map_sub device.flat (v k) (w t),
        map_sub device.flat (v (k + 1)) (w t)]
      exact (mixed (part_mem inside) _ _).trans (between (part_mem inside)
        (blocks.close k k_lt t inside) (blocks.close_next k k_lt t inside))
    refine (norm_add_le _ _).trans ((add_le_add ((norm_flat_le _).trans (smooth_part k_lt inside))
      rough).trans ?_)
    have : e ≤ ε / 2 := min_le_left _ _
    linarith
  · have squares : IntegrableOn (fun t => ‖course.state t - p t‖ ^ 2) (Icc 0 T) := by
      obtain ⟨L, L_le⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc 0 T)
        course.continuous_state.continuousOn
      have bounded : MemLp course.state 2 (MeasureTheory.volume.restrict (Icc 0 T)) :=
        .of_bound course.continuous_state.aestronglyMeasurable L
          ((ae_restrict_mem measurableSet_Icc).mono L_le)
      exact (bounded.sub p_square).integrable_norm_pow two_ne_zero
    have apart (a : device.SoluteField) : IntegrableOn (fun t => ‖a - w t‖ ^ 2) (Icc 0 T) :=
      ((memLp_const a).sub w_square).integrable_norm_pow two_ne_zero
    rw [← sum_blocks T_pos N_one squares]
    have each (k : ℕ) (k_mem : k ∈ Finset.range N) :
        ∫ t in (T / N * k)..(T / N * (k + 1)), ‖course.state t - p t‖ ^ 2 ≤
          h * (2 * e ^ 2) + 2 * (∫ t in (T / N * k)..(T / N * (k + 1)), ‖v k - w t‖ ^ 2) +
            2 * ∫ t in (T / N * k)..(T / N * (k + 1)), ‖v (k + 1) - w t‖ ^ 2 := by
      have k_lt := Finset.mem_range.mp k_mem
      have one := (intervalIntegrable_block T_pos (apart (v k)) k_lt).const_mul 2
      have two := (intervalIntegrable_block T_pos (apart (v (k + 1))) k_lt).const_mul 2
      have three : IntervalIntegrable (fun _ => 2 * e ^ 2) MeasureTheory.volume (T / N * k)
          (T / N * (k + 1)) := intervalIntegrable_const
      refine (intervalIntegral.integral_mono_on (block_ordered T_pos N k)
        (intervalIntegrable_block T_pos squares k_lt) ((three.add one).add two)
          fun t t_mem => ?_).trans_eq ?_
      · rw [rest_eq k_lt t_mem]
        have θ_mem := part_mem t_mem
        have rough := (mixed θ_mem (v k - w t) (v (k + 1) - w t)).trans (between θ_mem
          (le_max_left ‖v k - w t‖ ‖v (k + 1) - w t‖) (le_max_right _ _))
        have total := (norm_add_le _ _).trans (add_le_add (smooth_part k_lt t_mem) rough)
        refine (pow_le_pow_left₀ (norm_nonneg _) total 2).trans ?_
        have larger : max ‖v k - w t‖ ‖v (k + 1) - w t‖ ^ 2 ≤
            ‖v k - w t‖ ^ 2 + ‖v (k + 1) - w t‖ ^ 2 := by
          rcases max_cases ‖v k - w t‖ ‖v (k + 1) - w t‖ with ⟨same, -⟩ | ⟨same, -⟩ <;> rw [same]
          · exact le_add_of_nonneg_right (sq_nonneg _)
          · exact le_add_of_nonneg_left (sq_nonneg _)
        nlinarith [sq_nonneg (e - max ‖v k - w t‖ ‖v (k + 1) - w t‖)]
      · rw [intervalIntegral.integral_add (three.add one) two,
          intervalIntegral.integral_add three one, intervalIntegral.integral_const,
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, smul_eq_mul]
        congr 3
        ring
    refine (Finset.sum_le_sum each).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul]
    have whole : N * (h * (2 * e ^ 2)) = 2 * T * e ^ 2 := by
      simp only [h]
      field_simp
    have := mul_nonneg T_pos.le (sq_nonneg e)
    rw [whole]
    simp only [← Finset.mul_sum]
    linarith [blocks.near, blocks.near_next]
  · have drive := course.memLp_drive T
    have squares : IntegrableOn (fun t => ‖course.rate t + course.current t - E t‖ ^ 2)
        (Icc 0 T) := (drive.sub E_square).integrable_norm_pow two_ne_zero
    have r_square : MemLp r 2 (MeasureTheory.volume.restrict (Icc 0 T)) :=
      E_square.sub push_square
    have apart (a : device.SoluteField) : IntegrableOn (fun t => ‖a - r t‖ ^ 2) (Icc 0 T) :=
      ((memLp_const a).sub r_square).integrable_norm_pow two_ne_zero
    rw [← sum_blocks T_pos N_one squares]
    have each (k : ℕ) (k_mem : k ∈ Finset.range N) :
        ∫ t in (T / N * k)..(T / N * (k + 1)), ‖course.rate t + course.current t - E t‖ ^ 2 ≤
          h * (8 * e ^ 2) + 2 * ∫ t in (T / N * k)..(T / N * (k + 1)), ‖R k - r t‖ ^ 2 := by
      have k_lt := Finset.mem_range.mp k_mem
      have one := (intervalIntegrable_block T_pos (apart (R k)) k_lt).const_mul 2
      have two : IntervalIntegrable (fun _ => 8 * e ^ 2) MeasureTheory.volume (T / N * k)
          (T / N * (k + 1)) := intervalIntegrable_const
      refine (intervalIntegral.integral_mono_on_of_le_Ioo (block_ordered T_pos N k)
        (intervalIntegrable_block T_pos squares k_lt) (two.add one)
          fun t t_mem => ?_).trans_eq ?_
      · have split : course.rate t + course.current t - E t =
            h⁻¹ • (device.flat ((φ_test (k + 1)).pair - v (k + 1)) -
              device.flat ((φ_test k).pair - v k)) + ((Q_test ⟨k, k_lt⟩).pair -
                (R k - (N / T : ℝ) • (device.flat (v (k + 1)) - device.flat (v k)))) +
                  (R k - r t) := by
          rw [rate_eq k_lt t_mem, current_eq k_lt t_mem, map_sub, map_sub, h_inv]
          simp only [r]
          module
        have moved : ‖h⁻¹ • (device.flat ((φ_test (k + 1)).pair - v (k + 1)) -
            device.flat ((φ_test k).pair - v k))‖ ≤ e := by
          rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_le_iff₀ h_pos]
          have last := (norm_flat_le _).trans ((φ_near (k + 1) k_lt).1.trans
            (min_le_right e (h * e / 2)))
          have first := (norm_flat_le _).trans ((φ_near k k_lt.le).1.trans
            (min_le_right e (h * e / 2)))
          exact (norm_sub_le _ _).trans (by linarith)
        have total : ‖course.rate t + course.current t - E t‖ ≤ 2 * e + ‖R k - r t‖ := by
          rw [split]
          refine (norm_add_le _ _).trans (add_le_add_left ((norm_add_le _ _).trans ?_) _)
          linarith [Q_near ⟨k, k_lt⟩]
        refine (pow_le_pow_left₀ (norm_nonneg _) total 2).trans ?_
        nlinarith [sq_nonneg (2 * e - ‖R k - r t‖)]
      · rw [intervalIntegral.integral_add two one, intervalIntegral.integral_const,
          intervalIntegral.integral_const_mul, smul_eq_mul]
        congr 2
        ring
    refine (Finset.sum_le_sum each).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have whole : N * (h * (8 * e ^ 2)) = 8 * T * e ^ 2 := by
      simp only [h]
      field_simp
    rw [whole]
    simp only [← Finset.mul_sum]
    have near : ∑ k ∈ Finset.range N, ∫ t in (T / N * k)..(T / N * (k + 1)), ‖R k - r t‖ ^ 2 ≤
        ε / 8 := blocks.near_drive
    linarith

end MicroSimulator.Device
