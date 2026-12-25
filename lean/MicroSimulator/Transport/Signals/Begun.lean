module

public import MicroSimulator.Transport.Signals.Bounded /- abs_le_of_isWeakLaw -/

/-!
# Signals in a bounded flow

In a bounded flow the rate at which a signal is carried is a bounded form, so weak laws have
solutions and there is a signal from every start, `exists_isCarried_simple`. The levels of the ports
move along a line, and some concentration stands at each end of it. Where two ports that touch hold
different levels there is none, and no signal either.

The flow takes finitely many values in time here. That is enough, because every flow of finite
energy is a limit of such flows.
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ContDiff Gradient RealInnerProductSpace

namespace MicroSimulator.Device

variable {σ : Type*} {device : Device σ} {D v T : ℝ} {g : ℝ → Lp ℝ 2 device.volume}

/-- A test field is bounded. -/
theorem IsTestSolute.exists_abs_le {level : σ → ℝ} {φ : ℝ³ → ℝ}
    (test : device.IsTestSolute level φ) : ∃ B, ∀ᵐ x ∂device.volume, |test.pair.fst x| ≤ B := by
  obtain ⟨B, le⟩ := test.compact.exists_bound_of_continuous test.smooth.continuous
  refine ⟨B, ?_⟩
  filter_upwards [test.memLp.coeFn_toLp] with x same
  exact (congrArg abs same).trans_le (le x)

/-- A bounded flow as a bounded field. -/
def swift (u : device.boundedFlows) : Lp ℝ³ ⊤ device.volume :=
  (memLp_top_of_bound (Lp.aestronglyMeasurable u.1) _ u.2.1.choose_spec).toLp

/-- It is the same field. -/
theorem coeFn_swift (u : device.boundedFlows) : swift u =ᵐ[device.volume] u.1 :=
  (memLp_top_of_bound (Lp.aestronglyMeasurable u.1) _ u.2.1.choose_spec).coeFn_toLp

variable (device) in
/-- A bounded flow as a flow of finite energy. -/
def toFlow : device.boundedFlows →L[ℝ] device.Flow :=
  device.boundedFlows.subtypeL.codRestrict _ fun u => Submodule.le_topologicalClosure _ u.2

/-- **Bounded flows are near all.** -/
theorem denseRange_toFlow : DenseRange device.toFlow := by
  intro u
  rw [Topology.IsInducing.subtypeVal.closure_eq_preimage_closure_image]
  refine closure_mono ?_ u.2
  exact fun w w_mem => ⟨device.toFlow ⟨w, w_mem⟩, ⟨_, rfl⟩, rfl⟩

/-- **What a bounded flow does to a signal** is a bounded map of the signal. -/
def sweep (u : device.boundedFlows) : Lp ℝ 2 device.volume →L[ℝ] device.SoluteField :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).symm.toContinuousLinearMap.comp
    ((device.carry (memLp_fst_current u.1).toLp).prod (device.carry (swift u)))

/-- It is what the flow does. -/
theorem isMoved_sweep (u : device.boundedFlows) (c : Lp ℝ 2 device.volume) :
    IsMoved c (device.toFlow u) (sweep u c) where
  fst := by
    filter_upwards [device.coeFn_carry (memLp_fst_current u.1).toLp c,
      (memLp_fst_current u.1).coeFn_toLp] with x product same
    exact product.trans (congrArg (c x • ·) same)
  snd := by
    filter_upwards [device.coeFn_carry (swift u) c, coeFn_swift u] with x product same
    exact product.trans (congrArg (c x • ·) same)

/-- **A bounded flow does not add to the energy** of a signal that is zero in the ports, if no
reservoir runs dry. -/
theorem inner_sweep_le {u : device.boundedFlows} (supplies : device.Supplies u.1)
    (w : device.differences) : ⟪sweep u w.1.fst, w.1⟫ ≤ 0 := by
  have continuous : Continuous fun w : device.differences => ⟪sweep u w.1.fst, w.1⟫ :=
    ((sweep u).continuous.comp ((WithLp.continuous_fst 2 _ _).comp continuous_subtype_val)).inner
      continuous_subtype_val
  refine differences_induction (P := fun w => ⟪sweep u w.1.fst, w.1⟫ ≤ 0)
    (isClosed_le continuous continuous_const) (fun φ test => ?_) w
  obtain ⟨B, le⟩ := test.exists_abs_le
  exact (isMoved_sweep u _).inner_self_le (w := ⟨test.pair, test.pair_mem⟩) supplies le

/-- **How fast a signal falls** in a bounded flow, tested with a difference. -/
def fall (D v : ℝ) (u : device.boundedFlows) :
    device.SoluteField →L[ℝ] device.differences →L[ℝ] ℝ :=
  device.spread D v - device.push.comp ((sweep u).comp device.fieldValue)

/-- **The form of a signal** in a bounded flow controls its gradient, as diffusion does alone. -/
theorem exists_isWeakForm_fall (D_pos : 0 < D) (v_nonneg : 0 ≤ v)
    (u : SimpleFunc ℝ device.boundedFlows) (supplies : ∀ t, device.Supplies (u t).1) (T : ℝ) :
    ∃ M, IsWeakForm device.value T
      (fun t => (fall D v (u t)).comp device.differences.subtypeL) M D D := by
  let form := u.map fun u => (fall D v u).comp device.differences.subtypeL
  obtain ⟨M, le⟩ := form.exists_forall_norm_le
  refine ⟨M, form.aestronglyMeasurable, le, D_pos, D_pos.le, fun t w => ?_⟩
  refine ((isWeakForm_spread (device := device) D_pos v_nonneg T).coercive t w).trans
    (add_le_add_left ?_ _)
  change device.spread D v w.1 w ≤ device.spread D v w.1 w - ⟪sweep (u t) w.1.fst, w.1⟫
  linarith [inner_sweep_le (supplies t) w]

/-- What finitely many maps make of a square-integrable course is square-integrable. -/
theorem memLp_simple_apply {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (L : SimpleFunc ℝ (X →L[ℝ] Y)) {q : ℝ → X}
    (square : MemLp q 2 (MeasureTheory.volume.restrict (Icc 0 T))) :
    MemLp (fun t => L t (q t)) 2 (MeasureTheory.volume.restrict (Icc 0 T)) := by
  obtain ⟨M, le⟩ := L.exists_forall_norm_le
  exact square.of_le_mul (isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable
    (L.aestronglyMeasurable.prodMk square.aestronglyMeasurable))
      (.of_forall fun t => (L t).le_of_opNorm_le (le t) (q t))

/-- A signal is a field `h` that stands at its levels and a rest `w` that is zero in the ports. The
rate of the rest, with what the field gains at the rate `x`, is that of the signal. -/
private theorem rate_split {X Y : Type*} [AddCommGroup X] [Module ℝ X] [TopologicalSpace X]
    [AddCommGroup Y] [Module ℝ Y] [TopologicalSpace Y] [IsTopologicalAddGroup Y] (S C : X →L[ℝ] Y)
    {h w q : X} (same : w + h = q) (a x : Y) :
    a - (S - C) h - x - (S - C) w + x = a - S q + C q := by
  rw [← same, map_add, map_add, sub_apply, sub_apply]
  abel

variable [IsFiniteMeasure device.volume]

/-- **There is a signal in a bounded flow** from every bounded start. It stays within what the start
and the levels are within, but for what is made of it. -/
theorem exists_isCarried_simple {level slope : σ → ℝ} (T_pos : 0 < T)
    (bounded : Bornology.IsBounded device.Ω) (D_pos : 0 < D) (v_nonneg : 0 ≤ v)
    (u : SimpleFunc ℝ device.boundedFlows) (supplies : ∀ t, device.Supplies (u t).1)
    (allowed : (device.solutes level).Nonempty)
    (allowed' : (device.solutes slope).Nonempty)
    (g_square : MemLp g 2 (MeasureTheory.volume.restrict (Icc 0 T))) {x : Lp ℝ 2 device.volume}
    {N G : ℝ} (N_nonneg : 0 ≤ N) (G_nonneg : 0 ≤ G)
    (level_le : ∀ t ∈ Ioo 0 T, ∀ i, |level i + t * slope i| ≤ N)
    (start_le : ∀ᵐ y ∂device.volume, |x y| ≤ N)
    (g_le : ∀ᵐ t, t ∈ Icc 0 T → ∀ᵐ y ∂device.volume, |g t y| ≤ G) :
    ∃ p, device.IsCarried (fun t => level + t • slope) D v (fun t => device.toFlow (u t)) T p g ∧
      (p 0).fst = x ∧ ∀ t ∈ Icc 0 T, ∀ᵐ y ∂device.volume, |(p t).fst y| ≤ N + G * T := by
  obtain ⟨ψ, ψ_mem⟩ := allowed
  obtain ⟨χ, χ_mem⟩ := allowed'
  -- a field that stands at the levels
  let held (t : ℝ) : device.SoluteField := ψ + t • χ
  have held_square : MemLp held 2 (MeasureTheory.volume.restrict (Icc 0 T)) :=
    memLp_course_of_continuous (by fun_prop) T
  have falls {q : ℝ → device.SoluteField}
      (q_square : MemLp q 2 (MeasureTheory.volume.restrict (Icc 0 T))) :
      MemLp (fun t => fall D v (u t) (q t)) 2 (MeasureTheory.volume.restrict (Icc 0 T)) :=
    memLp_simple_apply (u.map (fall D v)) q_square
  obtain ⟨M, form⟩ := exists_isWeakForm_fall (device := device) D_pos v_nonneg u supplies T
  obtain ⟨c, w, law, w_square, same, start⟩ := form.exists_isWeakLaw T_pos
    (denseRange_value (supplies 0).apart)
    (((device.gift.comp_memLp' g_square).sub (falls held_square)).sub
      (memLp_const (device.gift χ.fst))) (x - ψ.fst)
  let p (t : ℝ) : device.SoluteField :=
    WithLp.toLp 2 (c t + (ψ.fst + t • χ.fst), (w t).1.snd + (ψ.snd + t • χ.snd))
  have p_eq : ∀ᵐ t, t ∈ Icc 0 T → (w t).1 + held t = p t := by
    filter_upwards [same] with t t_same t_mem
    refine (WithLp.equiv 2 _).injective (Prod.ext ?_ rfl)
    exact congrArg (· + (ψ.fst + t • χ.fst)) (t_same t_mem)
  have p_square : MemLp p 2 (MeasureTheory.volume.restrict (Icc 0 T)) :=
    ((device.differences.subtypeL.comp_memLp' w_square).add held_square).ae_eq
      ((ae_restrict_iff' measurableSet_Icc).mpr p_eq)
  have start_eq : (p 0).fst = x := by
    change c 0 + (ψ.fst + (0 : ℝ) • χ.fst) = x
    rw [start, zero_smul, add_zero, sub_add_cancel]
  -- its flux
  let F (t : ℝ) : device.SoluteField := sweep (u t) (p t).fst
  have flux : IsFlux T (fun t => device.toFlow (u t)) p F :=
    ⟨memLp_simple_apply (u.map sweep) (device.fieldValue.comp_memLp' p_square),
      .of_forall fun t _ => isMoved_sweep (u t) _⟩
  have p_law : IsWeakLaw device.value T (fun t => (p t).fst) (device.rate D v p g F) := by
    refine law.add_line T_pos.le ψ.fst χ.fst ?_
    filter_upwards [p_eq] with t t_eq t_mem
    exact rate_split (device.spread D v)
      (device.push.comp ((sweep (u t)).comp device.fieldValue)) (t_eq t_mem)
        (device.gift (g t)) (device.gift χ.fst)
  have p_mem : ∀ᵐ t, t ∈ Icc 0 T → p t ∈ device.solutes (level + t • slope) := by
    filter_upwards [p_eq] with t t_eq t_mem
    rw [← t_eq t_mem]
    have := combine_mem (combine_mem ψ_mem χ_mem 1 t) (w t).2 1 1
    simpa [held, add_comm] using this
  have u_square : MemLp (fun t => device.toFlow (u t)) 2
      (MeasureTheory.volume.restrict (Icc 0 T)) :=
    (u.map device.toFlow).memLp_of_isFiniteMeasure 2 _
  have within (t : ℝ) (t_mem : t ∈ Icc 0 T) : ∀ᵐ y ∂device.volume, |(p t).fst y| ≤ N + G * T := by
    have m_law : Integrates T (fun t => N + G * t) fun _ => G :=
      ⟨intervalIntegrable_const, fun t _ => by simp [mul_comm]⟩
    have inner : ∀ᵐ t : ℝ, t ≠ 0 ∧ t ≠ T :=
      (Measure.ae_ne MeasureTheory.volume 0).and (Measure.ae_ne MeasureTheory.volume T)
    refine (abs_le_of_isWeakLaw bounded D_pos.le v_nonneg p_law flux (fun t _ => supplies t)
      p_square u_square g_square p_mem m_law (memLp_const G) (fun t t_mem => add_nonneg N_nonneg
        (mul_nonneg G_nonneg t_mem.1)) ?_ ?_ g_le t_mem).mono fun y le => le.trans ?_
    · filter_upwards [inner] with s s_ne s_mem i
      exact (level_le s ⟨s_mem.1.lt_of_ne' s_ne.1, s_mem.2.lt_of_ne s_ne.2⟩ i).trans
        (le_add_of_nonneg_right (mul_nonneg G_nonneg s_mem.1))
    · rw [start_eq, mul_zero, add_zero]
      exact start_le
    · exact add_le_add_right (mul_le_mul_of_nonneg_left t_mem.2 G_nonneg) _
  exact ⟨p, isCarried_of_isWeakLaw T_pos.le p_law flux ⟨_, within⟩ p_square p_mem
    fun t _ => supplies t, start_eq, within⟩

end MicroSimulator.Device
