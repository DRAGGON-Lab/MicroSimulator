module

public import Mathlib.Analysis.InnerProductSpace.ProdL2 /- pairs of fields -/
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm /- bounded fields -/
public import MicroSimulator.Transport.Signals.Solutes /- differences, value -/
public import MicroSimulator.Transport.Evolution.WeakExistence /- IsWeakForm -/

/-!
# Signals that a flow carries

A signal in a flow `u` diffuses, is carried, and may be lost at a steady rate. Tested with a smooth
field `φ` that is zero in the ports, it changes at the rate

  `∫ (c u - D ∇c) · ∇φ - v ∫ c φ + ∫ g φ`,

where `g` is what is made of it. `Device.IsCarried` is this equation, for a signal that is
continuous in time, has a gradient, and stands at its levels in the ports. Nothing is asked of the
flow but that its speed is bounded, and nothing of the shape of the device but that its volume is
finite.

Diffusion controls the gradient of the signal, and a bounded flow leaves half of that control,
`Device.isWeakForm_fall`. So the theory of weak laws applies. From every start there is a signal,
`Device.exists_isCarried_line`, where some concentration stands at the levels of the ports. Where
two ports that touch hold different levels there is none, and no signal either.
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ContDiff Gradient RealInnerProductSpace

namespace MicroSimulator

variable {σ : Type*} {device : Device σ}

/-- The inner product as a continuous bilinear map. -/
def pairing (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    E →L[ℝ] E →L[ℝ] ℝ :=
  (isBoundedBilinearMap_inner (𝕜 := ℝ) (E := E)).toContinuousLinearMap

/-- A bilinear map with its arguments exchanged varies continuously with the map. -/
theorem continuous_flip {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G] :
    Continuous fun f : E →L[ℝ] F →L[ℝ] G => f.flip :=
  (ContinuousLinearMap.flipₗᵢ ℝ E F G).continuous

namespace Device

/-- **Bounded velocity fields** in a device. -/
abbrev Flow (device : Device σ) := Lp ℝ³ ⊤ device.volume

/-- What a flow carries of a field, `c u`. -/
def carry (device : Device σ) :
    device.Flow →L[ℝ] Lp ℝ 2 device.volume →L[ℝ] Lp ℝ³ 2 device.volume :=
  (ContinuousLinearMap.lsmul ℝ ℝ).flip.holderL device.volume ⊤ 2 2

/-- At almost every place it is the product. -/
theorem coeFn_carry (u : device.Flow) (f : Lp ℝ 2 device.volume) :
    device.carry u f =ᵐ[device.volume] fun x => f x • u x :=
  ContinuousLinearMap.coeFn_holder _ u f

/-- The speed of a flow is at most its norm. -/
theorem ae_norm_le (u : device.Flow) : ∀ᵐ x ∂device.volume, ‖u x‖ ≤ ‖u‖ := by
  have := ae_le_lpNorm_exponent_top (Lp.memLp u)
  rwa [← toReal_eLpNorm, ← Lp.norm_def] at this

/-- A flow carries no more than its speed allows. -/
theorem norm_carry_le (u : device.Flow) (f : Lp ℝ 2 device.volume) :
    ‖device.carry u f‖ ≤ ‖u‖ * ‖f‖ := by
  refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
  filter_upwards [device.coeFn_carry u f, ae_norm_le u] with x eq le
  rw [eq, norm_smul, mul_comm]
  exact mul_le_mul_of_nonneg_right le (norm_nonneg _)

/-- The value of a field, without its gradient. -/
def fieldValue (device : Device σ) : device.SoluteField →L[ℝ] Lp ℝ 2 device.volume :=
  WithLp.fstL 2 ℝ (Lp ℝ 2 device.volume) (Lp ℝ³ 2 device.volume)

/-- The gradient of a field. -/
def fieldSlope (device : Device σ) : device.SoluteField →L[ℝ] Lp ℝ³ 2 device.volume :=
  WithLp.sndL 2 ℝ (Lp ℝ 2 device.volume) (Lp ℝ³ 2 device.volume)

/-- **How fast a signal falls** by diffusion at `D`, a loss at the rate `v`, and the flow `u`,
tested with a difference `φ`: `D ∫ ∇c · ∇φ + v ∫ c φ - ∫ c u · ∇φ`. -/
def fall (device : Device σ) (D v : ℝ) (u : device.Flow) :
    device.SoluteField →L[ℝ] device.differences →L[ℝ] ℝ :=
  (D • (pairing _).bilinearComp device.fieldSlope device.fieldSlope +
    v • (pairing _).bilinearComp device.fieldValue device.fieldValue -
    (pairing _).bilinearComp ((device.carry u).comp device.fieldValue)
      device.fieldSlope).bilinearComp (.id ℝ _) device.differences.subtypeL

/-- It is what the three do. -/
theorem fall_apply (D v : ℝ) (u : device.Flow) (c : device.SoluteField) (φ : device.differences) :
    device.fall D v u c φ = D * ⟪c.snd, φ.1.snd⟫ + v * ⟪c.fst, φ.1.fst⟫ -
      ⟪device.carry u c.fst, φ.1.snd⟫ := rfl

/-- It varies continuously with the flow. -/
theorem continuous_fall (D v : ℝ) : Continuous (device.fall D v) := by
  have carried : Continuous fun u : device.Flow => (device.carry u).comp device.fieldValue :=
    device.carry.continuous.clm_comp continuous_const
  have inner : Continuous fun u : device.Flow => (pairing _).bilinearComp
      ((device.carry u).comp device.fieldValue) device.fieldSlope :=
    continuous_flip.comp ((continuous_flip.comp (continuous_const.clm_comp carried)).clm_comp
      continuous_const)
  exact continuous_flip.comp ((continuous_flip.comp ((continuous_const.sub inner).clm_comp
    continuous_const)).clm_comp continuous_const)

/-- **A signal falls no faster than in proportion to itself**, by an amount that the speed of the
flow bounds. -/
theorem norm_fall_le {D v : ℝ} (D_nonneg : 0 ≤ D) (v_nonneg : 0 ≤ v) (u : device.Flow) :
    ‖device.fall D v u‖ ≤ D + v + ‖u‖ := by
  refine ContinuousLinearMap.opNorm_le_bound₂ _ (by positivity) fun c φ => ?_
  have parts (c : device.SoluteField) : ‖c.fst‖ ≤ ‖c‖ ∧ ‖c.snd‖ ≤ ‖c‖ := by
    have := WithLp.prod_norm_sq_eq_of_L2 c
    exact ⟨abs_le_of_sq_le_sq' (by nlinarith [sq_nonneg ‖c.snd‖]) (norm_nonneg _) |>.2,
      abs_le_of_sq_le_sq' (by nlinarith [sq_nonneg ‖c.fst‖]) (norm_nonneg _) |>.2⟩
  have one := (abs_real_inner_le_norm c.snd φ.1.snd).trans
    (mul_le_mul (parts c).2 (parts φ.1).2 (norm_nonneg _) (norm_nonneg _))
  have two := (abs_real_inner_le_norm c.fst φ.1.fst).trans
    (mul_le_mul (parts c).1 (parts φ.1).1 (norm_nonneg _) (norm_nonneg _))
  have three := (abs_real_inner_le_norm (device.carry u c.fst) φ.1.snd).trans
    (mul_le_mul ((norm_carry_le _ _).trans
      (mul_le_mul_of_nonneg_left (parts c).1 (norm_nonneg u))) (parts φ.1).2 (norm_nonneg _)
        (by positivity))
  rw [fall_apply, Real.norm_eq_abs]
  change _ ≤ (D + v + ‖u‖) * ‖c‖ * ‖φ.1‖
  rw [abs_le] at one two three ⊢
  constructor <;> nlinarith [mul_le_mul_of_nonneg_left one.1 D_nonneg,
    mul_le_mul_of_nonneg_left one.2 D_nonneg, mul_le_mul_of_nonneg_left two.1 v_nonneg,
    mul_le_mul_of_nonneg_left two.2 v_nonneg]

/-- **The form of a signal** controls its gradient, in any bounded flow. -/
theorem isWeakForm_fall {D v U T : ℝ} (D_pos : 0 < D) (v_nonneg : 0 ≤ v) {u : ℝ → device.Flow}
    (measurable : AEStronglyMeasurable u (MeasureTheory.volume.restrict (Icc 0 T)))
    (u_le : ∀ t, ‖u t‖ ≤ U) :
    IsWeakForm device.value T (fun t => (device.fall D v (u t)).comp device.differences.subtypeL)
      (D + v + U) (D / 2) (U ^ 2 / (2 * D) + D / 2) := by
  have U_nonneg : 0 ≤ U := (norm_nonneg _).trans (u_le 0)
  have continuous : Continuous fun u : device.Flow =>
      (device.fall D v u).comp device.differences.subtypeL :=
    (continuous_fall D v).clm_comp continuous_const
  refine ⟨continuous.comp_aestronglyMeasurable measurable, fun t => ?_, by positivity,
    by positivity, fun t w => ?_⟩
  · refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    refine (mul_le_of_le_one_right (norm_nonneg _) (Submodule.norm_subtypeL_le _)).trans ?_
    exact (norm_fall_le D_pos.le v_nonneg _).trans (by linarith [u_le t])
  · have parts := WithLp.prod_norm_sq_eq_of_L2 w.1
    change D / 2 * ‖w.1‖ ^ 2 ≤ D * ⟪w.1.snd, w.1.snd⟫ + v * ⟪w.1.fst, w.1.fst⟫ -
      ⟪device.carry (u t) w.1.fst, w.1.snd⟫ + (U ^ 2 / (2 * D) + D / 2) * ‖w.1.fst‖ ^ 2
    rw [parts, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
    have carried : ⟪device.carry (u t) w.1.fst, w.1.snd⟫ ≤ U * ‖w.1.fst‖ * ‖w.1.snd‖ :=
      (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right ((norm_carry_le _ _).trans
        (mul_le_mul_of_nonneg_right (u_le t) (norm_nonneg _))) (norm_nonneg _))
    have square : 0 ≤ U ^ 2 / (2 * D) * ‖w.1.fst‖ ^ 2 + D / 2 * ‖w.1.snd‖ ^ 2 -
        U * ‖w.1.fst‖ * ‖w.1.snd‖ := by
      have same : U ^ 2 / (2 * D) * ‖w.1.fst‖ ^ 2 + D / 2 * ‖w.1.snd‖ ^ 2 -
          U * ‖w.1.fst‖ * ‖w.1.snd‖ = (U * ‖w.1.fst‖ - D * ‖w.1.snd‖) ^ 2 / (2 * D) := by
        field_simp
        ring
      rw [same]
      positivity
    linarith [mul_nonneg v_nonneg (sq_nonneg ‖w.1.fst‖)]

end Device

/-! ### The weak equation -/

/-- **The weak equation of a signal** `p`, given with its gradient, that diffuses at `D`, is lost at
the rate `v`, is carried by the flow `u`, and is made at the rate `g`, over the times from zero to
`T`. -/
structure Device.IsCarried (device : Device σ) (level : ℝ → σ → ℝ) (D v : ℝ)
    (u : ℝ → device.Flow) (T : ℝ) (p : ℝ → device.SoluteField) (g : ℝ → Lp ℝ 2 device.volume) :
    Prop where
  /-- the signal is continuous in time -/
  continuousOn : ContinuousOn (fun t => (p t).fst) (Icc 0 T)
  /-- the signal and its gradient are square-integrable in time -/
  square_integrable : MemLp p 2 (MeasureTheory.volume.restrict (Icc 0 T))
  /-- the signal stands at its levels in the ports -/
  mem : ∀ᵐ t, t ∈ Icc 0 T → p t ∈ device.solutes (level t)
  /-- the equation, for each test field -/
  weak : ∀ φ, device.IsTestSolute 0 φ → Integrates T (fun t => ∫ x in device.Ω, (p t).fst x * φ x)
    fun t => (∫ x in device.Ω, ⟪(p t).fst x • u t x - D • (p t).snd x, ∇ φ x⟫) -
      v * (∫ x in device.Ω, (p t).fst x * φ x) + ∫ x in device.Ω, g t x * φ x

namespace Device

/-- What is made of a signal, tested with a difference. -/
def gift (device : Device σ) : Lp ℝ 2 device.volume →L[ℝ] device.differences →L[ℝ] ℝ :=
  (pairing _).bilinearComp (.id ℝ _) device.value

/-- The rate of a signal, tested with a difference. -/
def rate (device : Device σ) (D v : ℝ) (u : ℝ → device.Flow) (p : ℝ → device.SoluteField)
    (g : ℝ → Lp ℝ 2 device.volume) (t : ℝ) : device.differences →L[ℝ] ℝ :=
  device.gift (g t) - device.fall D v (u t) (p t)

variable {level : ℝ → σ → ℝ} {D v U T : ℝ} {u : ℝ → device.Flow} {p : ℝ → device.SoluteField}
  {g : ℝ → Lp ℝ 2 device.volume}

/-- The rate is square-integrable in time. -/
theorem memLp_rate (D_nonneg : 0 ≤ D) (v_nonneg : 0 ≤ v)
    (measurable : AEStronglyMeasurable u (MeasureTheory.volume.restrict (Icc 0 T)))
    (u_le : ∀ t, ‖u t‖ ≤ U) (p_square : MemLp p 2 (MeasureTheory.volume.restrict (Icc 0 T)))
    (g_square : MemLp g 2 (MeasureTheory.volume.restrict (Icc 0 T))) :
    MemLp (device.rate D v u p g) 2 (MeasureTheory.volume.restrict (Icc 0 T)) := by
  have fall_measurable : AEStronglyMeasurable (fun t => device.fall D v (u t))
      (MeasureTheory.volume.restrict (Icc 0 T)) :=
    (continuous_fall D v).comp_aestronglyMeasurable measurable
  have apply : Continuous fun q : (device.SoluteField →L[ℝ] device.differences →L[ℝ] ℝ) ×
      device.SoluteField => q.1 q.2 := continuous_fst.clm_apply continuous_snd
  have falls : MemLp (fun t => device.fall D v (u t) (p t)) 2
      (MeasureTheory.volume.restrict (Icc 0 T)) := by
    refine p_square.of_le_mul (c := D + v + U)
      (apply.comp_aestronglyMeasurable (fall_measurable.prodMk p_square.aestronglyMeasurable))
      (.of_forall fun t => ?_)
    exact (device.fall D v (u t)).le_of_opNorm_le
      ((norm_fall_le D_nonneg v_nonneg _).trans (by linarith [u_le t])) (p t)
  exact (device.gift.comp_memLp' g_square).sub falls

/-- The inner product with a test field is an integral. -/
theorem IsTestSolute.inner_pair {φ : ℝ³ → ℝ} {level : σ → ℝ} (test : device.IsTestSolute level φ)
    (f : Lp ℝ 2 device.volume) : ⟪f, test.pair.fst⟫ = ∫ x in device.Ω, f x * φ x := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [test.memLp.coeFn_toLp] with x same
  exact (mul_comm _ _).trans (congrArg (f x * ·) same)

/-- Tested with a smooth field, the rate is that of the equation. -/
theorem rate_pair {φ : ℝ³ → ℝ} (test : device.IsTestSolute 0 φ) (t : ℝ) :
    device.rate D v u p g t ⟨test.pair, test.pair_mem⟩ =
      (∫ x in device.Ω, ⟪(p t).fst x • u t x - D • (p t).snd x, ∇ φ x⟫) -
        v * (∫ x in device.Ω, (p t).fst x * φ x) + ∫ x in device.Ω, g t x * φ x := by
  have moved : ⟪device.carry (u t) (p t).fst - D • (p t).snd, test.pair.snd⟫ =
      ∫ x in device.Ω, ⟪(p t).fst x • u t x - D • (p t).snd x, ∇ φ x⟫ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [test.memLp_gradient.coeFn_toLp, device.coeFn_carry (u t) (p t).fst,
      Lp.coeFn_sub (device.carry (u t) (p t).fst) (D • (p t).snd),
      Lp.coeFn_smul D (p t).snd] with x same carried difference scaled
    rw [difference, Pi.sub_apply, carried, scaled, Pi.smul_apply]
    exact congrArg (fun w : ℝ³ => ⟪(p t).fst x • u t x - D • (p t).snd x, w⟫) same
  rw [← moved, ← test.inner_pair, ← test.inner_pair, inner_sub_left, real_inner_smul_left]
  change ⟪g t, test.pair.fst⟫ - (D * ⟪(p t).snd, test.pair.snd⟫ + v * ⟪(p t).fst, test.pair.fst⟫ -
    ⟪device.carry (u t) (p t).fst, test.pair.snd⟫) = _
  ring

/-- **The smooth test fields are dense** among the differences. -/
theorem dense_pairs : Dense {w : device.differences |
    ∃ (φ : ℝ³ → ℝ) (test : device.IsTestSolute 0 φ), w = ⟨test.pair, test.pair_mem⟩} := by
  intro w
  rw [Topology.IsInducing.subtypeVal.closure_eq_preimage_closure_image]
  refine closure_mono ?_ w.2
  rintro c ⟨φ, test, value, slope⟩
  refine ⟨⟨test.pair, test.pair_mem⟩, ⟨φ, test, rfl⟩, ?_⟩
  refine (WithLp.equiv 2 _).injective (Prod.ext ?_ ?_)
  · exact Lp.ext (test.memLp.coeFn_toLp.trans value.symm)
  · exact Lp.ext (test.memLp_gradient.coeFn_toLp.trans slope.symm)

/-- **The weak equation is a weak law**, tested with every difference. -/
theorem IsCarried.isWeakLaw (signal : device.IsCarried level D v u T p g) (T_nonneg : 0 ≤ T)
    (D_nonneg : 0 ≤ D) (v_nonneg : 0 ≤ v)
    (measurable : AEStronglyMeasurable u (MeasureTheory.volume.restrict (Icc 0 T)))
    (u_le : ∀ t, ‖u t‖ ≤ U) (g_square : MemLp g 2 (MeasureTheory.volume.restrict (Icc 0 T))) :
    IsWeakLaw device.value T (fun t => (p t).fst) (device.rate D v u p g) := by
  refine .of_dense T_nonneg signal.continuousOn
    (memLp_rate D_nonneg v_nonneg measurable u_le signal.square_integrable g_square) dense_pairs ?_
  rintro _ ⟨φ, test, rfl⟩
  have := signal.weak φ test
  simp only [← rate_pair test] at this
  simp only [← test.inner_pair] at this
  exact this

/-- **A weak law of signals is the weak equation.** -/
theorem isCarried_of_isWeakLaw
    (law : IsWeakLaw device.value T (fun t => (p t).fst) (device.rate D v u p g))
    (square : MemLp p 2 (MeasureTheory.volume.restrict (Icc 0 T)))
    (mem : ∀ᵐ t, t ∈ Icc 0 T → p t ∈ device.solutes (level t)) :
    device.IsCarried level D v u T p g where
  continuousOn := law.continuousOn
  square_integrable := square
  mem := mem
  weak φ test := by
    simp only [← rate_pair test]
    simp only [← test.inner_pair]
    exact law.weak ⟨test.pair, test.pair_mem⟩

/-- **Signals exist**, from every start, where the levels of the ports move along a line and some
concentration stands at each end of it. -/
theorem exists_isCarried_line {level slope : σ → ℝ} (T_pos : 0 < T) (D_pos : 0 < D)
    (v_nonneg : 0 ≤ v)
    (measurable : AEStronglyMeasurable u (MeasureTheory.volume.restrict (Icc 0 T)))
    (u_le : ∀ t, ‖u t‖ ≤ U) (allowed : (device.solutes level).Nonempty)
    (allowed' : (device.solutes slope).Nonempty)
    (g_square : MemLp g 2 (MeasureTheory.volume.restrict (Icc 0 T)))
    (x : Lp ℝ 2 device.volume) :
    ∃ p, device.IsCarried (fun t => level + t • slope) D v u T p g ∧ (p 0).fst = x := by
  obtain ⟨ψ, ψ_mem⟩ := allowed
  obtain ⟨χ, χ_mem⟩ := allowed'
  -- a field that stands at the levels
  let held (t : ℝ) : device.SoluteField := ψ + t • χ
  have held_square : MemLp held 2 (MeasureTheory.volume.restrict (Icc 0 T)) :=
    memLp_course_of_continuous (by fun_prop) T
  have f_square := (memLp_rate D_pos.le v_nonneg measurable u_le held_square g_square).sub
    (memLp_const (device.gift χ.fst))
  obtain ⟨c, w, law, w_square, same, start⟩ := (isWeakForm_fall D_pos v_nonneg measurable
    u_le).exists_isWeakLaw T_pos denseRange_value f_square (x - ψ.fst)
  let p (t : ℝ) : device.SoluteField :=
    WithLp.toLp 2 (c t + (ψ.fst + t • χ.fst), (w t).1.snd + (ψ.snd + t • χ.snd))
  have p_eq : ∀ᵐ t, t ∈ Icc 0 T → (w t).1 + held t = p t := by
    filter_upwards [same] with t t_same t_mem
    refine (WithLp.equiv 2 _).injective (Prod.ext ?_ rfl)
    exact congrArg (· + (ψ.fst + t • χ.fst)) (t_same t_mem)
  have p_square : MemLp p 2 (MeasureTheory.volume.restrict (Icc 0 T)) :=
    ((device.differences.subtypeL.comp_memLp' w_square).add held_square).ae_eq
      ((ae_restrict_iff' measurableSet_Icc).mpr p_eq)
  refine ⟨p, isCarried_of_isWeakLaw ?_ p_square ?_, ?_⟩
  · refine law.add_line T_pos.le ψ.fst χ.fst ?_
    filter_upwards [p_eq] with t t_eq t_mem
    have split : device.fall D v (u t) (p t) =
        device.fall D v (u t) (held t) + device.fall D v (u t) (w t).1 := by
      rw [← t_eq t_mem, add_comm, ContinuousLinearMap.map_add]
    change device.gift (g t) - device.fall D v (u t) (held t) - device.gift χ.fst -
      device.fall D v (u t) (w t).1 + device.gift χ.fst =
        device.gift (g t) - device.fall D v (u t) (p t)
    rw [split]
    abel
  · filter_upwards [p_eq] with t t_eq t_mem
    rw [← t_eq t_mem]
    have := combine_mem (combine_mem ψ_mem χ_mem 1 t) (w t).2 1 1
    simpa [held, add_comm] using this
  · change c 0 + (ψ.fst + (0 : ℝ) • χ.fst) = x
    rw [start, zero_smul, add_zero, sub_add_cancel]

end Device

end MicroSimulator
