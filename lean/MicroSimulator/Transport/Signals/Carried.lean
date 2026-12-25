module

public import MicroSimulator.Transport.Evolution.WeakLaw /- IsWeakLaw -/
public import MicroSimulator.Transport.Signals.Flows /- Flow -/

/-!
# Signals that a flow carries

A signal in a flow `u` diffuses, is carried, and may be lost at a steady rate. Tested with a smooth
field `φ` that is zero in the ports, it changes at the rate

  `∫ (c u - D ∇c) · ∇φ - v ∫ c φ + ∫ g φ`,

where `g` is what is made of it. `Device.IsCarried` is this equation, for a signal that is bounded
and continuous in time, has a gradient, and stands at its levels in the ports. Nothing is asked of
the flow but that its energy is finite, and nothing of the shape of the device.

The theory of weak laws asks for a rate that can be tested with every concentration that is zero in
the ports, not only with smooth ones. `Device.rate` is that rate. It takes the flux `c u` as a
square-integrable field, which it is because the signal is bounded and the flow is square-integrable
(`IsCarried.exists_isFlux`). The weak equation and the weak law are the same,
`IsCarried.isWeakLaw` and `isCarried_of_isWeakLaw`.
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ContDiff Gradient RealInnerProductSpace

namespace MicroSimulator

variable {σ : Type*} {device : Device σ}

/-! ### The weak equation -/

/-- **The weak equation of a signal** `p`, given with its gradient, that diffuses at `D`, is lost at
the rate `v`, is carried by the flow `u`, and is made at the rate `g`, over the times from zero to
`T`. -/
structure Device.IsCarried (device : Device σ) (level : ℝ → σ → ℝ) (D v : ℝ)
    (u : ℝ → device.Flow) (T : ℝ) (p : ℝ → device.SoluteField) (g : ℝ → Lp ℝ 2 device.volume) :
    Prop where
  /-- the signal is continuous in time -/
  continuousOn : ContinuousOn (fun t => (p t).fst) (Icc 0 T)
  /-- the signal is bounded -/
  bounded : ∃ M, ∀ t ∈ Icc 0 T, ∀ᵐ x ∂device.volume, |(p t).fst x| ≤ M
  /-- the signal and its gradient are square-integrable in time -/
  square_integrable : MemLp p 2 (MeasureTheory.volume.restrict (Icc 0 T))
  /-- the signal stands at its levels in the ports -/
  mem : ∀ᵐ t, t ∈ Icc 0 T → p t ∈ device.solutes (level t)
  /-- the equation, for each test field -/
  weak : ∀ φ, device.IsTestSolute 0 φ → Integrates T (fun t => ∫ x in device.Ω, (p t).fst x * φ x)
    fun t => (∫ x in device.Ω, ⟪(p t).fst x • (u t).1 x - D • (p t).snd x, ∇ φ x⟫) -
      v * (∫ x in device.Ω, (p t).fst x * φ x) + ∫ x in device.Ω, g t x * φ x

namespace Device

/-! ### The weak law -/

/-- The inner product as a continuous bilinear map. -/
def pairing (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    E →L[ℝ] E →L[ℝ] ℝ :=
  (isBoundedBilinearMap_inner (𝕜 := ℝ) (E := E)).toContinuousLinearMap

/-- The value of a field, without its gradient. -/
def fieldValue (device : Device σ) : device.SoluteField →L[ℝ] Lp ℝ 2 device.volume :=
  WithLp.fstL 2 ℝ (Lp ℝ 2 device.volume) (Lp ℝ³ 2 device.volume)

/-- The gradient of a field. -/
def fieldSlope (device : Device σ) : device.SoluteField →L[ℝ] Lp ℝ³ 2 device.volume :=
  WithLp.sndL 2 ℝ (Lp ℝ 2 device.volume) (Lp ℝ³ 2 device.volume)

/-- What is made of a signal, tested with a difference. -/
def gift (device : Device σ) : Lp ℝ 2 device.volume →L[ℝ] device.differences →L[ℝ] ℝ :=
  (pairing _).bilinearComp (.id ℝ _) device.value

/-- What a flux does to a signal, tested with a difference: `∫ F · ∇φ`. -/
def push (device : Device σ) : Lp ℝ³ 2 device.volume →L[ℝ] device.differences →L[ℝ] ℝ :=
  (pairing _).bilinearComp (.id ℝ _) (device.fieldSlope.comp device.differences.subtypeL)

/-- **How fast a signal falls** by diffusion at `D` and a loss at the rate `v`, tested with a
difference `φ`: `D ∫ ∇c · ∇φ + v ∫ c φ`. -/
def spread (device : Device σ) (D v : ℝ) :
    device.SoluteField →L[ℝ] device.differences →L[ℝ] ℝ :=
  (D • (pairing _).bilinearComp device.fieldSlope device.fieldSlope +
    v • (pairing _).bilinearComp device.fieldValue device.fieldValue).bilinearComp (.id ℝ _)
      device.differences.subtypeL

/-- **The rate of a signal** with the flux `F`, tested with a difference. -/
def rate (device : Device σ) (D v : ℝ) (p : ℝ → device.SoluteField) (g : ℝ → Lp ℝ 2 device.volume)
    (F : ℝ → Lp ℝ³ 2 device.volume) (t : ℝ) : device.differences →L[ℝ] ℝ :=
  device.gift (g t) - device.spread D v (p t) + device.push (F t)

/-- **The flux of a signal** `p` in the flow `u`, over the times from zero to `T`: what the flow
carries of it, `c u`, as a square-integrable field. -/
structure IsFlux (T : ℝ) (u : ℝ → device.Flow) (p : ℝ → device.SoluteField)
    (F : ℝ → Lp ℝ³ 2 device.volume) : Prop where
  /-- it is square-integrable in time -/
  square : MemLp F 2 (MeasureTheory.volume.restrict (Icc 0 T))
  /-- it is the product at almost every place -/
  eq : ∀ᵐ t, t ∈ Icc 0 T → F t =ᵐ[device.volume] fun x => (p t).fst x • (u t).1 x

variable {level level' : ℝ → σ → ℝ} {D v T : ℝ} {u : ℝ → device.Flow}
  {p p' : ℝ → device.SoluteField} {g g' : ℝ → Lp ℝ 2 device.volume}
  {F F' : ℝ → Lp ℝ³ 2 device.volume}

/-- The difference of two signals has the difference of their fluxes. -/
theorem IsFlux.sub (flux : IsFlux T u p F) (flux' : IsFlux T u p' F') :
    IsFlux T u (fun t => p t - p' t) fun t => F t - F' t where
  square := flux.square.sub flux'.square
  eq := by
    filter_upwards [flux.eq, flux'.eq] with t first second t_mem
    filter_upwards [first t_mem, second t_mem, Lp.coeFn_sub (F t) (F' t),
      Lp.coeFn_sub (p t).fst (p' t).fst] with x one two three four
    have four : (p t - p' t).fst x = (p t).fst x - (p' t).fst x := four
    rw [three, Pi.sub_apply, one, two, four, sub_smul]

/-- **A bounded signal has a flux** in every flow of finite energy. -/
theorem exists_isFlux {M : ℝ}
    (p_square : MemLp p 2 (MeasureTheory.volume.restrict (Icc 0 T)))
    (p_le : ∀ᵐ t, t ∈ Icc 0 T → ∀ᵐ x ∂device.volume, |(p t).fst x| ≤ M)
    (u_square : MemLp u 2 (MeasureTheory.volume.restrict (Icc 0 T))) :
    ∃ F, IsFlux T u p F ∧ ∀ t, ‖F t‖ ≤ |M| * ‖u t‖ := by
  -- the signal, cut off at its bound
  let clip (y : ℝ) : ℝ := max (-|M|) (min |M| y)
  have clip_continuous : Continuous clip := by fun_prop
  have clip_le (y : ℝ) : |clip y| ≤ |M| :=
    abs_le.mpr ⟨le_max_left _ _, max_le (by linarith [abs_nonneg M]) (min_le_left _ _)⟩
  have clip_eq {y : ℝ} (le : |y| ≤ M) : clip y = y := by
    have := abs_le.mp (le.trans (le_abs_self M))
    simp only [clip]
    rw [min_eq_right this.2, max_eq_right this.1]
  let F (t : ℝ) : Lp ℝ³ 2 device.volume :=
    (memLp_comp_smul clip_continuous clip_le (p t).fst (u t).1).toLp
  have F_le (t : ℝ) : ‖F t‖ ≤ |M| * ‖u t‖ := by
    refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
    filter_upwards [(memLp_comp_smul clip_continuous clip_le (p t).fst (u t).1).coeFn_toLp]
      with x same
    rw [same, norm_smul]
    exact mul_le_mul_of_nonneg_right (clip_le _) (norm_nonneg _)
  refine ⟨F, ⟨u_square.of_le_mul ?_ (.of_forall F_le), ?_⟩, F_le⟩
  · exact (continuous_comp_smul clip_continuous clip_le).comp_aestronglyMeasurable
      (((WithLp.continuous_fst 2 _ _).comp_aestronglyMeasurable
        p_square.aestronglyMeasurable).prodMk
          (continuous_subtype_val.comp_aestronglyMeasurable u_square.aestronglyMeasurable))
  · filter_upwards [p_le] with t le t_mem
    filter_upwards [(memLp_comp_smul clip_continuous clip_le (p t).fst (u t).1).coeFn_toLp,
      le t_mem] with x same small
    rw [same, clip_eq small]

/-- A signal has a flux. -/
theorem IsCarried.exists_isFlux (signal : device.IsCarried level D v u T p g)
    (u_square : MemLp u 2 (MeasureTheory.volume.restrict (Icc 0 T))) :
    ∃ F, IsFlux T u p F := by
  obtain ⟨M, le⟩ := signal.bounded
  obtain ⟨F, flux, -⟩ := Device.exists_isFlux signal.square_integrable (.of_forall le) u_square
  exact ⟨F, flux⟩

/-- The rate is square-integrable in time. -/
theorem memLp_rate (p_square : MemLp p 2 (MeasureTheory.volume.restrict (Icc 0 T)))
    (g_square : MemLp g 2 (MeasureTheory.volume.restrict (Icc 0 T)))
    (F_square : MemLp F 2 (MeasureTheory.volume.restrict (Icc 0 T))) :
    MemLp (device.rate D v p g F) 2 (MeasureTheory.volume.restrict (Icc 0 T)) :=
  ((device.gift.comp_memLp' g_square).sub ((device.spread D v).comp_memLp' p_square)).add
    (device.push.comp_memLp' F_square)

/-- The inner product with a test field is an integral. -/
theorem IsTestSolute.inner_pair {φ : ℝ³ → ℝ} {level : σ → ℝ} (test : device.IsTestSolute level φ)
    (f : Lp ℝ 2 device.volume) : ⟪f, test.pair.fst⟫ = ∫ x in device.Ω, f x * φ x := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [test.memLp.coeFn_toLp] with x same
  exact (mul_comm _ _).trans (congrArg (f x * ·) same)

/-- Tested with a smooth field, the rate is that of the equation. -/
theorem rate_pair {φ : ℝ³ → ℝ} (test : device.IsTestSolute 0 φ) {t : ℝ}
    (flux : F t =ᵐ[device.volume] fun x => (p t).fst x • (u t).1 x) :
    device.rate D v p g F t ⟨test.pair, test.pair_mem⟩ =
      (∫ x in device.Ω, ⟪(p t).fst x • (u t).1 x - D • (p t).snd x, ∇ φ x⟫) -
        v * (∫ x in device.Ω, (p t).fst x * φ x) + ∫ x in device.Ω, g t x * φ x := by
  have moved : ⟪F t - D • (p t).snd, test.pair.snd⟫ =
      ∫ x in device.Ω, ⟪(p t).fst x • (u t).1 x - D • (p t).snd x, ∇ φ x⟫ := by
    rw [test.inner_slope]
    refine integral_congr_ae ?_
    filter_upwards [flux, Lp.coeFn_sub (F t) (D • (p t).snd), Lp.coeFn_smul D (p t).snd]
      with x carried difference scaled
    rw [difference, Pi.sub_apply, carried, scaled, Pi.smul_apply]
  rw [← moved, ← test.inner_pair, ← test.inner_pair, inner_sub_left, real_inner_smul_left]
  change ⟪g t, test.pair.fst⟫ - (D * ⟪(p t).snd, test.pair.snd⟫ + v * ⟪(p t).fst, test.pair.fst⟫) +
    ⟪F t, test.pair.snd⟫ = _
  ring

/-- **The weak equation is a weak law**, tested with every difference. -/
theorem IsCarried.isWeakLaw (signal : device.IsCarried level D v u T p g) (T_nonneg : 0 ≤ T)
    (flux : IsFlux T u p F) (g_square : MemLp g 2 (MeasureTheory.volume.restrict (Icc 0 T))) :
    IsWeakLaw device.value T (fun t => (p t).fst) (device.rate D v p g F) := by
  refine .of_dense T_nonneg signal.continuousOn
    (memLp_rate signal.square_integrable g_square flux.square) dense_pairs ?_
  rintro _ ⟨φ, test, rfl⟩
  refine (signal.weak φ test).congr_ae T_nonneg (fun t _ => (test.inner_pair _).symm) ?_
  filter_upwards [flux.eq] with t same t_mem
  exact (rate_pair test (same t_mem)).symm

/-- **A weak law of signals is the weak equation.** -/
theorem isCarried_of_isWeakLaw (T_nonneg : 0 ≤ T)
    (law : IsWeakLaw device.value T (fun t => (p t).fst) (device.rate D v p g F))
    (flux : IsFlux T u p F)
    (bounded : ∃ M, ∀ t ∈ Icc 0 T, ∀ᵐ x ∂device.volume, |(p t).fst x| ≤ M)
    (square : MemLp p 2 (MeasureTheory.volume.restrict (Icc 0 T)))
    (mem : ∀ᵐ t, t ∈ Icc 0 T → p t ∈ device.solutes (level t)) :
    device.IsCarried level D v u T p g where
  continuousOn := law.continuousOn
  bounded := bounded
  square_integrable := square
  mem := mem
  weak φ test := by
    refine (law.weak ⟨test.pair, test.pair_mem⟩).congr_ae T_nonneg
      (fun t _ => test.inner_pair _) ?_
    filter_upwards [flux.eq] with t same t_mem
    exact rate_pair test (same t_mem)

/-- **The difference of two weak laws** is a weak law. -/
theorem isWeakLaw_sub (law : IsWeakLaw device.value T (fun t => (p t).fst) (device.rate D v p g F))
    (law' : IsWeakLaw device.value T (fun t => (p' t).fst) (device.rate D v p' g' F')) :
    IsWeakLaw device.value T (fun t => (p t - p' t).fst)
      (device.rate D v (fun t => p t - p' t) (fun t => g t - g' t) fun t => F t - F' t) := by
  have same : (fun t => device.rate D v p g F t - device.rate D v p' g' F' t) =
      device.rate D v (fun t => p t - p' t) (fun t => g t - g' t) fun t => F t - F' t := by
    funext t
    have made : device.gift (g t - g' t) = device.gift (g t) - device.gift (g' t) := map_sub _ _ _
    have fallen : device.spread D v (p t - p' t) =
        device.spread D v (p t) - device.spread D v (p' t) := map_sub _ _ _
    have moved : device.push (F t - F' t) = device.push (F t) - device.push (F' t) :=
      map_sub _ _ _
    simp only [rate, made, fallen, moved]
    abel
  have both := law.sub law'
  rw [same] at both
  exact both

/-- A signal is one for a shorter time. -/
theorem IsCarried.mono (signal : device.IsCarried level D v u T p g) {T' : ℝ}
    (T'_mem : T' ∈ Icc 0 T) : device.IsCarried level D v u T' p g where
  continuousOn := signal.continuousOn.mono (Icc_subset_Icc_right T'_mem.2)
  bounded := signal.bounded.imp fun _ le t t_mem => le t ⟨t_mem.1, t_mem.2.trans T'_mem.2⟩
  square_integrable := signal.square_integrable.mono_measure
    (Measure.restrict_mono (Icc_subset_Icc_right T'_mem.2) le_rfl)
  mem := by
    filter_upwards [signal.mem] with t t_mem inside
    exact t_mem ⟨inside.1, inside.2.trans T'_mem.2⟩
  weak φ test :=
    ⟨(signal.weak φ test).integrable_of_mem T'_mem,
      fun t t_mem => (signal.weak φ test).eq t ⟨t_mem.1, t_mem.2.trans T'_mem.2⟩⟩

/-! ### A signal among the fields that are zero in the ports -/

/-- A field that is zero in the ports at almost every time, as a course of differences. -/
theorem exists_differences {q : ℝ → device.SoluteField}
    (square : MemLp q 2 (MeasureTheory.volume.restrict (Icc 0 T)))
    (mem : ∀ᵐ t, t ∈ Icc 0 T → q t ∈ device.solutes 0) :
    ∃ w : ℝ → device.differences, MemLp w 2 (MeasureTheory.volume.restrict (Icc 0 T)) ∧
      ∀ᵐ t, t ∈ Icc 0 T → (w t).1 = q t := by
  refine ⟨fun t => device.differences.orthogonalProjectionOnto (q t),
    device.differences.orthogonalProjectionOnto.comp_memLp' square, ?_⟩
  filter_upwards [mem] with t inside t_mem
  exact congrArg Subtype.val (Submodule.orthogonalProjectionOnto_mem_subspace_eq_self
    (K := device.differences) ⟨_, inside t_mem⟩)

/-- Two signals with the same levels differ by a field that is zero in the ports. -/
theorem IsCarried.sub_mem {u' : ℝ → device.Flow} (signal : device.IsCarried level D v u T p g)
    (signal' : device.IsCarried level D v u' T p' g') :
    ∀ᵐ t, t ∈ Icc 0 T → p t - p' t ∈ device.solutes 0 := by
  filter_upwards [signal.mem, signal'.mem] with t first second t_mem
  have inside := Device.sub_mem (first t_mem) (second t_mem)
  rwa [sub_self] at inside

end Device

end MicroSimulator
