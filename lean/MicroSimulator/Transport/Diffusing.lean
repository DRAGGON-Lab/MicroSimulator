module

public import MicroSimulator.Transport.Amounts /- toAmount, diffuseAmount -/
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension /- a smooth cutoff -/
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct /- balls of space -/

/-!
# What diffusion gives a colony

The argument that a colony of cells has one course uses few facts about diffusion, and none about
the shape of the device. `Device.Diffuses` lists them. There is a way of spreading for fields that
are square-integrable and one for fields with a finite amount, they agree, nothing becomes negative,
and Duhamel's equation says the same as the weak equation of the signal, `Device.IsSignal`.

`Device.diffuses_box` proves the facts for a box without ports. A device of another shape, or one
with ports, has them by a proof of its own, and what is built on them holds for it as well.
-/

@[expose] public section

open MeasureTheory Set
open scoped ContDiff Gradient RealInnerProductSpace

namespace MicroSimulator

variable {σ : Type*}

/-- **The weak equation of a signal** `p`, given with its gradient, that diffuses at `D`, is lost at
the rate `v`, and is made at the rate `g`, over the times from zero to `T`. -/
structure Device.IsSignal (device : Device σ) (level : σ → ℝ) (D v T : ℝ)
    (p : ℝ → device.SoluteField) (g : ℝ → Lp ℝ 2 device.volume) : Prop where
  /-- the signal and its gradient are square-integrable in time -/
  square_integrable : MemLp p 2 (MeasureTheory.volume.restrict (Icc 0 T))
  /-- the signal stands at its levels in the ports -/
  mem : ∀ᵐ t, t ∈ Icc 0 T → p t ∈ device.solutes level
  /-- the equation, for each test field -/
  weak : ∀ φ, device.IsTestSolute 0 φ → Integrates T (fun t => ∫ x in device.Ω, (p t).fst x * φ x)
    fun t => -(D * ∫ x in device.Ω, ⟪(p t).snd x, ∇ φ x⟫) -
      v * (∫ x in device.Ω, (p t).fst x * φ x) + ∫ x in device.Ω, g t x * φ x

namespace Device.IsSignal

variable {device : Device σ} {level : σ → ℝ} {D v T : ℝ} {p : ℝ → device.SoluteField}
  {g g' : ℝ → Lp ℝ 2 device.volume}

/-- What the signal is made at counts only over the times of the equation. -/
theorem congr (signal : device.IsSignal level D v T p g) (T_nonneg : 0 ≤ T)
    (same : ∀ t ∈ Icc 0 T, g t = g' t) : device.IsSignal level D v T p g' where
  square_integrable := signal.square_integrable
  mem := signal.mem
  weak φ test := by
    refine (signal.weak φ test).congr T_nonneg fun t t_mem => ?_
    simp only [same t t_mem]

/-- A test field times a square-integrable field can be integrated. -/
theorem _root_.MicroSimulator.Device.IsTestSolute.integrable_mul [IsFiniteMeasure device.volume]
    {φ : ℝ³ → ℝ} (test : device.IsTestSolute 0 φ) (f : Lp ℝ 2 device.volume) :
    Integrable (fun x => f x * φ x) device.volume := by
  obtain ⟨M, le⟩ := test.compact.exists_bound_of_continuous test.smooth.continuous
  exact (((Lp.memLp f).integrable one_le_two).mul_bdd (c := M)
    test.smooth.continuous.aestronglyMeasurable (.of_forall le))

/-- **A loss is something made**, with the opposite sign. -/
theorem shift [IsFiniteMeasure device.volume] (signal : device.IsSignal level D v T p g)
    (T_nonneg : 0 ≤ T) (w : ℝ) :
    device.IsSignal level D (v + w) T p fun t => w • (p t).fst + g t where
  square_integrable := signal.square_integrable
  mem := signal.mem
  weak φ test := by
    refine (signal.weak φ test).congr T_nonneg fun t _ => ?_
    have more : ∫ x in device.Ω, (w • (p t).fst + g t) x * φ x =
        w * (∫ x in device.Ω, (p t).fst x * φ x) + ∫ x in device.Ω, g t x * φ x := by
      rw [← integral_const_mul, ← integral_add ((test.integrable_mul _).const_mul w)
        (test.integrable_mul _)]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_add (w • (p t).fst) (g t), Lp.coeFn_smul w (p t).fst] with x h₁ h₂
      rw [h₁, Pi.add_apply, h₂, Pi.smul_apply, smul_eq_mul]
      ring
    rw [more]
    ring

end Device.IsSignal

/-- **Duhamel's equation** for a rate that is given. -/
def IsFed {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (S : ℝ → E →L[ℝ] E) (T : ℝ)
    (c g : ℝ → E) : Prop :=
  ∀ t ∈ Icc 0 T, c t = S t (c 0) + ∫ s in 0..t, S (t - s) (g s)

/-- **Diffusion in a device** at the diffusivity `D`, with the loss `v`: `S` is what it makes of
square-integrable fields, and `S'` what it makes of fields with a finite amount. -/
structure Device.IsDiffusion (device : Device σ) [IsFiniteMeasure device.volume] (level : σ → ℝ)
    (D v : ℝ) (S : ℝ → Lp ℝ 2 device.volume →L[ℝ] Lp ℝ 2 device.volume)
    (S' : ℝ → AmountField device.volume →L[ℝ] AmountField device.volume) : Prop where
  /-- it is a way of spreading for square-integrable fields -/
  spreading : IsSpreading S
  /-- it is one for fields with a finite amount -/
  spreading' : IsSpreading S'
  /-- in no time nothing spreads -/
  zero : ∀ f, S 0 f = f
  /-- in no time no amount spreads -/
  zero' : ∀ f, S' 0 f = f
  /-- the two agree -/
  agree : ∀ t f, S' t (toAmount _ f) = toAmount _ (S t f)
  /-- nothing becomes negative -/
  nonneg : ∀ t f, 0 ≤ f → 0 ≤ S' t f
  /-- a signal that solves Duhamel's equation has a gradient and solves the weak equation -/
  isSignal : ∀ {T : ℝ} {c g : ℝ → Lp ℝ 2 device.volume}, 0 ≤ T → ContinuousOn c (Icc 0 T) →
    IntervalIntegrable g MeasureTheory.volume 0 T →
      IntervalIntegrable (fun t => ‖g t‖ ^ 2) MeasureTheory.volume 0 T →
      IsFed S T c g → ∃ p, (∀ t, (p t).fst = c t) ∧ device.IsSignal level D v T p g
  /-- a signal that solves the weak equation solves Duhamel's -/
  isFed : ∀ {T : ℝ} {p : ℝ → device.SoluteField} {g : ℝ → Lp ℝ 2 device.volume}, 0 ≤ T →
    IntervalIntegrable g MeasureTheory.volume 0 T → device.IsSignal level D v T p g →
      IsFed S T (fun t => (p t).fst) g

/-- **A device in which signals diffuse**, at every diffusivity and with every loss. -/
def Device.Diffuses (device : Device σ) (level : σ → ℝ) : Prop :=
  ∃ _ : IsFiniteMeasure device.volume, ∀ D v : ℝ, 0 < D → 0 ≤ v →
    ∃ S S', device.IsDiffusion level D v S S'

/-- A test field that is one all over a bounded device without ports. -/
theorem Device.exists_isTestSolute_one [IsEmpty σ] {device : Device σ}
    (bounded : Bornology.IsBounded device.Ω) :
    ∃ φ, device.IsTestSolute 0 φ ∧ ∀ x ∈ device.Ω, φ x = 1 ∧ ∇ φ x = 0 := by
  obtain ⟨R, inside⟩ := bounded.subset_ball 0
  let bump : ContDiffBump (0 : ℝ³) :=
    ⟨max R 1, max R 1 + 1, lt_max_of_lt_right one_pos, lt_add_one _⟩
  refine ⟨bump, ⟨bump.contDiff, bump.hasCompactSupport, isEmptyElim⟩, fun x x_mem => ?_⟩
  have near : x ∈ Metric.ball 0 (max R 1) :=
    Metric.ball_subset_ball (le_max_left _ _) (inside x_mem)
  have one := bump.eventuallyEq_one_of_mem_ball near
  refine ⟨one.self_of_nhds, ?_⟩
  rw [one.gradient_eq]
  exact gradient_const x 1

/-! ### A box without ports -/

variable [IsEmpty σ] {a b : Fin 3 → ℝ}

/-- The pairing of a square-integrable field with a smooth one is an inner product. -/
theorem inner_smoothPair_fst {φ : ℝ³ → ℝ} (smooth : ContDiff ℝ ∞ φ) (f : BoxField a b) :
    ⟪(smoothPair a b φ smooth).fst, f⟫ = ∫ x in boxRegion a b, f x * φ x := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [(memLp_of_continuous (a := a) (b := b) smooth.continuous).coeFn_toLp] with x same
  exact congrArg (f x * ·) same

/-- The pairing of a field of vectors with the gradient of a smooth field is one too. -/
theorem inner_smoothPair_snd {φ : ℝ³ → ℝ} (smooth : ContDiff ℝ ∞ φ)
    (G : Lp ℝ³ 2 (boxVolume a b)) :
    ⟪(smoothPair a b φ smooth).snd, G⟫ = ∫ x in boxRegion a b, ⟪G x, ∇ φ x⟫ := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [(memLp_of_continuous (a := a) (b := b)
    (contDiff_gradient smooth).continuous).coeFn_toLp] with x same
  exact (congrArg (fun u : ℝ³ => ⟪u, G x⟫) same).trans (real_inner_comm _ _)

/-- **Signals diffuse in a box without ports.** -/
theorem Device.diffuses_box (ordered : ∀ i, a i < b i) (port : σ → Set ℝ³)
    (on_boundary : ∀ i, port i ⊆ frontier (boxRegion a b)) (level : σ → ℝ) :
    (Device.box a b port on_boundary).Diffuses level := by
  have finite : IsFiniteMeasure (Device.box a b port on_boundary).volume :=
    isFiniteMeasure_boxRegion
  refine ⟨finite, fun D v D_pos v_nonneg =>
    ⟨diffuseLosing ordered D v, diffuseAmount ordered D v, ?_⟩⟩
  have zero (f : BoxField a b) : diffuseLosing ordered D v 0 f = f := by
    unfold diffuseLosing
    rw [_root_.smul_apply, mul_zero, diffuse_zero]
    simp
  have test {φ : ℝ³ → ℝ} (smooth : ContDiff ℝ ∞ φ) (compact : HasCompactSupport φ) :
      (Device.box a b port on_boundary).IsTestSolute 0 φ := ⟨smooth, compact, isEmptyElim⟩
  refine
    { spreading := isSpreading_diffuseLosing ordered v_nonneg
      spreading' := isSpreading_diffuseAmount ordered D_pos.le v_nonneg
      zero := zero
      zero' := fun f => ?_
      agree := diffuseAmount_toAmount ordered D_pos.le v_nonneg
      nonneg := fun t f => diffuseAmount_nonneg ordered D_pos.le v_nonneg t
      isSignal := ?_
      isFed := ?_ }
  · have closed : IsClosed {f : AmountField (boxVolume a b) | diffuseAmount ordered D v 0 f = f} :=
      isClosed_eq (ContinuousLinearMap.continuous _) continuous_id
    refine closed.closure_subset_iff.mpr ?_ (denseRange_toAmount f)
    rintro _ ⟨g, rfl⟩
    exact (diffuseAmount_toAmount ordered D_pos.le v_nonneg 0 g).trans (congrArg _ (zero g))
  · intro T c g T_nonneg c_continuous g_integrable g_square fed
    have modes := (modesDecay_iff ordered D_pos.le v_nonneg T_nonneg g_integrable).mpr fed
    have has := ae_hasGradient ordered D_pos v_nonneg T_nonneg c_continuous g_integrable g_square
      modes
    refine ⟨fun t => withGradient (c t), fun _ => rfl, ?_, ?_, fun φ φ_test => ?_⟩
    · rw [Measure.restrict_congr_set Ioc_ae_eq_Icc.symm]
      exact memLp_withGradient ordered D_pos v_nonneg T_nonneg c_continuous g_integrable g_square
        modes
    · rw [← ae_restrict_iff' measurableSet_Icc, Measure.restrict_congr_set Ioc_ae_eq_Icc.symm,
        solutes_box]
      filter_upwards [has] with t t_has
      exact t_has.mem_sobolev ordered
    · have law := weak_of_modes ordered D_pos v_nonneg T_nonneg c_continuous g_integrable g_square
        modes φ φ_test.smooth φ_test.compact
      have made (t : ℝ) := inner_smoothPair_fst (a := a) (b := b) φ_test.smooth (g t)
      simp only [inner_smoothPair_fst, inner_smoothPair_snd] at law
      simp only [made] at law
      exact law
  · intro T p g T_nonneg g_integrable signal
    refine (modesDecay_iff ordered D_pos.le v_nonneg T_nonneg g_integrable).mp
      (modes_of_weak ordered T_nonneg ?_ fun φ smooth compact => ?_)
    · filter_upwards [signal.mem] with t t_mem inside
      have := t_mem inside
      rwa [solutes_box] at this
    · have made (t : ℝ) := inner_smoothPair_fst (a := a) (b := b) smooth (g t)
      simp only [inner_smoothPair_fst, inner_smoothPair_snd]
      simp only [made]
      exact signal.weak φ (test smooth compact)

end MicroSimulator
