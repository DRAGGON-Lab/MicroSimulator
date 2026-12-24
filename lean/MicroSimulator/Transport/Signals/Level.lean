module

public import MicroSimulator.Device.Channel /- exists_cutoff -/
public import MicroSimulator.Transport.Signals.Compared /- excess, IsCarried.excess_sub_le -/

/-!
# What enters through ports is bounded by their levels

A signal diffuses in from a port that stands at a high level and is carried in from it, so the
amount of a signal in a device may grow though no cell makes any. It does not grow without end,
because no part of the device comes to stand higher than the ports by what enters. `Device.above`
measures a signal so that this shows: `∫ max(c, M)`, for a level `M` that no port exceeds, counts
only what stands above `M` and takes the rest of the device to stand at `M`. It is at least the
amount of the signal, and it grows by no more than what is made (`Device.IsCarried.above_le`).

The proof compares the signal with one that stands at `M` everywhere. That is a signal of the device
where the flow makes nothing of a uniform concentration, which `Device.Passes` says: as much leaves
as enters, and nothing crosses the walls.
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ContDiff Gradient RealInnerProductSpace

namespace MicroSimulator.Device

variable {σ : Type*} {device : Device σ} {level : ℝ → σ → ℝ} {D U T M : ℝ}
  {u : ℝ → device.Flow} {p : ℝ → device.SoluteField} {g : ℝ → Lp ℝ 2 device.volume}

/-- **A flow makes nothing of a uniform concentration.** -/
def Passes (u : device.Flow) : Prop :=
  ∀ φ, device.IsTestSolute 0 φ → ∫ x in device.Ω, ⟪u x, ∇ φ x⟫ = 0

section Finite

variable [IsFiniteMeasure device.volume]

variable (device) in
/-- **A uniform concentration**, with its gradient, which is zero. -/
def standing (M : ℝ) : device.SoluteField :=
  WithLp.toLp 2 ((memLp_const M).toLp, 0)

/-- It stands at one level everywhere. -/
theorem coeFn_standing (M : ℝ) : (device.standing M).fst =ᵐ[device.volume] fun _ => M :=
  (memLp_const M).coeFn_toLp

/-- It stands at that level in every port of a bounded device. -/
theorem standing_mem (bounded : Bornology.IsBounded device.Ω) (M : ℝ) :
    device.standing M ∈ device.solutes fun _ => M := by
  obtain ⟨χ, smooth, compact, one⟩ := exists_cutoff bounded.closure
  have near (x : ℝ³) (x_mem : x ∈ closure device.Ω) : (fun y => M * χ y) =ᶠ[𝓝 x] fun _ => M := by
    filter_upwards [one x x_mem] with y one
    rw [one, mul_one]
  have inside : ∀ᵐ x ∂device.volume, x ∈ device.Ω :=
    ae_restrict_mem device.open_Ω.measurableSet
  refine subset_closure ⟨fun x => M * χ x, ⟨contDiff_const.mul smooth, compact.mul_left,
    fun i => eventually_nhdsSet_iff_forall.mpr fun x x_mem =>
      near x (frontier_subset_closure (device.port_subset i x_mem))⟩, ?_, ?_⟩
  · filter_upwards [coeFn_standing (device := device) M, inside] with x value x_mem
    exact value.trans (near x (subset_closure x_mem)).self_of_nhds.symm
  · filter_upwards [Lp.coeFn_zero ℝ³ 2 device.volume, inside] with x zero x_mem
    refine zero.trans ?_
    rw [(near x (subset_closure x_mem)).gradient_eq]
    exact (gradient_const x M).symm

/-- **A uniform concentration is a signal** in a flow that makes nothing of it. -/
theorem isCarried_standing (bounded : Bornology.IsBounded device.Ω) (D M : ℝ) (T : ℝ)
    (passes : ∀ t, device.Passes (u t)) :
    device.IsCarried (fun _ _ => M) D 0 u T (fun _ => device.standing M) fun _ => 0 where
  continuousOn := continuousOn_const
  square_integrable := memLp_const _
  mem := .of_forall fun _ _ => standing_mem bounded M
  weak φ test := by
    have none (t : ℝ) : (∫ x in device.Ω, ⟪(device.standing M).fst x • u t x -
        D • (device.standing M).snd x, ∇ φ x⟫) -
          0 * (∫ x in device.Ω, (device.standing M).fst x * φ x) +
            ∫ x in device.Ω, (0 : Lp ℝ 2 device.volume) x * φ x = 0 := by
      have made : ∫ x in device.Ω, (0 : Lp ℝ 2 device.volume) x * φ x = 0 := by
        refine integral_eq_zero_of_ae ?_
        filter_upwards [Lp.coeFn_zero ℝ 2 device.volume] with x zero
        rw [zero, Pi.zero_apply, zero_mul]
      have carried : ∫ x in device.Ω, ⟪(device.standing M).fst x • u t x -
          D • (device.standing M).snd x, ∇ φ x⟫ = M * ∫ x in device.Ω, ⟪u t x, ∇ φ x⟫ := by
        rw [← integral_const_mul]
        refine integral_congr_ae ?_
        filter_upwards [coeFn_standing (device := device) M, Lp.coeFn_zero ℝ³ 2 device.volume]
          with x value zero
        have slope : (device.standing M).snd x = 0 := zero
        rw [value, slope, smul_zero, sub_zero, real_inner_smul_left]
      rw [made, carried, passes t φ test]
      ring
    simp only [none]
    exact ⟨intervalIntegrable_const, fun t _ => by simp⟩

variable (device) in
/-- **How much of a signal there is above the level `M`**, with the rest of the device at `M`. -/
def above (M : ℝ) (c : Lp ℝ 2 device.volume) : ℝ :=
  ∫ x in device.Ω, max (c x) M

/-- It is the excess over a uniform concentration, and that concentration. -/
theorem above_eq (M : ℝ) (c : Lp ℝ 2 device.volume) :
    device.above M c = excess (c - (device.standing M).fst) + M * device.volume.real univ := by
  have split : ∀ᵐ x ∂device.volume,
      max (c x) M = max ((c - (device.standing M).fst : Lp ℝ 2 device.volume) x) 0 + M := by
    filter_upwards [Lp.coeFn_sub c (device.standing M).fst, coeFn_standing (device := device) M]
      with x difference value
    rw [difference, Pi.sub_apply, value, ← max_add_add_right, sub_add_cancel, zero_add]
  unfold above excess
  rw [integral_congr_ae split, integral_add (integrable_field _).pos_part (integrable_const M),
    integral_const, smul_eq_mul, mul_comm M]

/-- It varies continuously with the signal. -/
theorem continuous_above (M : ℝ) : Continuous (device.above M) := by
  have same : device.above M = fun c =>
      excess (c - (device.standing M).fst) + M * device.volume.real univ := funext (above_eq M)
  rw [same]
  exact (continuous_excess.comp (continuous_id.sub continuous_const)).add continuous_const

/-- **What stands above the ports grows by no more than what is made.** -/
theorem IsCarried.above_le (signal : device.IsCarried level D 0 u T p g) (D_pos : 0 < D)
    (bounded : Bornology.IsBounded device.Ω)
    (measurable : AEStronglyMeasurable u (MeasureTheory.volume.restrict (Icc 0 T)))
    (u_le : ∀ t, ‖u t‖ ≤ U) (passes : ∀ t, device.Passes (u t)) (level_le : ∀ t i, level t i ≤ M)
    (g_square : MemLp g 2 (MeasureTheory.volume.restrict (Icc 0 T))) {t : ℝ}
    (t_mem : t ∈ Icc 0 T) :
    device.above M (p t).fst ≤ device.above M (p 0).fst + ∫ s in 0..t, excess (g s) := by
  have compared := signal.excess_sub_le (isCarried_standing bounded D M T passes) D_pos le_rfl
    measurable u_le level_le g_square MemLp.zero t_mem
  simp only [sub_zero] at compared
  rw [above_eq, above_eq]
  linarith

end Finite

/-- The amount of a signal is at most what is above a level. -/
theorem integral_le_above [IsFiniteMeasure device.volume] (M : ℝ) (c : Lp ℝ 2 device.volume) :
    ∫ x in device.Ω, c x ≤ device.above M c :=
  integral_mono_ae (integrable_field c)
    ((integrable_field c).sup (integrable_const M)) (.of_forall fun _ => le_max_left _ _)

end MicroSimulator.Device
