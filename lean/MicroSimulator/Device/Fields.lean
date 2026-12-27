module

public import MicroSimulator.Device.Basic /- Device, PortCondition, inflow, wall -/
public import Mathlib.Analysis.Calculus.ContDiff.Basic /- ContDiff -/
public import Mathlib.Analysis.Normed.Lp.ProdLp /- WithLp 2 of a product -/
public import Mathlib.MeasureTheory.Function.L2Space /- the inner product of L² -/

/-!
# Fields in a device

A flow or a concentration that answers cells need not be smooth: the force that a cell spreads over
the fluid begins and ends with the cell, and the corners of a device are sharp. The equations are
therefore stated *weakly*. A field is known by its integrals against smooth fields, called *test
fields*, and has a gradient that is square-integrable and need not exist at every point.

A velocity in `Device.VelocityField` is a pair, the velocity and its gradient, and a concentration
in `Device.SoluteField` is likewise the concentration and its gradient. The two halves of such a
pair could be unrelated. The sets `Device.clinging`, in `Flow.Stokes.Viscous`, and `Device.solutes`
hold the pairs that belong together, as limits of smooth fields paired with their own gradients. The
limit also carries the conditions at the boundary:

* a velocity in `clinging` is incompressible, does not slip at the wall, and crosses each port along
  its normal;
* a concentration in `solutes` stands at its stated level at each port, and at one level in all the
  ports of a reservoir.

A condition that holds of every field in these sets needs no equation of its own. That a port holds
a pressure, and that no solute crosses the wall, follow from the weak equations instead.
-/

@[expose] public section

open MeasureTheory Set
open scoped ContDiff Gradient

namespace MicroSimulator

/-- **The gradient of a velocity** at a point, listed by its three partial derivatives. -/
abbrev VelocityGradient := PiLp 2 fun _ : Fin 3 => ℝ³

/-- `∇u`, the gradient of a velocity field `u`. -/
noncomputable def velocityGradient (u : ℝ³ → ℝ³) (x : ℝ³) : VelocityGradient :=
  WithLp.toLp 2 fun j => fderiv ℝ u x (EuclideanSpace.single j 1)

/-- The gradient as the linear map that takes a displacement to a change of velocity. -/
noncomputable def VelocityGradient.toMap (G : VelocityGradient) : ℝ³ →L[ℝ] ℝ³ :=
  ∑ j, (EuclideanSpace.proj j : ℝ³ →L[ℝ] ℝ).smulRight (G j)

namespace Device

variable {σ : Type*} (device : Device σ)

/-- **Volume** within the device and in the reservoirs behind its ports. -/
noncomputable abbrev volume : Measure ℝ³ :=
  MeasureTheory.volume.restrict device.Ω + device.reservoirs.measure

/-- A bounded part of space holds a finite volume of the device. -/
instance : IsLocallyFiniteMeasure device.volume where
  finiteAtNhds x := by
    obtain ⟨s, s_mem, small⟩ :=
      (inferInstance : IsLocallyFiniteMeasure (MeasureTheory.volume.restrict device.Ω)).1 x
    refine ⟨s, s_mem, ?_⟩
    rw [Measure.add_apply]
    exact ENNReal.add_lt_top.mpr ⟨small, measure_lt_top _ _⟩

/-- A bounded device has a finite volume. -/
theorem isFiniteMeasure_volume (bounded : Bornology.IsBounded device.Ω) :
    IsFiniteMeasure device.volume := by
  have : IsFiniteMeasure (MeasureTheory.volume.restrict device.Ω) :=
    ⟨by simpa using bounded.measure_lt_top⟩
  infer_instance

/-- All of it lies in the device or in its boundary. -/
theorem ae_closure : ∀ᵐ x ∂device.volume, x ∈ closure device.Ω :=
  ae_add_measure_iff.mpr ⟨(ae_restrict_mem device.open_Ω.measurableSet).mono fun _ mem =>
    subset_closure mem, device.reservoirs.ae_measure fun j j_mem => by
      obtain ⟨i, mem⟩ := device.reservoirs.mouth_mem j j_mem
      exact frontier_subset_closure (device.port_subset i mem)⟩

/-- No reservoir lies in the fluid. -/
theorem restrict_volume : device.volume.restrict device.Ω =
    MeasureTheory.volume.restrict device.Ω := by
  have none : device.reservoirs.measure device.Ω = 0 := by
    refine measure_eq_zero_iff_ae_notMem.mpr (device.reservoirs.ae_measure fun j j_mem inside => ?_)
    obtain ⟨i, mem⟩ := device.reservoirs.mouth_mem j j_mem
    exact (disjoint_interior_frontier (s := device.Ω)).ne_of_mem
      (device.open_Ω.interior_eq.symm ▸ inside) (device.port_subset i mem) rfl
  rw [Measure.restrict_add, Measure.restrict_restrict_of_subset subset_rfl,
    Measure.restrict_eq_zero.mpr none, add_zero]

/-- What holds almost everywhere in the device does so in the fluid. -/
theorem restrict_le_volume : MeasureTheory.volume.restrict device.Ω ≤ device.volume :=
  Measure.le_add_right le_rfl

/-- **The size of what is zero in the reservoirs** is that over the fluid. -/
theorem eLpNorm_volume {E : Type*} [NormedAddCommGroup E] {f : ℝ³ → E} {p : ENNReal}
    (zero : ∀ᵐ x ∂device.reservoirs.measure, f x = 0) :
    eLpNorm f p device.volume = eLpNorm f p (MeasureTheory.volume.restrict device.Ω) := by
  have measurable := device.open_Ω.measurableSet
  have cut : f =ᵐ[device.volume] device.Ω.indicator f := by
    refine ae_add_measure_iff.mpr ⟨(ae_restrict_mem measurable).mono fun x x_mem =>
      (indicator_of_mem x_mem f).symm, zero.mono fun x none => ?_⟩
    by_cases x_mem : x ∈ device.Ω <;> simp [none, x_mem]
  rw [eLpNorm_congr_ae cut,
    eLpNorm_indicator_eq_eLpNorm_restrict measurable.nullMeasurableSet, restrict_volume]

/-- No reservoir lies in the fluid. -/
theorem ae_reservoirs_notMem : ∀ᵐ x ∂device.reservoirs.measure, x ∉ device.Ω :=
  device.reservoirs.ae_measure fun j j_mem inside => by
    obtain ⟨i, mem⟩ := device.reservoirs.mouth_mem j j_mem
    exact (disjoint_interior_frontier (s := device.Ω)).ne_of_mem
      (device.open_Ω.interior_eq.symm ▸ inside) (device.port_subset i mem) rfl

/-- Outside the fluid there are the reservoirs. -/
theorem restrict_compl_volume : device.volume.restrict device.Ωᶜ = device.reservoirs.measure := by
  have measurable := device.open_Ω.measurableSet
  rw [Measure.restrict_add, Measure.restrict_restrict measurable.compl, compl_inter_self,
    Measure.restrict_empty, zero_add]
  exact Measure.restrict_eq_self_of_ae_mem device.ae_reservoirs_notMem

/-- **The integral of what is zero outside the fluid** is one over the fluid. -/
theorem integral_volume {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ³ → E}
    (zero : ∀ x ∉ device.Ω, f x = 0) : ∫ x, f x ∂device.volume = ∫ x in device.Ω, f x := by
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero zero, restrict_volume]

/-- **An integral over the device** is one over the fluid and a sum over the reservoirs. -/
theorem integral_volume_eq_add {f : ℝ³ → ℝ} (integrable : IntegrableOn f device.Ω) :
    ∫ x, f x ∂device.volume = (∫ x in device.Ω, f x) + ∑ j ∈ device.reservoirs.held,
      device.reservoirs.size j * f (device.reservoirs.mouth j) := by
  rw [integral_add_measure integrable (device.reservoirs.integrable_measure f),
    Reservoirs.integral_measure]

/-- What is small over the device is so in the fluid and in the reservoirs. -/
theorem parts_le_of_volume {f : ℝ³ → ℝ} (integrable : IntegrableOn f device.Ω) {ν : ℝ}
    (le : ∫ x, |f x| ∂device.volume ≤ ν) : (∫ x in device.Ω, |f x|) ≤ ν ∧
      ∑ j ∈ device.reservoirs.held,
        (device.reservoirs.size j : ℝ) * |f (device.reservoirs.mouth j)| ≤ ν := by
  rw [device.integral_volume_eq_add integrable.abs] at le
  have fluid : 0 ≤ ∫ x in device.Ω, |f x| := integral_nonneg fun _ => abs_nonneg _
  have tanks : 0 ≤ ∑ j ∈ device.reservoirs.held,
      (device.reservoirs.size j : ℝ) * |f (device.reservoirs.mouth j)| := by positivity
  constructor <;> linarith

/-- **Where no port opens onto a reservoir** all of the volume lies in the fluid. -/
theorem ae_mem_of_alone (alone : device.reservoirs = .none device.port) :
    ∀ᵐ x ∂device.volume, x ∈ device.Ω :=
  ae_add_measure_iff.mpr ⟨ae_restrict_mem device.open_Ω.measurableSet,
    device.reservoirs.ae_measure fun j j_mem => by simp [alone, Reservoirs.none] at j_mem⟩

/-- Such a device has the volume of its fluid. -/
theorem volume_eq_of_alone (alone : device.reservoirs = .none device.port) :
    device.volume = MeasureTheory.volume.restrict device.Ω := by
  rw [← device.restrict_volume, Measure.restrict_eq_self_of_ae_mem (device.ae_mem_of_alone alone)]

/-- What is measurable in the fluid and zero outside of it is measurable in the device. -/
theorem aestronglyMeasurable_volume {E : Type*} [NormedAddCommGroup E] {f : ℝ³ → E}
    (measurable : AEStronglyMeasurable f (MeasureTheory.volume.restrict device.Ω))
    (zero : ∀ x ∉ device.Ω, f x = 0) : AEStronglyMeasurable f device.volume := by
  have cut : device.Ω.indicator f = f := indicator_eq_self.mpr fun x x_mem => by
    by_contra outside
    exact x_mem (zero x outside)
  rw [← cut, aestronglyMeasurable_indicator_iff device.open_Ω.measurableSet, restrict_volume]
  exact measurable

/-- **The device as the fluid sees it.** The fluid may cross each port at a pressure of its own,
whatever reservoir is behind it. Solutes have as much room as before. -/
abbrev untied : Device σ :=
  { device with reservoirs := { device.reservoirs with behind := fun _ => none } }

/-- **Velocity fields** with their gradients, both square-integrable over the device. -/
abbrev VelocityField :=
  WithLp 2 (Lp ℝ³ 2 device.volume × Lp VelocityGradient 2 device.volume)

/-- **Concentrations** with their gradients, both square-integrable over the device. -/
abbrev SoluteField :=
  WithLp 2 (Lp ℝ 2 device.volume × Lp ℝ³ 2 device.volume)

/-- **Test velocities.** Smooth, incompressible fields that vanish near the wall and cross each
port along its normal. -/
structure IsTestVelocity (φ : ℝ³ → ℝ³) : Prop where
  /-- the field is smooth -/
  smooth : ContDiff ℝ ∞ φ
  /-- the field vanishes far away -/
  compact : HasCompactSupport φ
  /-- the field vanishes near the wall -/
  no_slip : Disjoint (tsupport φ) (closure device.wall)
  /-- the field is incompressible -/
  incompressible : ∀ x ∈ device.Ω, div φ x = 0
  /-- the field crosses each port along the normal -/
  normal : ∀ i, ∀ x ∈ device.port i, ∃ c : ℝ, φ x = c • device.n x

/-- **Test concentrations.** Smooth fields that stand at `level i` near port `i`, and near the ports
of one reservoir at one level, whichever it is. -/
structure IsTestSolute (level : σ → ℝ) (φ : ℝ³ → ℝ) : Prop where
  /-- the field is smooth -/
  smooth : ContDiff ℝ ∞ φ
  /-- the field vanishes far away -/
  compact : HasCompactSupport φ
  /-- the field stands at the level of each port near it, which a reservoir may choose -/
  at_port : ∃ ρ : ℕ → ℝ, ∀ i, ∀ᶠ x in nhdsSet (device.port i),
    φ x = (device.reservoirs.behind i).elim (level i) ρ

namespace IsTestSolute

variable {device} {level : σ → ℝ} {φ : ℝ³ → ℝ}

/-- **A smooth function of a test field** is a test field, if it takes zero to zero. -/
theorem comp (test : device.IsTestSolute level φ) {f : ℝ → ℝ} (smooth : ContDiff ℝ ∞ f)
    (zero : f 0 = 0) : device.IsTestSolute (f ∘ level) (f ∘ φ) where
  smooth := smooth.comp test.smooth
  compact := test.compact.comp_left zero
  at_port := by
    obtain ⟨ρ, at_port⟩ := test.at_port
    refine ⟨f ∘ ρ, fun i => ?_⟩
    filter_upwards [at_port i] with x same
    rw [Function.comp_apply, same]
    cases device.reservoirs.behind i <;> rfl

/-- A smooth field that has one value near every port is a test field. -/
theorem of_const {c : ℝ} (smooth : ContDiff ℝ ∞ φ) (compact : HasCompactSupport φ)
    (same : ∀ i, ∀ᶠ x in nhdsSet (device.port i), φ x = c) :
    device.IsTestSolute (fun _ => c) φ where
  smooth := smooth
  compact := compact
  at_port := ⟨fun _ => c, fun i => (same i).mono fun x eq => eq.trans (by
    cases device.reservoirs.behind i <;> rfl)⟩

end IsTestSolute

/-- **The concentrations a device allows** where port `i` stands at `level i`, unless a
reservoir is behind it: limits of test concentrations, each with its gradient. -/
def solutes (level : σ → ℝ) : Set device.SoluteField :=
  closure {c | ∃ φ, device.IsTestSolute level φ ∧
    c.fst =ᵐ[device.volume] φ ∧ c.snd =ᵐ[device.volume] ∇ φ}

end Device

end MicroSimulator
