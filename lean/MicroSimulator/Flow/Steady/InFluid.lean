module

public import MicroSimulator.Flow.Steady.Driven /- entering -/

/-!
# A flow within the fluid

The volume of a device counts the reservoirs behind its ports, so a flow has a velocity there too.
No law of the fluid says what it is. This module cuts a flow to the fluid, `Device.inFluid`, and
proves that nothing else about it changes. The cut flow still conserves volume,
`inFluid_mem_flows`, and brings in the same through every port, `entering_inFluid`, because the
slope of every field that measures these is nothing in the ports.
-/

@[expose] public section

open MeasureTheory Set
open scoped Gradient RealInnerProductSpace

namespace MicroSimulator.Device

variable {σ : Type*} {device : Device σ}

/-- A field cut to the fluid has a finite energy. -/
theorem memLp_cut (u : Lp ℝ³ 2 device.volume) :
    MemLp (device.Ω.indicator u) 2 device.volume :=
  (Lp.memLp u).indicator device.open_Ω.measurableSet.nullMeasurableSet

variable (device) in
/-- **A field of velocities within the fluid**, and nothing in the reservoirs. -/
noncomputable def inFluid : Lp ℝ³ 2 device.volume →L[ℝ] Lp ℝ³ 2 device.volume :=
  LinearMap.mkContinuous
    { toFun := fun u => (memLp_cut u).toLp
      map_add' := fun u v => by
        rw [← MemLp.toLp_add]
        refine MemLp.toLp_congr _ _ ?_
        filter_upwards [Lp.coeFn_add u v] with x sum
        by_cases x_mem : x ∈ device.Ω
        · simp only [Pi.add_apply, indicator_of_mem x_mem]
          exact sum
        · simp [x_mem]
      map_smul' := fun a u => by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
        refine MemLp.toLp_congr _ _ ?_
        filter_upwards [Lp.coeFn_smul a u] with x scaled
        by_cases x_mem : x ∈ device.Ω
        · simp only [Pi.smul_apply, indicator_of_mem x_mem]
          exact scaled
        · simp [x_mem] }
    1 fun u => by
      rw [one_mul]
      refine Lp.norm_le_norm_of_ae_le ?_
      filter_upwards [(memLp_cut u).coeFn_toLp] with x same
      exact (congrArg norm same).trans_le (norm_indicator_le_norm_self _ _)

/-- It is the field in the fluid. -/
theorem coeFn_inFluid (u : Lp ℝ³ 2 device.volume) :
    device.inFluid u =ᵐ[device.volume] device.Ω.indicator u :=
  (memLp_cut u).coeFn_toLp

/-- It is no larger than the field. -/
theorem norm_inFluid_le (u : Lp ℝ³ 2 device.volume) : ‖device.inFluid u‖ ≤ ‖u‖ := by
  refine Lp.norm_le_norm_of_ae_le ?_
  filter_upwards [coeFn_inFluid u] with x same
  rw [same]
  exact norm_indicator_le_norm_self _ _

/-- In the fluid nothing is cut. -/
theorem inFluid_ae_eq (u : Lp ℝ³ 2 device.volume) :
    device.inFluid u =ᵐ[MeasureTheory.volume.restrict device.Ω] u := by
  have whole := ae_restrict_of_ae (s := device.Ω) (coeFn_inFluid u)
  rw [device.restrict_volume] at whole
  filter_upwards [whole, ae_restrict_mem device.open_Ω.measurableSet] with x same x_mem
  rw [same, indicator_of_mem x_mem]

/-- A field that is nothing outside the fluid is itself. -/
theorem inFluid_eq_self {u : Lp ℝ³ 2 device.volume}
    (still : ∀ᵐ x ∂device.volume, x ∉ device.Ω → u x = 0) : device.inFluid u = u := by
  refine Lp.ext ?_
  filter_upwards [coeFn_inFluid u, still] with x same zero
  rw [same]
  by_cases x_mem : x ∈ device.Ω
  · rw [indicator_of_mem x_mem]
  · rw [indicator_of_notMem x_mem, zero x_mem]

/-- One of two fields may be cut as well as the other. -/
theorem inner_inFluid (u v : Lp ℝ³ 2 device.volume) :
    ⟪device.inFluid u, v⟫ = ⟪u, device.inFluid v⟫ := by
  rw [L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_inFluid u, coeFn_inFluid v] with x first second
  rw [first, second]
  by_cases x_mem : x ∈ device.Ω <;> simp [x_mem]

/-- **A test field has no slope in the reservoirs**, since it has one value near each port. -/
theorem IsTestSolute.ae_gradient_eq_zero {level : σ → ℝ} {φ : ℝ³ → ℝ}
    (test : device.untied.IsTestSolute level φ) :
    ∀ᵐ x ∂device.volume, x ∉ device.Ω → ∇ φ x = 0 := by
  refine ae_add_measure_iff.mpr ⟨(ae_restrict_mem device.open_Ω.measurableSet).mono
    fun x x_mem outside => absurd x_mem outside, device.reservoirs.ae_measure fun j j_mem _ => ?_⟩
  obtain ⟨i, mouth⟩ := device.reservoirs.mouth_mem j j_mem
  obtain ⟨ρ, stands⟩ := test.at_port
  have near := (eventually_nhdsSet_iff_forall.mp (stands i)) _ mouth
  exact (Filter.EventuallyEq.gradient_eq near).trans (gradient_const _ _)

/-- So what it measures of a velocity is an integral over the fluid. -/
theorem IsTestSolute.integral_inner_gradient {level : σ → ℝ} {φ : ℝ³ → ℝ}
    (test : device.untied.IsTestSolute level φ) (u : Lp ℝ³ 2 device.volume) :
    ∫ x, ⟪u x, ∇ φ x⟫ ∂device.volume = ∫ x in device.Ω, ⟪∇ φ x, u x⟫ := by
  rw [← setIntegral_eq_integral_of_ae_compl_eq_zero (s := device.Ω)
    (test.ae_gradient_eq_zero.mono fun x zero x_mem => by rw [zero x_mem, inner_zero_right]),
    device.restrict_volume]
  simp only [real_inner_comm]

/-- **The slope of a field that stands at levels** is nothing in the reservoirs. -/
theorem inFluid_slope {level : σ → ℝ} {q : device.SoluteField}
    (q_mem : q ∈ device.untied.solutes level) : device.inFluid q.snd = q.snd := by
  have closed : IsClosed {q : device.SoluteField | device.inFluid q.snd = q.snd} :=
    isClosed_eq (device.inFluid.continuous.comp (WithLp.continuous_snd 2 _ _))
      (WithLp.continuous_snd 2 _ _)
  refine closed.closure_subset_iff.mpr ?_ q_mem
  rintro q ⟨φ, test, value, slope⟩
  refine inFluid_eq_self ?_
  filter_upwards [slope, test.ae_gradient_eq_zero] with x same zero outside
  rw [same, zero outside]

/-- **A cut flow is a flow.** -/
theorem inFluid_mem_flows {u : Lp ℝ³ 2 device.volume}
    (u_mem : u ∈ device.boundedFlows.topologicalClosure) :
    device.inFluid u ∈ device.boundedFlows.topologicalClosure := by
  refine map_mem_closure device.inFluid.continuous u_mem fun v => ?_
  rintro ⟨⟨U, U_le⟩, passes⟩
  refine ⟨⟨U, ?_⟩, fun w => ?_⟩
  · filter_upwards [coeFn_inFluid v, U_le] with x same le
    rw [same]
    exact (norm_indicator_le_norm_self _ _).trans le
  · have slope : device.inFluid w.1.snd = w.1.snd := inFluid_slope w.2
    rw [inner_inFluid, slope, passes]

/-- **It brings in the same** through every port. -/
theorem entering_inFluid [DecidableEq σ] (i : σ) (u : Lp ℝ³ 2 device.volume) :
    device.entering i (device.inFluid u) = device.entering i u := by
  have slope : device.inFluid (device.mark i).snd = (device.mark i).snd := by
    by_cases stands : (device.untied.solutes (Pi.single i 1)).Nonempty
    · exact inFluid_slope (mark_mem stands)
    · rw [mark, dite_eq_right stands]
      exact map_zero _
  change -⟪(device.mark i).snd, device.inFluid u⟫ = -⟪(device.mark i).snd, u⟫
  rw [← inner_inFluid, slope]

end MicroSimulator.Device
