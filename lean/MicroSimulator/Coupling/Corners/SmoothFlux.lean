module

public import MicroSimulator.Coupling.Corners.Tight /- IsTight, IsTestFlux -/
public import MicroSimulator.Flow.Stokes.Sheltered /- setIntegral_mul_div_add_eq_zero -/
public import MicroSimulator.Transport.Signals.Flows /- differences_induction -/

/-!
# Smooth fluxes come near every flux that balances

A signal at a corner has a flux `q` that is only square-integrable, and what is made less what
gathers of it, `f`, balances the flux in the sense of integrals,

  `∫ f w + ⟪q, ∇w⟫ = 0`   for each difference `w` of concentrations.

This module proves that smooth fluxes `Q` that vanish near the walls come near such a pair, with
their divergences near `f`, in a tight device without reservoirs, `mem_closure_smoothFluxes`. A
scheme on a grid can then be compared with `Q`, whose divergence over a site is what crosses the
sides of the site.

The proof is by projection. What is orthogonal to all pairs `(div Q, Q)` is a field with a weak
gradient that is weakly zero in the ports, so in a tight device it is a difference of
concentrations, and the pair `(f, q)` is orthogonal to those.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal Gradient RealInnerProductSpace

namespace MicroSimulator.Device

variable {σ : Type*} {device : Device σ}

namespace IsTestFlux

variable {Q Q' : ℝ³ → ℝ³}

/-- No flux is a test flux. -/
theorem zero : device.IsTestFlux 0 where
  smooth := contDiff_const
  compact := .zero
  sealed := by simp

/-- Test fluxes add. -/
theorem add (test : device.IsTestFlux Q) (test' : device.IsTestFlux Q') :
    device.IsTestFlux (Q + Q') where
  smooth := test.smooth.add test'.smooth
  compact := test.compact.add test'.compact
  sealed := (test.sealed.union_left test'.sealed).mono_left (tsupport_add Q Q')

/-- So do their multiples. -/
theorem const_smul (test : device.IsTestFlux Q) (a : ℝ) : device.IsTestFlux (a • Q) where
  smooth := test.smooth.const_smul a
  compact := test.compact.smul_left (f := fun _ => a)
  sealed := test.sealed.mono_left (closure_mono (Function.support_const_smul_subset a Q))

/-- The divergence is continuous. -/
theorem continuous_div (test : device.IsTestFlux Q) : Continuous (div Q) := by
  unfold div
  refine continuous_finsetSum _ fun i _ => (PiLp.continuous_apply 2 _ i).comp ?_
  exact (test.smooth.continuous_fderiv (by simp)).clm_apply continuous_const

/-- It vanishes far away. -/
theorem compact_div (test : device.IsTestFlux Q) : HasCompactSupport (div Q) :=
  (test.compact.fderiv (𝕜 := ℝ)).comp_left
    (g := fun L : ℝ³ →L[ℝ] ℝ³ => ∑ i, L (EuclideanSpace.single i 1) i) (by simp)

/-- The flux is square-integrable. -/
theorem memLp (test : device.IsTestFlux Q) : MemLp Q 2 device.volume :=
  test.smooth.continuous.memLp_of_hasCompactSupport test.compact

/-- So is its divergence. -/
theorem memLp_div (test : device.IsTestFlux Q) : MemLp (div Q) 2 device.volume :=
  test.continuous_div.memLp_of_hasCompactSupport test.compact_div

/-- It is zero on the walls. -/
theorem eq_zero (test : device.IsTestFlux Q) {x : ℝ³} (x_mem : x ∈ closure device.wall) :
    Q x = 0 :=
  image_eq_zero_of_notMem_tsupport fun near => disjoint_left.mp test.sealed near x_mem

end IsTestFlux

variable (device) in
/-- **The pairs of a divergence and the smooth flux that it is of.** -/
noncomputable def smoothFluxes : Submodule ℝ device.SoluteField where
  carrier := {E | ∃ Q, device.IsTestFlux Q ∧ E.fst =ᵐ[device.volume] div Q ∧
    E.snd =ᵐ[device.volume] Q}
  zero_mem' := by
    refine ⟨0, .zero, (Lp.coeFn_zero _ _ _).trans (.of_forall fun x => ?_), Lp.coeFn_zero _ _ _⟩
    simp [div]
  add_mem' := by
    rintro E E' ⟨Q, test, first, second⟩ ⟨Q', test', first', second'⟩
    refine ⟨Q + Q', test.add test', ?_, ?_⟩
    · filter_upwards [first, first', Lp.coeFn_add E.fst E'.fst] with x same same' sum
      refine sum.trans ?_
      rw [Pi.add_apply, same, same']
      exact (div_add (test.smooth.differentiable (by simp) x)
        (test'.smooth.differentiable (by simp) x)).symm
    · filter_upwards [second, second', Lp.coeFn_add E.snd E'.snd] with x same same' sum
      refine sum.trans ?_
      rw [Pi.add_apply, same, same', Pi.add_apply]
  smul_mem' := by
    rintro a E ⟨Q, test, first, second⟩
    refine ⟨a • Q, test.const_smul a, ?_, ?_⟩
    · filter_upwards [first, Lp.coeFn_smul a E.fst] with x same scaled
      refine scaled.trans ?_
      rw [Pi.smul_apply, same]
      exact (div_const_smul a (test.smooth.differentiable (by simp) x)).symm
    · filter_upwards [second, Lp.coeFn_smul a E.snd] with x same scaled
      refine scaled.trans ?_
      rw [Pi.smul_apply, same, Pi.smul_apply]

/-- Without reservoirs the volume of a device is that of its fluid. -/
theorem volume_of_alone (alone : device.reservoirs = .none device.port) :
    device.volume = MeasureTheory.volume.restrict device.Ω := by
  have none : device.reservoirs.measure = 0 := by
    refine (Measure.measure_univ_eq_zero).mp ?_
    rw [measure_eq_zero_iff_ae_notMem]
    exact device.reservoirs.ae_measure fun j j_mem => by simp [alone, Reservoirs.none] at j_mem
  rw [Device.volume, none, add_zero]

/-- **A test flux with its divergence.** -/
noncomputable def IsTestFlux.pair {Q : ℝ³ → ℝ³} (test : device.IsTestFlux Q) :
    device.SoluteField :=
  WithLp.toLp 2 (test.memLp_div.toLp, test.memLp.toLp)

/-- What a test flux makes of a field is an integral over the fluid. -/
theorem IsTestFlux.inner_pair {Q : ℝ³ → ℝ³} (test : device.IsTestFlux Q)
    (alone : device.reservoirs = .none device.port) (W : device.SoluteField) :
    ⟪test.pair, W⟫ = ∫ x in device.Ω, W.fst x * div Q x + ⟪W.snd x, Q x⟫ := by
  change ⟪test.pair.fst, W.fst⟫ + ⟪test.pair.snd, W.snd⟫ = _
  rw [L2.inner_def, L2.inner_def, ← integral_add (L2.integrable_inner (𝕜 := ℝ) _ _)
    (L2.integrable_inner (𝕜 := ℝ) _ _), ← volume_of_alone alone]
  refine integral_congr_ae ?_
  filter_upwards [test.memLp_div.coeFn_toLp, test.memLp.coeFn_toLp] with x x_eq x_eq'
  change ⟪(test.memLp_div.toLp : ℝ³ → ℝ) x, W.fst x⟫ + ⟪(test.memLp.toLp : ℝ³ → ℝ³) x, _⟫ = _
  rw [x_eq, x_eq', real_inner_comm (W.snd x)]
  simp

/-- **A difference of concentrations is weakly zero in the ports**, with its gradient. -/
theorem vanishesWeakly_of_mem (alone : device.reservoirs = .none device.port)
    {W : device.SoluteField} (W_mem : W ∈ device.differences) :
    device.VanishesWeakly W.fst W.snd := by
  intro Q test
  rw [← test.inner_pair alone]
  refine differences_induction (P := fun w => ⟪test.pair, w.1⟫ = 0)
    (isClosed_eq (continuous_const.inner continuous_subtype_val) continuous_const)
    (fun φ test' => ?_) ⟨W, W_mem⟩
  change ⟪test.pair, test'.pair⟫ = 0
  rw [test.inner_pair alone, ← volume_of_alone alone]
  refine Eq.trans (integral_congr_ae ?_) (Eq.trans (by rw [volume_of_alone alone])
    (setIntegral_mul_div_add_eq_zero (device := device) test.smooth test.compact test'.smooth
      fun x x_mem => ?_))
  · filter_upwards [test'.memLp.coeFn_toLp, test'.memLp_gradient.coeFn_toLp] with x x_eq x_eq'
    change (test'.memLp.toLp : ℝ³ → ℝ) x * _ +
      ⟪(test'.memLp_gradient.toLp : ℝ³ → ℝ³) x, _⟫ = _
    rw [x_eq, x_eq', real_inner_comm]
  · by_cases port : x ∈ ⋃ i, device.port i
    · obtain ⟨i, port⟩ := mem_iUnion.mp port
      obtain ⟨ρ, at_port⟩ := test'.at_port
      refine .inl ((Filter.eventually_iff_exists_mem.mp (at_port i)).elim fun U U_mem => ?_)
      filter_upwards [mem_nhdsSet_iff_forall.mp U_mem.1 x port] with y y_mem
      rw [U_mem.2 y y_mem]
      simp [alone, Reservoirs.none]
    · exact .inr (notMem_tsupport_iff_eventuallyEq.mp fun near =>
        disjoint_left.mp test.sealed near (subset_closure ⟨x_mem, port⟩))

/-- **In a tight device a field with a weak gradient is near a test field**, which is no larger. -/
theorem IsTight.exists_near (tight : device.IsTight)
    (alone : device.reservoirs = .none device.port) {W : device.SoluteField}
    (vanishes : device.VanishesWeakly W.fst W.snd) {ε : ℝ} (ε_pos : 0 < ε) :
    ∃ (φ : ℝ³ → ℝ) (test : device.IsTestSolute 0 φ), ‖test.pair - W‖ < ε ∧
      ∀ M ≥ 0, (∀ᵐ x ∂device.volume, |W.fst x| ≤ M) → ∀ x, |φ x| ≤ M := by
  have same := volume_of_alone alone
  obtain ⟨φ, test, value, slope, no_larger⟩ := tight W.fst W.snd (same ▸ Lp.memLp W.fst)
    (same ▸ Lp.memLp W.snd) vanishes (ENNReal.ofReal (ε / 3)) (by simpa using ε_pos)
  refine ⟨φ, test, ?_, fun M M_nonneg le => no_larger M M_nonneg (same ▸ le)⟩
  have near {F : Type} [NormedAddCommGroup F] (A B : Lp F 2 device.volume) {f : ℝ³ → F}
      (f_eq : B =ᵐ[device.volume] f) (le : eLpNorm (fun x => f x - A x) 2
        (MeasureTheory.volume.restrict device.Ω) ≤ ENNReal.ofReal (ε / 3)) :
      ‖B - A‖ ≤ ε / 3 := by
    rw [Lp.norm_def]
    refine ENNReal.toReal_le_of_le_ofReal (by positivity) (le_of_eq_of_le ?_ le)
    rw [← same]
    refine eLpNorm_congr_ae ?_
    filter_upwards [Lp.coeFn_sub B A, f_eq] with x split at_x
    rw [split, Pi.sub_apply, at_x]
  have one := near W.fst test.pair.fst test.memLp.coeFn_toLp value
  have two := near W.snd test.pair.snd test.memLp_gradient.coeFn_toLp slope
  have parts (A : device.SoluteField) : ‖A‖ ≤ ‖A.fst‖ + ‖A.snd‖ := by
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    rw [WithLp.prod_norm_sq_eq_of_L2]
    nlinarith [norm_nonneg A.fst, norm_nonneg A.snd]
  refine (parts _).trans_lt ((add_le_add one two).trans_lt ?_)
  linarith

/-- **In a tight device a field with a weak gradient is a difference of concentrations.** -/
theorem IsTight.mem_differences (tight : device.IsTight)
    (alone : device.reservoirs = .none device.port) {W : device.SoluteField}
    (vanishes : device.VanishesWeakly W.fst W.snd) : W ∈ device.differences := by
  refine Metric.mem_closure_iff.mpr fun ε ε_pos => ?_
  obtain ⟨φ, test, near, -⟩ := tight.exists_near alone vanishes ε_pos
  refine ⟨test.pair, ⟨φ, test, test.memLp.coeFn_toLp, test.memLp_gradient.coeFn_toLp⟩, ?_⟩
  rwa [dist_comm, dist_eq_norm]

/-- **Smooth fluxes come near a flux that balances**, with their divergences, in a tight device
without reservoirs. -/
theorem IsTight.mem_closure_smoothFluxes (tight : device.IsTight)
    (alone : device.reservoirs = .none device.port) {E : device.SoluteField}
    (balance : ∀ w ∈ device.differences, ⟪E, w⟫ = 0) :
    E ∈ device.smoothFluxes.topologicalClosure := by
  rw [← Submodule.orthogonal_orthogonal_eq_closure]
  refine (Submodule.mem_orthogonal _ _).mpr fun W W_mem => ?_
  rw [real_inner_comm]
  refine balance W (tight.mem_differences alone fun Q test => ?_)
  rw [← test.inner_pair alone]
  exact (Submodule.mem_orthogonal _ _).mp W_mem _
    ⟨Q, test, test.memLp_div.coeFn_toLp, test.memLp.coeFn_toLp⟩

/-- **A flux that balances is near a test flux**, with its divergence. -/
theorem IsTight.exists_flux_near (tight : device.IsTight)
    (alone : device.reservoirs = .none device.port) {E : device.SoluteField}
    (balance : ∀ w ∈ device.differences, ⟪E, w⟫ = 0) {ε : ℝ} (ε_pos : 0 < ε) :
    ∃ (Q : ℝ³ → ℝ³) (test : device.IsTestFlux Q), ‖test.pair - E‖ < ε := by
  obtain ⟨F, ⟨Q, test, first, second⟩, near⟩ :=
    Metric.mem_closure_iff.mp (tight.mem_closure_smoothFluxes alone balance) ε ε_pos
  have same : F = test.pair := (WithLp.equiv 2 _).injective (Prod.ext
    (Lp.ext (first.trans test.memLp_div.coeFn_toLp.symm))
      (Lp.ext (second.trans test.memLp.coeFn_toLp.symm)))
  exact ⟨Q, test, by rwa [← same, ← dist_eq_norm, dist_comm]⟩

end MicroSimulator.Device
