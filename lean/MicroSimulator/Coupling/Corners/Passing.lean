module

public import MicroSimulator.Coupling.Corners.FaceDefect /- Backs -/
public import MicroSimulator.Coupling.Corners.SmoothFlux /- passes -/
public import MicroSimulator.Coupling.Exchange.Spread /- filled -/
public import MicroSimulator.Transport.Scheme.Exchanged /- sum_sidesOnto_eq -/

/-!
# What crosses the ports of a reservoir on a grid

A flux that crosses the ports of a reservoir is known in the model by its integral with the plug of
the reservoir, a field that is one near its ports and zero near all others. On a grid it is the sum
over the sides of the sites that lie in the ports, `FluidGrid.passesOnto`. For the means of a smooth
flux over the faces the two differ by no more than what the sites leave out of the device,
`IsTestFlux.abs_passes_sub_le`. For the velocities of a solve they differ besides by how far the
solve is from the flow in the mean square, and by what it leaks, `abs_passesOnto_sub_le`.
-/

@[expose] public section

open MeasureTheory Set Topology Matrix
open MicroSimulator.Lattice (Direction)
open scoped ContDiff Gradient RealInnerProductSpace

namespace MicroSimulator

namespace FluidGrid

variable {σ : Type*}

/-- **What velocities carry through the ports of a reservoir** out of the fluid. -/
noncomputable def passesOnto (g : FluidGrid ℝ) (onto : σ → Option ℕ)
    (behind : g.FluidSite → Direction → Behind g.FluidSite σ) (U : g.shape.Face → ℝ) (j : ℕ) : ℝ :=
  (∏ a, g.h a) * ∑ t ∈ sidesOnto onto behind j, g.sideVelocity U t.1 t.2 / g.h t.2.1

variable {device : Device σ} {axis : σ → Fin 3} {g : FluidGrid ℝ} {o : ℝ³}
  {P : σ → ℝ} {held : g.shape.Face → ℝ} {behind : g.FluidSite → Direction → Behind g.FluidSite σ}

/-- **What leaves a site through a side** enters the next. -/
theorem Backs.sideVelocity_back (backs : g.Backs o device behind) (U : g.shape.Face → ℝ)
    {i j : g.FluidSite} {d : Direction} (there : behind i d = .site j) :
    g.sideVelocity U j (d.1, !d.2) = -g.sideVelocity U i d := by
  have sign : Difference.sign (d.1, !d.2) = -Difference.sign d := by
    rcases d with ⟨a, _ | _⟩ <;> simp [Difference.sign]
  simp only [sideVelocity, backs.meet i j d there, sign]
  ring

/-- Nothing leaves through a wall in velocities that respect the grid. -/
theorem Backs.sideVelocity_wall (backs : g.Backs o device behind) {U : g.shape.Face → ℝ}
    (idle : ∀ x, g.carries x = false → U x = 0) {i : g.FluidSite} {d : Direction}
    (here : behind i d = .wall) : g.sideVelocity U i d = 0 := by
  rw [sideVelocity, idle _ ((backs.carries i d).mpr here), mul_zero]

end FluidGrid

namespace Device

variable {σ : Type*} {device : Device σ} {axis : σ → Fin 3} {g : FluidGrid ℝ} {o : ℝ³}
  {P : σ → ℝ} {held : g.shape.Face → ℝ} {behind : g.FluidSite → Direction → Behind g.FluidSite σ}

/-- **A plug as a field**: it is one near the ports of a reservoir and zero near all others. -/
structure IsPlug (device : Device σ) (j : ℕ) (χ : ℝ³ → ℝ) : Prop where
  /-- it is a test field -/
  test : device.IsTestSolute 0 χ
  /-- it is the plug of the reservoir -/
  pair : device.plug j = test.pair
  /-- it is one near its ports, and zero near the others -/
  near : ∀ i, ∀ᶠ x in 𝓝ˢ (device.port i),
    χ x = if device.reservoirs.behind i = some j then 1 else 0

/-- **What passes a reservoir** is the integral of a divergence. -/
theorem IsPlug.passes_eq {j : ℕ} {χ : ℝ³ → ℝ} (plug : device.IsPlug j χ) (Q : ℝ³ → ℝ³) :
    device.passes j Q = ∫ x in device.Ω, χ x * div Q x + ⟪∇ χ x, Q x⟫ := by
  refine integral_congr_ae ?_
  filter_upwards [ae_mono device.restrict_le_volume plug.test.memLp.coeFn_toLp,
    ae_mono device.restrict_le_volume plug.test.memLp_gradient.coeFn_toLp] with x value slope
  have value : (device.plug j).fst x = χ x := by rw [plug.pair]; exact value
  have slope : (device.plug j).snd x = ∇ χ x := by rw [plug.pair]; exact slope
  rw [value, slope]

/-- The divergence of a flux times a field. -/
theorem _root_.MicroSimulator.div_smul_field {χ : ℝ³ → ℝ} {Q : ℝ³ → ℝ³} {x : ℝ³}
    (χ_smooth : DifferentiableAt ℝ χ x) (Q_smooth : DifferentiableAt ℝ Q x) :
    div (fun x => χ x • Q x) x = χ x * div Q x + ⟪∇ χ x, Q x⟫ := by
  have slope : ⟪∇ χ x, Q x⟫ = fderiv ℝ χ x (Q x) := by
    rw [gradient, InnerProductSpace.toDual_symm_apply]
  have parts : fderiv ℝ χ x (Q x) = ∑ i, Q x i * fderiv ℝ χ x (EuclideanSpace.single i 1) := by
    conv_lhs => rw [← (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr (Q x)]
    simp [map_sum]
  rw [slope, parts]
  unfold div
  rw [fderiv_fun_smul χ_smooth Q_smooth, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [mul_comm]

/-- A flux times a plug is a flux. -/
theorem IsPlug.isTestFlux {j : ℕ} {χ : ℝ³ → ℝ} (plug : device.IsPlug j χ) {Q : ℝ³ → ℝ³}
    (test : device.IsTestFlux Q) : device.IsTestFlux fun x => χ x • Q x where
  smooth := plug.test.smooth.smul test.smooth
  compact := HasCompactSupport.smul_left (f := χ) (f' := Q) test.compact
  sealed := test.sealed.mono_left (tsupport_smul_subset_right χ Q)

/-- Means over the faces respect the grid. -/
private theorem faceMean_idle (R : ℝ³ → ℝ³) (x : g.shape.Face) (none : g.carries x = false) :
    g.faceMean o (fun a x => R x a) x = 0 := by
  simp [FluidGrid.faceMean, none]

/-- The sides at the ports of a reservoir carry what the sites give of a flux that is zero in all
other ports. -/
private theorem passesOnto_eq_sum (backs : g.Backs o device behind)
    (back : ∀ i j d, behind i d = .site j → behind j (d.1, !d.2) = .site i) {j : ℕ} {R : ℝ³ → ℝ³}
    (none : ∀ p, device.reservoirs.behind p ≠ some j → ∀ x ∈ device.port p, R x = 0) :
    g.passesOnto device.reservoirs.behind behind (g.faceMean o fun a x => R x a) j =
      (∏ a, g.h a) * ∑ i : g.FluidSite, (g.D *ᵥ g.faceMean o fun a x => R x a) i := by
  have crossing := sum_sidesOnto_eq (onto := device.reservoirs.behind) (behind := behind) (j := j)
    (x := fun i d => g.sideVelocity (g.faceMean o fun a x => R x a) i d / g.h d.1)
    (c := fun _ => 1) back
    (fun i k d there => by simp only [backs.sideVelocity_back _ there, neg_div])
    (fun i d here => by simp only [backs.sideVelocity_wall (faceMean_idle R) here, zero_div])
    fun i d p here => by
      rw [one_mul]
      split_ifs with onto
      · rfl
      · have none : g.faceMean o (fun a x => R x a) (g.sideFace i d) = 0 := by
          unfold FluidGrid.faceMean
          split_ifs
          · refine integral_eq_zero_of_ae (.of_forall fun θ => ?_)
            simp [none p onto _ (backs.port i d p here θ)]
          · rfl
        simp [FluidGrid.sideVelocity, none]
  have still (i : g.FluidSite) (d : Direction) :
      acrossSide behind (fun _ => 1)
        (fun i d => g.sideVelocity (g.faceMean o fun a x => R x a) i d / g.h d.1) i d = 0 := by
    unfold acrossSide
    split <;> simp
  simp only [still, Finset.sum_const_zero, sub_zero, one_mul,
    FluidGrid.sum_sideVelocity_div (faceMean_idle R)] at crossing
  rw [FluidGrid.passesOnto, crossing]

/-- They carry the integral of its divergence over the sites. -/
private theorem passesOnto_eq_integral {R : ℝ³ → ℝ³} (test : device.IsTestFlux R)
    (still : g.IsStillBeside device R)
    (laid : g.IsLaidOver o device axis P held) (h_pos : ∀ a, 0 < g.h a)
    (backs : g.Backs o device behind)
    (back : ∀ i j d, behind i d = .site j → behind j (d.1, !d.2) = .site i) {j : ℕ}
    (none : ∀ p, device.reservoirs.behind p ≠ some j → ∀ x ∈ device.port p, R x = 0) :
    g.passesOnto device.reservoirs.behind behind (g.faceMean o fun a x => R x a) j =
      ∫ x in g.filled o, div R x := by
  have integrable : IntegrableOn (div R) (g.filled o) :=
    (test.continuous_div.integrable_of_hasCompactSupport test.compact_div).integrableOn
  rw [passesOnto_eq_sum backs back none, Finset.mul_sum,
    FluidGrid.integral_filled h_pos integrable]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [laid.D_mulVec_faceMean_apply h_pos (test.smooth.of_le (by simp)) test.compact
      still i.2,
    ← FluidGrid.siteMean_eq h_pos _ test.continuous_div, FluidGrid.siteMean, setAverage_eq,
    FluidGrid.volume_tile h_pos, smul_eq_mul,
    mul_inv_cancel_left₀ (Finset.prod_pos fun a _ => h_pos a).ne']

/-- **A smooth flux passes a reservoir on a grid** as it does in the model, up to what the sites
leave out. -/
theorem IsTestFlux.abs_passes_sub_le {Q : ℝ³ → ℝ³} (test : device.IsTestFlux Q)
    (still : g.IsStillBeside device Q) (bounded : Bornology.IsBounded device.Ω)
    (laid : g.IsLaidOver o device axis P held) (h_pos : ∀ a, 0 < g.h a)
    (backs : g.Backs o device behind)
    (back : ∀ i j d, behind i d = .site j → behind j (d.1, !d.2) = .site i) {j : ℕ} {χ : ℝ³ → ℝ}
    (plug : device.IsPlug j χ) {K : ℝ}
    (K_le : ∀ x ∈ device.Ω, |χ x * div Q x + ⟪∇ χ x, Q x⟫| ≤ K) :
    |device.passes j Q -
        g.passesOnto device.reservoirs.behind behind (g.faceMean o fun a x => Q x a) j| ≤
      K * MeasureTheory.volume.real (device.Ω \ g.filled o) := by
  have R_test := plug.isTestFlux test
  have value {p : σ} {x : ℝ³} (x_mem : x ∈ device.port p) :=
    (eventually_nhdsSet_iff_forall.mp (plug.near p) x x_mem).self_of_nhds
  have div_eq (x : ℝ³) : div (fun x => χ x • Q x) x = χ x * div Q x + ⟪∇ χ x, Q x⟫ :=
    div_smul_field (plug.test.smooth.differentiable (by simp) x)
      (test.smooth.differentiable (by simp) x)
  have integrable : IntegrableOn (div fun x => χ x • Q x) device.Ω :=
    (R_test.continuous_div.integrable_of_hasCompactSupport R_test.compact_div).integrableOn
  have same : g.passesOnto device.reservoirs.behind behind (g.faceMean o fun a x => Q x a) j =
      g.passesOnto device.reservoirs.behind behind
        (g.faceMean o fun a x => (χ x • Q x) a) j := by
    unfold FluidGrid.passesOnto
    refine congrArg _ (Finset.sum_congr rfl fun t t_mem => ?_)
    obtain ⟨p, here, onto⟩ : ∃ p, behind t.1 t.2 = .port p ∧
        device.reservoirs.behind p = some j := by simpa [sidesOnto] using t_mem
    have one (θ) := (value (backs.port _ _ _ here θ)).trans (ite_eq_left onto)
    simp only [FluidGrid.sideVelocity, FluidGrid.faceMean, one, one_smul]
  have none (p : σ) (other : device.reservoirs.behind p ≠ some j) (x : ℝ³)
      (x_mem : x ∈ device.port p) : χ x • Q x = 0 := by
    rw [value x_mem, ite_eq_right other, zero_smul]
  have rest : device.passes j Q - ∫ x in g.filled o, div (fun x => χ x • Q x) x =
      ∫ x in device.Ω \ g.filled o, div (fun x => χ x • Q x) x := by
    rw [plug.passes_eq, setIntegral_sdiff FluidGrid.measurableSet_filled integrable
      (FluidGrid.filled_subset laid.inside)]
    simp only [div_eq]
  rw [same, passesOnto_eq_integral R_test
    (still.smul (plug.test.smooth.differentiable (by simp)) (test.smooth.differentiable (by simp)))
      laid h_pos backs back none, rest]
  exact norm_setIntegral_le_of_norm_le_const (f := div fun x => χ x • Q x)
    ((measure_mono sdiff_subset).trans_lt bounded.measure_lt_top) fun x x_mem => by
      rw [div_eq]
      exact K_le x x_mem.1

/-- **The plugs share their bounds**: their size `X`, their slope `L`, and a distance `ρ` from the
ports within which they stand at one or zero. -/
theorem exists_isPlug (apart : device.reservoirs.AreApart)
    (few : {i | (device.port i).Nonempty}.Finite) (closed : ∀ i, IsCompact (device.port i)) :
    ∃ X ≥ 0, ∃ L ≥ 0, ∃ ρ > 0, ∀ j ∈ device.reservoirs.held, ∃ χ, device.IsPlug j χ ∧
      (∀ x, |χ x| ≤ X) ∧ (∀ x, ‖∇ χ x‖ ≤ L) ∧ (∀ x y, |χ x - χ y| ≤ L * dist x y) ∧
        ∀ p, ∀ x ∈ device.port p, ∀ y, dist y x < ρ →
          χ y = if device.reservoirs.behind p = some j then 1 else 0 := by
  classical
  choose χ test pair near using fun j : device.reservoirs.held => exists_plug apart j.2
  have plug (j) : device.IsPlug j.1 (χ j) := ⟨test j, pair j, near j⟩
  choose X X_le using fun j => (test j).compact.exists_bound_of_continuous
    (test j).smooth.continuous
  have smooth (j) : ContDiff ℝ 1 (χ j) := (test j).smooth.of_le (by simp)
  choose L L_le using fun j => ((test j).compact.fderiv (𝕜 := ℝ)).exists_bound_of_continuous
    ((smooth j).continuous_fderiv one_ne_zero)
  obtain ⟨ρ, ρ_pos, stands⟩ := exists_near_port few closed
    (Q := fun p y => ∀ j, χ j y = if device.reservoirs.behind p = some j.1 then 1 else 0)
      fun p x x_mem => Filter.eventually_all.mpr fun j =>
        (near j p).filter_mono (nhds_le_nhdsSet x_mem)
  have X_le' (j) : X j ≤ ∑ j, |X j| := (le_abs_self _).trans
    (Finset.single_le_sum (f := fun j => |X j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j))
  have L_le' (j) : L j ≤ ∑ j, |L j| := (le_abs_self _).trans
    (Finset.single_le_sum (f := fun j => |L j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j))
  refine ⟨∑ j, |X j|, Finset.sum_nonneg fun _ _ => abs_nonneg _, ∑ j, |L j|,
    Finset.sum_nonneg fun _ _ => abs_nonneg _, ρ, ρ_pos, fun j j_mem =>
      ⟨χ ⟨j, j_mem⟩, plug ⟨j, j_mem⟩, fun x => (X_le _ x).trans (X_le' _), fun x => ?_,
        fun x y => ?_, fun p x x_mem y close => stands p x x_mem y close ⟨j, j_mem⟩⟩⟩
  · rw [gradient, LinearIsometryEquiv.norm_map]
    exact (L_le _ x).trans (L_le' _)
  · have line := convex_univ.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
      (fun w _ => (smooth ⟨j, j_mem⟩).differentiable one_ne_zero w)
        (fun w _ => (L_le _ w).trans (L_le' _)) (mem_univ y) (mem_univ x)
    rwa [dist_eq_norm]

/-- A test velocity is a test flux. -/
theorem IsTestVelocity.isTestFlux {ψ : ℝ³ → ℝ³} (test : device.IsTestVelocity ψ) :
    device.IsTestFlux ψ := ⟨test.smooth, test.compact, test.no_slip⟩

/-- **What a test velocity passes** is what it makes of the slope of the plug. -/
theorem IsTestVelocity.passes_eq {ψ : ℝ³ → ℝ³} (test : device.IsTestVelocity ψ) (j : ℕ) :
    device.passes j ψ = ⟪(device.plug j).snd, test.toMotion.fst⟫ := by
  have measurable := device.open_Ω.measurableSet
  have same : (fun x => ⟪(device.plug j).snd x, test.toMotion.fst x⟫) =ᵐ[device.volume]
      device.Ω.indicator fun x => ⟪(device.plug j).snd x, ψ x⟫ := by
    filter_upwards [test.coeFn_fst] with x pace
    rw [pace]
    by_cases x_mem : x ∈ device.Ω <;> simp [x_mem]
  rw [L2.inner_def, integral_congr_ae same, integral_indicator measurable, restrict_volume, passes]
  refine setIntegral_congr_fun measurable fun x x_mem => ?_
  simp [test.incompressible x x_mem]

/-- **What the velocities of a solve carry through the ports of a reservoir** is near what the flow
does, by what the solve leaks, by how far it is from a test velocity `ψ` in the mean square, and by
what the sites leave out. -/
theorem IsPlug.abs_passesOnto_sub_le {j : ℕ} {χ : ℝ³ → ℝ} (plug : device.IsPlug j χ) {X L : ℝ}
    (χ_le : ∀ x, |χ x| ≤ X) (slope_le : ∀ x, ‖∇ χ x‖ ≤ L) (L_nonneg : 0 ≤ L)
    (steady : ∀ x y, |χ x - χ y| ≤ L * dist x y) (bounded : Bornology.IsBounded device.Ω)
    (laid : g.IsLaidOver o device axis P held) (h_pos : ∀ a, 0 < g.h a)
    (backs : g.Backs o device behind)
    (back : ∀ i j d, behind i d = .site j → behind j (d.1, !d.2) = .site i)
    (stands : ∀ p, ∀ x ∈ device.port p, ∀ y, dist y x ≤ ∑ a, g.h a →
      χ y = if device.reservoirs.behind p = some j then 1 else 0)
    {U : g.shape.Face → ℝ} (idle : ∀ x, g.carries x = false → U x = 0) {ψ : ℝ³ → ℝ³}
    (test : device.IsTestVelocity ψ) (still : g.IsStillBeside device ψ) {A Y : ℝ}
    (pace_le : ∀ x, ‖ψ x‖ ≤ A)
    (pace : (∏ a, g.h a) * ∑ x, (U x - g.faceMean o (fun a x => ψ x a) x) ^ 2 ≤ Y) :
    |g.passesOnto device.reservoirs.behind behind U j -
        ⟪(device.plug j).snd, test.toMotion.fst⟫| ≤
      X * ((∏ a, g.h a) * ∑ i : g.FluidSite, |(g.D *ᵥ U) i|) +
        L * √(3 * MeasureTheory.volume.real device.Ω * Y) +
          L * A * MeasureTheory.volume.real (device.Ω \ g.filled o) := by
  set V := ∏ a, g.h a
  have V_pos : 0 < V := Finset.prod_pos fun a _ => h_pos a
  set Ψ := g.faceMean o fun a x => ψ x a
  let e (x : g.shape.Face) : ℝ := U x - Ψ x
  have Ψ_idle := faceMean_idle (g := g) (o := o) ψ
  have e_idle (x) (none : g.carries x = false) : e x = 0 := by
    simp only [e, idle x none, Ψ, Ψ_idle x none, sub_zero]
  have smooth := test.isTestFlux.abs_passes_sub_le still bounded laid h_pos backs back plug
    (K := L * A) fun x x_mem => by
      rw [test.incompressible x x_mem, mul_zero, zero_add]
      exact (abs_real_inner_le_norm _ _).trans
        (mul_le_mul (slope_le x) (pace_le x) (norm_nonneg _) L_nonneg)
  rw [test.passes_eq, abs_sub_comm] at smooth
  have crossing := sum_sidesOnto_eq (onto := device.reservoirs.behind) (behind := behind) (j := j)
    (x := fun i d => g.sideVelocity e i d / g.h d.1) (c := fun i => χ (g.centerOf o i)) back
    (fun i k d there => by simp only [backs.sideVelocity_back _ there, neg_div])
    (fun i d here => by simp only [backs.sideVelocity_wall e_idle here, zero_div])
    fun i d p here => by
      have close : dist (g.centerOf o i) (g.onFace o (g.sideFace i d) FluidGrid.middle) ≤
          ∑ a, g.h a := FluidGrid.dist_le_of_mem_closure_tile h_pos
        (FluidGrid.placeIn_mem_closure_tile h_pos i.1 _)
          (FluidGrid.onFace_sideOf_mem h_pos i.1 d FluidGrid.middle)
      rw [stands p _ (backs.port i d p here _) _ close]
      split_ifs <;> simp
  have leaks (i : g.FluidSite) : ∑ d, g.sideVelocity e i d / g.h d.1 = (g.D *ᵥ U) i := by
    rw [FluidGrid.sum_sideVelocity_div e_idle, show e = U - Ψ from rfl, mulVec_sub,
      laid.D_mulVec_faceMean h_pos test still, sub_zero]
  simp only [leaks] at crossing
  -- the plug changes little from one site to the next
  have across (i : g.FluidSite) (d : Direction) : |acrossSide behind (fun i => χ (g.centerOf o i))
      (fun i d => g.sideVelocity e i d / g.h d.1) i d| ≤ L / 2 * |e (g.sideFace i d)| := by
    unfold acrossSide
    rcases here : behind i d with k | p | _
    · have h := h_pos d.1
      have sign : |Difference.sign d| = 1 := by
        rcases d with ⟨a, _ | _⟩ <;> simp [Difference.sign]
      have apart : dist (g.centerOf o i) (g.centerOf o k) = g.h d.1 := by
        have step := backs.step i k d here FluidGrid.middle
        change g.centerOf o k = along (g.centerOf o i) d (g.h d.1) at step
        rw [dist_comm, step, dist_along, abs_of_pos h]
      have change := steady (g.centerOf o i) (g.centerOf o k)
      rw [apart] at change
      have side : |g.sideVelocity e i d| = |e (g.sideFace i d)| := by
        rw [FluidGrid.sideVelocity, abs_mul, sign, one_mul]
      change |(χ (g.centerOf o i) - χ (g.centerOf o k)) / 2 * (g.sideVelocity e i d / g.h d.1)| ≤ _
      rw [abs_mul, abs_div, abs_div, side, abs_of_pos h, abs_two]
      calc _ ≤ L * g.h d.1 / 2 * (|e (g.sideFace i d)| / g.h d.1) := by gcongr
        _ = _ := by field_simp
    · simpa using by positivity
    · simpa using by positivity
  let sides (i : g.FluidSite) : ℝ := ∑ d, |e (g.sideFace i d)|
  have total : V * ∑ i, sides i ≤ √(12 * MeasureTheory.volume.real device.Ω * Y) := by
    refine Real.le_sqrt_of_sq_le ?_
    have six : ((Finset.univ : Finset Direction).card : ℝ) = 6 := by
      simp [Direction, Fintype.card_prod]
    have each (i) : sides i ^ 2 ≤ 6 * ∑ d, e (g.sideFace i d) ^ 2 := by
      have := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun d => |e (g.sideFace i d)|)
      rw [six] at this
      simpa only [sq_abs] using this
    have squares : ∑ i, sides i ^ 2 ≤ 12 * ∑ x, e x ^ 2 := by
      refine (Finset.sum_le_sum fun i _ => each i).trans ?_
      rw [← Finset.mul_sum]
      have := FluidGrid.sum_sideFace_le (g := g) (f := fun x => e x ^ 2) fun x => sq_nonneg _
      linarith
    have cauchy := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := sides)
    have card := FluidGrid.prod_mul_card_le laid bounded h_pos
    rw [Finset.card_univ] at cauchy
    have sum_nonneg : 0 ≤ ∑ x, e x ^ 2 := Finset.sum_nonneg fun x _ => sq_nonneg _
    calc (V * ∑ i, sides i) ^ 2 = V ^ 2 * (∑ i, sides i) ^ 2 := by ring
      _ ≤ V ^ 2 * (Fintype.card g.FluidSite * (12 * ∑ x, e x ^ 2)) :=
          mul_le_mul_of_nonneg_left (cauchy.trans
            (mul_le_mul_of_nonneg_left squares (Nat.cast_nonneg _))) (sq_nonneg V)
      _ = V * Fintype.card g.FluidSite * (12 * (V * ∑ x, e x ^ 2)) := by ring
      _ ≤ MeasureTheory.volume.real device.Ω * (12 * Y) :=
          mul_le_mul card (by linarith) (by positivity) measureReal_nonneg
      _ = _ := by ring
  have half : √(12 * MeasureTheory.volume.real device.Ω * Y) =
      2 * √(3 * MeasureTheory.volume.real device.Ω * Y) := by
    rw [show 12 * MeasureTheory.volume.real device.Ω * Y =
      2 ^ 2 * (3 * MeasureTheory.volume.real device.Ω * Y) by ring, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq zero_le_two]
  have gap : |g.passesOnto device.reservoirs.behind behind U j -
      g.passesOnto device.reservoirs.behind behind Ψ j| ≤
        X * (V * ∑ i : g.FluidSite, |(g.D *ᵥ U) i|) + L / 2 * (V * ∑ i, sides i) := by
    have split : g.passesOnto device.reservoirs.behind behind U j -
        g.passesOnto device.reservoirs.behind behind Ψ j =
          V * ∑ t ∈ sidesOnto device.reservoirs.behind behind j,
            g.sideVelocity e t.1 t.2 / g.h t.2.1 := by
      simp only [FluidGrid.passesOnto, FluidGrid.sideVelocity, e, mul_sub, sub_div,
        Finset.sum_sub_distrib, V]
    rw [split, crossing, abs_mul, abs_of_pos V_pos]
    have one : |∑ i : g.FluidSite, χ (g.centerOf o i) * (g.D *ᵥ U) i| ≤
        X * ∑ i : g.FluidSite, |(g.D *ᵥ U) i| := by
      rw [Finset.mul_sum]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (χ_le _) (abs_nonneg _)
    have two : |∑ i, ∑ d, acrossSide behind (fun i => χ (g.centerOf o i))
        (fun i d => g.sideVelocity e i d / g.h d.1) i d| ≤ L / 2 * ∑ i, sides i := by
      simp only [sides, Finset.mul_sum]
      exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ =>
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun d _ => across i d))
    have both := mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add one two)) V_pos.le
    linarith
  have scaled := mul_le_mul_of_nonneg_left (total.trans_eq half) (by positivity : 0 ≤ L / 2)
  linarith [abs_sub_le (g.passesOnto device.reservoirs.behind behind U j)
    (g.passesOnto device.reservoirs.behind behind Ψ j)
    ⟪(device.plug j).snd, test.toMotion.fst⟫]

/-- **What the velocities of a solve let run over from the reservoirs** is near what the flow does,
by what the solve leaks, by how far it is from a test velocity in the mean square, by what the sites
leave out, and by how far this velocity is from the flow. -/
theorem exists_overflow_near (apart : device.reservoirs.AreApart)
    (few : {i | (device.port i).Nonempty}.Finite) (closed : ∀ i, IsCompact (device.port i))
    (bounded : Bornology.IsBounded device.Ω) : ∃ K ≥ 0, ∃ ρ > 0, ∀ {g : FluidGrid ℝ} {o : ℝ³}
      {axis : σ → Fin 3} {P : σ → ℝ} {held : g.shape.Face → ℝ}
      {behind : g.FluidSite → Direction → Behind g.FluidSite σ}, (∀ a, 0 < g.h a) →
        ∑ a, g.h a ≤ ρ → g.IsLaidOver o device axis P held → g.Backs o device behind →
        (∀ i j d, behind i d = .site j → behind j (d.1, !d.2) = .site i) →
        ∀ {U : g.shape.Face → ℝ}, (∀ x, g.carries x = false → U x = 0) → ∀ {ψ : ℝ³ → ℝ³}
          (test : device.IsTestVelocity ψ), g.IsStillBeside device ψ → ∀ {A Y : ℝ},
          (∀ x, ‖ψ x‖ ≤ A) →
          (∏ a, g.h a) * ∑ x, (U x - g.faceMean o (fun a x => ψ x a) x) ^ 2 ≤ Y →
          ∀ u : Lp ℝ³ 2 device.volume, ∀ j ∈ device.reservoirs.held,
            |device.reservoirs.renewal j + g.passesOnto device.reservoirs.behind behind U j /
                device.reservoirs.size j - overflowFrom u j| ≤
              K * ((∏ a, g.h a) * ∑ i : g.FluidSite, |(g.D *ᵥ U) i| + √Y +
                A * MeasureTheory.volume.real (device.Ω \ g.filled o) +
                  ‖test.toMotion.fst - device.inFluid u‖) := by
  obtain ⟨X, X_nonneg, L, L_nonneg, ρ, ρ_pos, plugs⟩ := exists_isPlug apart few closed
  let B : ℝ := X + L * √(3 * MeasureTheory.volume.real device.Ω) + L +
    ∑ j ∈ device.reservoirs.held, ‖(device.plug j).snd‖
  let I : ℝ := ∑ j ∈ device.reservoirs.held, (device.reservoirs.size j : ℝ)⁻¹
  refine ⟨I * B, by positivity, ρ / 2, by positivity, fun {g o axis P held behind} h_pos h_le laid
    backs back {U} idle {ψ} test still {A Y} pace_le pace u j j_mem => ?_⟩
  obtain ⟨χ, plug, χ_le, slope_le, steady, stands⟩ := plugs j j_mem
  have size_pos : 0 < (device.reservoirs.size j : ℝ) :=
    NNReal.coe_pos.mpr (device.reservoirs.size_pos j j_mem)
  have near := plug.abs_passesOnto_sub_le χ_le slope_le L_nonneg steady bounded laid h_pos backs
    back (fun p x x_mem y close => stands p x x_mem y (by linarith)) idle test still pace_le pace
  have cut : ⟪(device.plug j).snd, device.inFluid u⟫ = ⟪(device.plug j).snd, u⟫ := by
    rw [← inner_inFluid, inFluid_eq_self]
    refine ae_add_measure_iff.mpr ⟨?_, ?_⟩
    · filter_upwards [ae_restrict_mem device.open_Ω.measurableSet] with x x_mem outside
      exact absurd x_mem outside
    · obtain ⟨φ, test, pair, -⟩ := exists_plug apart j_mem
      rw [pair]
      filter_upwards [mem_levelFields.mp (test.pair_mem_levelFields apart)] with x flat _
      exact flat
  have moved := abs_real_inner_le_norm (device.plug j).snd (test.toMotion.fst - device.inFluid u)
  rw [inner_sub_right, cut] at moved
  have split : device.reservoirs.renewal j + g.passesOnto device.reservoirs.behind behind U j /
      device.reservoirs.size j - overflowFrom u j = (device.reservoirs.size j : ℝ)⁻¹ *
        ((g.passesOnto device.reservoirs.behind behind U j -
          ⟪(device.plug j).snd, test.toMotion.fst⟫) +
            (⟪(device.plug j).snd, test.toMotion.fst⟫ - ⟪(device.plug j).snd, u⟫)) := by
    rw [overflowFrom, drawnFrom]
    ring
  have inverse : (device.reservoirs.size j : ℝ)⁻¹ ≤ I :=
    Finset.single_le_sum (f := fun j => (device.reservoirs.size j : ℝ)⁻¹)
      (fun _ _ => by positivity) j_mem
  have own : ‖(device.plug j).snd‖ ≤ ∑ j ∈ device.reservoirs.held, ‖(device.plug j).snd‖ :=
    Finset.single_le_sum (f := fun j => ‖(device.plug j).snd‖) (fun _ _ => norm_nonneg _) j_mem
  rw [split, abs_mul, abs_of_pos (inv_pos.mpr size_pos), mul_assoc]
  have sum_nonneg : 0 ≤ (∏ a, g.h a) * ∑ i : g.FluidSite, |(g.D *ᵥ U) i| :=
    mul_nonneg (Finset.prod_nonneg fun a _ => (h_pos a).le)
      (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  have A_nonneg : 0 ≤ A := (norm_nonneg _).trans (pace_le 0)
  have rest_nonneg : 0 ≤ A * MeasureTheory.volume.real (device.Ω \ g.filled o) :=
    mul_nonneg A_nonneg measureReal_nonneg
  set W := ∑ j ∈ device.reservoirs.held, ‖(device.plug j).snd‖
  have W_nonneg : 0 ≤ W := Finset.sum_nonneg fun _ _ => norm_nonneg _
  set s := (∏ a, g.h a) * ∑ i : g.FluidSite, |(g.D *ᵥ U) i|
  set r := A * MeasureTheory.volume.real (device.Ω \ g.filled o) with r_eq
  set m := ‖test.toMotion.fst - device.inFluid u‖
  have m_nonneg : 0 ≤ m := norm_nonneg _
  have root := Real.sqrt_nonneg Y
  refine mul_le_mul inverse ((abs_add_le _ _).trans ((add_le_add near moved).trans ?_))
    (abs_nonneg _) (Finset.sum_nonneg fun _ _ => by positivity)
  rw [Real.sqrt_mul (by positivity) Y, mul_assoc L A, ← r_eq, ← mul_assoc L]
  set Z := L * √(3 * MeasureTheory.volume.real device.Ω)
  have Z_nonneg : 0 ≤ Z := by positivity
  have last := mul_le_mul_of_nonneg_right own m_nonneg
  have h₁ : X * s ≤ B * s := mul_le_mul_of_nonneg_right (by simp only [B]; linarith) sum_nonneg
  have h₂ : Z * √Y ≤ B * √Y := mul_le_mul_of_nonneg_right (by simp only [B]; linarith) root
  have h₃ : L * r ≤ B * r := mul_le_mul_of_nonneg_right (by simp only [B]; linarith) rest_nonneg
  have h₄ : W * m ≤ B * m := mul_le_mul_of_nonneg_right (by simp only [B]; linarith) m_nonneg
  linarith

end Device

end MicroSimulator
