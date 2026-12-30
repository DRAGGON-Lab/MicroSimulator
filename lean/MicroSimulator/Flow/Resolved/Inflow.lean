module

public import MicroSimulator.Flow.Resolved.Fills /- Fills -/
public import MicroSimulator.Flow.Resolved.Forcing /- force -/

/-!
# What comes in through a port of a grid

A port that states a speed takes whatever pressure delivers it. A solve is then known by what it
brings in through the port, `FluidGrid.inflow`: the velocities of the faces that lie in the port,
times their area, into the device. It is also the work that a unit pressure in the port does on the
velocities, `Fills.work_held`. So a pressure does no work on velocities that bring in nothing.

The means of a test velocity over the faces bring in exactly what the velocity does, on a grid of
any spacing, `Fills.inflow_faceMean`. By the divergence theorem both are the integral of the
velocity against the slope of a field that is one in the port and zero in the others.
-/

@[expose] public section

open MeasureTheory Set Matrix
open scoped ContDiff Gradient RealInnerProductSpace

/-- The unit interval. -/
local notation "I" => unitInterval

namespace MicroSimulator.FluidGrid

variable {σ : Type*} (g : FluidGrid ℝ) (o : ℝ³) (device : Device σ)

open Classical in
/-- **The faces that lie in a port**: one there, and zero elsewhere. -/
noncomputable def atPort (i : σ) (x : g.shape.Face) : ℝ :=
  if ∀ θ, g.onFace o x θ ∈ device.port i then 1 else 0

/-- **What velocities on the faces bring in through a port**, a volume for each unit of time. -/
noncomputable def inflow (i : σ) (U : g.shape.Face → ℝ) : ℝ :=
  (∏ a, g.h a) * ∑ x, U x * g.force 0 (g.atPort o device i) 0 x

variable {g o device}

variable (g o device) in
/-- **A solve is driven as a device asks**: its ports hold the pressures `P`, but for those in `T`,
which may hold any and through which the velocities bring in what is `asked`. They do up to `δ`,
which counts what is amiss once and once more for each unit of the pressure there. -/
structure IsDriven (T : Finset σ) (P asked P' : σ → ℝ) (δ : ℝ) (U : g.shape.Face → ℝ) : Prop where
  /-- the other ports hold their pressures, up to `δ` -/
  holds : ∀ i ∉ T, |P' i - P i| ≤ δ
  /-- these bring in what is asked -/
  brings : ∀ i ∈ T, |g.inflow o device i U - asked i| * (1 + |P' i|) ≤ δ

/-- So does one that is driven more exactly. -/
theorem IsDriven.mono {T : Finset σ} {P asked P' : σ → ℝ} {δ δ' : ℝ} {U : g.shape.Face → ℝ}
    (driven : g.IsDriven o device T P asked P' δ U) (le : δ ≤ δ') :
    g.IsDriven o device T P asked P' δ' U :=
  ⟨fun i i_notMem => (driven.holds i i_notMem).trans le,
    fun i i_mem => (driven.brings i i_mem).trans le⟩

/-- What velocities bring in adds. -/
theorem inflow_add (i : σ) (U V : g.shape.Face → ℝ) :
    g.inflow o device i (U + V) = g.inflow o device i U + g.inflow o device i V := by
  simp only [inflow, Pi.add_apply, add_mul, Finset.sum_add_distrib, mul_add]

/-- So does it for a multiple. -/
theorem inflow_smul (i : σ) (c : ℝ) (U : g.shape.Face → ℝ) :
    g.inflow o device i (c • U) = c * g.inflow o device i U := by
  simp only [inflow, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
  ring

/-- **A pressure that is held outside** pushes the faces at the edge of the grid. -/
theorem force_held (held : g.shape.Face → ℝ) {x : g.shape.Face} (carries : g.carries x) :
    g.force 0 held 0 x = (((if (g.shape.lowerSite x.1 x.2).isNone then 1 else 0) -
      if (g.shape.upperSite x.1 x.2).isNone then 1 else 0) / g.h x.1) * held x := by
  have none : g.meanBeside ((0 : Fin 3 → g.shape.Sites → ℝ) x.1) x = 0 := by
    unfold meanBeside
    cases (g.shape.lowerSite x.1 x.2).filter g.fluid <;>
      cases (g.shape.upperSite x.1 x.2).filter g.fluid <;> simp
  rw [force, ite_eq_left carries, none]
  cases g.shape.lowerSite x.1 x.2 <;> cases g.shape.upperSite x.1 x.2 <;> simp <;> ring

/-- What the pressures outside push adds to what the bodies push. -/
theorem force_split (held held' : g.shape.Face → ℝ) (pushes : Fin 3 → g.shape.Sites → ℝ)
    (x : g.shape.Face) : g.force 0 held' pushes x =
      g.force 0 held pushes x - (g.force 0 held 0 x - g.force 0 held' 0 x) := by
  by_cases carries : g.carries x
  swap
  · simp [force, carries]
  rw [force_held _ carries, force_held _ carries]
  simp only [force, ite_eq_left carries]
  cases g.shape.lowerSite x.1 x.2 <;> cases g.shape.upperSite x.1 x.2 <;> simp <;> ring

/-- A pressure that is the same everywhere is the gradient of one within the grid. -/
theorem force_one (clear : ∀ x, g.carries x → g.isClear x) (x : g.shape.Face) :
    g.force 0 1 0 x = (g.G *ᵥ 1) x := by
  by_cases carries : g.carries x
  · have known := force_eq g 1 1 0 carries (clear x carries)
    have none : g.force 1 1 0 x = 0 := by
      have beside : g.meanBeside ((0 : Fin 3 → g.shape.Sites → ℝ) x.1) x = 0 := by
        unfold meanBeside
        cases (g.shape.lowerSite x.1 x.2).filter g.fluid <;>
          cases (g.shape.upperSite x.1 x.2).filter g.fluid <;> simp
      rw [force, ite_eq_left carries, beside]
      cases g.shape.lowerSite x.1 x.2 <;> cases g.shape.upperSite x.1 x.2 <;> simp
    linarith
  · rw [force, ite_eq_right carries]
    change 0 = ∑ t, g.G x t * 1
    exact (Finset.sum_eq_zero fun t _ => by simp [G, D, carries]).symm

namespace Fills

variable {P : σ → ℝ} {held : g.shape.Face → ℝ} (fills : g.Fills o device P held)
  (h_pos : ∀ a, 0 < g.h a)
include fills

/-- A pressure held outside does nothing to a face within the grid, and the others lie in ports. -/
theorem within_or_at_port {x : g.shape.Face} (carries : g.carries x) :
    (∀ held : g.shape.Face → ℝ, g.force 0 held 0 x = 0) ∨
      ∃ i, held x = P i ∧ ∀ θ, g.onFace o x θ ∈ device.port i := by
  by_cases edge : ∃ up : Bool,
      (if up then g.shape.upperSite x.1 x.2 else g.shape.lowerSite x.1 x.2) = none
  · obtain ⟨up, none⟩ := edge
    obtain ⟨i, holds, there⟩ := fills.port x up carries none
    exact .inr ⟨i, holds, there⟩
  · push Not at edge
    have low := edge false
    have high := edge true
    simp only [Bool.false_eq_true, ite_true, ite_false, ne_eq, ← Option.isNone_iff_eq_none]
      at low high
    exact .inl fun held => by simp [force_held _ carries, low, high]

/-- **The work of the pressures** that are held at the ports on velocities is what these bring in
at the pressure of each port. -/
theorem work_held (apart : ∀ i k, i ≠ k → Disjoint (device.port i) (device.port k)) {F : Finset σ}
    (closed : ∀ i ∉ F, device.port i = ∅) (U : g.shape.Face → ℝ) :
    (∏ a, g.h a) * ∑ x, U x * g.force 0 held 0 x = ∑ i ∈ F, P i * g.inflow o device i U := by
  simp only [inflow, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases carries : g.carries x
  swap
  · simp [force, carries]
  rcases fills.within_or_at_port carries with nothing | ⟨i, holds, there⟩
  · simp [nothing]
  have own : g.atPort o device i x = 1 := ite_eq_left there
  have other {k : σ} (ne : k ≠ i) : g.atPort o device k x = 0 :=
    ite_eq_right fun all => disjoint_left.mp (apart k i ne) (all 0) (there 0)
  have i_mem : i ∈ F := by
    by_contra i_notMem
    simpa [closed i i_notMem] using there 0
  simp only [force_held _ carries]
  rw [Finset.sum_eq_single i (fun k _ ne => by simp [other ne])
    fun i_notMem => absurd i_mem i_notMem, own, holds]
  ring

/-- **A solve at other pressures.** What the pressures of the ports push differs from what others
would push by a force that does work on what velocities bring in alone. -/
theorem relevel (apart : ∀ i k, i ≠ k → Disjoint (device.port i) (device.port k)) {F : Finset σ}
    (closed : ∀ i ∉ F, device.port i = ∅) (P' : σ → ℝ) :
    ∃ held' : g.shape.Face → ℝ, g.Fills o device P' held' ∧
      ∀ U : g.shape.Face → ℝ, (∏ a, g.h a) * ∑ x, U x * (g.force 0 held 0 x - g.force 0 held' 0 x) =
        ∑ i ∈ F, (P i - P' i) * g.inflow o device i U := by
  let held' (x : g.shape.Face) : ℝ := held x + ∑ i ∈ F, (P' i - P i) * g.atPort o device i x
  have fills' : g.Fills o device P' held' :=
    { fills with
      port := fun x up carries none => by
        obtain ⟨i, holds, there⟩ := fills.port x up carries none
        have i_mem : i ∈ F := by
          by_contra i_notMem
          simpa [closed i i_notMem] using there 0
        have own : g.atPort o device i x = 1 := ite_eq_left there
        have other (k : σ) (ne : k ≠ i) : g.atPort o device k x = 0 :=
          ite_eq_right fun all => disjoint_left.mp (apart k i ne) (all 0) (there 0)
        refine ⟨i, ?_, there⟩
        simp only [held']
        rw [Finset.sum_eq_single i (fun k _ ne => by rw [other k ne, mul_zero])
          fun i_notMem => absurd i_mem i_notMem, own, holds]
        ring }
  refine ⟨held', fills', fun U => ?_⟩
  simp only [mul_sub, Finset.sum_sub_distrib, sub_mul, fills.work_held apart closed U,
    fills'.work_held apart closed U]

include h_pos

omit h_pos in
/-- **What velocities bring in through all ports** is what they gather in the sites. -/
theorem sum_inflow (apart : ∀ i k, i ≠ k → Disjoint (device.port i) (device.port k)) {F : Finset σ}
    (closed : ∀ i ∉ F, device.port i = ∅) (U : g.shape.Face → ℝ) :
    ∑ i ∈ F, g.inflow o device i U = -((∏ a, g.h a) * ∑ t, (g.D *ᵥ U) t) := by
  obtain ⟨held', fills', -⟩ := fills.relevel apart closed 1
  have work := fills'.work_held apart closed U
  simp only [Pi.one_apply, one_mul] at work
  have same (x : g.shape.Face) : U x * g.force 0 held' 0 x = U x * g.force 0 1 0 x := by
    by_cases carries : g.carries x
    swap
    · simp [force, carries]
    rcases fills'.within_or_at_port carries with nothing | ⟨i, holds, -⟩
    · simp [nothing]
    · rw [force_held _ carries, force_held _ carries, holds, Pi.one_apply, Pi.one_apply]
  have turned : ∑ x, U x * g.force 0 1 0 x = -∑ t, (g.D *ᵥ U) t := by
    simp only [force_one fills.clear]
    change _ ⬝ᵥ g.G *ᵥ 1 = _
    rw [G, neg_mulVec, dotProduct_neg, mulVec_transpose, dotProduct_comm, ← dotProduct_mulVec]
    simp [dotProduct]
  rw [← work, Finset.sum_congr rfl fun x _ => same x, turned, mul_neg]

/-- **The means of a test velocity over the faces bring in what the velocity does.** That is what it
does to the slope of a field that is one in the port and zero in all others, with the sign
turned. -/
theorem inflow_faceMean [DecidableEq σ] {i : σ} {χ : ℝ³ → ℝ}
    (one : device.untied.IsTestSolute (Pi.single i 1) χ) {φ : ℝ³ → ℝ³}
    (test : device.IsTestVelocity φ) (still : g.IsStillBeside device φ) :
    g.inflow o device i (g.faceMean o fun a x => φ x a) = -∫ x in device.Ω, ⟪∇ χ x, φ x⟫ := by
  have smooth_χ : ContDiff ℝ ∞ χ := one.smooth
  have smooth_φ : ContDiff ℝ ∞ φ := test.smooth
  let ψ : ℝ³ → ℝ³ := fun x => χ x • φ x
  have smooth : ContDiff ℝ ∞ ψ := smooth_χ.smul smooth_φ
  have compact : HasCompactSupport ψ := test.compact.smul_left (f := χ)
  have still : g.IsStillBeside device ψ :=
    still.smul (smooth_χ.differentiable (by simp)) (smooth_φ.differentiable (by simp))
  -- on a face in a port the field is one or nothing
  have each (x : g.shape.Face) : g.faceMean o (fun a x => φ x a) x *
      g.force 0 (g.atPort o device i) 0 x =
        g.faceMean o (fun a x => ψ x a) x * g.force 0 1 0 x := by
    by_cases carries : g.carries x
    swap
    · simp [force, carries]
    rcases fills.within_or_at_port carries with nothing | ⟨k, -, there⟩
    · simp [nothing]
    obtain ⟨_, at_port⟩ := one.at_port
    have level (j : σ) {y : ℝ³} (y_mem : y ∈ device.port j) :
        χ y = (Pi.single i 1 : σ → ℝ) j := (at_port j).self_of_nhdsSet y y_mem
    have own : g.atPort o device i x = (Pi.single i 1 : σ → ℝ) k := by
      unfold atPort
      split_ifs with all
      · rw [← level k (there 0), level i (all 0), Pi.single_eq_same]
      · have ne : k ≠ i := fun same => all (same ▸ there)
        rw [Pi.single_eq_of_ne ne]
    have mean : g.faceMean o (fun a x => ψ x a) x =
        (Pi.single i 1 : σ → ℝ) k * g.faceMean o (fun a x => φ x a) x := by
      simp only [faceMean, ite_eq_left carries, ← integral_const_mul]
      exact integral_congr_ae (.of_forall fun θ => by simp [ψ, level k (there θ)])
    rw [force_held _ carries, force_held _ carries, own, mean, Pi.one_apply]
    ring
  have turned : ∑ x, g.faceMean o (fun a x => ψ x a) x * g.force 0 1 0 x =
      -∑ t, (g.D *ᵥ g.faceMean o fun a x => ψ x a) t := by
    simp only [force_one fills.clear]
    change _ ⬝ᵥ g.G *ᵥ 1 = _
    rw [G, neg_mulVec, dotProduct_neg, mulVec_transpose, dotProduct_comm, ← dotProduct_mulVec]
    simp [dotProduct]
  have continuous_div : Continuous (div ψ) := by
    unfold div
    refine continuous_finsetSum _ fun a _ => (PiLp.continuous_apply 2 _ a).comp ?_
    exact (smooth.continuous_fderiv (by simp)).clm_apply continuous_const
  have compact_div : HasCompactSupport (div ψ) :=
    (compact.fderiv (𝕜 := ℝ)).comp_left (g := fun L : ℝ³ →L[ℝ] ℝ³ =>
      ∑ a, L (EuclideanSpace.single a 1) a) (by simp)
  have integrable : Integrable (div ψ) := continuous_div.integrable_of_hasCompactSupport compact_div
  let F : Finset g.shape.Sites := Finset.univ.filter fun t => g.fluid t
  have sites : (∏ a, g.h a) * ∑ t, (g.D *ᵥ g.faceMean o fun a x => ψ x a) t =
      ∫ x in ⋃ t ∈ F, g.tile o t, div ψ x := by
    rw [integral_biUnion_finset F (s := g.tile o) (fun t _ => isOpen_boxRegion.measurableSet)
      (fun t _ t' _ other => disjoint_tile h_pos other) fun t _ => integrable.integrableOn,
      ← Finset.sum_subset (Finset.subset_univ F) fun t _ t_notMem => ?_, Finset.mul_sum]
    · refine Finset.sum_congr rfl fun t t_mem => ?_
      rw [fills.D_mulVec_faceMean_apply h_pos (smooth.of_le (by simp)) compact still
        (Finset.mem_filter.mp t_mem).2, prod_mul_integral_placeIn h_pos t continuous_div]
    · have solid : ¬g.fluid t := by simpa [F] using t_notMem
      change ∑ x, g.D t x * _ = 0
      exact Finset.sum_eq_zero fun x _ => by simp [D, solid]
  rw [inflow, Finset.sum_congr rfl fun x _ => each x, turned, mul_neg, sites,
    ← fills.setIntegral_eq fun x near => still.div_eq_zero near]
  refine congrArg Neg.neg (setIntegral_congr_fun device.open_Ω.measurableSet fun x x_mem => ?_)
  have none := test.incompressible x x_mem
  have dχ := smooth_χ.differentiable (by simp) x
  have dφ := smooth_φ.differentiable (by simp) x
  unfold div at none
  simp only [div, ψ, fderiv_fun_smul dχ dφ]
  simp only [_root_.add_apply, _root_.smul_apply,
    ContinuousLinearMap.smulRight_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    Finset.sum_add_distrib, ← Finset.mul_sum, none, mul_zero, zero_add]
  rw [PiLp.inner_apply]
  exact Finset.sum_congr rfl fun a _ => by
    rw [gradient_apply]
    simp [mul_comm]

end Fills

end MicroSimulator.FluidGrid
