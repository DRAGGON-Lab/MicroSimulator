module

public import MicroSimulator.Cells.Reading /- Kernel.norm_read_le, read_sub -/
public import MicroSimulator.Coupling.Exchange.SideVelocity /- sideFace, abs_faceMean_sub_le -/
public import MicroSimulator.Flow.Resolved.WeakConvergence /- converges_to_weak_flows -/
public import MicroSimulator.Flow.Steady.InFluid /- inFluid_ae_eq -/

/-!
# What a cell reads of a solved flow

A cell reads the flow as a mean over the space around it. A run takes this mean over the sites of
its grid: each fluid site has a weight, and the velocity at a site is the mean of those on its two
faces along each axis, `FluidGrid.siteRead`.

In a device with corners the solver's velocities approach the weak flow in the mean square, and at
no single face. That is enough for a mean. Let the weight of a site be near the integral of the
kernel over it, `FluidGrid.Weighs`. The velocities of a solve are near those of a smooth field, and
by the inequality of Cauchy and Schwarz what a cell reads of the difference is at most its size in
the mean square, whatever the grid. Of the smooth field, sites and integral read nearly the same.
The smooth field is near the weak flow, and what a cell reads of that difference is as small. So
what the cells of a run read approaches what those of the model read, for all cells and all times of
a run at one rate, `FluidGrid.reads_converge`.
-/

@[expose] public section

open MeasureTheory Set
open MicroSimulator.Lattice (Direction)
open Filter Topology

namespace MicroSimulator.FluidGrid

/-- **What a cell reads on a grid**: the mean velocity at the fluid sites by their weights `p`. The
velocity at a site is the mean of those on its two faces along each axis. -/
noncomputable def siteRead (g : FluidGrid ℝ) (p : g.FluidSite → ℝ) (U : g.shape.Face → ℝ) : ℝ³ :=
  WithLp.toLp 2 fun a =>
    ∑ t, p t * ((U (g.sideFace t (a, false)) + U (g.sideFace t (a, true))) / 2)

/-- **The weights of the sites are those of a kernel** `w`, up to `δ` by volume, and the sites leave
out at most the volume `δ` of the device. -/
structure Weighs {σ : Type*} (g : FluidGrid ℝ) (o : ℝ³) (device : Device σ) (w : ℝ³ → ℝ) (δ : ℝ)
    (p : g.FluidSite → ℝ) : Prop where
  /-- a site weighs what the kernel does over it -/
  near : ∀ t : g.FluidSite, ∀ x ∈ g.tile o t, |p t - (∏ a, g.h a) * w x| ≤ (∏ a, g.h a) * δ
  /-- the sites fill the device -/
  rest : volume.real (device.Ω \ ⋃ t : g.FluidSite, g.tile o t) ≤ δ

variable {σ : Type*} {device : Device σ} {g : FluidGrid ℝ} {o : ℝ³} {w : ℝ³ → ℝ} {W δ : ℝ}
  {p : g.FluidSite → ℝ}

/-- **What cells put on a site** by their weights `w`, per volume, where each has `q` to give. -/
noncomputable def deposit {C : Type*} [Fintype C] (g : FluidGrid ℝ) (w : C → g.FluidSite → ℝ)
    (q : C → ℝ) (t : g.FluidSite) : ℝ :=
  ∑ c, q c * (w c t / ∏ a, g.h a)

/-- **A deposit is near what the cells give at a place**, up to the walls of the site, if their
kernels have no jump. -/
theorem abs_deposit_sub_le {C : Type*} [Fintype C] {f : C → ℝ³ → ℝ} {w : C → g.FluidSite → ℝ}
    (weighs : ∀ c, g.Weighs o device (f c) δ (w c)) (h_pos : ∀ a, 0 < g.h a)
    (continuous : ∀ c, Continuous (f c)) (q : C → ℝ) (t : g.FluidSite) {x : ℝ³}
    (x_mem : x ∈ closure (g.tile o t)) :
    |g.deposit w q t - ∑ c, q c * f c x| ≤ (∑ c, |q c|) * δ := by
  have V_pos : 0 < ∏ a, g.h a := Finset.prod_pos fun a _ => h_pos a
  have each (c : C) : |w c t / (∏ a, g.h a) - f c x| ≤ δ := by
    refine closure_minimal (s := g.tile o t) (t := {x | |w c t / (∏ a, g.h a) - f c x| ≤ δ})
      (fun y y_mem => ?_) (isClosed_le (continuous_const.sub (continuous c)).abs continuous_const)
        x_mem
    have near := (weighs c).near t y y_mem
    have split : w c t / (∏ a, g.h a) - f c y =
        (w c t - (∏ a, g.h a) * f c y) / ∏ a, g.h a := by
      field_simp
    change |_| ≤ δ
    rwa [split, abs_div, abs_of_pos V_pos, div_le_iff₀ V_pos, mul_comm δ]
  rw [deposit, ← Finset.sum_sub_distrib, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun c _ => ?_)
  rw [← mul_sub, abs_mul]
  exact mul_le_mul_of_nonneg_left (each c) (abs_nonneg _)

/-- Weights that are near are so with a larger `δ`. -/
theorem Weighs.mono (weighs : g.Weighs o device w δ p) (h_pos : ∀ a, 0 < g.h a) {δ' : ℝ}
    (le : δ ≤ δ') : g.Weighs o device w δ' p where
  near t x x_mem := (weighs.near t x x_mem).trans
    (mul_le_mul_of_nonneg_left le (Finset.prod_nonneg fun a _ => (h_pos a).le))
  rest := weighs.rest.trans le

/-- What a cell reads of a difference is the difference of what it reads. -/
theorem siteRead_sub (p : g.FluidSite → ℝ) (U U' : g.shape.Face → ℝ) :
    g.siteRead p (U - U') = g.siteRead p U - g.siteRead p U' := by
  ext a
  simp only [siteRead, PiLp.sub_apply, Pi.sub_apply, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun t _ => by ring

/-- **No site weighs much more** than the greatest weight of the kernel by its volume. -/
theorem Weighs.abs_le (weighs : g.Weighs o device w δ p) (h_pos : ∀ a, 0 < g.h a)
    (w_le : ∀ x, |w x| ≤ W) (δ_le_one : δ ≤ 1) (t : g.FluidSite) :
    |p t| ≤ (∏ a, g.h a) * (W + 1) := by
  have V_pos : 0 < ∏ a, g.h a := Finset.prod_pos fun a _ => h_pos a
  obtain ⟨x, x_mem⟩ : (g.tile o t).Nonempty := nonempty_of_measureReal_ne_zero (μ := volume)
    (by rw [volume_tile h_pos]; exact V_pos.ne')
  have close := weighs.near t x x_mem
  have size : |(∏ a, g.h a) * w x| ≤ (∏ a, g.h a) * W := by
    rw [abs_mul, abs_of_pos V_pos]
    exact mul_le_mul_of_nonneg_left (w_le x) V_pos.le
  have := abs_sub_abs_le_abs_sub (p t) ((∏ a, g.h a) * w x)
  have := mul_le_mul_of_nonneg_left δ_le_one V_pos.le
  linarith

/-- The fluid sites fill at most the device. -/
theorem card_mul_le (h_pos : ∀ a, 0 < g.h a) (bounded : Bornology.IsBounded device.Ω)
    (inside : ∀ t, g.fluid t → g.tile o t ⊆ device.Ω) :
    (Fintype.card g.FluidSite : ℝ) * ∏ a, g.h a ≤ volume.real device.Ω := by
  have finite : volume device.Ω ≠ ⊤ := bounded.measure_lt_top.ne
  have whole := measureReal_iUnion_fintype (μ := volume) (f := fun t : g.FluidSite => g.tile o t)
    (fun t t' other => disjoint_tile h_pos fun same => other (Subtype.ext same))
    (fun t => isOpen_boxRegion.measurableSet)
    fun t => ((measure_mono (inside t t.2)).trans_lt bounded.measure_lt_top).ne
  simp only [volume_tile h_pos, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at whole
  rw [← whole]
  exact measureReal_mono (iUnion_subset fun t => inside t t.2) finite

/-- **What a cell reads of an error** is at most its size in the mean square. -/
private theorem abs_siteRead_le (h_pos : ∀ a, 0 < g.h a) (bounded : Bornology.IsBounded device.Ω)
    (inside : ∀ t, g.fluid t → g.tile o t ⊆ device.Ω) {B : ℝ} (B_nonneg : 0 ≤ B)
    (p_le : ∀ t, |p t| ≤ (∏ a, g.h a) * B) (e : g.shape.Face → ℝ) (a : Fin 3) :
    |g.siteRead p e a| ≤ B * √(volume.real device.Ω) * √((∏ a, g.h a) * ∑ x, e x ^ 2) := by
  set V := ∏ a, g.h a
  have V_nonneg : 0 ≤ V := Finset.prod_nonneg fun a _ => (h_pos a).le
  let m (t : g.FluidSite) : ℝ := (e (g.sideFace t (a, false)) + e (g.sideFace t (a, true))) / 2
  have squares : ∑ t, m t ^ 2 ≤ ∑ x, e x ^ 2 := by
    have sides := sum_sideFace_le (g := g) (f := fun x => e x ^ 2) fun x => sq_nonneg _
    have each (t : g.FluidSite) : 2 * m t ^ 2 ≤ ∑ d, e (g.sideFace t d) ^ 2 := by
      have pair : e (g.sideFace t (a, true)) ^ 2 + e (g.sideFace t (a, false)) ^ 2 ≤
          ∑ d, e (g.sideFace t d) ^ 2 := by
        rw [Fintype.sum_prod_type]
        refine le_trans (le_of_eq ?_) (Finset.single_le_sum (f := fun b =>
          ∑ up, e (g.sideFace t (b, up)) ^ 2) (fun b _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
            (Finset.mem_univ a))
        rw [Fintype.sum_bool]
      simp only [m]
      nlinarith [sq_nonneg (e (g.sideFace t (a, false)) - e (g.sideFace t (a, true)))]
    have total := Finset.sum_le_sum fun t (_ : t ∈ Finset.univ) => each t
    rw [← Finset.mul_sum] at total
    linarith
  have weights : ∑ t, p t ^ 2 ≤ V * (B ^ 2 * volume.real device.Ω) := by
    have each (t : g.FluidSite) : p t ^ 2 ≤ (V * B) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (p_le t) 2
    refine (Finset.sum_le_sum fun t _ => each t).trans ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have := mul_le_mul_of_nonneg_left (card_mul_le h_pos bounded inside)
      (by positivity : 0 ≤ V * B ^ 2)
    linarith
  have cauchy := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ p m
  change |∑ t, p t * m t| ≤ _
  refine Real.abs_le_sqrt (cauchy.trans (mul_le_mul weights squares
    (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity))) |>.trans (le_of_eq ?_)
  have split : V * (B ^ 2 * volume.real device.Ω) * ∑ x, e x ^ 2 =
      B ^ 2 * (volume.real device.Ω * (V * ∑ x, e x ^ 2)) := by ring
  rw [split, Real.sqrt_mul (sq_nonneg B), Real.sqrt_sq B_nonneg, Real.sqrt_mul measureReal_nonneg]
  ring

/-- The size of a velocity is at most that of its three parts together. -/
private theorem norm_le_of_abs_le {v : ℝ³} {c : ℝ} (le : ∀ a, |v a| ≤ c) : ‖v‖ ≤ 3 * c := by
  have c_nonneg : 0 ≤ c := (abs_nonneg _).trans (le 0)
  rw [EuclideanSpace.norm_eq]
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  have each (a : Fin 3) : ‖v a‖ ^ 2 ≤ c ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (le a) 2
  rw [Fin.sum_univ_three]
  nlinarith [each 0, each 1, each 2]

/-- **What a cell reads of an error** is at most a multiple of its size in the mean square, whatever
the grid. -/
theorem norm_siteRead_le (h_pos : ∀ a, 0 < g.h a) (bounded : Bornology.IsBounded device.Ω)
    (inside : ∀ t, g.fluid t → g.tile o t ⊆ device.Ω) {B : ℝ} (B_nonneg : 0 ≤ B)
    (p_le : ∀ t, |p t| ≤ (∏ a, g.h a) * B) (e : g.shape.Face → ℝ) :
    ‖g.siteRead p e‖ ≤ 3 * (B * √(volume.real device.Ω) * √((∏ a, g.h a) * ∑ x, e x ^ 2)) :=
  norm_le_of_abs_le (abs_siteRead_le h_pos bounded inside B_nonneg p_le e)

/-- **A weighted sum over the sites is near the integral**, for values `m` at the sites that are
near those of a field `f`. -/
theorem abs_sum_sub_integral_le (h_pos : ∀ a, 0 < g.h a)
    (bounded : Bornology.IsBounded device.Ω)
    (inside : ∀ t, g.fluid t → g.tile o t ⊆ device.Ω) {f : ℝ³ → ℝ} (continuous_f : Continuous f)
    (measurable : AEStronglyMeasurable w) (W_nonneg : 0 ≤ W)
    (w_le : ∀ x, |w x| ≤ W) (δ_nonneg : 0 ≤ δ) (weighs : g.Weighs o device w δ p) {A η : ℝ}
    (f_le : ∀ x, |f x| ≤ A) (η_nonneg : 0 ≤ η) {m : g.FluidSite → ℝ} (m_le : ∀ t, |m t| ≤ A)
    (m_near : ∀ t : g.FluidSite, ∀ x ∈ g.tile o t, |m t - f x| ≤ η) :
    |∑ t, p t * m t - ∫ x in device.Ω, w x * f x| ≤
      volume.real device.Ω * (δ * A + W * η) + δ * (W * A) := by
  set V := ∏ a, g.h a
  have V_pos : 0 < V := Finset.prod_pos fun a _ => h_pos a
  have A_nonneg : 0 ≤ A := (abs_nonneg _).trans (f_le 0)
  have finite : volume device.Ω ≠ ⊤ := bounded.measure_lt_top.ne
  have product_le (x : ℝ³) : |w x * f x| ≤ W * A := by
    rw [abs_mul]
    exact mul_le_mul (w_le x) (f_le x) (abs_nonneg _) W_nonneg
  have integrable : IntegrableOn (fun x => w x * f x) device.Ω :=
    Measure.integrableOn_of_bounded finite (measurable.mul continuous_f.aestronglyMeasurable)
      (.of_forall product_le)
  let tiles : Set ℝ³ := ⋃ t : g.FluidSite, g.tile o t
  have within : tiles ⊆ device.Ω := iUnion_subset fun t => inside t t.2
  have tiles_measurable : MeasurableSet tiles :=
    .iUnion fun t => isOpen_boxRegion.measurableSet
  have parts : ∫ x in tiles, w x * f x = ∑ t : g.FluidSite, ∫ x in g.tile o t, w x * f x :=
    integral_iUnion_fintype (fun t => isOpen_boxRegion.measurableSet)
      (fun t t' other => disjoint_tile h_pos fun same => other (Subtype.ext same))
      fun t => integrable.mono_set (inside t t.2)
  have cut : ∫ x in device.Ω, w x * f x =
      (∑ t : g.FluidSite, ∫ x in g.tile o t, w x * f x) + ∫ x in device.Ω \ tiles, w x * f x := by
    rw [← parts, ← integral_inter_add_sdiff tiles_measurable integrable, inter_eq_right.mpr within]
  have each (t : g.FluidSite) :
      |p t * m t - ∫ x in g.tile o t, w x * f x| ≤ V * (δ * A + W * η) := by
    have small : volume (g.tile o t) < ⊤ := (measure_mono (inside t t.2)).trans_lt
      bounded.measure_lt_top
    have constant : p t * m t = ∫ _ in g.tile o t, p t * m t / V := by
      rw [setIntegral_const, volume_tile h_pos, smul_eq_mul, mul_div_cancel₀ _ V_pos.ne']
    rw [constant, ← integral_sub (integrableOn_const small.ne) (integrable.mono_set (inside t t.2)),
      ← Real.norm_eq_abs, mul_comm V]
    refine (norm_setIntegral_le_of_norm_le_const (C := δ * A + W * η) small
      fun x x_mem => ?_).trans_eq (by rw [volume_tile h_pos])
    have weight : |p t / V - w x| ≤ δ := by
      have := weighs.near t x x_mem
      rw [show p t / V - w x = (p t - V * w x) / V by field_simp, abs_div, abs_of_pos V_pos,
        div_le_iff₀ V_pos]
      linarith
    have split : p t * m t / V - w x * f x = (p t / V - w x) * m t + w x * (m t - f x) := by ring
    rw [Real.norm_eq_abs, split]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul]
      exact mul_le_mul weight (m_le t) (abs_nonneg _) δ_nonneg
    · rw [abs_mul]
      exact mul_le_mul (w_le x) (m_near t x x_mem) (abs_nonneg _) W_nonneg
  have others : |∫ x in device.Ω \ tiles, w x * f x| ≤ δ * (W * A) := by
    rw [← Real.norm_eq_abs]
    refine (norm_setIntegral_le_of_norm_le_const
      ((measure_mono sdiff_subset).trans_lt bounded.measure_lt_top)
      fun x _ => product_le x).trans ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right weighs.rest (by positivity)
  rw [cut, ← sub_sub, ← Finset.sum_sub_distrib]
  refine ((abs_sub_le _ 0 _).trans_eq (by rw [sub_zero, zero_sub, abs_neg])).trans
    (add_le_add ?_ others)
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun t _ => each t).trans ?_)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (card_mul_le h_pos bounded inside) (by positivity)

variable {X : Type*} {axis : σ → Fin 3} {kernel : Kernel device} {rod : Rod}

/-- What a cell reads of a test velocity, one part at a time. -/
private theorem read_test_apply {φ : ℝ³ → ℝ³} (test : device.IsTestVelocity φ) (a : Fin 3) :
    kernel.read rod test.toMotion.fst a = ∫ x in device.Ω, kernel.w rod x * φ x a := by
  have same : ∀ᵐ x ∂volume.restrict device.Ω, test.toMotion.fst x = φ x := by
    have there : ∀ᵐ x ∂volume.restrict device.Ω, test.toMotion.fst x = device.Ω.indicator φ x := by
      rw [← device.restrict_volume]
      exact ae_restrict_of_ae test.coeFn_fst
    filter_upwards [there, ae_restrict_mem device.open_Ω.measurableSet] with x x_eq x_mem
    rw [x_eq, indicator_of_mem x_mem]
  have continuous : Continuous φ := test.smooth.continuous
  obtain ⟨A, le⟩ := test.compact.exists_bound_of_continuous continuous
  have integrable : IntegrableOn (fun x => kernel.w rod x • φ x) device.Ω :=
    (kernel.integrable rod).integrableOn.smul_bdd A continuous.aestronglyMeasurable (.of_forall le)
  have read : kernel.read rod test.toMotion.fst = ∫ x in device.Ω, kernel.w rod x • φ x :=
    integral_congr_ae (same.mono fun x x_eq => congrArg (kernel.w rod x • ·) x_eq)
  rw [read]
  exact ((EuclideanSpace.proj a : ℝ³ →L[ℝ] ℝ).integral_comp_comm integrable).symm

/-- A cell reads the fluid, and nothing of a reservoir. -/
theorem _root_.MicroSimulator.Kernel.read_inFluid (kernel : Kernel device) (rod : Rod)
    (u : Lp ℝ³ 2 device.volume) : kernel.read rod (device.inFluid u) = kernel.read rod u :=
  integral_congr_ae ((Device.inFluid_ae_eq u).mono fun x x_eq =>
    congrArg (kernel.w rod x • ·) x_eq)

/-- **What a cell reads of one solve**, by how near its velocities are to the means of a test
velocity, and how near that is to the flow. -/
private theorem norm_siteRead_sub_le (h_pos : ∀ a, 0 < g.h a)
    (bounded : Bornology.IsBounded device.Ω) {P : σ → ℝ} {held : g.shape.Face → ℝ}
    (laid : g.IsLaidOver o device axis P held) {φ : ℝ³ → ℝ³} (test : device.IsTestVelocity φ)
    (still : g.IsStillBeside device φ) (W_nonneg : 0 ≤ W) (w_le : ∀ x, kernel.w rod x ≤ W)
    (δ_nonneg : 0 ≤ δ) (δ_le_one : δ ≤ 1)
    (weighs : g.Weighs o device (kernel.w rod) δ p) {A η : ℝ} (φ_le : ∀ x, ‖φ x‖ ≤ A)
    (η_nonneg : 0 ≤ η) (η_le : η ≤ 1 / 2)
    (steady : ∀ x y, dist x y ≤ ∑ a, g.h a → ‖φ x - φ y‖ ≤ η) {U : g.shape.Face → ℝ} {c r : ℝ}
    (error : √((∏ a, g.h a) * ∑ x, (U x - g.faceMean o (fun a x => φ x a) x) ^ 2) ≤ c)
    {u : Lp ℝ³ 2 device.volume} (near : ‖u - test.toMotion.fst‖ ≤ r) :
    ‖g.siteRead p U - kernel.read rod u‖ ≤ 3 * ((W + 1) * √(volume.real device.Ω) * c +
      (δ * ((volume.real device.Ω + W) * (A + 1)) + volume.real device.Ω * W * (2 * η)) +
        W * √(device.volume.real univ) * r) := by
  have := device.isFiniteMeasure_volume bounded
  have inside := laid.inside
  have w_abs (x : ℝ³) : |kernel.w rod x| ≤ W :=
    (abs_of_nonneg (kernel.nonneg rod x)).trans_le (w_le x)
  have V_pos : 0 < ∏ a, g.h a := Finset.prod_pos fun a _ => h_pos a
  have φ_continuous : Continuous φ := test.smooth.continuous
  let M : g.shape.Face → ℝ := g.faceMean o fun a x => φ x a
  let m (a : Fin 3) (i : g.FluidSite) : ℝ :=
    (M (g.sideFace i (a, false)) + M (g.sideFace i (a, true))) / 2
  have center_mem (i : g.FluidSite) : g.centerOf o i ∈ closure (g.tile o i) :=
    placeIn_mem_closure_tile h_pos i.1 middle
  have filled (i : g.FluidSite) : (g.tile o i).Nonempty := nonempty_of_measureReal_ne_zero
    (μ := volume) (by rw [volume_tile h_pos]; exact V_pos.ne')
  have p_le := weighs.abs_le h_pos w_abs δ_le_one
  have mean (i : g.FluidSite) (b : Direction) (x : ℝ³) (x_mem : x ∈ g.tile o i) :
      |M (g.sideFace i b) - φ x b.1| ≤ 2 * η := by
    have part (y z : ℝ³) (close : dist y z ≤ ∑ a, g.h a) : |φ y b.1 - φ z b.1| ≤ η :=
      (PiLp.norm_apply_le (φ y - φ z) b.1).trans (steady y z close)
    have first := abs_faceMean_sub_le (A₀ := A) isClosed_closure.measurableSet
      (laid.meets h_pos still)
      (fun a => (by fun_prop : Continuous fun x => φ x a).continuousOn)
      (fun a x _ => (PiLp.norm_apply_le (φ x) a).trans (φ_le x)) i b (ω := η) fun θ _ =>
        part _ _ (dist_le_of_mem_closure_tile h_pos (placeIn_mem_closure_tile h_pos i.1 θ)
          (center_mem i))
    have second := part (g.centerOf o i) x (dist_le_of_mem_closure_tile h_pos (center_mem i)
      (subset_closure x_mem))
    exact (abs_sub_le _ _ _).trans (by linarith)
  have m_near (a : Fin 3) (i : g.FluidSite) (x : ℝ³) (x_mem : x ∈ g.tile o i) :
      |m a i - φ x a| ≤ 2 * η := by
    have first := mean i (a, false) x x_mem
    have second := mean i (a, true) x x_mem
    have split : m a i - φ x a =
        ((M (g.sideFace i (a, false)) - φ x a) + (M (g.sideFace i (a, true)) - φ x a)) / 2 := by
      simp only [m]
      ring
    rw [split, abs_div, abs_two, div_le_iff₀ two_pos]
    exact (abs_add_le _ _).trans (by linarith)
  have φ_part (x : ℝ³) (a : Fin 3) : |φ x a| ≤ A := (PiLp.norm_apply_le (φ x) a).trans (φ_le x)
  refine norm_le_of_abs_le fun a => ?_
  have one := (abs_siteRead_le h_pos bounded inside (by positivity : 0 ≤ W + 1) p_le
    (fun x => U x - M x) a).trans (mul_le_mul_of_nonneg_left error (by positivity))
  have two := abs_sum_sub_integral_le (A := A + 1) (m := m a) h_pos bounded inside
    (by fun_prop : Continuous fun x => φ x a) (kernel.integrable rod).aestronglyMeasurable
    W_nonneg w_abs δ_nonneg weighs (fun x => (φ_part x a).trans (by linarith))
    (by positivity : 0 ≤ 2 * η) (fun i => by
      obtain ⟨x, x_mem⟩ := filled i
      have := abs_sub_abs_le_abs_sub (m a i) (φ x a)
      linarith [m_near a i x x_mem, φ_part x a]) (m_near a)
  have three : |kernel.read rod test.toMotion.fst a - kernel.read rod u a| ≤
      W * √(device.volume.real univ) * r := by
    have apart := kernel.norm_read_le w_le (u - test.toMotion.fst)
    rw [kernel.read_sub w_le, norm_sub_rev] at apart
    exact (PiLp.norm_apply_le (kernel.read rod test.toMotion.fst - kernel.read rod u)
      a).trans (apart.trans (mul_le_mul_of_nonneg_left near (by positivity)))
  have split : g.siteRead p U a = g.siteRead p (fun x => U x - M x) a + ∑ i, p i * m a i := by
    simp only [siteRead, m]
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [← read_test_apply test a] at two
  have whole : (g.siteRead p U - kernel.read rod u) a = g.siteRead p (fun x => U x - M x) a +
      (∑ i, p i * m a i - kernel.read rod test.toMotion.fst a) +
        (kernel.read rod test.toMotion.fst a - kernel.read rod u a) := by
    rw [PiLp.sub_apply, split]
    ring
  rw [whole]
  refine (abs_add_three _ _ _).trans (add_le_add (add_le_add one (two.trans (le_of_eq ?_))) three)
  ring

/-- **What a cell reads follows the velocities it reads.** For a family of test velocities there
is one `δ`, such that on every grid with a spacing of at most `δ` a cell reads of any velocities on
the faces what it reads of a flow, up to `ε` and in proportion to how far both are from one of the
test velocities. The `δ` serves for every kernel that is nowhere above `W`. -/
theorem exists_norm_siteRead_sub_le (bounded : Bornology.IsBounded device.Ω)
    {W : ℝ} (W_nonneg : 0 ≤ W) :
    ∃ K ≥ 0, ∀ {Φ : Set (ℝ³ → ℝ³)}, device.IsTestFamily Φ → ∀ ε > 0,
      ∃ δ > 0, ∀ φ ∈ Φ, ∀ (test : device.IsTestVelocity φ) {g : FluidGrid ℝ} {o : ℝ³} {P : σ → ℝ}
        {held : g.shape.Face → ℝ}, (∀ a, 0 < g.h a) → ∑ a, g.h a ≤ δ →
          g.IsLaidOver o device axis P held → ∀ (kernel : Kernel device) (rod : Rod)
            (p : g.FluidSite → ℝ), (∀ x, kernel.w rod x ≤ W) →
              g.Weighs o device (kernel.w rod) δ p → ∀ (U : g.shape.Face → ℝ)
                (u : Lp ℝ³ 2 device.volume), ‖g.siteRead p U - kernel.read rod u‖ ≤ ε +
                  K * (√((∏ a, g.h a) * ∑ x, (U x - g.faceMean o (fun a x => φ x a) x) ^ 2) +
                    ‖u - test.toMotion.fst‖) := by
  set v : ℝ := volume.real device.Ω
  have v_nonneg : 0 ≤ v := measureReal_nonneg
  set D : ℝ := √(device.volume.real univ)
  let K : ℝ := 3 * ((W + 1) * √v + W * D)
  refine ⟨K, by positivity, fun {Φ} family ε ε_pos => ?_⟩
  let η : ℝ := min (1 / 2) (ε / (12 * (v * W + 1)))
  have η_pos : 0 < η := by positivity
  have η_small : v * W * η ≤ ε / 12 := by
    refine (mul_le_mul (by linarith : v * W ≤ v * W + 1) (min_le_right _ _) η_pos.le
      (by positivity)).trans_eq ?_
    field_simp
  obtain ⟨A, A_nonneg, φ_le⟩ := family.bounded
  obtain ⟨δ₀, δ₀_pos, φ_still⟩ := family.exists_isStillBeside
  obtain ⟨δ₁, δ₁_pos, φ_steady⟩ := family.steady η η_pos
  let C : ℝ := (v + W) * (A + 1)
  have C_nonneg : 0 ≤ C := by positivity
  let δ₂ : ℝ := ε / (6 * (C + 1))
  have δ₂_pos : 0 < δ₂ := by positivity
  have δ₂_small : C * δ₂ ≤ ε / 6 := by
    refine (mul_le_mul_of_nonneg_right (by linarith : C ≤ C + 1) δ₂_pos.le).trans_eq ?_
    simp only [δ₂]
    field_simp
  refine ⟨min (min δ₀ δ₁) (min δ₂ 1), by positivity, fun φ φ_mem test {g o P held} h_pos h_le laid
    kernel rod p w_le weighs U u => ?_⟩
  refine (norm_siteRead_sub_le h_pos bounded laid test (φ_still φ φ_mem g
    (h_le.trans ((min_le_left _ _).trans (min_le_left _ _)))) W_nonneg w_le (by positivity)
    ((min_le_right _ _).trans (min_le_right _ _)) weighs (φ_le φ φ_mem) η_pos.le (min_le_left _ _)
    (fun x y close => φ_steady φ φ_mem x y (close.trans (h_le.trans
      ((min_le_left _ _).trans (min_le_right _ _))))) le_rfl le_rfl).trans ?_
  have first : min (min δ₀ δ₁) (min δ₂ 1) * C ≤ ε / 6 := (mul_comm _ _).trans_le
    ((mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (min_le_left _ _)) C_nonneg).trans
      δ₂_small)
  set c := √((∏ a, g.h a) * ∑ x, (U x - g.faceMean o (fun a x => φ x a) x) ^ 2)
  set r := ‖u - test.toMotion.fst‖
  have c_nonneg : 0 ≤ c := Real.sqrt_nonneg _
  have r_nonneg : 0 ≤ r := norm_nonneg _
  have one : 0 ≤ (W + 1) * √v * r := by positivity
  have two : 0 ≤ W * D * c := by positivity
  simp only [K, C] at first ⊢
  linarith

/-- **What the cells of a run read of its flow approaches what those of the model read.** For every
`ε` there is a `δ` such that, at each time of a run and on every grid with a spacing of at most `δ`,
a cell whose weights are those of the kernel up to `δ` reads the velocity within `ε`, and what the
errors `e` of the drag, the force, and the solve add, in proportion to `e`. The device must be snug,
and may have corners at which the flow has no greatest slope. -/
theorem reads_converge [TopologicalSpace X] [CompactSpace X] [DecidableEq σ] {T : Finset σ}
    (snug : device.IsSnug axis)
    (bounded : Bornology.IsBounded device.Ω) (few : {i | (device.port i).Nonempty}.Finite)
    (closed : ∀ i, IsCompact (device.port i))
    (apart : ∀ i k, i ≠ k → Disjoint (device.port i) (device.port k))
    (lies : device.LiesAcross axis) {P : X → σ → ℝ} {d : X → ℝ³ → ℝ} {s : X → ℝ³ → ℝ³}
    {u : X → device.VelocityField} (continuous_P : ∀ i, Continuous fun t => P t i)
    (continuous_d : ContinuousOn (fun z : X × ℝ³ => d z.1 z.2) (univ ×ˢ closure device.Ω))
    (continuous_s : ContinuousOn (fun z : X × ℝ³ => s z.1 z.2) (univ ×ˢ closure device.Ω))
    (continuous_u : Continuous u) (flow : ∀ t, device.IsWeakFlow T (P t) (d t) (s t) (u t))
    (kernel : Kernel device) {H W : ℝ} (H_pos : 0 < H) (W_nonneg : 0 ≤ W) :
    ∃ F ≥ 0, ∀ ε > 0, ∃ δ > 0, ∀ t, ∀ {g : FluidGrid ℝ} {o : ℝ³} {drag held : g.shape.Face → ℝ}
      {pushes : Fin 3 → g.shape.Sites → ℝ} {e : ℝ} {U : g.shape.Face → ℝ}
      {Q : g.shape.Sites → ℝ} {P' : σ → ℝ}, 0 ≤ e →
        ∀ v ∈ device.clinging, ‖v - u t‖ ≤ δ →
        g.IsDriven o device T (P t) (fun i => device.entering i v.fst) P' δ U →
        g.IsSolveOver o device axis P' (d t) (s t) drag held pushes 0 H δ e U Q →
          ∀ (rod : Rod) (p : g.FluidSite → ℝ), (∀ x, kernel.w rod x ≤ W) →
            g.Weighs o device (kernel.w rod) δ p →
              ‖g.siteRead p U - kernel.read rod (u t).fst‖ ≤ ε + F * e := by
  obtain ⟨F, F_nonneg, solved⟩ := converges_to_weak_flows snug bounded few closed apart lies
    continuous_P continuous_d continuous_s continuous_u flow H_pos
  obtain ⟨K, K_nonneg, reads⟩ := exists_norm_siteRead_sub_le (axis := axis) bounded W_nonneg
  let F' : ℝ := 2 * H ^ 2 * F
  have F'_nonneg : 0 ≤ F' := by positivity
  refine ⟨K * √F', by positivity, fun ε ε_pos => ?_⟩
  -- a test velocity near the flow, and a grid that is fine for all of these
  let r : ℝ := ε / (4 * (K + 1))
  have r_pos : 0 < r := by positivity
  have r_small : K * r ≤ ε / 4 := by
    refine (mul_le_mul_of_nonneg_right (by linarith : K ≤ K + 1) r_pos.le).trans_eq ?_
    simp only [r]
    field_simp
  obtain ⟨δ₁, δ₁_pos, Φ, family, near⟩ :=
    solved (min r (r ^ 2 / (2 * H ^ 2))) (by positivity)
  obtain ⟨δ₂, δ₂_pos, read⟩ := reads family (ε / 2) (half_pos ε_pos)
  refine ⟨min δ₁ δ₂, by positivity, fun t {g o drag held pushes e U Q P'} e_nonneg v v_mem v_near
    driven solve rod p w_le weighs => ?_⟩
  obtain ⟨φ, φ_mem, test, φ_near, error⟩ :=
    near t v v_mem (v_near.trans (min_le_left _ _))
  have h_pos := solve.h_pos
  have root : √((∏ a, g.h a) * ∑ x, (U x - g.faceMean o (fun a x => φ x a) x) ^ 2) ≤
      r + √F' * e := by
    have energy := error e_nonneg (driven.mono (min_le_left _ _)) (solve.mono (min_le_left _ _))
    simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero] at energy
    replace energy := energy.trans (add_le_add_left (min_le_right _ _) _)
    refine Real.sqrt_le_iff.mpr ⟨by positivity, (solve.sum_sq_le (v := U - g.faceMean o _)
      fun x idle => by simp [faceMean, idle, solve.idle x idle]).trans
        ((mul_le_mul_of_nonneg_left energy (by positivity)).trans ?_)⟩
    have cross : 0 ≤ r * (√F' * e) := by positivity
    calc 2 * H ^ 2 * (r ^ 2 / (2 * H ^ 2) + F * e ^ 2) = r ^ 2 + √F' ^ 2 * e ^ 2 := by
          rw [Real.sq_sqrt F'_nonneg]
          simp only [F']
          field_simp
      _ ≤ _ := by linarith
  have weighs' : g.Weighs o device (kernel.w rod) δ₂ p := weighs.mono h_pos (min_le_right _ _)
  refine (read φ φ_mem test h_pos (solve.h_le.trans (min_le_right _ _)) solve.laid kernel rod p w_le
    weighs' U (u t).fst).trans ?_
  have := mul_le_mul_of_nonneg_left (add_le_add root
    ((Device.norm_pace_le (u t - test.toMotion)).trans (φ_near.trans (min_le_left _ _)))) K_nonneg
  change K * (_ + ‖(u t).fst - test.toMotion.fst‖) ≤ _ at this
  linarith

end MicroSimulator.FluidGrid
