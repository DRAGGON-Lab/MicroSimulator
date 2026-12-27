module

public import MicroSimulator.Cells.TentToWalls /- exists_tentUpTo_le -/
public import MicroSimulator.Coupling.Exchange.SiteWeights /- exists_tentWeight_weighs -/
public import MicroSimulator.WellPosedness.Equations.Numbers /- cellOf -/

/-!
# Where the cells of a document read the flow

A cell reads the flow around it through the kernel by which it drags on it, and at six places beside
it, up and down each axis, through narrower ones. The difference of a pair of these turns the cell.
So a colony reads the flow at finitely many spots, `Model.Spot`, and each spot has a cell, a kernel,
and weights that follow the center of the cell, `Model.exists_weightAt_le`.

On a grid a spot weighs each site by the integral of its tent over it, `Model.siteWeightAt`, and
these weights are near those of the kernel where the grid is fine
(`Model.exists_siteWeightAt_weighs`).
-/

@[expose] public section

open MeasureTheory Set

namespace MicroSimulator.Model

open Document

variable {model : Model} {start : model.State}

variable (start) in
/-- **A spot at which a colony reads the flow**: around a cell, or beside it along an axis, up or
down. -/
abbrev Spot := start.alive ⊕ (start.alive × Fin 3 × Bool)

/-- The cell that reads at a spot. -/
def cellAt : Spot start → start.alive
  | .inl i => i
  | .inr side => side.1

/-- The kernel by which it reads there. -/
noncomputable def kernelAt : Spot start → Kernel model.device
  | .inl _ => model.dragKernel
  | .inr side => model.besideKernel side.2.1 side.2.2

/-- The rod that reads at a spot, by the numbers of the cells. -/
noncomputable def rodAt (c : Spot start) (z : Number start → ℝ) : Rod :=
  (cellOf z (cellAt c)).pressed

/-- How far around the spot it reads. -/
noncomputable def reachAround : Spot start → ℝ
  | .inl i => model.flowReach (start.cell i).rest
  | .inr side => 5 / 2 * (start.cell side.1).rest.r

/-- How far the spot is from the cell. -/
noncomputable def shiftAt : Spot start → ℝ³
  | .inl _ => 0
  | .inr side => EuclideanSpace.single side.2.1
      (if side.2.2 then (start.cell side.1).rest.r else -(start.cell side.1).rest.r)

/-- **The weight of a spot at a place**, in the fluid or on its walls. -/
noncomputable def weightAt (c : Spot start) (z : Number start → ℝ) (x : ℝ³) : ℝ :=
  tentUpTo model.device (reachAround c)
    (model.environment.device.region.seat (centerOf z (cellAt c))) (shiftAt c) x

/-- The center of a cell is at most three times as far from another as any of its numbers. -/
theorem dist_centerOf_le (z z' : Number start → ℝ) (i : start.alive) :
    dist (centerOf z i) (centerOf z' i) ≤ 3 * ‖z - z'‖ := by
  rw [EuclideanSpace.dist_eq]
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  have each (j : Fin 3) : dist (centerOf z i j) (centerOf z' i j) ^ 2 ≤ ‖z - z'‖ ^ 2 :=
    pow_le_pow_left₀ dist_nonneg (norm_le_pi_norm (z - z') (i, .place j)) 2
  rw [Fin.sum_univ_three]
  nlinarith [each 0, each 1, each 2, sq_nonneg ‖z - z'‖]

/-- **A spot is read through a tent** that has its reach and its shift for all numbers of the
cells. -/
theorem exists_tent (c : Spot start) : ∃ (R : Rod → ℝ) (R_pos : ∀ rod, 0 < R rod)
    (shift : Rod → ℝ³) (small : ∀ rod, ‖shift rod‖ ≤ 2 / 5 * R rod),
      kernelAt c = model.tentBeside R R_pos shift small ∧
        (∀ z, R (rodAt c z) = reachAround c) ∧ ∀ z, shift (rodAt c z) = shiftAt c :=
  match c with
  | .inl _ => ⟨_, model.flowReach_pos, _, norm_zero_le_tent model.flowReach_pos, rfl,
      fun _ => rfl, fun _ => rfl⟩
  | .inr side => ⟨fun rod => 5 / 2 * rod.r, fun rod => mul_pos (by norm_num) rod.r_pos, _,
      fun rod => by cases side.2.2 <;> simp [abs_of_pos rod.r_pos] <;> linarith, rfl,
        fun _ => rfl, fun _ => rfl⟩

/-- **The weights of one spot** are those of its kernel, bounded, and they change little from place
to place and with the numbers of the cells. -/
private theorem exists_weightAt_le_of (bounded : Bornology.IsBounded model.device.Ω)
    (c : Spot start) : ∃ W ≥ 0, ∀ z : Number start → ℝ,
      (∀ x ∈ model.device.Ω, (kernelAt c).w (rodAt c z) x = weightAt c z x) ∧
      (∀ x ∈ closure model.device.Ω, |weightAt c z x| ≤ W) ∧
      (∀ x x', |weightAt c z x - weightAt c z x'| ≤ W * dist x x') ∧
      ∀ z', ∀ x ∈ closure model.device.Ω, |weightAt c z x - weightAt c z' x| ≤ W * ‖z - z'‖ := by
  obtain ⟨R, R_pos, shift, small, kernel_eq, R_eq, shift_eq⟩ := exists_tent c
  have reach_pos : 0 < reachAround c := (R_eq 0).symm ▸ R_pos _
  obtain ⟨W, W_nonneg, tent⟩ := exists_tentUpTo_le model.device bounded
    model.environment.device.region.seat model.environment.device.region.seat_mem R R_pos shift
      small (greatest := reachAround c) reach_pos
  refine ⟨3 * W, by positivity, fun z => ?_⟩
  obtain ⟨same, le, steady, near⟩ := tent (rodAt c z) (R_eq z).ge (R_eq z).le
  rw [R_eq, shift_eq] at same le steady near
  refine ⟨fun x x_mem => ?_, fun x x_mem => (le x x_mem).trans (by linarith),
    fun x x' => (steady x x').trans ?_, fun z' x x_mem => ?_⟩
  · rw [kernel_eq]
    exact same x x_mem
  · exact mul_le_mul_of_nonneg_right (by linarith) dist_nonneg
  · have moved := near (rodAt c z') (R_eq z').ge (R_eq z').le x x_mem
    rw [R_eq, shift_eq, dist_self, sub_self, abs_zero, add_zero, add_zero] at moved
    refine moved.trans ?_
    have seats := model.lipschitzWith_seat.dist_le_mul (rodAt c z).x (rodAt c z').x
    rw [NNReal.coe_one, one_mul] at seats
    refine (mul_le_mul_of_nonneg_left (seats.trans (dist_centerOf_le z z' (cellAt c)))
      W_nonneg).trans_eq ?_
    ring

/-- **The weights of the spots of a colony** are those of their kernels, bounded, and they change
little from place to place and with the numbers of the cells. -/
theorem exists_weightAt_le (bounded : Bornology.IsBounded model.device.Ω) :
    ∃ W ≥ 0, ∀ (c : Spot start) (z : Number start → ℝ),
      (∀ x ∈ model.device.Ω, (kernelAt c).w (rodAt c z) x = weightAt c z x) ∧
      (∀ x ∈ closure model.device.Ω, |weightAt c z x| ≤ W) ∧
      (∀ x x', |weightAt c z x - weightAt c z x'| ≤ W * dist x x') ∧
      ∀ z', ∀ x ∈ closure model.device.Ω, |weightAt c z x - weightAt c z' x| ≤ W * ‖z - z'‖ := by
  choose W W_nonneg each using fun c : Spot start => exists_weightAt_le_of bounded c
  have le (c : Spot start) : W c ≤ ∑ c, W c :=
    Finset.single_le_sum (fun c _ => W_nonneg c) (Finset.mem_univ c)
  refine ⟨∑ c, W c, Finset.sum_nonneg fun c _ => W_nonneg c, fun c z => ?_⟩
  obtain ⟨same, most, steady, near⟩ := each c z
  exact ⟨same, fun x x_mem => (most x x_mem).trans (le c),
    fun x x' => (steady x x').trans (mul_le_mul_of_nonneg_right (le c) dist_nonneg),
    fun z' x x_mem => (near z' x x_mem).trans (mul_le_mul_of_nonneg_right (le c) (norm_nonneg _))⟩

/-! ### The spots on a grid -/

/-- **The weight of a spot on each site of a grid**: the integral of its tent over the site, over
the sum of all, times how much the cell is in touch with the fluid. -/
noncomputable def siteWeightAt (g : FluidGrid ℝ) (o : ℝ³) (c : Spot start) (z : Number start → ℝ) :
    g.FluidSite → ℝ :=
  shares (exposure model.device (reachAround c)
    (model.environment.device.region.seat (centerOf z (cellAt c))))
      (g.tentWeight o (model.environment.device.region.seat (centerOf z (cellAt c)) + shiftAt c)
        (reachAround c))

/-- **These are the weights of the kernel** up to `δ`, on every fine grid whose sites fill the
device but for little. -/
theorem exists_siteWeightAt_weighs (bounded : Bornology.IsBounded model.device.Ω) {δ : ℝ}
    (δ_pos : 0 < δ) : ∃ η > 0, ∀ {g : FluidGrid ℝ} {o : ℝ³}, (∀ a, 0 < g.h a) →
      (∀ t, g.fluid t → g.tile o t ⊆ model.device.Ω) → ∑ a, g.h a ≤ η →
        volume.real (model.device.Ω \ ⋃ t : g.FluidSite, g.tile o t) ≤ η →
          ∀ (c : Spot start) (z : Number start → ℝ),
            g.Weighs o model.device ((kernelAt c).w (rodAt c z)) δ (siteWeightAt g o c z) := by
  have each (c : Spot start) : ∃ η > 0, ∀ {g : FluidGrid ℝ} {o : ℝ³}, (∀ a, 0 < g.h a) →
      (∀ t, g.fluid t → g.tile o t ⊆ model.device.Ω) → ∑ a, g.h a ≤ η →
        volume.real (model.device.Ω \ ⋃ t : g.FluidSite, g.tile o t) ≤ η →
          ∀ z : Number start → ℝ,
            g.Weighs o model.device ((kernelAt c).w (rodAt c z)) δ (siteWeightAt g o c z) := by
    obtain ⟨R, R_pos, shift, small, kernel_eq, R_eq, shift_eq⟩ := exists_tent c
    have reach_pos : 0 < reachAround c := (R_eq 0).symm ▸ R_pos _
    obtain ⟨η, η_pos, weighs⟩ := FluidGrid.exists_tentWeight_weighs bounded
      model.environment.device.region.seat model.environment.device.region.seat_mem R R_pos shift
        small (greatest := reachAround c) reach_pos δ_pos
    refine ⟨η, η_pos, fun h_pos inside h_le rest z => ?_⟩
    have here := weighs h_pos inside h_le rest (rodAt c z) (R_eq z).ge (R_eq z).le
    rw [R_eq, shift_eq] at here
    rw [kernel_eq]
    exact here
  choose η η_pos weighs using each
  obtain ⟨least, least_pos, least_le⟩ : ∃ least > 0, ∀ c, least ≤ η c := by
    rcases isEmpty_or_nonempty (Spot start) with none | some
    · exact ⟨1, one_pos, isEmptyElim⟩
    · obtain ⟨c, le⟩ := Finite.exists_min η
      exact ⟨η c, η_pos c, le⟩
  exact ⟨least, least_pos, fun h_pos inside h_le rest c =>
    weighs c h_pos inside (h_le.trans (least_le c)) (rest.trans (least_le c))⟩

/-- No weight is negative. -/
theorem siteWeightAt_nonneg {g : FluidGrid ℝ} (h_pos : ∀ a, 0 < g.h a) (o : ℝ³) (c : Spot start)
    (z : Number start → ℝ) (t : g.FluidSite) : 0 ≤ siteWeightAt g o c z t := by
  obtain ⟨R, R_pos, -, -, -, R_eq, -⟩ := exists_tent c
  have reach_pos : 0 < reachAround c := (R_eq 0).symm ▸ R_pos _
  have each (t : g.FluidSite) (y : ℝ³) : 0 ≤ g.tentWeight o y (reachAround c) t :=
    Finset.prod_nonneg fun a _ => axisWeight_nonneg (by
      have := h_pos a
      gcongr
      linarith)
  exact mul_nonneg (exposure_nonneg _ _ _)
    (div_nonneg (each t _) (Finset.sum_nonneg fun t _ => each t _))

/-- Those of a spot sum to at most one. -/
theorem sum_siteWeightAt_le (g : FluidGrid ℝ) (o : ℝ³) (c : Spot start) (z : Number start → ℝ) :
    ∑ t, siteWeightAt g o c z t ≤ 1 := by
  obtain ⟨R, R_pos, -, -, -, R_eq, -⟩ := exists_tent c
  have reach_pos : 0 < reachAround c := (R_eq 0).symm ▸ R_pos _
  simp only [siteWeightAt, shares]
  rw [← Finset.mul_sum, ← Finset.sum_div]
  exact (mul_le_mul_of_nonneg_left (div_self_le_one _) (exposure_nonneg _ _ _)).trans
    ((mul_one _).trans_le (exposure_le_one _ reach_pos _))

end MicroSimulator.Model
