module

public import MicroSimulator.Convergence.Deposits /- roomWeight -/
public import MicroSimulator.Convergence.Spots /- siteWeightAt -/
public import MicroSimulator.Convergence.SignalLaws /- nearAt_follows -/
public import MicroSimulator.WellPosedness.Continuity.NearState /- statesInRange -/

/-!
# One grid weighs for all colonies

The cells of a run read the flow and the signals by weights that are integrals of tents over the
sites. On a fine grid these are near the weights of the model. How fine it has to be depends on how
wide the tents are, and a tent is as wide as `5/2` radii of its cell or some length that the
document states. The radii of all colonies in the range of the check lie between two positive
numbers. So one grid serves for every colony that events lead to, `Model.exists_weights_weigh`.
-/

@[expose] public section

open MeasureTheory

namespace MicroSimulator.Model

open Document

variable {model : Model} {limits : model.Limits}

/-- **The weights of the cells on a grid are those of the model** up to `δ`: those by which they
read the flow, those by which they hear and release, and those by which they act on the space around
them. -/
structure WeighsAll (start : model.State) (g : FluidGrid ℝ) (o : ℝ³) (δ : ℝ) : Prop where
  /-- by these they read the flow -/
  spots : ∀ (c : Spot start) (z : Number start → ℝ),
    g.Weighs o model.device ((kernelAt c).w (rodAt c z)) δ (siteWeightAt g o c z)
  /-- by these they hear and release -/
  near : ∀ (i : start.alive) (z : Number start → ℝ), g.Weighs o model.device (nearAt i z) δ
    (roomWeight g o (5 / 2 * (start.cell i).rest.r) i z)
  /-- by these they act around them -/
  around : ∀ (i : start.alive) (z : Number start → ℝ), g.Weighs o model.device (aroundAt i z) δ
    (roomWeight g o (model.degradationRadius : ℚ) i z)

/-- A cell in range is as thick as the limits say. -/
theorem r_mem_of_inRange {start : model.State} (within : start ∈ statesInRange limits)
    (i : start.alive) : (start.cell i).rest.r ∈ Set.Icc limits.thinnest limits.thickest := by
  obtain ⟨_, inRange⟩ := within
  exact ⟨(limits.thinnest_le _).trans (inRange.least_radius i),
    (inRange.greatest_radius i).trans (limits.le_thickest _)⟩

/-- **On every fine grid the weights are those of the model**, for all colonies in the range of the
check. -/
theorem exists_weights_weigh (limits : model.Limits) (bounded : Bornology.IsBounded model.device.Ω)
    {δ : ℝ} (δ_pos : 0 < δ) : ∃ η > 0, ∀ {g : FluidGrid ℝ} {o : ℝ³}, (∀ a, 0 < g.h a) →
      (∀ t, g.fluid t → g.tile o t ⊆ model.device.Ω) → ∑ a, g.h a ≤ η →
        volume.real (model.device.Ω \ ⋃ t : g.FluidSite, g.tile o t) ≤ η →
          ∀ start ∈ statesInRange limits, WeighsAll start g o δ := by
  let seat := model.environment.device.region.seat
  have seat_mem := model.environment.device.region.seat_mem
  let least : ℝ := 5 / 2 * limits.thinnest
  let greatest : ℝ := 5 / 2 * limits.thickest
  have least_pos : 0 < least := mul_pos (by norm_num) limits.thinnest_pos
  have width {start : model.State} (within : start ∈ statesInRange limits) (i : start.alive) :
      least ≤ 5 / 2 * (start.cell i).rest.r ∧ 5 / 2 * (start.cell i).rest.r ≤ greatest := by
    have mem := r_mem_of_inRange within i
    exact ⟨mul_le_mul_of_nonneg_left mem.1 (by norm_num),
      mul_le_mul_of_nonneg_left mem.2 (by norm_num)⟩
  -- the reach of a cell in the flow
  obtain ⟨η₁, η₁_pos, drag⟩ := FluidGrid.exists_tentWeight_weighs bounded seat seat_mem
    model.flowReach model.flowReach_pos (fun _ => 0) (norm_zero_le_tent model.flowReach_pos)
      (least := min model.averagingRadius least) (greatest := max model.averagingRadius greatest)
        (lt_min model.averagingRadius_pos least_pos) δ_pos
  choose η₂ η₂_pos beside using fun side : Fin 3 × Bool =>
    FluidGrid.exists_tentWeight_weighs bounded seat seat_mem (fun rod => 5 / 2 * rod.r)
      (fun rod => mul_pos (by norm_num) rod.r_pos)
        (fun rod => EuclideanSpace.single side.1 (if side.2 then rod.r else -rod.r)) (fun rod => by
          cases side.2 <;> simp [abs_of_pos rod.r_pos] <;> linarith)
          (greatest := greatest) least_pos δ_pos
  obtain ⟨η₃, η₃_pos, near⟩ := FluidGrid.exists_tentWeight_weighs bounded seat seat_mem
    (fun rod => 5 / 2 * rod.r) (fun rod => mul_pos (by norm_num) rod.r_pos) (fun _ => 0)
      (norm_zero_le_tent fun rod => mul_pos (by norm_num) rod.r_pos) (greatest := greatest)
        least_pos δ_pos
  have ρ_pos : (0 : ℝ) < (model.degradationRadius : ℚ) :=
    Rat.cast_pos.mpr model.degradationRadius.2
  obtain ⟨η₄, η₄_pos, around⟩ := FluidGrid.exists_tentWeight_weighs bounded seat seat_mem
    (fun _ => (model.degradationRadius : ℚ)) (fun _ => ρ_pos) (fun _ => 0)
      (norm_zero_le_tent fun _ => ρ_pos) (greatest := (model.degradationRadius : ℚ)) ρ_pos δ_pos
  obtain ⟨η₀, η₀_pos, η₀_le⟩ : ∃ η₀ > 0, ∀ side, η₀ ≤ η₂ side := by
    obtain ⟨side, le⟩ := Finite.exists_min η₂
    exact ⟨η₂ side, η₂_pos side, le⟩
  refine ⟨min (min η₁ η₀) (min η₃ η₄), by positivity, fun {g o} h_pos inside fine rest start
    within => ?_⟩
  have ⟨le₁₂, le₃₄⟩ := le_min_iff.mp (le_refl (min (min η₁ η₀) (min η₃ η₄)))
  have ⟨le₁, le₂⟩ := le_min_iff.mp le₁₂
  have ⟨le₃, le₄⟩ := le_min_iff.mp le₃₄
  refine ⟨fun c z => ?_, fun i z => ?_, fun i z => ?_⟩
  · match c with
    | .inl i =>
      have mem := width within i
      have reach : model.flowReach (cellOf z i).pressed ∈
          Set.Icc (min model.averagingRadius least) (max model.averagingRadius greatest) := by
        unfold flowReach
        split_ifs
        exacts [⟨min_le_left _ _, le_max_left _ _⟩,
          ⟨(min_le_right _ _).trans mem.1, mem.2.trans (le_max_right _ _)⟩]
      exact drag h_pos inside (fine.trans le₁) (rest.trans le₁) (cellOf z i).pressed reach.1 reach.2
    | .inr (i, axis, up) =>
      exact beside (axis, up) h_pos inside (fine.trans (le₂.trans (η₀_le _)))
        (rest.trans (le₂.trans (η₀_le _))) (cellOf z i).pressed (width within i).1
          (width within i).2
  · have here := near h_pos inside (fine.trans le₃) (rest.trans le₃) (cellOf z i).rest
      (width within i).1 (width within i).2
    rw [add_zero] at here
    refine ⟨fun t x x_mem => ?_, here.rest⟩
    rw [← (nearAt_follows (R := 0) bounded i).1 z x (inside t t.2 x_mem)]
    exact here.near t x x_mem
  · have here := around h_pos inside (fine.trans le₄) (rest.trans le₄) (cellOf z i).rest le_rfl
      le_rfl
    rw [add_zero] at here
    refine ⟨fun t x x_mem => ?_, here.rest⟩
    rw [← (aroundAt_follows (R := 0) bounded i).1 z x (inside t t.2 x_mem)]
    exact here.near t x x_mem

end MicroSimulator.Model
