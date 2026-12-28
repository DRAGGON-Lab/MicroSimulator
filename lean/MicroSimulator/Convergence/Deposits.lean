module

public import MicroSimulator.Convergence.Spots /- exists_siteWeightAt_weighs -/
public import MicroSimulator.Convergence.SignalLaws /- nearAt, aroundAt -/

/-!
# Where the cells of a document act on the signals

A cell takes up and releases signals through a tent around its seat, and it breaks them down and
fills the space around it through another. On a grid it weighs each site by the integral of the tent
over it, `Model.roomWeight`, as it does where it reads the flow.

A `Model.Record` asks that these weights be near those of the model, that none be negative, and that
what the cells release, break down, and slow be the deposits by them. Here the weights of the tents
are shown to be such weights on every grid that is fine enough (`Model.exists_roomWeight_weighs`).
-/

@[expose] public section

open MeasureTheory Set

namespace MicroSimulator.Model

open Document

variable {model : Model} {start : model.State}

/-- **The weight of the space around a cell on each site of a grid**, up to the distance `ρ`: the
integral of its tent over the site, over the sum of all, times how much the cell is in touch with
the fluid. -/
noncomputable def roomWeight (g : FluidGrid ℝ) (o : ℝ³) (ρ : ℝ) (i : start.alive)
    (z : Number start → ℝ) : g.FluidSite → ℝ :=
  shares (exposure model.device ρ (model.environment.device.region.seat (centerOf z i)))
    (g.tentWeight o (model.environment.device.region.seat (centerOf z i)) ρ)

/-- No such weight is negative. -/
theorem roomWeight_nonneg {g : FluidGrid ℝ} (h_pos : ∀ a, 0 < g.h a) (o : ℝ³) {ρ : ℝ}
    (ρ_pos : 0 < ρ) (i : start.alive) (z : Number start → ℝ) (t : g.FluidSite) :
    0 ≤ roomWeight g o ρ i z t :=
  FluidGrid.shares_tentWeight_nonneg h_pos (exposure_nonneg _ _ _) _ ρ_pos t

/-- **These are the weights of the tent** up to `δ`, on every fine grid whose sites fill the device
but for little. -/
theorem exists_roomWeight_weighs (bounded : Bornology.IsBounded model.device.Ω) {ρ : ℝ}
    (ρ_pos : 0 < ρ) {δ : ℝ} (δ_pos : 0 < δ) : ∃ η > 0, ∀ {g : FluidGrid ℝ} {o : ℝ³},
      (∀ a, 0 < g.h a) → (∀ t, g.fluid t → g.tile o t ⊆ model.device.Ω) → ∑ a, g.h a ≤ η →
        volume.real (model.device.Ω \ ⋃ t : g.FluidSite, g.tile o t) ≤ η →
          ∀ (i : start.alive) (z : Number start → ℝ), g.Weighs o model.device
            (tentUpTo model.device ρ (model.environment.device.region.seat (centerOf z i)) 0) δ
              (roomWeight g o ρ i z) := by
  have small : ∀ _ : Rod, ‖(0 : ℝ³)‖ ≤ 2 / 5 * ρ := fun _ => by rw [norm_zero]; positivity
  obtain ⟨η, η_pos, weighs⟩ := FluidGrid.exists_tentWeight_weighs bounded
    model.environment.device.region.seat model.environment.device.region.seat_mem (fun _ => ρ)
      (fun _ => ρ_pos) (fun _ => 0) small (greatest := ρ) ρ_pos δ_pos
  obtain ⟨W, -, tent⟩ := exists_tentUpTo_le model.device bounded
    model.environment.device.region.seat model.environment.device.region.seat_mem (fun _ => ρ)
      (fun _ => ρ_pos) (fun _ => 0) small (greatest := ρ) ρ_pos
  refine ⟨η, η_pos, fun h_pos inside h_le rest i z => ?_⟩
  have here := weighs h_pos inside h_le rest (cellOf z i).pressed le_rfl le_rfl
  rw [add_zero] at here
  refine ⟨fun t x x_mem => ?_, here.rest⟩
  have same := (tent (cellOf z i).pressed le_rfl le_rfl).1 x (inside t t.2 x_mem)
  have near := here.near t x x_mem
  rw [same] at near
  exact near

/-- **The weights by which the cells hear and release** and those by which they break down and slow
what diffuses are those of the model up to `δ`, on every fine grid whose sites fill the device but
for little. -/
theorem exists_roomWeights_weigh (bounded : Bornology.IsBounded model.device.Ω)
    {δ : ℝ} (δ_pos : 0 < δ) : ∃ η > 0, ∀ {g : FluidGrid ℝ} {o : ℝ³}, (∀ a, 0 < g.h a) →
      (∀ t, g.fluid t → g.tile o t ⊆ model.device.Ω) → ∑ a, g.h a ≤ η →
        volume.real (model.device.Ω \ ⋃ t : g.FluidSite, g.tile o t) ≤ η →
          ∀ (i : start.alive) (z : Number start → ℝ),
            g.Weighs o model.device (nearAt i z) δ
              (roomWeight g o (5 / 2 * (start.cell i).rest.r) i z) ∧
            g.Weighs o model.device (aroundAt i z) δ
              (roomWeight g o (model.degradationRadius : ℚ) i z) := by
  obtain ⟨η₀, η₀_pos, around⟩ := exists_roomWeight_weighs (start := start) bounded
    (Rat.cast_pos.mpr model.degradationRadius.2) δ_pos
  choose η η_pos near using fun i : start.alive => exists_roomWeight_weighs (start := start)
    bounded (mul_pos (by norm_num : (0 : ℝ) < 5 / 2) (start.cell i).rest.r_pos) δ_pos
  obtain ⟨least, least_pos, least_le⟩ : ∃ least > 0, ∀ i, least ≤ η i := by
    rcases isEmpty_or_nonempty start.alive with none | some
    · exact ⟨1, one_pos, isEmptyElim⟩
    · obtain ⟨i, le⟩ := Finite.exists_min η
      exact ⟨η i, η_pos i, le⟩
  refine ⟨min least η₀, lt_min least_pos η₀_pos, fun h_pos inside h_le rest i z => ⟨?_, ?_⟩⟩
  · have le := (min_le_left least η₀).trans (least_le i)
    exact near i h_pos inside (h_le.trans le) (rest.trans le) i z
  · have le := min_le_right least η₀
    exact around h_pos inside (h_le.trans le) (rest.trans le) i z

end MicroSimulator.Model
