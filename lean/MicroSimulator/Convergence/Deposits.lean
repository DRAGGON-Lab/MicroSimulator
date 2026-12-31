module

public import MicroSimulator.Coupling.Exchange.SiteWeights /- tentWeight, shares -/
public import MicroSimulator.WellPosedness.Equations.Numbers /- centerOf -/

/-!
# Where the cells of a document act on the signals

A cell takes up and releases signals through a tent around its seat, and it breaks them down and
fills the space around it through another. On a grid it weighs each site by the integral of the tent
over it, `Model.roomWeight`, as it does where it reads the flow.

A `Model.Record` asks that these weights be near those of the model, that none be negative, and that
what the cells release, break down, and slow be the deposits by them. On a fine grid they are near,
`Model.exists_weights_weigh`.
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

end MicroSimulator.Model
