module

public import MicroSimulator.Convergence.SignalLaws /- releasesAt, spreadsAt -/
public import MicroSimulator.Convergence.Stirring /- heldAt, broughtAt -/
public import MicroSimulator.Coupling.Corners.SignalError /- IsCarrying -/
public import MicroSimulator.WellPosedness.Equations.AnsweringPorts /- portsOf -/

/-!
# The record of a run

A run of a document goes from event to event in steps of one length on one grid. What it computes
between two events is a `Model.Record`: at each step the numbers of the cells, the velocities and
pressures of the solve, what the cells read and gave, and the concentrations of the signals with all
that changes them.

`Model.IsRun` says when such a record is that of a run, up to an error `d`. Nothing in it refers to
a solution of the document. Each step is held against the laws of the document at the numbers, the
readings, and the time of the run itself, whose clock may be a little off. So the conditions can be
checked on a run, and they mean the same after an event as before it.
-/

@[expose] public section

open MicroSimulator.Lattice (Direction)
open scoped Matrix

namespace MicroSimulator.Model

open Document

variable {model : Model}

/-- **What a run computes between two events** of the colony `start`, on the grid `g`. -/
structure Record (start : model.State) (g : FluidGrid ℝ) where
  /-- how many steps it takes -/
  N : ℕ
  /-- the pressures held outside the grid -/
  held : ℕ → g.shape.Face → ℝ
  /-- the weights by which the cells read the velocities at their spots -/
  p : ℕ → Spot start → g.FluidSite → ℝ
  /-- the velocities that a solve is given for the cells -/
  fed : ℕ → Spot start → ℝ³
  /-- the velocities that it finds -/
  U : ℕ → g.shape.Face → ℝ
  /-- the pressures that it finds -/
  Q : ℕ → g.shape.Sites → ℝ
  /-- the numbers of the cells -/
  Z : ℕ → Number start → ℝ
  /-- what the cells hear of the signals -/
  hear : ℕ → start.alive → Fin model.names.signals → ℝ
  /-- the weights by which they hear -/
  w : ℕ → start.alive → g.FluidSite → ℝ
  /-- what they release -/
  m : ℕ → Fin model.names.signals → g.FluidSite → ℝ
  /-- how fast they break the signals down -/
  lam : ℕ → Fin model.names.signals → g.FluidSite → ℝ
  /-- the concentrations -/
  c : ℕ → Fin model.names.signals → g.FluidSite → ℝ
  /-- the transport of the signals -/
  grid : ℕ → Fin model.names.signals → TransportGrid g.FluidSite
  /-- the diffusivities at the sides of the sites -/
  D : ℕ → Fin model.names.signals → g.FluidSite → Direction → ℝ
  /-- the levels at the ports -/
  ℓ : ℕ → Fin model.names.signals → ℕ → ℝ

namespace Record

variable {start : model.State} {g : FluidGrid ℝ}

/-- What the cells read of the velocities in a step. -/
noncomputable def reads (record : Record start g) (n : ℕ) (c : Spot start) : ℝ³ :=
  g.siteRead (record.p n c) (record.U n)

/-- **What a step makes of a signal** at a site: what the cells release there, less what they take
up, in proportion to the concentration at the start of the step. -/
noncomputable def made (record : Record start g) (n : ℕ) (k : Fin model.names.signals)
    (i : g.FluidSite) : ℝ :=
  record.m n k i - (∑ j, takesAt k (record.Z n) (record.hear n) j / record.hear n j k *
    (record.w n j i / ∏ a, g.h a)) * record.c n k i

/-- What a step leaves of the balance of a signal at a site. -/
noncomputable def residual (record : Record start g)
    (behind : g.FluidSite → Direction → Behind g.FluidSite ℕ) (Δt : ℝ) (n : ℕ)
    (k : Fin model.names.signals) (i : g.FluidSite) : ℝ :=
  record.c (n + 1) k i - Δt * (record.grid n k).rate (record.c (n + 1) k) 0 i -
    (record.c n k i + Δt * (record.made n k i + ∑ s, sideFeed (record.D n k i) g.h
      (g.sideVelocity (record.U n) i) (record.ℓ n k) (behind i) s))

end Record

/-- **A record is that of a run** of the document from the state `start`, with steps of length `Δt`
and errors of at most `d`. The clock of the run shows the time of this state when it begins. Of the
concentrations in that state nothing is asked, since the record has its own. The first solve is
given velocities of a size of at most `G`, and what the cells make of a reading is known to `d`
where it is of a size of at most `R`. The flow is solved once in each step, and not in the last
state. There the cells hear the signals, by which an event may be due. -/
structure IsRun {start : model.State} {g : FluidGrid ℝ} (record : Record start g)
    (axis : ℕ → Fin 3) (o : ℝ³) (behind : g.FluidSite → Direction → Behind g.FluidSite ℕ)
    (H G R α D₁ d Δt : ℝ) : Prop where
  /-- time passes -/
  Δt_pos : 0 < Δt
  /-- the steps are short -/
  Δt_le : Δt ≤ d
  /-- every spacing is positive -/
  h_pos : ∀ a, 0 < g.h a
  /-- the grid is fine -/
  h_le : ∑ a, g.h a ≤ d
  /-- it is laid over the device, whose ports hold nearly their pressures, or bring in nearly what
  they state -/
  laid : ∀ n ≤ record.N, ∃ P', g.IsLaidOver o model.device axis P' (record.held n) ∧
    (n < record.N → g.IsDriven o model.device model.stating
      (((model.environment.viscosity : ℚ) : ℝ)⁻¹ • model.heldAt (start.t + n * Δt))
      (model.broughtAt (start.t + n * Δt)) P' d (record.U n))
  /-- there are walls at both ends of some axis -/
  sheltered : ∃ a, g.IsSheltered a ∧ (g.shape.dim a + 1) * g.h a ≤ H
  /-- the cells begin with the numbers that they have in the state -/
  begins : ‖record.Z 0 - numbersOf start.cell‖ ≤ d
  /-- the weights at the spots are those of the cells -/
  weighs : ∀ n < record.N, ∀ c,
    g.Weighs o model.device ((kernelAt c).w (rodAt c (record.Z n))) d (record.p n c)
  /-- no weight is negative -/
  p_nonneg : ∀ n < record.N, ∀ c t, 0 ≤ record.p n c t
  /-- those of a spot sum to at most one -/
  p_sum_le : ∀ n < record.N, ∀ c, ∑ t, record.p n c t ≤ 1
  /-- what the first solve is given has a bound -/
  starts : ∀ c, ‖record.fed 0 c‖ ≤ G
  /-- a later one is given what the cells made of the solve before -/
  gives : ∀ n < record.N, ‖record.reads n‖ ≤ R → ∀ c,
    ‖record.fed (n + 1) c - giveAt c (record.Z n) (record.reads n)‖ ≤ d
  /-- the solve finds no flow where the grid carries none -/
  idle : ∀ n < record.N, ∀ x, g.carries x = false → record.U n x = 0
  /-- its forces balance but for a small residual -/
  balance : ∀ n < record.N, ∀ x, g.carries x →
    |(g.A (g.sidesDrag (record.p n) (fun c => dragAt c (record.Z n))
        ((∏ a, g.h a) * (model.environment.viscosity : ℚ))) *ᵥ record.U n + g.G *ᵥ record.Q n) x -
      (g.force 0 (record.held n) 0 x + g.sidesPush (record.p n)
        (fun c => dragAt c (record.Z n)) ((∏ a, g.h a) * (model.environment.viscosity : ℚ))
          (record.fed n) x)| ≤ d
  /-- the fluid is hardly compressed -/
  leaks : ∀ n < record.N, g.leak (record.U n) (record.Q n) ≤ d
  /-- a step advances the cells at the rate by what they read and hear -/
  moves : ∀ n < record.N, ‖record.reads n‖ ≤ R → ‖record.Z (n + 1) - record.Z n -
    Δt • rateBy (record.hear n, record.Z n) (record.reads n)‖ ≤ Δt * d
  /-- what lies behind a side is what the device has there -/
  backs : g.Backs o model.device behind
  /-- no concentration is negative -/
  c_nonneg : ∀ n ≤ record.N, ∀ k i, 0 ≤ record.c n k i
  /-- the cells weigh the sites by their weights -/
  near : ∀ n ≤ record.N, ∀ j, g.Weighs o model.device (nearAt j (record.Z n)) d (record.w n j)
  /-- no such weight is negative -/
  w_nonneg : ∀ n ≤ record.N, ∀ j i, 0 ≤ record.w n j i
  /-- they hear by these weights -/
  hears : ∀ n ≤ record.N, ∀ j k, record.hear n j k = ∑ i, record.w n j i * record.c n k i
  /-- they release what their numbers and what they hear asks -/
  releases : ∀ n < record.N, ∀ k (i : g.FluidSite), ∀ x ∈ g.tile o i,
    |record.m n k i - releasesAt k (record.Z n) (record.hear n) x| ≤ d
  /-- so do they break down -/
  loses : ∀ n < record.N, ∀ k (i : g.FluidSite), ∀ x ∈ g.tile o i,
    |record.lam n k i - losesAt k (record.Z n) (record.hear n) x| ≤ d
  /-- the flow carries each signal, which diffuses among the cells -/
  carries : ∀ n < record.N, ∀ k, g.IsCarrying o behind (spreadsAt k (record.Z n)) α D₁ d
    (record.grid n k) (record.D n k) (record.U n) (record.lam n k)
  /-- the ports have nearly the levels that the flow among the cells gives them -/
  levels : ∀ n < record.N, ∀ k i,
    |record.ℓ n k i - portsOf start k (start.t + (n + 1 : ℕ) * Δt) (record.Z n) i| ≤ d
  /-- each step is solved but for a small amount -/
  steps : ∀ n < record.N, ∀ k,
    (∏ a, g.h a) * ∑ i, |record.residual behind Δt n k i| ≤ Δt * d

end MicroSimulator.Model
