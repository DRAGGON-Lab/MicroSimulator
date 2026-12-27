module

public import MicroSimulator.Convergence.SignalLaws /- releasesAt, spreadsAt -/
public import MicroSimulator.Convergence.Stirring /- heldAt, broughtAt -/
public import MicroSimulator.Coupling.Corners.SignalError /- IsCarrying -/
public import MicroSimulator.Transport.Scheme.LimitedLaid /- exists_limited -/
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

The signals are carried by the upwind scheme or by the limited one. The two differ in the
concentration that a face carries, and both are covered, because a step of the limited scheme is one
of the upwind scheme with a little less diffusion, `Model.IsRun.exists_upwind`. This asks that the
flow be slow on the scale of the grid, `|u| h ≤ d` for the velocity through each side and its
spacing, where the limited scheme is in use.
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
  /-- the concentrations that the flow carries from one site to another -/
  φ : ℕ → Fin model.names.signals → g.FluidSite → g.FluidSite → ℝ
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
  record.c (n + 1) k i -
    Δt * (record.grid n k).limitedRate (record.φ n k) (record.c (n + 1) k) 0 i -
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
  /-- it carries what is in the site it comes from, or a mean of this and what is in the next, if it
  is slow on the scale of the grid -/
  faces : ∀ n < record.N, ∀ k, (∀ i j, record.φ n k i j = record.c (n + 1) k i) ∨
    (∀ i j, record.φ n k i j ∈ Set.uIcc (record.c (n + 1) k i) (record.c (n + 1) k j)) ∧
      ∀ i s, |g.sideVelocity (record.U n) i s| * g.h s.1 ≤ d
  /-- the ports have nearly the levels that the flow among the cells gives them -/
  levels : ∀ n < record.N, ∀ k i,
    |record.ℓ n k i - portsOf start k (start.t + (n + 1 : ℕ) * Δt) (record.Z n) i| ≤ d
  /-- each step is solved but for a small amount -/
  steps : ∀ n < record.N, ∀ k,
    (∏ a, g.h a) * ∑ i, |record.residual behind Δt n k i| ≤ Δt * d

/-- **Every step of a run is one of the upwind scheme**, whichever scheme the run uses. The limited
scheme takes a little off the diffusivities. -/
theorem IsRun.exists_upwind {start : model.State} {g : FluidGrid ℝ} {record : Record start g}
    {axis : ℕ → Fin 3} {o : ℝ³} {behind : g.FluidSite → Direction → Behind g.FluidSite ℕ}
    {H G R α D₁ d Δt : ℝ} (run : IsRun record axis o behind H G R α D₁ d Δt) (small : d ≤ α / 2) :
    ∃ (grid : ℕ → Fin model.names.signals → TransportGrid g.FluidSite)
      (D : ℕ → Fin model.names.signals → g.FluidSite → Direction → ℝ), ∀ n < record.N, ∀ k,
        g.IsCarrying o behind (spreadsAt k (record.Z n)) (α / 2) D₁ (2 * d) (grid n k) (D n k)
          (record.U n) (record.lam n k) ∧
        ∀ i, record.residual behind Δt n k i = record.c (n + 1) k i -
          Δt * (grid n k).rate (record.c (n + 1) k) 0 i -
            (record.c n k i + Δt * (record.made n k i + ∑ s, sideFeed (D n k i) g.h
              (g.sideVelocity (record.U n) i) (record.ℓ n k) (behind i) s)) := by
  have d_pos : 0 < d := run.Δt_pos.trans_le run.Δt_le
  have each (n : ℕ) (k) : ∃ (grid : TransportGrid g.FluidSite) (D : g.FluidSite → Direction → ℝ),
      n < record.N → g.IsCarrying o behind (spreadsAt k (record.Z n)) (α / 2) D₁ (2 * d) grid D
          (record.U n) (record.lam n k) ∧
        ∀ i, record.residual behind Δt n k i = record.c (n + 1) k i -
          Δt * grid.rate (record.c (n + 1) k) 0 i -
            (record.c n k i + Δt * (record.made n k i + ∑ s, sideFeed (D i) g.h
              (g.sideVelocity (record.U n) i) (record.ℓ n k) (behind i) s)) := by
    by_cases n_lt : n < record.N
    swap
    · exact ⟨record.grid n k, record.D n k, fun now => absurd now n_lt⟩
    have carries := run.carries n n_lt k
    rcases run.faces n n_lt k with upwind | ⟨between, slow⟩
    · refine ⟨record.grid n k, record.D n k, fun _ => ⟨{ carries with
        least := fun i s => by linarith [carries.least i s]
        near := fun i s open_side => (carries.near i s open_side).trans (by linarith) },
          fun i => ?_⟩⟩
      unfold Record.residual TransportGrid.limitedRate TransportGrid.limitedFlux
      simp only [upwind]
      rfl
    · obtain ⟨grid, D, laid, D_mem, port, rate⟩ := carries.laid.exists_limited between fun i s =>
        (slow i s).trans (by linarith [carries.least i s])
      refine ⟨grid, D, fun _ => ⟨{
        laid := laid
        least := fun i s => by linarith [(D_mem i s).1, slow i s, carries.least i s]
        most := fun i s => (D_mem i s).2.trans (carries.most i s)
        lam_nonneg := carries.lam_nonneg
        near := fun i s open_side => by
          have own := abs_le.mp (carries.near i s open_side)
          exact abs_le.mpr ⟨by linarith [(D_mem i s).1, slow i s], by linarith [(D_mem i s).2]⟩
        conserves := carries.conserves
        still := carries.still }, fun i => ?_⟩⟩
      unfold Record.residual
      rw [rate]
      have feeds (s : Direction) : sideFeed (D i) g.h (g.sideVelocity (record.U n) i)
          (record.ℓ n k) (behind i) s = sideFeed (record.D n k i) g.h
            (g.sideVelocity (record.U n) i) (record.ℓ n k) (behind i) s := by
        unfold sideFeed
        rcases here : behind i s with j | p | _
        · rfl
        · simp only [port i s p here]
        · rfl
      simp only [feeds]
  choose grid D holds using each
  exact ⟨grid, D, fun n n_lt k => holds n k n_lt⟩

end MicroSimulator.Model
