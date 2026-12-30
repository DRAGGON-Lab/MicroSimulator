module

public import MicroSimulator.Convergence.SignalLaws /- releasesAt, spreadsAt -/
public import MicroSimulator.Convergence.Stirring /- heldAt, broughtAt -/
public import MicroSimulator.Convergence.Substeps /- IsAdvanced -/
public import MicroSimulator.Coupling.Colony.HeardRun /- IsCarrying, amount, tankTakes -/
public import MicroSimulator.Transport.Scheme.LimitedLaid /- exists_limited -/
public import MicroSimulator.Transport.Scheme.Relaxed /- IsSwept, sub_takenFrom_nonneg -/

/-!
# The record of a run

A run of a document goes from event to event in steps of one length on one grid. What it computes
between two events is a `Model.Record`: at each step the numbers of the cells, the velocities and
pressures of the solve, what the cells read and gave, and the concentrations of the signals with all
that changes them. The reservoirs behind the ports have levels of their own.

`Model.IsRun` says when such a record is that of a run, up to an error `d`. Nothing in it refers to
a solution of the document. Each step is held against the laws of the document at the numbers, the
readings, and the time of the run itself, whose clock may be a little off. So the conditions can be
checked on a run, and they mean the same after an event as before it.

The signals are carried by the upwind scheme or by the limited one. The two differ in the
concentration that a face carries, and both are covered, because a step of the limited scheme is one
of the upwind scheme with a little less diffusion, `Model.IsRunBy.exists_upwind`. Where the flow is
fast on the scale of the grid, what the limited scheme adds is a flux of its own instead. A solve
may have such velocities at a few sides, for its residual is small only in the mean, and nothing is
asked of them.
-/

@[expose] public section

open MicroSimulator.Lattice (Direction)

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
  /-- the step from whose cells the drag and the push of a solve were last taken, or a negative
  number if they are older than the run -/
  took : ℕ → ℤ
  /-- the drag of the cells that a solve has at each site -/
  drag : ℕ → g.shape.Sites → ℝ
  /-- their push that it has there -/
  push : ℕ → Fin 3 → g.shape.Sites → ℝ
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
  /-- the step from whose cells the medium around them was last taken, which is what they break down
  and how they slow what diffuses, or a negative number if it is older than the run -/
  was : ℕ → ℤ
  /-- the weights by which they break down signals and fill the space around them -/
  v : ℕ → start.alive → g.FluidSite → ℝ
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
  /-- the levels at the ports without a reservoir -/
  ℓ : ℕ → Fin model.names.signals → ℕ → ℝ
  /-- the levels in the reservoirs -/
  b : ℕ → Fin model.names.signals → ℕ → ℝ
  /-- how fast each reservoir runs over -/
  over : ℕ → ℕ → ℝ

namespace Record

variable {start : model.State} {g : FluidGrid ℝ}

/-- What the cells read of the velocities in a step. -/
noncomputable def reads (record : Record start g) (n : ℕ) (c : Spot start) : ℝ³ :=
  g.siteRead (record.p n c) (record.U n)

/-- **The cells keep to a size** at a step: their numbers and what they hear are at most `R`. -/
def Fits (record : Record start g) (R : ℝ) (n : ℕ) : Prop :=
  ‖record.Z n‖ ≤ R ∧ ‖record.hear n‖ ≤ R

/-- What keeps to a size keeps to a greater one. -/
theorem Fits.mono {record : Record start g} {R R' : ℝ} {n : ℕ} (fits : record.Fits R' n)
    (le : R' ≤ R) : record.Fits R n :=
  ⟨fits.1.trans le, fits.2.trans le⟩

/-- **How fast the cells take a signal up** at a site, for each unit of what is there. -/
noncomputable def uptake (record : Record start g) (n : ℕ) (k : Fin model.names.signals)
    (i : g.FluidSite) : ℝ :=
  ∑ j, takesAt k (record.Z n) (record.hear n) j / record.hear n j k * (record.w n j i / ∏ a, g.h a)

/-- **What a step makes of a signal** at a site: what the cells release there, less what they take
up, in proportion to the concentration at the start of the step. -/
noncomputable def made (record : Record start g) (n : ℕ) (k : Fin model.names.signals)
    (i : g.FluidSite) : ℝ :=
  record.m n k i - record.uptake n k i * record.c n k i

/-- **How much of its diffusivity a signal keeps** in a site, by the volumes of the cells in it and
how much they hinder, if the medium of the step `n` is taken from the cells of the step `r`. -/
noncomputable def openAt (record : Record start g) (n r : ℕ) (t : g.FluidSite) : ℝ :=
  crowdedDiffusivity
    (g.deposit (record.v n) (fun i => hindrance (model.inside (start.cell i).mark.strain) *
      (cellOf (record.Z r) i).pressed.capsuleVolume) t)
    (g.deposit (record.v n) (fun i => (cellOf (record.Z r) i).pressed.capsuleVolume) t)

/-- **The diffusivity at a side**: between two sites the harmonic mean of theirs, and at a port that
of the site. -/
noncomputable def spreads (record : Record start g)
    (behind : g.FluidSite → Direction → Behind g.FluidSite ℕ) (n r : ℕ)
    (k : Fin model.names.signals) (i : g.FluidSite) (s : Direction) : ℝ :=
  model.coupled.D k * match behind i s with
    | .site j => faceShare (record.openAt n r i) (record.openAt n r j)
    | _ => record.openAt n r i

/-- The drag of the cells of a step at each site, by which they slow the fluid. -/
noncomputable def dragOf (record : Record start g) (n : ℕ) : g.shape.Sites → ℝ :=
  g.siteDrag (record.p n) (fun c => dragAt c (record.Z n))
    ((∏ a, g.h a) * (model.environment.viscosity : ℚ))

/-- The push of the cells of a step at each site, by the velocities that its solve is given. -/
noncomputable def pushOf (record : Record start g) (n : ℕ) : Fin 3 → g.shape.Sites → ℝ :=
  g.sitePush (record.p n) (fun c => dragAt c (record.Z n))
    ((∏ a, g.h a) * (model.environment.viscosity : ℚ)) (record.fed n)

/-- **What a run has from before the step `n` is of a size of at most `G`**: the velocities that the
solve of this step is given, what the cells break down in the steps whose medium is older, and the
drag and the push in the solves that have those of an older step. So are the concentrations with
which the step begins, at the sites and in the reservoirs. -/
structure IsGiven (record : Record start g) (n : ℕ) (G : ℝ) : Prop where
  /-- so are the velocities -/
  fed : ∀ c, ‖record.fed n c‖ ≤ G
  /-- so is the breakdown -/
  lam : ∀ i < record.N, record.was i < n → ∀ k x, record.lam i k x ≤ G
  /-- so are the drag and the push -/
  kept : ∀ i < record.N, record.took i < n → ∀ t, record.drag i t ∈ Set.Icc 0 G ∧
    ∀ a, |record.push i a t| ≤ G
  /-- so are the concentrations -/
  most : ∀ k, (∀ i, record.c n k i ≤ G) ∧ ∀ j ∈ model.device.reservoirs.held, record.b n k j ≤ G

/-- What has a bound has every greater one. -/
theorem IsGiven.mono {record : Record start g} {n : ℕ} {G G' : ℝ} (given : record.IsGiven n G)
    (le : G ≤ G') : record.IsGiven n G' :=
  ⟨fun c => (given.fed c).trans le, fun i i_lt older k x => (given.lam i i_lt older k x).trans le,
    fun i i_lt older t => (given.kept i i_lt older t).imp (fun mem => ⟨mem.1, mem.2.trans le⟩)
      fun small a => (small a).trans le,
    fun k => ⟨fun i => ((given.most k).1 i).trans le, fun j j_mem =>
      ((given.most k).2 j j_mem).trans le⟩⟩

/-- **What a run leaves is of a size of at most `G`**: what a later step would have from before the
last state, and what the cells of the last state break down, with their drag and their push. A flow
or a medium that is taken from these cells may outlast them, since an event changes the colony
before the next is taken. -/
structure Leaves (record : Record start g) (o : ℝ³) (d G : ℝ) : Prop where
  /-- what is from before the last state has the bound -/
  given : record.IsGiven record.N G
  /-- so does what its cells break down -/
  breaks : ∀ v : start.alive → g.FluidSite → ℝ,
    (∀ j, g.Weighs o model.device (aroundAt j (record.Z record.N)) d (v j)) →
      ∀ (k : Fin model.names.signals) (lam : g.FluidSite → ℝ), (∀ i, |lam i - g.deposit v (fun j =>
        breaksOf ((record.hear record.N, record.Z record.N) : Sensed start) j k) i| ≤ d) →
          ∀ i, lam i ≤ G
  /-- and so do their drag and their push -/
  resists : ∀ p : Spot start → g.FluidSite → ℝ, (∀ c, g.Weighs o model.device
    ((kernelAt c).w (rodAt c (record.Z record.N))) d (p c)) → (∀ c t, 0 ≤ p c t) → ∀ t,
      g.siteDrag p (fun c => dragAt c (record.Z record.N))
        ((∏ a, g.h a) * (model.environment.viscosity : ℚ)) t ∈ Set.Icc 0 G ∧
      ∀ a, |g.sitePush p (fun c => dragAt c (record.Z record.N))
        ((∏ a, g.h a) * (model.environment.viscosity : ℚ)) (record.fed record.N) a t| ≤ G

/-- What a run leaves has every greater bound. -/
theorem Leaves.mono {record : Record start g} {o : ℝ³} {d G G' : ℝ} (leaves : record.Leaves o d G)
    (le : G ≤ G') : record.Leaves o d G' where
  given := leaves.given.mono le
  breaks := fun v around k lam near i => (leaves.breaks v around k lam near i).trans le
  resists := fun p weighs nonneg t => (leaves.resists p weighs nonneg t).imp
    (fun mem => ⟨mem.1, mem.2.trans le⟩) fun small a => (small a).trans le

/-- What a step leaves of the balance of a signal at a site. A reservoir holds its level through the
step at the ports that open onto it. -/
noncomputable def residual (record : Record start g)
    (behind : g.FluidSite → Direction → Behind g.FluidSite ℕ) (Δt : ℝ) (n : ℕ)
    (k : Fin model.names.signals) (i : g.FluidSite) : ℝ :=
  record.c (n + 1) k i -
    Δt * (record.grid n k).limitedRate (record.φ n k) (record.c (n + 1) k) 0 i -
    (record.c n k i + Δt * (record.made n k i + ∑ s, sideFeed (record.D n k i) g.h
      (g.sideVelocity (record.U n) i) (portLevel model.device.reservoirs.behind (record.ℓ n k)
        (record.b n k)) (behind i) s))

/-- What it leaves of the balance of a reservoir, which gives and takes through its ports, is fed,
and keeps a share of what it has as it runs over. -/
noncomputable def tankResidual (record : Record start g)
    (behind : g.FluidSite → Direction → Behind g.FluidSite ℕ) (Δt : ℝ) (n : ℕ)
    (k : Fin model.names.signals) (j : ℕ) : ℝ :=
  record.b (n + 1) k j - Hearing.keptIn Δt (record.over n) j * (record.b n k j -
    Δt * g.tankTakes model.device behind (record.D n k) (record.U n) (record.c (n + 1) k)
      (record.b n k) j + Δt * (model.device.reservoirs.renewal j * model.feed k j))

/-- **A solve that tests the residual of every site against the step** leaves as little as
`Model.IsRunBy.steps` and `Model.IsRunBy.even` ask. Its tolerance `τ` counts per unit of time and is
the same on every grid: it only has to be small by the volume `V` of the fluid and the
reservoirs. -/
theorem solved_of_abs_residual_le (record : Record start g)
    {behind : g.FluidSite → Direction → Behind g.FluidSite ℕ} {Δt τ V d : ℝ}
    (h_pos : ∀ a, 0 < g.h a) (Δt_nonneg : 0 ≤ Δt) (τ_nonneg : 0 ≤ τ) (τ_le : τ ≤ 1)
    (small : V * τ ≤ d) (volume : (∏ a, g.h a) * Fintype.card g.FluidSite +
      ∑ j ∈ model.device.reservoirs.held, (model.device.reservoirs.size j : ℝ) ≤ V)
    {n : ℕ} {k : Fin model.names.signals}
    (sites : ∀ i, |record.residual behind Δt n k i| ≤ Δt * τ)
    (tanks : ∀ j ∈ model.device.reservoirs.held, |record.tankResidual behind Δt n k j| ≤ Δt * τ) :
    g.amount model.device (record.residual behind Δt n k) (record.tankResidual behind Δt n k) ≤
      Δt * d ∧ ∀ i, |record.residual behind Δt n k i| ≤ Δt := by
  refine ⟨(FluidGrid.amount_le h_pos sites tanks).trans ?_, fun i =>
    (sites i).trans (mul_le_of_le_one_right Δt_nonneg τ_le)⟩
  refine (mul_le_mul_of_nonneg_right volume (mul_nonneg Δt_nonneg τ_nonneg)).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left small Δt_nonneg

end Record

/-- **A record is that of a run by the laws of the document**, with the cells of the state `start`,
steps of length `Δt`, and errors of at most `d`. At the step `n` the ports and the media state `here
n`. What it has from before it begins is of a size of at most `G`. The medium around the cells,
which is what they break down and how they slow what diffuses, is taken anew at least every `lag`
steps. So it may be that of an earlier step, and in the first steps it may be older than the run.
The same holds of the drag and the push of the cells in the solves, while the ports go on.
What the cells do is known to `d` where their numbers and what they hear and read are of a size of
at most `R`. The flow is solved once in each step, and not in the last state. There the cells hear
the signals, by which an event may be due. -/
structure IsRunBy {start : model.State} {g : FluidGrid ℝ} (record : Record start g)
    (here : ℕ → model.Statement) (o : ℝ³)
    (behind : g.FluidSite → Direction → Behind g.FluidSite ℕ)
    (lag : ℕ) (H G R α D₁ d Δt : ℝ) : Prop where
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
  laid : ∀ n ≤ record.N, ∃ P', g.IsLaidOver o model.device
    model.environment.device.portAxes P' (record.held n) ∧
    (n < record.N → g.IsDriven o model.device model.stating
      (((model.environment.viscosity : ℚ) : ℝ)⁻¹ • heldAt (here n).1)
      (broughtAt (here n).1) P' d (record.U n))
  /-- where the fluid clings to the walls, there are some at both ends of an axis -/
  sheltered : model.grip = .clings → ∃ a, g.IsSheltered a ∧ (g.shape.dim a + 1) * g.h a ≤ H
  /-- the weights at the spots are those of the cells -/
  weighs : ∀ n < record.N, ∀ c,
    g.Weighs o model.device ((kernelAt c).w (rodAt c (record.Z n))) d (record.p n c)
  /-- no weight is negative -/
  p_nonneg : ∀ n < record.N, ∀ c t, 0 ≤ record.p n c t
  /-- those of a spot sum to at most one -/
  p_sum_le : ∀ n < record.N, ∀ c, ∑ t, record.p n c t ≤ 1
  /-- what the run has from before has a bound -/
  starts : record.IsGiven 0 G
  /-- a later one is given what the cells made of the solve before and of what they heard -/
  gives : ∀ n < record.N, record.Fits R n → ‖record.reads n‖ ≤ R → ∀ c,
    ‖record.fed (n + 1) c - giveAt c (record.Z n) (record.reads n) (record.hear n)‖ ≤ d
  /-- the solve finds no flow where the grid carries none -/
  idle : ∀ n < record.N, ∀ x, g.carries x = false → record.U n x = 0
  /-- its forces balance but for a small residual -/
  balance : ∀ n < record.N, g.Balances model.grip o (record.drag n) (record.push n)
    (record.held n) d (record.U n) (record.Q n)
  /-- the drag and the push in it are not much older than the step -/
  tookLate : ∀ n < record.N, record.took n ≤ n ∧ n < record.took n + lag
  /-- they are those of the cells of the step from which they are taken -/
  resists : ∀ n < record.N, ∀ r : ℕ, record.took n = r → record.drag n = record.dragOf r ∧
    record.push n = record.pushOf r
  /-- the fluid is hardly compressed -/
  leaks : ∀ n < record.N, g.leak (record.U n) (record.Q n) ≤ d
  /-- a step moves the cells by what they read and hear, in substeps where they push -/
  moves : ∀ n < record.N, record.Fits R n → ‖record.reads n‖ ≤ R →
    IsAdvanced (record.hear n, record.Z n) (record.reads n) d Δt (record.Z (n + 1))
  /-- what lies behind a side is what the device has there -/
  backs : g.Backs o model.device behind
  /-- the run begins without a negative concentration -/
  c_start : ∀ k i, 0 ≤ record.c 0 k i
  /-- and a step makes none, if it is short enough for the cells to leave something at each site -/
  keeps : ∀ n < record.N, ∀ k, (∀ i, 0 ≤ record.c n k i) → (∀ i, Δt * record.uptake n k i ≤ 1) →
    ∀ i, 0 ≤ record.c (n + 1) k i
  /-- the cells weigh the sites by their weights -/
  near : ∀ n ≤ record.N, ∀ j, g.Weighs o model.device (nearAt j (record.Z n)) d (record.w n j)
  /-- no such weight is negative -/
  w_nonneg : ∀ n ≤ record.N, ∀ j i, 0 ≤ record.w n j i
  /-- they hear by these weights -/
  hears : ∀ n ≤ record.N, ∀ j k, record.hear n j k = ∑ i, record.w n j i * record.c n k i
  /-- the medium around them is not much older than the step -/
  taken : ∀ n < record.N, record.was n ≤ n ∧ n < record.was n + lag
  /-- by weights of their own they act on the space around them -/
  around : ∀ n < record.N, ∀ r : ℕ, record.was n = r → ∀ j,
    g.Weighs o model.device (aroundAt j (record.Z r)) d (record.v n j)
  /-- none of these is negative -/
  v_nonneg : ∀ n < record.N, ∀ j i, 0 ≤ record.v n j i
  /-- they release what their numbers and what they hear asks -/
  releases : ∀ n < record.N, ∀ k i, |record.m n k i - g.deposit (record.w n)
    (fun j => max (givesOf ((record.hear n, record.Z n) : Sensed start) j k) 0) i| ≤ d
  /-- so do they break down, when the medium is taken -/
  loses : ∀ n < record.N, ∀ r : ℕ, record.was n = r → ∀ k i,
    |record.lam n k i - g.deposit (record.v n)
      (fun j => breaksOf ((record.hear r, record.Z r) : Sensed start) j k) i| ≤ d
  /-- the flow carries each signal -/
  carries : ∀ n < record.N, ∀ k, g.IsCarried behind α D₁ (record.grid n k) (record.D n k)
    (record.U n) (record.lam n k)
  /-- which diffuses among the cells -/
  spreads : ∀ n < record.N, ∀ r : ℕ, record.was n = r → ∀ k i s, behind i s ≠ .wall →
    |record.D n k i s - record.spreads behind n r k i s| ≤ d
  /-- it carries a mean of what is in the site it comes from and what is in the next -/
  faces : ∀ n < record.N, ∀ k i j,
    record.φ n k i j ∈ Set.uIcc (record.c (n + 1) k i) (record.c (n + 1) k j)
  /-- and where no site has more than the one it comes from, what is in this -/
  peaks : ∀ n < record.N, ∀ k i, (∀ j, record.c (n + 1) k j ≤ record.c (n + 1) k i) →
    ∀ j, record.φ n k i j = record.c (n + 1) k i
  /-- the sites fill the device but for little -/
  rest : MeasureTheory.volume.real (model.device.Ω \ g.filled o) ≤ d
  /-- the ports without a reservoir have nearly the levels that go with what the solve brings in
  through them -/
  levels : ∀ n < record.N, ∀ k i, model.device.reservoirs.behind i = none →
    |record.ℓ n k i - model.levelBy k (here (n + 1)) i (g.inflow o model.device i (record.U n))| ≤ d
  /-- a reservoir runs over by what it is fed and what the flow brings into it -/
  spills : ∀ n < record.N, ∀ j ∈ model.device.reservoirs.held, 0 ≤ record.over n j ∧
    |record.over n j - max (model.device.reservoirs.renewal j +
      g.passesOnto model.device.reservoirs.behind behind (record.U n) j /
        model.device.reservoirs.size j) 0| ≤ d
  /-- a step takes at most half of what a reservoir holds -/
  takes : ∀ n < record.N, ∀ k, ∀ j ∈ model.device.reservoirs.held,
    Δt * ((∏ a, g.h a) * ∑ t ∈ sidesOnto model.device.reservoirs.behind behind j,
      (record.D n k t.1 t.2 / g.h t.2.1 ^ 2 +
        max (-g.sideVelocity (record.U n) t.1 t.2) 0 / g.h t.2.1)) ≤
          model.device.reservoirs.size j / 2
  /-- each step is solved but for a small amount -/
  steps : ∀ n < record.N, ∀ k, g.amount model.device (record.residual behind Δt n k)
    (record.tankResidual behind Δt n k) ≤ Δt * d
  /-- and at no site is it large -/
  even : ∀ n < record.N, ∀ k i, |record.residual behind Δt n k i| ≤ Δt

/-- **A record is that of a run** of the document from the state `start`. The clock of the run shows
the time of this state when it begins. Of the concentrations in that state nothing is asked, since
the record has its own. -/
structure IsRun {start : model.State} {g : FluidGrid ℝ} (record : Record start g)
    (o : ℝ³) (behind : g.FluidSite → Direction → Behind g.FluidSite ℕ)
    (lag : ℕ) (H G R α D₁ d Δt : ℝ) : Prop extends
    IsRunBy record (fun n => model.statement (start.t + n * Δt)) o behind lag H G R α D₁ d Δt where
  /-- the cells begin with the numbers that they have in the state -/
  begins : ‖record.Z 0 - numbersOf start.cell‖ ≤ d

section Parts

variable {start : model.State} {g : FluidGrid ℝ} {record : Record start g}
  {here : ℕ → model.Statement} {o : ℝ³}
  {behind : g.FluidSite → Direction → Behind g.FluidSite ℕ} {lag : ℕ} {H G R R' α D₁ d Δt : ℝ}

/-- A run that keeps to what the cells make of readings up to a size keeps to it up to a smaller
one. -/
theorem IsRunBy.mono (run : IsRunBy record here o behind lag H G R α D₁ d Δt) (le : R' ≤ R) :
    IsRunBy record here o behind lag H G R' α D₁ d Δt :=
  { run with
    gives := fun n n_lt fits small => run.gives n n_lt (fits.mono le) (small.trans le)
    moves := fun n n_lt fits small => run.moves n n_lt (fits.mono le) (small.trans le) }

/-- **The first steps of a run** are a run. -/
theorem IsRunBy.take (run : IsRunBy record here o behind lag H G R α D₁ d Δt) {N : ℕ}
    (le : N ≤ record.N) :
    IsRunBy { record with N := N } here o behind lag H G R α D₁ d Δt :=
  { run with
    laid := fun n n_le => by
      obtain ⟨P', laid, driven⟩ := run.laid n (n_le.trans le)
      exact ⟨P', laid, fun n_lt => driven (n_lt.trans_le le)⟩
    weighs := fun n n_lt => run.weighs n (n_lt.trans_le le)
    p_nonneg := fun n n_lt => run.p_nonneg n (n_lt.trans_le le)
    p_sum_le := fun n n_lt => run.p_sum_le n (n_lt.trans_le le)
    gives := fun n n_lt => run.gives n (n_lt.trans_le le)
    idle := fun n n_lt => run.idle n (n_lt.trans_le le)
    balance := fun n n_lt => run.balance n (n_lt.trans_le le)
    leaks := fun n n_lt => run.leaks n (n_lt.trans_le le)
    moves := fun n n_lt => run.moves n (n_lt.trans_le le)
    keeps := fun n n_lt => run.keeps n (n_lt.trans_le le)
    near := fun n n_le => run.near n (n_le.trans le)
    w_nonneg := fun n n_le => run.w_nonneg n (n_le.trans le)
    hears := fun n n_le => run.hears n (n_le.trans le)
    releases := fun n n_lt => run.releases n (n_lt.trans_le le)
    loses := fun n n_lt => run.loses n (n_lt.trans_le le)
    starts := ⟨run.starts.fed, fun i i_lt => run.starts.lam i (i_lt.trans_le le),
      fun i i_lt => run.starts.kept i (i_lt.trans_le le), run.starts.most⟩
    tookLate := fun n n_lt => run.tookLate n (n_lt.trans_le le)
    resists := fun n n_lt => run.resists n (n_lt.trans_le le)
    taken := fun n n_lt => run.taken n (n_lt.trans_le le)
    around := fun n n_lt => run.around n (n_lt.trans_le le)
    v_nonneg := fun n n_lt => run.v_nonneg n (n_lt.trans_le le)
    spreads := fun n n_lt => run.spreads n (n_lt.trans_le le)
    carries := fun n n_lt => run.carries n (n_lt.trans_le le)
    faces := fun n n_lt => run.faces n (n_lt.trans_le le)
    levels := fun n n_lt => run.levels n (n_lt.trans_le le)
    spills := fun n n_lt => run.spills n (n_lt.trans_le le)
    takes := fun n n_lt => run.takes n (n_lt.trans_le le)
    peaks := fun n n_lt => run.peaks n (n_lt.trans_le le)
    steps := fun n n_lt => run.steps n (n_lt.trans_le le)
    even := fun n n_lt => run.even n (n_lt.trans_le le) }

/-- **What is left of a record** after its first steps. -/
def Record.drop (record : Record start g) (m : ℕ) : Record start g where
  N := record.N - m
  held n := record.held (m + n)
  p n := record.p (m + n)
  fed n := record.fed (m + n)
  took n := record.took (m + n) - m
  drag n := record.drag (m + n)
  push n := record.push (m + n)
  U n := record.U (m + n)
  Q n := record.Q (m + n)
  Z n := record.Z (m + n)
  hear n := record.hear (m + n)
  w n := record.w (m + n)
  was n := record.was (m + n) - m
  v n := record.v (m + n)
  m n := record.m (m + n)
  lam n := record.lam (m + n)
  c n := record.c (m + n)
  φ n := record.φ (m + n)
  grid n := record.grid (m + n)
  D n := record.D (m + n)
  ℓ n := record.ℓ (m + n)
  b n := record.b (m + n)
  over n := record.over (m + n)

/-- **The later steps of a run** are a run too, if what they have from before them has a bound and
no concentration is negative where they begin. -/
theorem IsRunBy.drop (run : IsRunBy record here o behind lag H G R α D₁ d Δt) {m : ℕ}
    (le : m ≤ record.N) {G' : ℝ} (starts : record.IsGiven m G')
    (nonneg : ∀ k i, 0 ≤ record.c m k i) :
    IsRunBy (record.drop m) (fun n => here (m + n)) o behind lag H G' R α D₁ d Δt := by
  have lt {n : ℕ} (n_lt : n < record.N - m) : m + n < record.N := by omega
  have le' {n : ℕ} (n_le : n ≤ record.N - m) : m + n ≤ record.N := by omega
  -- the medium of a later step is that of a step after the first `m`, or older than these
  have at_step {n r : ℕ} (was : (record.drop m).was n = r) : record.was (m + n) = (m + r : ℕ) := by
    have : record.was (m + n) - m = r := was
    push_cast
    omega
  exact {
    Δt_pos := run.Δt_pos
    Δt_le := run.Δt_le
    h_pos := run.h_pos
    h_le := run.h_le
    sheltered := run.sheltered
    backs := run.backs
    rest := run.rest
    starts := ⟨starts.fed, fun i i_lt older => starts.lam (m + i) (lt i_lt) (by
      have : record.was (m + i) - m < (0 : ℕ) := older
      push_cast at this
      omega), fun i i_lt older => starts.kept (m + i) (lt i_lt) (by
      have : record.took (m + i) - m < (0 : ℕ) := older
      push_cast at this
      omega), starts.most⟩
    tookLate := fun n n_lt => by
      have := run.tookLate (m + n) (lt n_lt)
      change record.took (m + n) - m ≤ n ∧ n < record.took (m + n) - m + lag
      push_cast at this
      omega
    resists := fun n n_lt r took => run.resists (m + n) (lt n_lt) (m + r) (by
      have : record.took (m + n) - m = r := took
      push_cast
      omega)
    taken := fun n n_lt => by
      have := run.taken (m + n) (lt n_lt)
      change record.was (m + n) - m ≤ n ∧ n < record.was (m + n) - m + lag
      push_cast at this
      omega
    laid := fun n n_le => by
      obtain ⟨P', laid, driven⟩ := run.laid (m + n) (le' n_le)
      exact ⟨P', laid, fun n_lt => driven (lt n_lt)⟩
    weighs := fun n n_lt => run.weighs (m + n) (lt n_lt)
    p_nonneg := fun n n_lt => run.p_nonneg (m + n) (lt n_lt)
    p_sum_le := fun n n_lt => run.p_sum_le (m + n) (lt n_lt)
    gives := fun n n_lt => run.gives (m + n) (lt n_lt)
    idle := fun n n_lt => run.idle (m + n) (lt n_lt)
    balance := fun n n_lt => run.balance (m + n) (lt n_lt)
    leaks := fun n n_lt => run.leaks (m + n) (lt n_lt)
    moves := fun n n_lt => run.moves (m + n) (lt n_lt)
    releases := fun n n_lt => run.releases (m + n) (lt n_lt)
    loses := fun n n_lt r was => run.loses (m + n) (lt n_lt) (m + r) (at_step was)
    around := fun n n_lt r was => run.around (m + n) (lt n_lt) (m + r) (at_step was)
    v_nonneg := fun n n_lt => run.v_nonneg (m + n) (lt n_lt)
    spreads := fun n n_lt r was => run.spreads (m + n) (lt n_lt) (m + r) (at_step was)
    carries := fun n n_lt => run.carries (m + n) (lt n_lt)
    faces := fun n n_lt => run.faces (m + n) (lt n_lt)
    peaks := fun n n_lt => run.peaks (m + n) (lt n_lt)
    even := fun n n_lt => run.even (m + n) (lt n_lt)
    levels := fun n n_lt => run.levels (m + n) (lt n_lt)
    spills := fun n n_lt => run.spills (m + n) (lt n_lt)
    takes := fun n n_lt => run.takes (m + n) (lt n_lt)
    steps := fun n n_lt => run.steps (m + n) (lt n_lt)
    c_start := nonneg
    keeps := fun n n_lt => run.keeps (m + n) (lt n_lt)
    near := fun n n_le => run.near (m + n) (le' n_le)
    w_nonneg := fun n n_le => run.w_nonneg (m + n) (le' n_le)
    hears := fun n n_le => run.hears (m + n) (le' n_le) }

/-- **A step that is solved by sweeps makes no concentration negative**, as `IsRunBy.keeps` asks,
if nothing negative is released and no level at the ports is negative. -/
theorem Record.keeps_of_isSwept {n : ℕ} {k : Fin model.names.signals} (Δt_nonneg : 0 ≤ Δt)
    (h_pos : ∀ a, 0 < g.h a) (D_nonneg : ∀ i s, 0 ≤ record.D n k i s)
    (m_nonneg : ∀ i, 0 ≤ record.m n k i) (ℓ_nonneg : ∀ i, 0 ≤ record.ℓ n k i)
    (b_nonneg : ∀ i j, model.device.reservoirs.behind i = some j → 0 ≤ record.b n k j)
    (swept : (record.grid n k).IsSwept Δt (fun i => record.c n k i + Δt * (record.made n k i +
      ∑ s, sideFeed (record.D n k i) g.h (g.sideVelocity (record.U n) i) (portLevel
        model.device.reservoirs.behind (record.ℓ n k) (record.b n k)) (behind i) s))
          (record.c n k) (record.c (n + 1) k))
    (c_nonneg : ∀ i, 0 ≤ record.c n k i) (affords : ∀ i, Δt * record.uptake n k i ≤ 1) :
    ∀ i, 0 ≤ record.c (n + 1) k i := by
  refine swept.nonneg Δt_nonneg (fun i => ?_) c_nonneg
  refine rightSide_nonneg Δt_nonneg (c_nonneg i) (m_nonneg i)
    (Finset.sum_nonneg fun s _ => ?_) (affords i)
  unfold sideFeed
  split
  · refine mul_nonneg (add_nonneg (div_nonneg (D_nonneg i s) (sq_nonneg _))
      (div_nonneg (le_max_right _ _) (h_pos s.1).le)) ?_
    unfold portLevel
    cases there : model.device.reservoirs.behind _ with
    | none => exact ℓ_nonneg _
    | some j => exact b_nonneg _ j there
  · exact le_rfl

/-- **Nor does the level of a reservoir become negative**, where its balance is met. -/
theorem IsRunBy.b_nonneg_of_tankResidual (run : IsRunBy record here o behind lag H G R α D₁ d Δt)
    {n : ℕ} (n_lt : n < record.N) {k : Fin model.names.signals} {j : ℕ}
    (j_mem : j ∈ model.device.reservoirs.held) (D_nonneg : ∀ i s, 0 ≤ record.D n k i s)
    (c_nonneg : ∀ i, 0 ≤ record.c (n + 1) k i) (b_nonneg : 0 ≤ record.b n k j)
    (met : record.tankResidual behind Δt n k j = 0) : 0 ≤ record.b (n + 1) k j := by
  have left := sub_takenFrom_nonneg (onto := model.device.reservoirs.behind) (behind := behind)
    (size := fun j => model.device.reservoirs.size j) (w := g.sideVelocity (record.U n))
    (Finset.prod_nonneg fun a _ => (run.h_pos a).le) run.Δt_pos.le
    (NNReal.coe_pos.mpr (model.device.reservoirs.size_pos j j_mem)) D_nonneg run.h_pos c_nonneg
    b_nonneg (run.takes n n_lt k j j_mem)
  have fed : (0 : ℝ) ≤ Δt * (model.device.reservoirs.renewal j * model.feed k j) :=
    mul_nonneg run.Δt_pos.le (mul_nonneg (NNReal.coe_nonneg _) (NNReal.coe_nonneg _))
  rw [sub_eq_zero.mp met]
  exact mul_nonneg (Real.exp_pos _).le (add_nonneg left fed)

@[inherit_doc IsRunBy.mono]
theorem IsRun.mono (run : IsRun record o behind lag H G R α D₁ d Δt) (le : R' ≤ R) :
    IsRun record o behind lag H G R' α D₁ d Δt :=
  { run.toIsRunBy.mono le with begins := run.begins }

@[inherit_doc IsRunBy.take]
theorem IsRun.take (run : IsRun record o behind lag H G R α D₁ d Δt) {N : ℕ}
    (le : N ≤ record.N) : IsRun { record with N := N } o behind lag H G R α D₁ d Δt :=
  { run.toIsRunBy.take le with begins := run.begins }

end Parts

/-- **Every step of a run is one of the upwind scheme**, whichever scheme the run uses. The limited
scheme takes a little off the diffusivities, but none at the ports. Where the flow is fast on the
scale of the grid it adds a flux between the sites instead, which is no more than what the flow
carries of a concentration `M`, if this is greater than all that the step ends with. -/
theorem IsRunBy.exists_upwind {start : model.State} {g : FluidGrid ℝ} {record : Record start g}
    {here : ℕ → model.Statement} {o : ℝ³}
    {behind : g.FluidSite → Direction → Behind g.FluidSite ℕ} {lag : ℕ} {H G R α D₁ d Δt : ℝ}
    (run : IsRunBy record here o behind lag H G R α D₁ d Δt) (small : √d ≤ α / 2) :
    ∃ (grid : ℕ → Fin model.names.signals → TransportGrid g.FluidSite)
      (D extra : ℕ → Fin model.names.signals → g.FluidSite → Direction → ℝ), ∀ n < record.N, ∀ k,
        g.IsCarried behind (α / 2) D₁ (grid n k) (D n k) (record.U n) (record.lam n k) ∧
        (∀ i s, |D n k i s - record.D n k i s| ≤ √d) ∧
        (∀ i s p, behind i s = .port p → D n k i s = record.D n k i s) ∧
        IsBetween behind (extra n k) ∧
        (∀ M, (∀ i, record.c (n + 1) k i ∈ Set.Icc 0 M) → ∀ i s, extra n k i s = 0 ∨
          1 ≤ g.sideVelocity (record.U n) i s ^ 2 * g.h s.1 ∧
            |extra n k i s| ≤ M * |g.sideVelocity (record.U n) i s|) ∧
        ∀ i, record.residual behind Δt n k i = record.c (n + 1) k i -
          Δt * (grid n k).rate (record.c (n + 1) k) 0 i -
            (record.c n k i + Δt * (record.made n k i + ∑ s, extra n k i s / g.h s.1 +
              ∑ s, sideFeed (D n k i) g.h (g.sideVelocity (record.U n) i)
                (portLevel model.device.reservoirs.behind (record.ℓ n k) (record.b n k))
                  (behind i) s)) := by
  -- the slow sides are those at which the flow gets through a spacing no faster than diffusion
  have slow {n : ℕ} {i : g.FluidSite} {s : Direction}
      (calm : g.sideVelocity (record.U n) i s ^ 2 * g.h s.1 < 1) :
      |g.sideVelocity (record.U n) i s| * g.h s.1 ≤ √d := by
    have h_pos := run.h_pos s.1
    have side := (Finset.single_le_sum (fun a _ => (run.h_pos a).le) (Finset.mem_univ s.1)).trans
      run.h_le
    refine Real.le_sqrt_of_sq_le ?_
    rw [mul_pow, sq_abs]
    have := mul_le_mul_of_nonneg_right calm.le h_pos.le
    linarith
  have each (n : ℕ) (k) : ∃ (grid : TransportGrid g.FluidSite)
      (D extra : g.FluidSite → Direction → ℝ),
      n < record.N → g.IsCarried behind (α / 2) D₁ grid D (record.U n) (record.lam n k) ∧
        (∀ i s, |D i s - record.D n k i s| ≤ √d) ∧
        (∀ i s p, behind i s = .port p → D i s = record.D n k i s) ∧
        IsBetween behind extra ∧
        (∀ M, (∀ i, record.c (n + 1) k i ∈ Set.Icc 0 M) → ∀ i s, extra i s = 0 ∨
          1 ≤ g.sideVelocity (record.U n) i s ^ 2 * g.h s.1 ∧
            |extra i s| ≤ M * |g.sideVelocity (record.U n) i s|) ∧
        ∀ i, record.residual behind Δt n k i = record.c (n + 1) k i -
          Δt * grid.rate (record.c (n + 1) k) 0 i -
            (record.c n k i + Δt * (record.made n k i + ∑ s, extra i s / g.h s.1 +
              ∑ s, sideFeed (D i) g.h (g.sideVelocity (record.U n) i)
                (portLevel model.device.reservoirs.behind (record.ℓ n k) (record.b n k))
                  (behind i) s)) := by
    by_cases n_lt : n < record.N
    swap
    · exact ⟨record.grid n k, record.D n k, 0, fun now => absurd now n_lt⟩
    have carries := run.carries n n_lt k
    obtain ⟨grid, D, extra, laid, D_mem, port, passes, slight, rate⟩ :=
      carries.laid.exists_limited (run.faces n n_lt k) fun i s calm =>
        (slow calm).trans (small.trans (by
          linarith [carries.least i s, (Real.sqrt_nonneg d).trans small]))
    have off (i) (s) : D i s ≤ record.D n k i s ∧ record.D n k i s - √d ≤ D i s := by
      rcases D_mem i s with same | ⟨calm, mem⟩
      · rw [same]
        exact ⟨le_rfl, sub_le_self _ (Real.sqrt_nonneg d)⟩
      · exact ⟨mem.2, (sub_le_sub_left (slow calm) _).trans mem.1⟩
    refine ⟨grid, D, extra, fun _ => ⟨{
      laid := laid
      least := fun i s => by linarith [(off i s).2, carries.least i s]
      most := fun i s => (off i s).1.trans (carries.most i s)
      lam_nonneg := carries.lam_nonneg
      conserves := carries.conserves
      still := carries.still }, fun i s => abs_le.mpr
        ⟨by linarith [(off i s).2], by linarith [(off i s).1, Real.sqrt_nonneg d]⟩, port, passes,
      fun M mem => slight M fun i j => abs_le.mpr
        ⟨by linarith [(mem i).2, (mem j).1], by linarith [(mem i).1, (mem j).2]⟩, fun i => ?_⟩⟩
    unfold Record.residual
    rw [rate 0 i]
    have fed (s : Direction) : sideFeed (record.D n k i) g.h (g.sideVelocity (record.U n) i)
        (portLevel model.device.reservoirs.behind (record.ℓ n k) (record.b n k)) (behind i) s =
          sideFeed (D i) g.h (g.sideVelocity (record.U n) i) (portLevel
            model.device.reservoirs.behind (record.ℓ n k) (record.b n k)) (behind i) s := by
      rcases there : behind i s with j | p | _ <;> simp only [sideFeed, there]
      rw [port i s p there]
    rw [Finset.sum_congr rfl fun s _ => fed s]
    ring
  choose grid D extra upwind using each
  exact ⟨grid, D, extra, fun n n_lt k => upwind n k n_lt⟩

/-- **How far concentrations are from a field**, by amount: those at the sites from its means there,
and those in the reservoirs from its values at the mouths. -/
noncomputable abbrev _root_.MicroSimulator.FluidGrid.off {σ : Type*} (g : FluidGrid ℝ)
    (device : Device σ) (o : ℝ³) (c : g.FluidSite → ℝ) (b : ℕ → ℝ) (f : ℝ³ → ℝ) : ℝ :=
  g.amount device (fun i => c i - g.siteMean o f i)
    (fun j => b j - f (device.reservoirs.mouth j))

end MicroSimulator.Model
