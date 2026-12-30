module

public import MicroSimulator.Convergence.Tested /- exists_tested_le -/
public import MicroSimulator.Convergence.Weights /- WeighsAll -/
public import MicroSimulator.Convergence.Moves /- IsStep -/
public import MicroSimulator.Convergence.NearColony /- IsSized -/

/-!
# What a method computes on a grid

A run of a document is a record of numbers that satisfy the laws of the document up to small errors.
This module describes a method that computes such numbers, `Model.Record.IsMade`, and proves that
what it computes is a run, `Model.Record.IsMade.isRun`.

The method solves for three things in a step: the flow, the levels of the signals, and the motions
of the cells that push. A solve may return any answer that passes its test at the tolerance `δ`. The
flow has to balance the forces, bring in what the ports state, and hardly compress. A signal has to
meet its balance at every site, and it goes on by sweeps from the levels of the step before. A step
of the cells has to pass the test of the contacts in each of its substeps. All else is written out:
the weights by which cells read the flow and hear the signals, what they release and break down, the
diffusivities among them, and the levels at the ports.

A run allows its errors to be at most `d`. Most of what the method computes has no error at all.
What remains is the residual of each signal, which is at most `δ` at each site and so at most `V δ`
in all, for `V` the volume of the fluid and of the reservoirs. The weights are near those of the
model if the grid is fine, which is part of what makes a grid fit, `Model.IsFit`. That the flow and
the steps of the cells are as good as a run asks, and that no concentration was negative before, is
left to hypotheses of `isRun`.
-/

@[expose] public section

open Matrix
open MicroSimulator.Lattice (Direction)

namespace MicroSimulator.Model

open Document

variable {model : Model} {limits : model.Limits} {start : model.State}

/-- **A record is made by the method** on a grid, with steps of the length `Δt` from the state
`start`. The solves of the flow, of the signals, and of the contacts each end with some answer that
passes a test at the tolerance `δ`. All else is computed from what they find. The drag of the cells
and the medium around them are taken anew at least every `lag` steps, and the first solve is given
velocities of a size of at most `F`. -/
structure Record.IsMade {g : FluidGrid ℝ} (record : Record start g) (o : ℝ³)
    (behind : g.FluidSite → Direction → Behind g.FluidSite ℕ) (lag : ℕ) (F δ Δt : ℝ) : Prop where
  /-- the cells begin with the numbers that they have -/
  begins : record.Z 0 = numbersOf start.cell
  /-- they read the flow by the integrals of their tents over the sites -/
  p_eq : ∀ n < record.N, ∀ c, record.p n c = siteWeightAt g o c (record.Z n)
  /-- so do they hear the signals -/
  w_eq : ∀ n ≤ record.N, ∀ j,
    record.w n j = roomWeight g o (5 / 2 * (start.cell j).rest.r) j (record.Z n)
  /-- by these weights -/
  hears : ∀ n ≤ record.N, ∀ j k, record.hear n j k = ∑ i, record.w n j i * record.c n k i
  /-- the first solve is given some velocities for the cells -/
  given : ∀ c, ‖record.fed 0 c‖ ≤ F
  /-- a later one what the cells made of the solve before -/
  fed_eq : ∀ n < record.N, ∀ c,
    record.fed (n + 1) c = giveAt c (record.Z n) (record.reads n) (record.hear n)
  /-- the drag and the push are those of the cells of this step or of one shortly before -/
  resists : ∀ n < record.N, ∃ r ≤ n, n < r + lag ∧ record.took n = r ∧
    record.drag n = record.dragOf r ∧ record.push n = record.pushOf r
  /-- the ports hold some pressures, and the solve of the flow passes its tests with them. It takes
  no more than its volume into any site in a unit of time -/
  solves : ∀ n ≤ record.N, ∃ P, g.IsLaidOver o model.device model.environment.device.portAxes P
    (record.held n) ∧ (n < record.N → g.IsTested model.grip o model.device model.stating
      (((model.environment.viscosity : ℚ) : ℝ)⁻¹ •
        heldAt (model.statement (start.t + n * Δt)).1)
      (broughtAt (model.statement (start.t + n * Δt)).1) (record.drag n) (record.push n)
      (record.held n) δ P (record.U n) (record.Q n) ∧
        ∀ t : g.FluidSite, -1 ≤ (g.D *ᵥ record.U n) t)
  /-- the cells move by what they hear and read, in substeps where they push -/
  moves : ∀ n < record.N,
    IsStep δ ((record.hear n, record.Z n) : Sensed start) (record.reads n) Δt (record.Z (n + 1))
  /-- they release what they give -/
  m_eq : ∀ n < record.N, ∀ k, record.m n k = g.deposit (record.w n)
    fun j => max (givesOf ((record.hear n, record.Z n) : Sensed start) j k) 0
  /-- the cells of this step or of one shortly before break the signals down and slow them -/
  medium : ∀ n < record.N, ∃ r ≤ n, n < r + lag ∧ record.was n = r ∧
    (∀ j, record.v n j = roomWeight g o (model.degradationRadius : ℚ) j (record.Z r)) ∧
    (∀ k, record.lam n k = g.deposit (record.v n)
      fun j => breaksOf ((record.hear r, record.Z r) : Sensed start) j k) ∧
    ∀ k i s, record.D n k i s = record.spreads behind n r k i s
  /-- the signals pass between the sites by these diffusivities and by the flow -/
  laid : ∀ n < record.N, ∀ k, IsLaid (record.grid n k) behind (record.D n k) g.h
    (g.sideVelocity (record.U n)) (record.lam n k)
  /-- a face carries what is upwind of it, or what the limiter of van Leer makes of it -/
  faces : ∀ n < record.N, ∀ k, (record.φ n k = fun i _ => record.c (n + 1) k i) ∨
    ∃ far : g.FluidSite → g.FluidSite → g.FluidSite, record.φ n k = fun i j => vanLeerFaceValue
      (record.c (n + 1) k i) (record.c (n + 1) k j) (record.c (n + 1) k (far i j))
  /-- the ports have the levels that go with what the solve brings in -/
  ℓ_eq : ∀ n < record.N, ∀ k i, record.ℓ n k i = model.levelBy k
    (model.statement (start.t + (n + 1 : ℕ) * Δt)) i (g.inflow o model.device i (record.U n))
  /-- a reservoir runs over by what it is fed and what the flow brings into it -/
  over_eq : ∀ n < record.N, ∀ j, record.over n j = max (model.device.reservoirs.renewal j +
    g.passesOnto model.device.reservoirs.behind behind (record.U n) j /
      model.device.reservoirs.size j) 0
  /-- a step takes at most half of what a reservoir holds -/
  takes : ∀ n < record.N, ∀ k, ∀ j ∈ model.device.reservoirs.held,
    Δt * ((∏ a, g.h a) * ∑ t ∈ sidesOnto model.device.reservoirs.behind behind j,
      (record.D n k t.1 t.2 / g.h t.2.1 ^ 2 +
        max (-g.sideVelocity (record.U n) t.1 t.2) 0 / g.h t.2.1)) ≤
          model.device.reservoirs.size j / 2
  /-- the solve of a signal goes on by sweeps -/
  swept : ∀ n < record.N, ∀ k, (record.grid n k).IsSwept Δt (fun i => record.c n k i +
    Δt * (record.made n k i + ∑ s, sideFeed (record.D n k i) g.h (g.sideVelocity (record.U n) i)
      (portLevel model.device.reservoirs.behind (record.ℓ n k) (record.b n k)) (behind i) s))
        (record.c n k) (record.c (n + 1) k)
  /-- until it passes its test at every site -/
  small : ∀ n < record.N, ∀ k i, |record.residual behind Δt n k i| ≤ Δt * δ
  /-- the balance of a reservoir is met -/
  tanks : ∀ n < record.N, ∀ k, ∀ j ∈ model.device.reservoirs.held,
    record.tankResidual behind Δt n k j = 0

/-- **A grid is fit for runs with errors of at most `d`**: it is fine, it fills the device, it has
walls at most `H` apart where the fluid clings, and its weights are those of the model for every
colony in range. -/
structure IsFit (limits : model.Limits) (g : FluidGrid ℝ) (o : ℝ³)
    (behind : g.FluidSite → Direction → Behind g.FluidSite ℕ) (H d : ℝ) : Prop where
  /-- every spacing is positive -/
  h_pos : ∀ a, 0 < g.h a
  /-- and small -/
  h_le : ∑ a, g.h a ≤ d
  /-- there are walls near each other where the fluid clings to them -/
  sheltered : model.grip = .clings → ∃ a, g.IsSheltered a ∧ (g.shape.dim a + 1) * g.h a ≤ H
  /-- what lies behind a side is what the device has there -/
  backs : g.Backs o model.device behind
  /-- the sites fill the device -/
  rest : MeasureTheory.volume.real (model.device.Ω \ g.filled o) ≤ d
  /-- the weights are those of the model -/
  weighs : ∀ start ∈ statesInRange limits, WeighsAll start g o d

section Run

variable {g : FluidGrid ℝ} {record : Record start g} {o : ℝ³}
  {behind : g.FluidSite → Direction → Behind g.FluidSite ℕ} {lag : ℕ} {H G F R α D₁ d δ Δt : ℝ}

/-- **Among the cells every site keeps a share of the diffusivity**, from `least` to all of it. -/
theorem Record.openAt_mem {least : ℝ} (least_mem : least ∈ Set.Icc 0 1)
    (inside : ∀ s, least ≤ model.inside s) (h_pos : ∀ a, 0 < g.h a) {n r : ℕ}
    (v_nonneg : ∀ j t, 0 ≤ record.v n j t) (t : g.FluidSite) :
    record.openAt n r t ∈ Set.Icc least 1 := by
  have V_pos : 0 < ∏ a, g.h a := Finset.prod_pos fun a _ => h_pos a
  have := crowdedDiffusivity_mem_Icc Finset.univ
    (d := fun j => model.inside (start.cell j).mark.strain)
    (φ := fun j => (cellOf (record.Z r) j).pressed.capsuleVolume * (record.v n j t / ∏ a, g.h a))
    least_mem (fun j _ => ⟨inside _, (model.inside_mem _).2⟩)
    fun j _ => mul_nonneg (Rod.capsuleVolume_pos _).le (div_nonneg (v_nonneg j t) V_pos.le)
  simpa only [Record.openAt, FluidGrid.deposit, mul_assoc] using this

/-- **The diffusivity at each side** then lies between the same shares of that in the medium. -/
theorem Record.spreads_mem {least : ℝ} (least_mem : least ∈ Set.Icc 0 1)
    (inside : ∀ s, least ≤ model.inside s) (h_pos : ∀ a, 0 < g.h a) {n r : ℕ}
    (v_nonneg : ∀ j t, 0 ≤ record.v n j t) (k : Fin model.names.signals) (i : g.FluidSite)
    (s : Direction) :
    record.spreads behind n r k i s ∈ Set.Icc (model.coupled.D k * least) (model.coupled.D k) := by
  have D_nonneg := (model.coupled.D_pos k).le
  have mem := record.openAt_mem (r := r) least_mem inside h_pos v_nonneg
  suffices share : ∀ x ∈ Set.Icc least 1, model.coupled.D k * x ∈
      Set.Icc (model.coupled.D k * least) (model.coupled.D k) by
    unfold Record.spreads
    cases behind i s with
    | site j => exact share _ (faceShare_mem_Icc least_mem.1 (mem i) (mem j))
    | port _ => exact share _ (mem i)
    | wall => exact share _ (mem i)
  exact fun x x_mem => ⟨mul_le_mul_of_nonneg_left x_mem.1 D_nonneg,
    mul_le_of_le_one_right D_nonneg x_mem.2⟩

/-- **What the method makes is a run** up to the step `n`, if the tests of its solves are strict
enough for the errors `d`, its steps move the cells as a run asks, and no concentration has become
negative before. -/
theorem Record.IsMade.isRun (made : record.IsMade o behind lag F δ Δt) (sound : model.isSound)
    (within : start ∈ statesInRange limits) (fit : IsFit limits g o behind H d) {least : ℝ}
    (least_pos : 0 < least) (least_le : least ≤ 1) (inside : ∀ s, least ≤ model.inside s)
    (α_le : ∀ k, α ≤ model.coupled.D k * least) (D₁_ge : ∀ k, model.coupled.D k ≤ D₁)
    (Δt_pos : 0 < Δt) (Δt_le : Δt ≤ d) (δ_nonneg : 0 ≤ δ) (δ_le : δ ≤ 1) {V : ℝ}
    (strict : V * δ ≤ d) (volume : (∏ a, g.h a) * Fintype.card g.FluidSite +
      ∑ j ∈ model.device.reservoirs.held, (model.device.reservoirs.size j : ℝ) ≤ V)
    (F_le : F ≤ G) (most : ∀ k, (∀ i, record.c 0 k i ≤ G) ∧
      ∀ j ∈ model.device.reservoirs.held, record.b 0 k j ≤ G)
    (c_start : ∀ k i, 0 ≤ record.c 0 k i) {n : ℕ} (n_le : n ≤ record.N)
    (solved : ∀ m < n, ∀ P, g.IsLaidOver o model.device model.environment.device.portAxes P
      (record.held m) → g.IsTested model.grip o model.device model.stating
        (((model.environment.viscosity : ℚ) : ℝ)⁻¹ •
          heldAt (model.statement (start.t + m * Δt)).1)
        (broughtAt (model.statement (start.t + m * Δt)).1) (record.drag m) (record.push m)
        (record.held m) δ P (record.U m) (record.Q m) →
      g.Balances model.grip o (record.drag m) (record.push m) (record.held m) d (record.U m)
          (record.Q m) ∧
        g.IsDriven o model.device model.stating (((model.environment.viscosity : ℚ) : ℝ)⁻¹ •
          heldAt (model.statement (start.t + m * Δt)).1)
          (broughtAt (model.statement (start.t + m * Δt)).1) P d (record.U m) ∧
        g.leak (record.U m) (record.Q m) ≤ d)
    (moves : ∀ m < n, record.Fits R m → ‖record.reads m‖ ≤ R →
      IsAdvanced ((record.hear m, record.Z m) : Sensed start) (record.reads m) d Δt
        (record.Z (m + 1)))
    (b_nonneg : ∀ m < n, ∀ k, ∀ j ∈ model.device.reservoirs.held, 0 ≤ record.b m k j) :
    IsRun { record with N := n } o behind lag H G R α D₁ d Δt := by
  have d_nonneg : 0 ≤ d := Δt_pos.le.trans Δt_le
  have h_pos := fit.h_pos
  have V_pos : 0 < ∏ a, g.h a := Finset.prod_pos fun a _ => h_pos a
  have weighs := fit.weighs start within
  have exact_ {x y : ℝ} (same : x = y) : |x - y| ≤ d := by
    rwa [same, sub_self, abs_zero]
  have exact' {E : Type} [SeminormedAddCommGroup E] {x y : E} (same : x = y) : ‖x - y‖ ≤ d := by
    rwa [same, sub_self, norm_zero]
  have near_pos (j : start.alive) : 0 < 5 / 2 * (start.cell j).rest.r :=
    mul_pos (by norm_num) (start.cell j).rest.r_pos
  have ρ_pos : (0 : ℝ) < (model.degradationRadius : ℚ) :=
    Rat.cast_pos.mpr model.degradationRadius.2
  have w_nonneg (m : ℕ) (m_le : m ≤ record.N) (j i) : 0 ≤ record.w m j i := by
    rw [made.w_eq m m_le]
    exact roomWeight_nonneg h_pos o (near_pos j) j _ i
  have v_nonneg (m : ℕ) (m_lt : m < record.N) (j i) : 0 ≤ record.v m j i := by
    obtain ⟨r, -, -, -, v_eq, -⟩ := made.medium m m_lt
    rw [v_eq]
    exact roomWeight_nonneg h_pos o ρ_pos j _ i
  have D_mem (m : ℕ) (m_lt : m < record.N) (k i s) : record.D m k i s ∈
      Set.Icc (model.coupled.D k * least) (model.coupled.D k) := by
    obtain ⟨r, -, -, -, -, -, D_eq⟩ := made.medium m m_lt
    rw [D_eq]
    exact record.spreads_mem ⟨least_pos.le, least_le⟩ inside h_pos (v_nonneg m m_lt) k i s
  have D_nonneg (m : ℕ) (m_lt : m < record.N) (k i s) : 0 ≤ record.D m k i s :=
    (mul_nonneg (model.coupled.D_pos k).le least_pos.le).trans (D_mem m m_lt k i s).1
  have lt {m : ℕ} (m_lt : m < n) : m < record.N := m_lt.trans_le n_le
  exact {
    Δt_pos := Δt_pos
    Δt_le := Δt_le
    h_pos := h_pos
    h_le := fit.h_le
    laid := fun m m_le => by
      obtain ⟨P, laid, tested⟩ := made.solves m (m_le.trans n_le)
      exact ⟨P, laid, fun m_lt => (solved m m_lt P laid (tested (lt m_lt)).1).2.1⟩
    sheltered := fit.sheltered
    weighs := fun m m_lt c => (made.p_eq m (lt m_lt) c).symm ▸ weighs.spots c _
    p_nonneg := fun m m_lt c t => by
      change 0 ≤ record.p m c t
      rw [made.p_eq m (lt m_lt) c]
      exact siteWeightAt_nonneg h_pos o c _ t
    p_sum_le := fun m m_lt c => by
      change ∑ t, record.p m c t ≤ 1
      rw [made.p_eq m (lt m_lt) c]
      exact sum_siteWeightAt_le g o c _
    starts := {
      fed := fun c => (made.given c).trans F_le
      lam := fun m m_lt older => by
        obtain ⟨r, -, -, was, -⟩ := made.medium m (lt m_lt)
        change record.was m < (0 : ℕ) at older
        omega
      kept := fun m m_lt older => by
        obtain ⟨r, -, -, took, -⟩ := made.resists m (lt m_lt)
        change record.took m < (0 : ℕ) at older
        omega
      most := most }
    gives := fun m m_lt _ _ c => exact' (made.fed_eq m (lt m_lt) c)
    idle := fun m m_lt => by
      obtain ⟨P, -, tested⟩ := made.solves m (lt m_lt).le
      exact (tested (lt m_lt)).1.idle
    balance := fun m m_lt => by
      obtain ⟨P, laid, tested⟩ := made.solves m (lt m_lt).le
      exact (solved m m_lt P laid (tested (lt m_lt)).1).1
    tookLate := fun m m_lt => by
      obtain ⟨r, r_le, late, took, -⟩ := made.resists m (lt m_lt)
      change record.took m ≤ m ∧ m < record.took m + lag
      omega
    resists := fun m m_lt r' same => by
      obtain ⟨r, -, -, took, drag, push⟩ := made.resists m (lt m_lt)
      obtain rfl : r = r' := by exact_mod_cast took.symm.trans same
      exact ⟨drag, push⟩
    leaks := fun m m_lt => by
      obtain ⟨P, laid, tested⟩ := made.solves m (lt m_lt).le
      exact (solved m m_lt P laid (tested (lt m_lt)).1).2.2
    moves := moves
    backs := fit.backs
    c_start := c_start
    keeps := fun m m_lt k c_nonneg affords => by
      refine record.keeps_of_isSwept Δt_pos.le h_pos (D_nonneg m (lt m_lt) k) (fun i => ?_)
        (fun i => ?_) (fun i j there => b_nonneg m m_lt k j ?_) (made.swept m (lt m_lt) k)
          c_nonneg affords
      · rw [made.m_eq m (lt m_lt)]
        exact Finset.sum_nonneg fun j _ => mul_nonneg (le_max_right _ _)
          (div_nonneg (w_nonneg m (lt m_lt).le j i) V_pos.le)
      · rw [made.ℓ_eq m (lt m_lt)]
        exact levelBy_nonneg _ _ _ _
      · exact (areApart (opensApart_of_isSound sound)).1 i j there
    near := fun m m_le j => (made.w_eq m (m_le.trans n_le) j).symm ▸ weighs.near j _
    w_nonneg := fun m m_le => w_nonneg m (m_le.trans n_le)
    hears := fun m m_le => made.hears m (m_le.trans n_le)
    taken := fun m m_lt => by
      obtain ⟨r, r_le, late, was, -⟩ := made.medium m (lt m_lt)
      change record.was m ≤ m ∧ m < record.was m + lag
      omega
    around := fun m m_lt r' same j => by
      obtain ⟨r, -, -, was, v_eq, -⟩ := made.medium m (lt m_lt)
      obtain rfl : r = r' := by exact_mod_cast was.symm.trans same
      exact (v_eq j).symm ▸ weighs.around j _
    v_nonneg := fun m m_lt => v_nonneg m (lt m_lt)
    releases := fun m m_lt k i => exact_ (congrFun (made.m_eq m (lt m_lt) k) i)
    loses := fun m m_lt r' same k i => by
      obtain ⟨r, -, -, was, -, lam_eq, -⟩ := made.medium m (lt m_lt)
      obtain rfl : r = r' := by exact_mod_cast was.symm.trans same
      exact exact_ (congrFun (lam_eq k) i)
    carries := fun m m_lt k => {
      laid := made.laid m (lt m_lt) k
      least := fun i s => (α_le k).trans (D_mem m (lt m_lt) k i s).1
      most := fun i s => (D_mem m (lt m_lt) k i s).2.trans (D₁_ge k)
      lam_nonneg := fun i => by
        obtain ⟨r, -, -, -, -, lam_eq, -⟩ := made.medium m (lt m_lt)
        obtain ⟨_, inRange⟩ := within
        change 0 ≤ record.lam m k i
        rw [lam_eq k]
        exact Finset.sum_nonneg fun j _ => mul_nonneg
          ((moving sound inRange (Weights.none start model.device.volume)).breaks_nonneg
            (record.hear r, record.Z r) j k)
              (div_nonneg (v_nonneg m (lt m_lt) j i) V_pos.le)
      conserves := fun i => by
        obtain ⟨P, -, tested⟩ := made.solves m (lt m_lt).le
        obtain ⟨tested, conserves⟩ := tested (lt m_lt)
        exact (conserves i).trans_eq (FluidGrid.sum_sideVelocity_div tested.idle i).symm
      still := (made.laid m (lt m_lt) k).still }
    spreads := fun m m_lt r' same k i s _ => by
      obtain ⟨r, -, -, was, -, -, D_eq⟩ := made.medium m (lt m_lt)
      obtain rfl : r = r' := by exact_mod_cast was.symm.trans same
      exact exact_ (D_eq k i s)
    faces := fun m m_lt k i j => by
      change record.φ m k i j ∈ Set.uIcc (record.c (m + 1) k i) (record.c (m + 1) k j)
      rcases made.faces m (lt m_lt) k with upwind | ⟨far, limited⟩
      · rw [upwind]
        exact Set.left_mem_uIcc
      · rw [limited]
        exact vanLeerFaceValue_mem_uIcc
    peaks := fun m m_lt k i top j => by
      change record.φ m k i j = record.c (m + 1) k i
      rcases made.faces m (lt m_lt) k with upwind | ⟨far, limited⟩
      · rw [upwind]
      · rw [limited]
        have falls : ¬ 0 < (record.c (m + 1) k i - record.c (m + 1) k (far i j)) *
            (record.c (m + 1) k j - record.c (m + 1) k i) :=
          not_lt.mpr (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (top _))
            (sub_nonpos.mpr (top j)))
        simp only [vanLeerFaceValue, vanLeerIncrement, ite_eq_right falls, add_zero]
    rest := fit.rest
    levels := fun m m_lt k i _ => exact_ (made.ℓ_eq m (lt m_lt) k i)
    spills := fun m m_lt j _ => by
      have same := made.over_eq m (lt m_lt) j
      exact ⟨same.symm ▸ le_max_right _ _, exact_ same⟩
    takes := fun m m_lt => made.takes m (lt m_lt)
    steps := fun m m_lt k => (record.solved_of_abs_residual_le h_pos Δt_pos.le δ_nonneg δ_le strict
      volume (made.small m (lt m_lt) k) fun j j_mem => by
        rw [made.tanks m (lt m_lt) k j j_mem, abs_zero]
        positivity).1
    even := fun m m_lt k i => (made.small m (lt m_lt) k i).trans
      (mul_le_of_le_one_right Δt_pos.le δ_le)
    begins := exact' made.begins }

end Run

end MicroSimulator.Model
