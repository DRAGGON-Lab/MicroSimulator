module

public import MicroSimulator.Convergence.Made /- IsMade -/
public import MicroSimulator.Coupling.Exchange.SolvedTest /- exists_tested -/
public import MicroSimulator.Coupling.Exchange.TestedVelocity /- exists_tested_velocity_le -/
public import MicroSimulator.Transport.Scheme.LaidSides /- exists_isLaid -/
public import MicroSimulator.Coupling.Corners.LatticeSides /- exists_backs -/

/-!
# The method on a grid finds its next step

`Made` says what a method computes on a grid. This module shows that it can: from every state there
are answers that pass the tests of all the solves of a step, `Model.exists_solves`, and steps with
such answers make a record of the method, `Model.isMade_recordOf`.

The flow solve has an answer on every fine grid that is laid over the device, and one that loses no
volume, `Grip.exists_tested`. Where the fluid slips between two plates, the grid has to follow the
depth. A site has one depth, and that of the device may be another in a small volume, as under the
edge of a wall that hangs from the ceiling. The contacts of a step have an answer whatever its
length, `Model.exists_isStep`. The signals pass between the sites by the flow and by diffusivities
that both sites of a side agree on, so there is a transport grid, `TransportGrid.exists_isLaid`, and
sweeps solve its step to any tolerance that is positive, `IsLaid.exists_isSwept`.

Two things are asked of the step. It may take no more than half of what a reservoir holds. And the
flow may carry no more than a tenth of a site's volume through its sides, or the sweeps of the
limited scheme may not settle. Both depend on how fast the flow is. On one mesh the velocities of
all tested flows have a bound, if the cells drag and push by no more than some `A`,
`Grip.exists_tested_velocity_le`. So on every fine mesh there is a length below which every step is
short enough, `Model.exists_isBriefOn`.
-/

@[expose] public section

open Matrix Set
open MicroSimulator.Lattice (Direction)

namespace MicroSimulator.Model

open Document

variable {model : Model} {start : model.State} {g : FluidGrid ℝ} {rule : FaceRule} {o : ℝ³}
  {behind : g.FluidSite → Direction → Behind g.FluidSite ℕ}

/-- **A grid is a mesh of the device of a model**: it fills the device, with walls at most `H` apart
where the fluid clings to them. What lies behind a side of a site is what the device has there, and
two sites see the side between them alike. -/
structure IsMesh (model : Model) (g : FluidGrid ℝ) (o : ℝ³)
    (behind : g.FluidSite → Direction → Behind g.FluidSite ℕ) (H : ℝ) : Prop where
  /-- every spacing is positive -/
  h_pos : ∀ a, 0 < g.h a
  /-- the sites fill the device up to its walls, whatever its ports hold -/
  laid : ∃ P held, g.IsLaidOver o model.device model.environment.device.portAxes P held
  /-- there are walls near each other where the fluid clings to them -/
  sheltered : model.grip = .clings → ∃ a, g.IsSheltered a ∧ (g.shape.dim a + 1) * g.h a ≤ H
  /-- what lies behind a side is what the device has there -/
  backs : g.Backs o model.device behind
  /-- a side between two sites is seen from both -/
  back : ∀ i j d, behind i d = .site j → behind j (d.1, !d.2) = .site i

/-- **The sites of a fine mesh leave out little of the device.** -/
theorem exists_rest_le (bounded : Bornology.IsBounded model.device.Ω) {d : ℝ} (d_pos : 0 < d) :
    ∃ δ > 0, ∀ {g : FluidGrid ℝ} {o : ℝ³}
      {behind : g.FluidSite → Direction → Behind g.FluidSite ℕ} {H : ℝ},
      IsMesh model g o behind H → ∑ a, g.h a ≤ δ →
        MeasureTheory.volume.real (model.device.Ω \ g.filled o) ≤ d := by
  obtain ⟨δ, δ_pos, few⟩ := FluidGrid.exists_volume_near_wall_le bounded d_pos
  refine ⟨δ, δ_pos, fun {g o behind H} mesh h_le => le_trans ?_ (few g h_le)⟩
  obtain ⟨P, held, laid⟩ := mesh.laid
  refine ENNReal.toReal_mono ((MeasureTheory.measure_mono inter_subset_left).trans_lt
    bounded.measure_lt_top).ne (MeasureTheory.measure_mono_ae ?_)
  have either := (MeasureTheory.ae_restrict_iff' model.device.open_Ω.measurableSet).mp
    laid.toFills.ae_mem_tile_or_near
  filter_upwards [either] with x either x_mem
  refine ⟨x_mem.1, (either x_mem.1).resolve_left fun ⟨t, fluid, inside⟩ => x_mem.2 ?_⟩
  exact mem_iUnion.mpr ⟨⟨t, fluid⟩, inside⟩

/-- Two sites of a mesh share one side. -/
theorem IsMesh.once {H : ℝ} (mesh : IsMesh model g o behind H) (i j : g.FluidSite)
    (d d' : Direction) (one : behind i d = .site j) (other : behind i d' = .site j) : d = d' := by
  have same := (mesh.backs.step i j d one 0).symm.trans (mesh.backs.step i j d' other 0)
  unfold along at same
  have at_axis := congrArg (fun x : ℝ³ => x d.1) (add_left_cancel same)
  have pos := mesh.h_pos d.1
  rcases d with ⟨a, up⟩
  rcases d' with ⟨a', up'⟩
  by_cases axes : a = a'
  · subst axes
    cases up <;> cases up' <;> simp [Difference.sign, unitAxis] at at_axis ⊢ <;> linarith
  · have some : g.h a ≠ 0 := pos.ne'
    cases up <;> cases up' <;> simp [Difference.sign, unitAxis, axes, some] at at_axis

open Classical in
/-- **A grid that is laid over the device is a mesh of it**, for what the device has behind its
sides, if every face between two fluid sites carries flow. -/
theorem exists_isMesh {H : ℝ} (h_pos : ∀ a, 0 < g.h a) {P : ℕ → ℝ} {held : g.shape.Face → ℝ}
    (laid : g.IsLaidOver o model.device model.environment.device.portAxes P held)
    (sheltered : model.grip = .clings → ∃ a, g.IsSheltered a ∧ (g.shape.dim a + 1) * g.h a ≤ H)
    (opened : ∀ (a b : g.FluidSite) (d : Direction), Lattice.shift a.1 d.1 d.2 = some b.1 →
      g.carries (g.sideFace a d)) : ∃ behind, IsMesh model g o behind H := by
  obtain ⟨port, backs⟩ := FluidGrid.exists_backs laid opened
  exact ⟨_, h_pos, ⟨P, held, laid⟩, sheltered, backs, fun i j d there =>
    Lattice.behind_eq_site.mpr (Lattice.shift_symm.mp (Lattice.behind_eq_site.mp there))⟩

/-- **A step is short beside a grid** if no flow that passes the tests of a solve, with drags and
pushes of at most `A`, moves more than half of what a reservoir holds, or more than a tenth of a
site through its sides. -/
def IsBriefOn (model : Model) (g : FluidGrid ℝ) (o : ℝ³)
    (behind : g.FluidSite → Direction → Behind g.FluidSite ℕ) (A δ Δt : ℝ) : Prop :=
  ∀ {now : model.Statement} {P : ℕ → ℝ} {held U : g.shape.Face → ℝ}
    {drag Q : g.shape.Sites → ℝ} {push : Fin 3 → g.shape.Sites → ℝ}, now ∈ range model.statement →
      g.IsLaidOver o model.device model.environment.device.portAxes P held →
      (∀ t, drag t ∈ Icc 0 A ∧ ∀ a, |push a t| ≤ A) →
      g.IsTested model.grip o model.device model.stating
        (((model.environment.viscosity : ℚ) : ℝ)⁻¹ • heldAt now.1) (broughtAt now.1)
          drag push held δ P U Q → g.D *ᵥ U = 0 →
        (∀ k (D : g.FluidSite → Direction → ℝ), (∀ i s, D i s ≤ model.coupled.D k) →
          ∀ j ∈ model.device.reservoirs.held,
            Δt * ((∏ a, g.h a) * ∑ t ∈ sidesOnto model.device.reservoirs.behind behind j,
              (D t.1 t.2 / g.h t.2.1 ^ 2 + max (-g.sideVelocity U t.1 t.2) 0 / g.h t.2.1)) ≤
                model.device.reservoirs.size j / 2) ∧
        ∀ i, Δt * ∑ d, |g.sideVelocity U i d| / g.h d.1 ≤ 1 / 10

/-- What is short beside a grid for some cells is so for cells that drag and push less. -/
theorem IsBriefOn.mono {A A' δ Δt : ℝ} (short : IsBriefOn model g o behind A δ Δt) (le : A' ≤ A) :
    IsBriefOn model g o behind A' δ Δt :=
  fun stated laid kept => short stated laid fun t =>
    ⟨⟨(kept t).1.1, (kept t).1.2.trans le⟩, fun a => ((kept t).2 a).trans le⟩

/-- **On every fine mesh a step may be so short**, for cells that drag and push by at most `A` and
at every small tolerance. How short it has to be depends on the mesh. -/
theorem exists_isBriefOn (sound : model.isSound) (covered : model.isCovered)
    (crowd : ¬ model.isLone) {H A : ℝ} (H_pos : 0 < H) (A_nonneg : 0 ≤ A) :
    ∃ δ₀ > 0, ∀ {g : FluidGrid ℝ} {o : ℝ³}
      {behind : g.FluidSite → Direction → Behind g.FluidSite ℕ}, IsMesh model g o behind H →
        ∑ a, g.h a ≤ δ₀ → ∃ θ > 0, ∀ Δt > 0, Δt ≤ θ → ∀ δ ≥ 0, δ ≤ δ₀ →
          IsBriefOn model g o behind A δ Δt := by
  have opens := opensApart_of_isSound sound
  have faces := faces_of_isSound sound crowd
  have fit := isFit_device opens faces
  obtain ⟨S, stated⟩ := exists_stated_le model
  obtain ⟨δ₀, δ₀_pos, all⟩ := Grip.exists_tested_velocity_le (T := model.stating)
    (suits_device opens faces) finite_ports model.isCompact_port fit.isBounded
      (fun _ _ ne => disjoint_ports sound ne) fit.liesAcross (fun i i_mem => by
        obtain ⟨W, enters⟩ := admits_of_hasWays opens (hasWays_of_isCovered covered) i_mem
        exact ⟨W.1, free_subset_motions W.2, enters⟩) H_pos (A_nonneg.trans (le_max_left A S))
  refine ⟨δ₀, δ₀_pos, fun {g o behind} mesh h_le => ?_⟩
  have h_pos := mesh.h_pos
  obtain ⟨Y, Y_nonneg, fast⟩ := all h_le h_pos mesh.sheltered
  have V_nonneg : 0 ≤ ∏ a, g.h a := Finset.prod_nonneg fun a _ => (h_pos a).le
  -- the most that all sides carry, and the least reservoir
  let most : ℝ := (∏ a, g.h a) * ∑ t : g.FluidSite × Direction,
    ((∑ k, model.coupled.D k) / g.h t.2.1 ^ 2 + Y / g.h t.2.1)
  have D₁_nonneg : 0 ≤ ∑ k, model.coupled.D k :=
    Finset.sum_nonneg fun k _ => (model.coupled.D_pos k).le
  have each (t : g.FluidSite × Direction) :
      0 ≤ (∑ k, model.coupled.D k) / g.h t.2.1 ^ 2 + Y / g.h t.2.1 := by
    have := h_pos t.2.1
    positivity
  have most_nonneg : 0 ≤ most := mul_nonneg V_nonneg (Finset.sum_nonneg fun t _ => each t)
  obtain ⟨s, s_pos, s_le⟩ : ∃ s > 0, ∀ j ∈ model.device.reservoirs.held,
      s ≤ (model.device.reservoirs.size j : ℝ) := by
    rcases model.device.reservoirs.held.eq_empty_or_nonempty with none | some
    · exact ⟨1, one_pos, by simp [none]⟩
    · obtain ⟨j, j_mem, least⟩ := Finset.exists_min_image _
        (fun j => (model.device.reservoirs.size j : ℝ)) some
      exact ⟨_, NNReal.coe_pos.mpr (model.device.reservoirs.size_pos j j_mem), least⟩
  have across : 0 ≤ ∑ d : Direction, Y / g.h d.1 :=
    Finset.sum_nonneg fun d _ => div_nonneg Y_nonneg (h_pos _).le
  refine ⟨min (s / (2 * (most + 1))) (1 / (10 * (∑ d : Direction, Y / g.h d.1 + 1))),
    by positivity, fun Δt Δt_pos Δt_le δ δ_nonneg δ_le =>
      fun {now P held U drag Q push} now_mem laid kept tested still => ?_⟩
  have ⟨Δt_le, Δt_le'⟩ := le_min_iff.mp Δt_le
  obtain ⟨t, rfl⟩ := now_mem
  have speed := fast δ_nonneg δ_le laid
    (fun t _ => ⟨(kept t).1.1, (kept t).1.2.trans (le_max_left _ _)⟩)
      (fun a t _ => ((kept t).2 a).trans (le_max_left _ _))
        (fun i => (stated t i).1.trans (le_max_right _ _))
          (fun i => (stated t i).2.trans (le_max_right _ _)) tested still
  have side_le (i d) : |g.sideVelocity U i d| ≤ Y := by
    have sign : |Difference.sign d| = 1 := by
      rcases d with ⟨a, _ | _⟩ <;> simp [Difference.sign]
    rw [FluidGrid.sideVelocity, abs_mul, sign, one_mul]
    exact speed _
  refine ⟨fun k D D_le j j_mem => ?_, fun i => ?_⟩
  swap
  · have sum : ∑ d, |g.sideVelocity U i d| / g.h d.1 ≤ ∑ d : Direction, Y / g.h d.1 :=
      Finset.sum_le_sum fun d _ => div_le_div_of_nonneg_right (side_le i d) (h_pos _).le
    have room := (le_div_iff₀ (by positivity)).mp Δt_le'
    have := mul_le_mul_of_nonneg_left sum Δt_pos.le
    linarith
  have carried : (∏ a, g.h a) * ∑ t ∈ sidesOnto model.device.reservoirs.behind behind j,
      (D t.1 t.2 / g.h t.2.1 ^ 2 + max (-g.sideVelocity U t.1 t.2) 0 / g.h t.2.1) ≤ most := by
    refine mul_le_mul_of_nonneg_left ((Finset.sum_le_sum fun t _ => ?_).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun t _ _ => each t)) V_nonneg
    have h_pos := h_pos t.2.1
    have side : max (-g.sideVelocity U t.1 t.2) 0 ≤ Y :=
      max_le ((neg_le_abs _).trans (side_le _ _)) Y_nonneg
    have D_le : D t.1 t.2 ≤ ∑ k, model.coupled.D k := (D_le t.1 t.2).trans
      (Finset.single_le_sum (f := model.coupled.D) (fun k _ => (model.coupled.D_pos k).le)
        (Finset.mem_univ k))
    gcongr
  have room := (le_div_iff₀ (by positivity : 0 < 2 * (most + 1))).mp Δt_le
  have := mul_le_mul_of_nonneg_left carried Δt_pos.le
  have := s_le j j_mem
  nlinarith

/-! ### One step -/

/-- **What the method has at the start of a step.** -/
structure GridState (start : model.State) (g : FluidGrid ℝ) where
  /-- the numbers of the cells -/
  Z : Number start → ℝ
  /-- the concentrations -/
  c : Fin model.names.signals → g.FluidSite → ℝ
  /-- the levels in the reservoirs -/
  b : Fin model.names.signals → ℕ → ℝ
  /-- the velocities that the flow solve is given for the cells -/
  fed : Spot start → ℝ³

/-- **What the solves of a step find.** -/
structure GridMove (start : model.State) (g : FluidGrid ℝ) where
  /-- the pressures held outside the grid -/
  held : g.shape.Face → ℝ
  /-- the velocities -/
  U : g.shape.Face → ℝ
  /-- the pressures -/
  Q : g.shape.Sites → ℝ
  /-- the numbers of the cells after the step -/
  Z : Number start → ℝ
  /-- the transport of the signals -/
  grid : Fin model.names.signals → TransportGrid g.FluidSite
  /-- the concentrations after the step -/
  c : Fin model.names.signals → g.FluidSite → ℝ

/-- **What a method sees of the states `x`**, before it solves. The parts of the record that the
solves find are left at zero. -/
noncomputable def seenOf (o : ℝ³) (x : ℕ → GridState start g) : Record start g where
  N := 0
  held := 0
  p n c := siteWeightAt g o c (x n).Z
  fed n := (x n).fed
  took n := n
  drag := 0
  push := 0
  U := 0
  Q := 0
  Z n := (x n).Z
  hear n j k := ∑ i, roomWeight g o (5 / 2 * (start.cell j).rest.r) j (x n).Z i * (x n).c k i
  w n j := roomWeight g o (5 / 2 * (start.cell j).rest.r) j (x n).Z
  was n := n
  v n j := roomWeight g o (model.degradationRadius : ℚ) j (x n).Z
  m n k := g.deposit (fun j => roomWeight g o (5 / 2 * (start.cell j).rest.r) j (x n).Z)
    fun j => max (givesOf ((fun j k => ∑ i, roomWeight g o (5 / 2 * (start.cell j).rest.r) j
      (x n).Z i * (x n).c k i, (x n).Z) : Sensed start) j k) 0
  lam n k := g.deposit (fun j => roomWeight g o (model.degradationRadius : ℚ) j (x n).Z)
    fun j => breaksOf ((fun j k => ∑ i, roomWeight g o (5 / 2 * (start.cell j).rest.r) j
      (x n).Z i * (x n).c k i, (x n).Z) : Sensed start) j k
  c n := (x n).c
  φ := 0
  grid _ _ := ⟨0, 0, 0, fun _ _ => rfl, fun _ _ => le_rfl, fun _ _ => by simp, fun _ => le_rfl⟩
  D := 0
  ℓ := 0
  b n := (x n).b
  over := 0

/-- What it sees of one state. -/
noncomputable def GridState.seen (x : GridState start g) (o : ℝ³) : Record start g :=
  seenOf o fun _ => x

/-- The levels at the ports in the step `n`, by what its solve brings in. -/
noncomputable def GridMove.levels (e : GridMove start g) (o : ℝ³) (Δt : ℝ) (n : ℕ)
    (k : Fin model.names.signals) (i : ℕ) : ℝ :=
  model.levelBy k (model.statement (start.t + (n + 1 : ℕ) * Δt)) i (g.inflow o model.device i e.U)

/-- What the balance of a signal has at a site besides the transport between sites. -/
noncomputable def GridMove.feeds (e : GridMove start g) (x : GridState start g) (o : ℝ³)
    (behind : g.FluidSite → Direction → Behind g.FluidSite ℕ) (Δt : ℝ) (n : ℕ)
    (k : Fin model.names.signals) (i : g.FluidSite) : ℝ :=
  x.c k i + Δt * ((x.seen o).made 0 k i + ∑ s, sideFeed ((x.seen o).spreads behind 0 0 k i) g.h
    (g.sideVelocity e.U i) (portLevel model.device.reservoirs.behind (e.levels o Δt n k) (x.b k))
      (behind i) s)

/-- **The solves of the step `n` have found the move `e`** from the state `x`. Each passes its
tests. -/
structure GridMove.Solves (e : GridMove start g) (x : GridState start g) (o : ℝ³)
    (behind : g.FluidSite → Direction → Behind g.FluidSite ℕ) (rule : FaceRule) (δ Δt : ℝ)
    (n : ℕ) : Prop where
  /-- the flow passes its tests and is not compressed -/
  flow : ∃ P, g.IsLaidOver o model.device model.environment.device.portAxes P e.held ∧
    g.IsTested model.grip o model.device model.stating (((model.environment.viscosity : ℚ) : ℝ)⁻¹ •
      heldAt (model.statement (start.t + n * Δt)).1)
      (broughtAt (model.statement (start.t + n * Δt)).1) ((x.seen o).dragOf 0) ((x.seen o).pushOf 0)
      e.held δ P e.U e.Q ∧ ∀ t : g.FluidSite, -1 ≤ (g.D *ᵥ e.U) t
  /-- the cells move by what they hear and read -/
  moves : IsStep δ (((x.seen o).hear 0, x.Z) : Sensed start)
    (fun c => g.siteRead ((x.seen o).p 0 c) e.U) Δt e.Z
  /-- the signals pass between the sites as the medium and the flow have it -/
  laid : ∀ k, IsLaid (e.grid k) behind ((x.seen o).spreads behind 0 0 k) g.h (g.sideVelocity e.U)
    ((x.seen o).lam 0 k)
  /-- the step takes at most half of what a reservoir holds -/
  takes : ∀ k, ∀ j ∈ model.device.reservoirs.held,
    Δt * ((∏ a, g.h a) * ∑ t ∈ sidesOnto model.device.reservoirs.behind behind j,
      ((x.seen o).spreads behind 0 0 k t.1 t.2 / g.h t.2.1 ^ 2 +
        max (-g.sideVelocity e.U t.1 t.2) 0 / g.h t.2.1)) ≤ model.device.reservoirs.size j / 2
  /-- sweeps have solved for the signals -/
  swept : ∀ k, (e.grid k).IsSwept Δt (e.feeds x o behind Δt n k) (x.c k) (e.c k)
  /-- up to a small residual -/
  small : ∀ k i, |e.c k i - Δt * (e.grid k).limitedRate (rule.values behind (e.c k)) (e.c k) 0 i -
    e.feeds x o behind Δt n k i| ≤ Δt * δ

/-- **There is a move from every state** whose cells drag and push by at most `A`, on a fine mesh
that follows the depth of the device, if the step is short. -/
theorem exists_solves (sound : model.isSound) (covered : model.isCovered) (crowd : ¬ model.isLone) :
    ∃ δ₀ > 0, ∀ {start : model.State} {g : FluidGrid ℝ} {o : ℝ³}
      {behind : g.FluidSite → Direction → Behind g.FluidSite ℕ} {H A δ Δt : ℝ},
      (∃ limits : model.Limits, start ∈ statesInRange limits) → IsMesh model g o behind H →
      ∑ a, g.h a ≤ δ₀ → 0 < δ → model.grip.IsFollowed g o δ → 0 < Δt →
      IsBriefOn model g o behind A δ Δt → ∀ x : GridState start g,
      (∀ t, (x.seen o).dragOf 0 t ∈ Icc 0 A ∧ ∀ a, |(x.seen o).pushOf 0 a t| ≤ A) →
        ∀ (n : ℕ) (rule : FaceRule), ∃ e : GridMove start g, e.Solves x o behind rule δ Δt n := by
  have opens := opensApart_of_isSound sound
  have faces := faces_of_isSound sound crowd
  have fit := isFit_device opens faces
  obtain ⟨δ₀, δ₀_pos, answers⟩ := Grip.exists_tested (T := model.stating)
    (suits_device opens faces) finite_ports model.isCompact_port
      (fun _ _ ne => disjoint_ports sound ne) fun i i_mem => by
        obtain ⟨W, enters⟩ := admits_of_hasWays opens (hasWays_of_isCovered covered) i_mem
        exact ⟨W.1, free_subset_motions W.2, enters⟩
  refine ⟨δ₀, δ₀_pos, fun {start g o behind H A δ Δt} within mesh h_le δ_pos followed Δt_pos short x
    kept n rule => ?_⟩
  have h_pos := mesh.h_pos
  have V_pos : 0 < ∏ a, g.h a := Finset.prod_pos fun a _ => h_pos a
  obtain ⟨P₀, held₀, laid₀⟩ := mesh.laid
  obtain ⟨P, held, U, Q, laid, tested, kept_volume⟩ := answers
    (stated := ((model.environment.viscosity : ℚ) : ℝ)⁻¹ •
      heldAt (model.statement (start.t + n * Δt)).1)
    (asked := broughtAt (model.statement (start.t + n * Δt)).1) (push := (x.seen o).pushOf 0)
    δ_pos.le h_pos h_le laid₀ (fun clings => (mesh.sheltered clings).imp fun _ both => both.1)
      followed fun t => (kept t).1.1
  obtain ⟨Z', moves⟩ := exists_isStep δ_pos.le (((x.seen o).hear 0, x.Z) : Sensed start)
    (fun c => g.siteRead ((x.seen o).p 0 c) U) Δt_pos
  have ρ_pos : (0 : ℝ) < (model.degradationRadius : ℚ) :=
    Rat.cast_pos.mpr model.degradationRadius.2
  have v_nonneg (j) (i) : 0 ≤ (x.seen o).v 0 j i := roomWeight_nonneg h_pos o ρ_pos j _ i
  have D_mem (k i s) := (x.seen o).spreads_mem (behind := behind) (n := 0) (r := 0) (least := 0)
    ⟨le_rfl, zero_le_one⟩ (fun s => (model.inside_mem s).1.le) h_pos v_nonneg k i s
  have grids (k) : ∃ grid, IsLaid grid behind ((x.seen o).spreads behind 0 0 k) g.h
      (g.sideVelocity U) ((x.seen o).lam 0 k) := by
    refine TransportGrid.exists_isLaid (fun i s => (mul_zero _).symm.trans_le (D_mem k i s).1) h_pos
      mesh.once mesh.back (fun i j d there => ?_)
        (fun i j d there => mesh.backs.sideVelocity_back U there)
          (fun i d here => mesh.backs.sideVelocity_wall tested.idle here) fun i => ?_
    · simp only [Record.spreads, there, mesh.back i j d there]
      rw [faceShare_comm]
    · obtain ⟨_, _, inRange⟩ := within
      exact Finset.sum_nonneg fun j _ => mul_nonneg
        ((moving sound inRange (Weights.none start model.device.volume)).breaks_nonneg _ j k)
          (div_nonneg (v_nonneg j i) V_pos.le)
  choose grid grid_laid using grids
  let e₀ : GridMove start g := ⟨held, U, Q, Z', grid, x.c⟩
  have ⟨takes, slow⟩ := short ⟨_, rfl⟩ laid kept tested kept_volume
  choose c' swept small using fun k => (grid_laid k).exists_isSwept rule Δt_pos.le slow
    (e₀.feeds x o behind Δt n k) (x.c k) (mul_pos Δt_pos δ_pos)
  exact ⟨⟨held, U, Q, Z', grid, c'⟩, {
    flow := ⟨P, laid, tested, fun t => by
      rw [kept_volume]
      simp⟩
    moves := moves
    laid := grid_laid
    takes := fun k => takes k _ fun i s => (D_mem k i s).2
    swept := swept
    small := small }⟩

/-! ### Step after step -/

/-- **The state after the step `n`**, by what the solves have found. A reservoir meets its balance,
and the next flow solve is given what the cells made of this one. -/
noncomputable def GridMove.next (e : GridMove start g) (x : GridState start g) (o : ℝ³)
    (behind : g.FluidSite → Direction → Behind g.FluidSite ℕ) (Δt : ℝ) : GridState start g where
  Z := e.Z
  c := e.c
  b k j := Hearing.keptIn Δt (fun j => max (model.device.reservoirs.renewal j +
      g.passesOnto model.device.reservoirs.behind behind e.U j / model.device.reservoirs.size j) 0)
        j * (x.b k j - Δt * g.tankTakes model.device behind ((x.seen o).spreads behind 0 0 k) e.U
          (e.c k) (x.b k) j + Δt * (model.device.reservoirs.renewal j * model.feed k j))
  fed c := giveAt c x.Z (fun c => g.siteRead ((x.seen o).p 0 c) e.U) ((x.seen o).hear 0)

/-- **The record of `N` steps** that go through the states `x` by the moves `e`. -/
noncomputable def recordOf (o : ℝ³) (behind : g.FluidSite → Direction → Behind g.FluidSite ℕ)
    (rule : FaceRule) (Δt : ℝ) (x : ℕ → GridState start g) (e : ℕ → GridMove start g) (N : ℕ) :
    Record start g :=
  { seenOf o x with
    N := N
    held := fun n => (e n).held
    drag := (seenOf o x).dragOf
    push := (seenOf o x).pushOf
    U := fun n => (e n).U
    Q := fun n => (e n).Q
    φ := fun n k => rule.values behind ((e n).c k)
    grid := fun n => (e n).grid
    D := fun n => (seenOf o x).spreads behind n n
    ℓ := fun n => (e n).levels o Δt n
    over := fun n j => max (model.device.reservoirs.renewal j +
      g.passesOnto model.device.reservoirs.behind behind (e n).U j /
        model.device.reservoirs.size j) 0 }

/-- **Moves that solve make a record of the method**, if it begins with the numbers of the cells. -/
theorem isMade_recordOf {lag : ℕ} (lag_pos : 0 < lag) {F δ Δt : ℝ} {x : ℕ → GridState start g}
    {e : ℕ → GridMove start g} {N : ℕ} (begins : (x 0).Z = numbersOf start.cell)
    (given : ∀ c, ‖(x 0).fed c‖ ≤ F) (follows : ∀ n, x (n + 1) = (e n).next (x n) o behind Δt)
    (held : ∃ P, g.IsLaidOver o model.device model.environment.device.portAxes P (e N).held)
    (solves : ∀ n < N, (e n).Solves (x n) o behind rule δ Δt n) :
    (recordOf o behind rule Δt x e N).IsMade o behind rule lag F δ Δt := by
  have Z_eq (n : ℕ) : (x (n + 1)).Z = (e n).Z := congrArg GridState.Z (follows n)
  have c_eq (n : ℕ) : (x (n + 1)).c = (e n).c := congrArg GridState.c (follows n)
  have b_eq (n : ℕ) : (x (n + 1)).b = ((e n).next (x n) o behind Δt).b :=
    congrArg GridState.b (follows n)
  have fed_eq (n : ℕ) : (x (n + 1)).fed = ((e n).next (x n) o behind Δt).fed :=
    congrArg GridState.fed (follows n)
  exact {
    begins := begins
    p_eq := fun n _ c => rfl
    w_eq := fun n _ j => rfl
    hears := fun n _ j k => rfl
    given := given
    fed_eq := fun n _ c => congrFun (fed_eq n) c
    resists := fun n _ => ⟨n, le_rfl, by omega, rfl, rfl, rfl⟩
    solves := fun n n_le => by
      rcases n_le.eq_or_lt with rfl | n_lt
      · obtain ⟨P, laid⟩ := held
        exact ⟨P, laid, fun lt => absurd lt (lt_irrefl _)⟩
      · obtain ⟨P, laid, tested⟩ := (solves n n_lt).flow
        exact ⟨P, laid, fun _ => tested⟩
    moves := fun n n_lt => by
      change IsStep δ _ _ Δt (x (n + 1)).Z
      rw [Z_eq]
      exact (solves n n_lt).moves
    m_eq := fun n _ k => rfl
    medium := fun n _ => ⟨n, le_rfl, by omega, rfl, fun _ => rfl, fun _ => rfl, fun _ _ _ => rfl⟩
    laid := fun n n_lt => (solves n n_lt).laid
    faces := fun n _ k => by
      change rule.values behind ((e n).c k) = rule.values behind ((x (n + 1)).c k)
      rw [c_eq]
    ℓ_eq := fun n _ k i => rfl
    over_eq := fun n _ j => rfl
    takes := fun n n_lt => (solves n n_lt).takes
    swept := fun n n_lt k => by
      change TransportGrid.IsSwept _ _ _ _ ((x (n + 1)).c k)
      rw [c_eq]
      exact (solves n n_lt).swept k
    small := fun n n_lt k i => by
      have small := (solves n n_lt).small k i
      rw [← c_eq] at small
      change |(x (n + 1)).c k i - Δt * ((e n).grid k).limitedRate
        (rule.values behind ((e n).c k)) ((x (n + 1)).c k) 0 i - _| ≤ _
      rw [← c_eq]
      exact small
    tanks := fun n _ k j _ => by
      change (x (n + 1)).b k j - _ * (_ - Δt * g.tankTakes _ _ _ _ ((x (n + 1)).c k) _ _ + _) = 0
      rw [b_eq, c_eq]
      exact sub_self _ }

end MicroSimulator.Model
