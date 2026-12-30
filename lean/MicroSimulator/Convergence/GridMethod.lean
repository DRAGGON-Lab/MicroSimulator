module

public import MicroSimulator.Convergence.GridStep /- exists_solves, isMade_recordOf -/
public import MicroSimulator.Convergence.Method /- cellWith -/

/-!
# A method on a grid

A document that states signals or ports has its flow and its signals solved on a grid.
`Record.IsMade` says what a method computes there in a number of steps. This module goes with it
from event to event, `Model.ComputesOn`: before a step it takes an event of a cell that is due for
one, and otherwise it makes the step. It proves that the method ends somewhere, and that wherever it
can end is near the state that the model reaches, `Model.gridStepsApproach`.

**The method makes a run**, `Model.Leg.eventually_isSound`. Theorems on runs ask that the flow and
the velocities of the cells keep to a bound, that no concentration is negative, and that every step
moves the cells as the model does but for a small error. None of this is stated of the method, and
each needs the others. The tests of the flow solve bound its error only if the drag of the cells has
a bound. This has one if the cells keep to a size, which is known of a run. So the proof goes step
by step. Up to one step there is a run, and hence a size. With it the next solve is good, the next
step moves the cells rightly, and the run goes on. The bounds are those of the runs, and so they do
not grow from step to step.

The tolerance `δ` of the solves and the step `Δt` are at most the square of the error `d` that the
run is allowed. The factors that the tests of the solves lose are the same for all grids, and so
small errors make up for them.

**It goes on**, `Model.Leg.exists_isMade`. A step has an answer from every state whose cells drag
and push by at most some `A`, if it is short beside the mesh, by `GridStep`. The steps before are
those of a run, which gives this `A`. So the step may be chosen once for all, after the mesh.

**Events** go as in a run. The first of a clean history comes at nearly its time, whichever cell the
method takes first. What it leaves is near what it leaves in the model, and the method goes on from
there.

The faces between sites carry the concentration upwind of them or what the limiter of van Leer makes
of it, by the `FaceRule` that the method is given. All of this holds for both.

A mesh fills the device, `Model.IsMesh`, and so all walls of the fluid lie along the axes. No mesh
fills a device with a round body in it, such as a pillar. Of a document with one the theorem says
nothing.
-/

@[expose] public section

open Filter Matrix Set Topology
open MicroSimulator.Lattice (Direction)

namespace MicroSimulator

namespace Model

open Document

variable {model : Model} {limits : model.Limits} {start : model.State} {rule : FaceRule}

/-! ### The method -/

/-- **A stretch is made by the method** with solves that stop by tests of the length `δ`. It begins
with the concentrations and the levels of its first moment. Until it ends no event is due where a
step begins, but for the first, and there no joint is past its strength. -/
structure Leg.IsMade (leg : Leg model) (draws : Draws model.names.Chance) (rule : FaceRule)
    (lag : ℕ) (F δ : ℝ) : Prop where
  /-- the method makes its record -/
  made : leg.record.IsMade leg.first.o leg.first.behind rule lag F δ leg.first.Δt
  /-- the concentrations are those of the moment -/
  c_eq : leg.record.c 0 = leg.first.c
  /-- so are the levels in the reservoirs -/
  b_eq : leg.record.b 0 = leg.first.b
  /-- the cells at the end have the last numbers -/
  cell_eq : leg.cell = cellWith (leg.record.Z leg.record.N)
  /-- joints that are past their strength let go before a step -/
  holds : 0 < leg.record.N → ∀ i, leg.excess draws 0 i (.inl .joint) < 0
  /-- no event is passed by -/
  quiet : ∀ n > 0, n < leg.record.N → ∀ i cause, leg.excess draws n i cause < 0

/-- A stretch of the method passes no event. -/
theorem Leg.IsMade.isQuiet {leg : Leg model} {draws : Draws model.names.Chance} {lag : ℕ}
    {F δ : ℝ} (made : leg.IsMade draws rule lag F δ) (d_nonneg : 0 ≤ leg.first.d)
    (Δt_pos : 0 < leg.first.Δt) : leg.IsQuiet draws := by
  intro n n_pos _ before i cause
  have n_lt : n < leg.record.N := by
    by_contra! more
    have := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ).mpr more) Δt_pos.le
    change n * leg.first.Δt + leg.first.d < leg.record.N * leg.first.Δt at before
    linarith
  exact (made.quiet n n_pos n_lt i cause).trans_le d_nonneg

/-- **The method on a grid may end at the moment `stop`** after `K` steps from another. -/
inductive ComputesOn (draws : Draws model.names.Chance) (rule : FaceRule) (lag : ℕ) (F δ : ℝ) :
    ℕ → Moment model → Moment model → Prop
  /-- no more event is taken -/
  | rest {leg : Leg model} (made : leg.IsMade draws rule lag F δ) :
    ComputesOn draws rule lag F δ leg.record.N leg.first leg.last
  /-- a cell takes an event that is due to it -/
  | event {K : ℕ} {leg : Leg model} {stop : Moment model} (made : leg.IsMade draws rule lag F δ)
    (lt : leg.record.N < K) (i : leg.first.state.alive)
    (cause : model.Condition ⊕ model.names.Chance)
    (due : 0 ≤ leg.excess draws leg.record.N i cause)
    (others : ComputesOn draws rule lag F δ (K - leg.record.N) (leg.last.leaving draws i cause)
      stop) :
    ComputesOn draws rule lag F δ K leg.first stop

/-! ### Its stretches are those of a run -/

/-- The weights by which the cells of a method read the flow are those of the model. -/
private theorem weighs_of_isMade {d δ Δt F : ℝ} {g : FluidGrid ℝ} {record : Record start g}
    {o : ℝ³} {behind : g.FluidSite → Direction → Behind g.FluidSite ℕ} {lag : ℕ}
    (made : record.IsMade o behind rule lag F δ Δt) (weighs : WeighsAll start g o d)
    (h_pos : ∀ a, 0 < g.h a) {r : ℕ} (r_lt : r < record.N) :
    (∀ j, g.Weighs o model.device ((kernelAt j).w (rodAt j (record.Z r))) d (record.p r j)) ∧
      ∀ j t, 0 ≤ record.p r j t := by
  refine ⟨fun j => ?_, fun j t => ?_⟩ <;> rw [made.p_eq r r_lt j]
  exacts [weighs.spots j _, siteWeightAt_nonneg h_pos o j _ t]

/-- **The drag and the push in the solves of a method have a bound**, if the cells have kept to a
size and what the solves are given has one. -/
private theorem kept_le {reach F' d δ Δt F Y M : ℝ} {alike : Alike limits reach start}
    {g : FluidGrid ℝ} {record : Record alike.state g} {o : ℝ³}
    {behind : g.FluidSite → Direction → Behind g.FluidSite ℕ} {lag : ℕ}
    (made : record.IsMade o behind rule lag F δ Δt) (sized : alike.IsSized M Y)
    (weighs : WeighsAll alike.state g o d) (h_pos : ∀ a, 0 < g.h a) (Y_nonneg : 0 ≤ Y)
    (d_le : d ≤ 1) (F'_nonneg : 0 ≤ F') {n : ℕ} (n_lt : n < record.N)
    (size : ∀ r ≤ n, ‖record.Z r‖ ≤ M) (fed_le : ∀ r ≤ n, ∀ j, ‖record.fed r j‖ ≤ F')
    (t : g.shape.Sites) :
    let most := (1 + F') * (1 + Fintype.card (Spot start) *
      (Y * (Y + 1) / (model.environment.viscosity : ℚ)))
    record.drag n t ∈ Icc 0 most ∧ ∀ a, |record.push n a t| ≤ most := by
  obtain ⟨r, r_le, -, -, drag_eq, push_eq⟩ := made.resists n n_lt
  obtain ⟨weighs', p_nonneg⟩ := weighs_of_isMade made weighs h_pos (r_le.trans_lt n_lt)
  have both := sized.resists_le h_pos Y_nonneg d_le (size r r_le) weighs' p_nonneg
    (fed_le r r_le) F'_nonneg t
  rw [drag_eq, push_eq]
  exact both

/-- A step whose amounts go on at their rates uses up no more than there is. -/
private theorem keepsStock_succ {g : FluidGrid ℝ} {record : Record start g} {d Δt : ℝ} {m : ℕ}
    (d_nonneg : 0 ≤ d) (stock : { record with N := m }.KeepsStock d Δt)
    (some : ∀ i q, 0 ≤ record.Z m (i, .species q))
    (amounts : ∀ i q, record.Z (m + 1) (i, .species q) = record.Z m (i, .species q) +
      Δt * (rateBy (record.hear m, record.Z m) (record.reads m) : Number start → ℝ)
        (i, .species q)) :
    { record with N := m + 1 }.KeepsStock d Δt := by
  refine ⟨stock.begins, fun n n_lt i q => ?_⟩
  rcases Nat.lt_succ_iff_lt_or_eq.mp n_lt with earlier | rfl
  · exact stock.leaves n earlier i q
  · refine ⟨(record.hear n, record.Z n), by simpa using d_nonneg, rfl, fun half => ?_⟩
    refine le_of_le_of_eq ?_ (amounts i q).symm
    have := some i q
    change 0 ≤ record.Z n (i, .species q) +
      Δt * expressedOf ((record.hear n, record.Z n) : Sensed start) i q
    linarith

section Runs

variable (sound : model.isSound) (covered : model.isCovered) (crowd : ¬ model.isLone)
include sound covered crowd

/-- **The stretches of the method are those of a run** from every near moment, for as long as is
asked, if the grid is fit, and the steps and the tolerances are small beside the errors. -/
theorem Leg.eventually_isSound (inRange : ∃ reach, InRange limits reach start)
    (draws : Draws model.names.Chance) {T : ℝ} (T_pos : 0 < T) {lag : ℕ} {H G F α D₁ least : ℝ}
    (H_pos : 0 < H) (α_pos : 0 < α) (least_pos : 0 < least) (least_le : least ≤ 1)
    (inside : ∀ s, least ≤ model.inside s) (α_le : ∀ k, α ≤ model.coupled.D k * least)
    (D₁_ge : ∀ k, model.coupled.D k ≤ D₁) (F_le : F ≤ G) : ∃ R₀, ∀ R ≥ R₀,
      ∀ᶠ now in Moment.near limits start, IsFit limits now.g now.o now.behind H now.d →
        0 < now.Δt → now.Δt ≤ now.d ^ 2 → ∀ δ ≥ 0, δ ≤ now.d ^ 2 →
          (∀ k i, 0 ≤ now.c k i) → (∀ k, ∀ j ∈ model.device.reservoirs.held, 0 ≤ now.b k j) →
          (∀ k, (∀ i, now.c k i ≤ G) ∧ ∀ j ∈ model.device.reservoirs.held, now.b k j ≤ G) →
          ∀ leg : Leg model, leg.first = now → leg.IsMade draws rule lag F δ → leg.time ≤ T →
            (∀ k i, 0 ≤ leg.last.c k i) ∧
            (∀ k, ∀ j ∈ model.device.reservoirs.held, 0 ≤ leg.last.b k j) ∧
            ∀ G' ≥ F, (∀ k, (∀ i, now.c k i ≤ G') ∧
              ∀ j ∈ model.device.reservoirs.held, now.b k j ≤ G') →
                leg.IsSound limits lag H G' R α D₁ := by
  obtain ⟨reach, inRange⟩ := inRange
  have wider := inRange.mono (by linarith : reach ≤ reach + 1)
  have faces := faces_of_isSound sound crowd
  have bounded := (isFit_device (opensApart_of_isSound sound) faces).isBounded
  obtain ⟨R₀, B₀, keeps⟩ := exists_keeps_stock sound covered inRange T_pos
    (isSolution_solutionOf sound covered inRange T_pos.le) (lag := lag) (H := H) (G := G) (α := α)
      (D₁ := D₁) H_pos α_pos wider
  let B : ℝ := max B₀ 1
  have B₀_le : B₀ ≤ B := le_max_left _ _
  have B_pos : 0 < B := lt_max_of_lt_right one_pos
  obtain ⟨Y, Y_nonneg, sized⟩ := Alike.exists_isSized sound bounded wider B
  obtain ⟨S, stated⟩ := exists_stated_le model
  have μ_pos := viscosity_pos model
  let most : ℝ := (1 + B) * (1 + Fintype.card (Spot start) *
    (Y * (Y + 1) / (model.environment.viscosity : ℚ)))
  let A : ℝ := max most (max S 0)
  obtain ⟨L, L_ge, δ₀, δ₀_pos, passes⟩ := exists_tested_le sound covered faces H_pos
    (B := A) ((le_max_right _ _).trans (le_max_right _ _))
  let V : ℝ := MeasureTheory.volume.real model.device.Ω +
    ∑ j ∈ model.device.reservoirs.held, (model.device.reservoirs.size j : ℝ)
  have V_nonneg : 0 ≤ V := by positivity
  let W : ℝ := Fintype.card start.alive * Y * (Y + 1)
  have W_nonneg : 0 ≤ W := by positivity
  refine ⟨R₀, fun R R_ge => ?_⟩
  obtain ⟨e, e_pos, advances⟩ := exists_isAdvanced sound wider (max B R)
  let small : ℝ := min (min e 1) (min δ₀ (1 / (L + V + W + 1)))
  have small_pos : 0 < small := by positivity
  filter_upwards [keeps (advances.and sized) 1 one_pos, Moment.eventually_inRange,
    Moment.eventually_sameRadii, Moment.eventually_d_lt small_pos]
      with now near within radii ⟨d_pos, d_lt⟩
  obtain ⟨alike, same, ⟨advances, sized⟩, -, -, near⟩ := near
  rcases now with ⟨g, o, behind, d, Δt, state, c, b⟩
  dsimp only at same within d_pos d_lt radii near ⊢
  subst same
  have sized := sized fun i => radii i i.2 i.2
  intro fit Δt_pos Δt_le δ δ_nonneg δ_le c_nonneg b_nonneg conc leg first_eq made lasts
  rcases leg with ⟨first, record, cell⟩
  dsimp only at first_eq
  subst first_eq
  obtain ⟨made, c_eq, b_eq, cell_eq, holds, quiet⟩ := made
  dsimp only at made c_eq b_eq cell_eq holds quiet record
  change record.N * Δt ≤ T at lasts
  let now : Moment model := ⟨g, o, behind, d, Δt, alike.state, c, b⟩
  have ⟨d_lt₁, d_lt₂⟩ := lt_min_iff.mp d_lt
  have ⟨d_lt_e, d_lt_one⟩ := lt_min_iff.mp d_lt₁
  have ⟨d_lt_δ₀, d_lt₃⟩ := lt_min_iff.mp d_lt₂
  have square : d ^ 2 ≤ d := by nlinarith
  have Δt_le_d : Δt ≤ d := Δt_le.trans square
  have δ_le_d : δ ≤ d := δ_le.trans square
  have shares {x : ℝ} (x_le : x ≤ L + V + W + 1) : x * d ≤ 1 := by
    have := (lt_div_iff₀ (by positivity : 0 < L + V + W + 1)).mp d_lt₃
    nlinarith
  have strict {x : ℝ} (x_nonneg : 0 ≤ x) (x_le : x ≤ L + V + W + 1) : x * δ ≤ d := by
    have := mul_le_mul_of_nonneg_left δ_le x_nonneg
    have := mul_le_mul_of_nonneg_right (shares x_le) d_pos.le
    nlinarith
  have own := alike.inRange
  have h_pos := fit.h_pos
  have weighs := fit.weighs _ within
  have tiles : ∀ t, g.fluid t → g.tile o t ⊆ model.device.Ω := by
    obtain ⟨_, laid, _⟩ := made.solves 0 (Nat.zero_le _)
    exact laid.inside
  have volume : (∏ a, g.h a) * Fintype.card g.FluidSite +
      ∑ j ∈ model.device.reservoirs.held, (model.device.reservoirs.size j : ℝ) ≤ V := by
    have := FluidGrid.card_mul_le (device := model.device) h_pos bounded tiles
    rw [mul_comm]
    exact add_le_add_left this _
  have shorter {m : ℕ} (m_le : m ≤ record.N) : m * Δt ≤ T :=
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr m_le) Δt_pos.le).trans lasts
  have begins {m : ℕ} : now.Begins { record with N := m } := fun k => by
    change g.amount model.device (fun i => record.c 0 k i - c k i) (fun j => record.b 0 k j - b k j)
      ≤ d
    rw [c_eq, b_eq]
    simpa [FluidGrid.amount] using d_pos.le
  -- what a run up to a step says of it
  have facts {m : ℕ} (run : IsRun { record with N := m } o behind lag H G R α D₁ d Δt)
      (m_le : m ≤ record.N) := near R R_ge { record with N := m }
        ⟨fun lone => absurd lone crowd, fun _ => run⟩ begins (shorter m_le)
  have conc_start (G' : ℝ) (le : ∀ k, (∀ i, c k i ≤ G') ∧
      ∀ j ∈ model.device.reservoirs.held, b k j ≤ G') (k) : (∀ i, record.c 0 k i ≤ G') ∧
        ∀ j ∈ model.device.reservoirs.held, record.b 0 k j ≤ G' := by
    rw [c_eq, b_eq]
    exact le k
  have c_start (k i) : 0 ≤ record.c 0 k i := by
    rw [c_eq]
    exact c_nonneg k i
  have isRun (G' : ℝ) {m : ℕ} (m_le : m ≤ record.N) :=
    made.isRun (G := G') (H := H) (R := R) (α := α) (D₁ := D₁) sound within fit
      least_pos least_le inside α_le D₁_ge Δt_pos Δt_le_d δ_nonneg
      (δ_le_d.trans d_lt_one.le) (strict V_nonneg (by linarith)) volume (n := m)
  -- step by step
  have all (m : ℕ) (m_le : m ≤ record.N) :
      (∀ G' ≥ F, (∀ k, (∀ i, c k i ≤ G') ∧ ∀ j ∈ model.device.reservoirs.held, b k j ≤ G') →
          IsRun { record with N := m } o behind lag H G' R α D₁ d Δt) ∧
        (∀ n ≤ m, (∀ k i, 0 ≤ record.c n k i) ∧
          ∀ k, ∀ j ∈ model.device.reservoirs.held, 0 ≤ record.b n k j) ∧
        IsInOrder (start := alike.state) (record.Z m) ∧
          { record with N := m }.KeepsStock d Δt := by
    induction m with
    | zero =>
      refine ⟨fun G' F_le' le => isRun G' m_le F_le' (conc_start G' le) c_start m_le (by omega)
        (by omega) (by omega), fun n n_le => ?_, ?_, ?_, by simp⟩
      · obtain rfl : n = 0 := by omega
        rw [c_eq, b_eq]
        exact ⟨c_nonneg, b_nonneg⟩
      · rw [made.begins]
        exact own.isInOrder
      · intro i q
        change 0 ≤ record.Z 0 (i, .species q)
        rw [made.begins]
        exact mul_nonneg (own.species_nonneg i q) (Rod.B_pos _).le
    | succ m before =>
      obtain ⟨runs, nonneg, order, stock⟩ := before (by omega)
      have run := runs G F_le conc
      have m_lt : m < record.N := m_le
      have size (n : ℕ) (n_le : n ≤ m) : record.Fits B n :=
        ((facts run m_lt.le).2.1.1 n n_le).1.mono B₀_le
      have fed_le (n : ℕ) (n_le : n ≤ m) (j : Spot start) : ‖record.fed n j‖ ≤ B :=
        (((facts (run.take n_le) (n_le.trans m_lt.le)).2.1.2 crowd).1.given.fed j).trans B₀_le
      have sensed : ‖((record.hear m, record.Z m) : Sensed alike.state)‖ ≤ B :=
        max_le (size m le_rfl).2 (size m le_rfl).1
      -- no joint is past its strength where the step begins
      have held (i : alike.state.alive) : model.contacts.past
          (fun j => (alike.state.cell j).mark.who) (placeOf (start := alike.state) (record.Z m)) i
            ≤ d := by
        have less : excessAt (start := alike.state) draws (record.hear m, record.Z m) i
            (.inl .joint) < 0 := by
          rcases m.eq_zero_or_pos with rfl | m_pos
          exacts [holds m_lt i, quiet m m_pos m_lt i _]
        exact (less.trans d_pos).le
      have advanced (reads_le : ‖record.reads m‖ ≤ max B R) :=
        advances (record.hear m, record.Z m) (record.reads m) (record.Z (m + 1)) δ d Δt
          (sensed.trans (le_max_left _ _)) reads_le Δt_pos (Δt_le.trans (by nlinarith)) d_lt_e.le
            δ_nonneg δ_le_d order (fun _ => held) (made.moves m m_lt)
      have runs' (G' : ℝ) (F_le' : F ≤ G') (le : ∀ k, (∀ i, c k i ≤ G') ∧
          ∀ j ∈ model.device.reservoirs.held, b k j ≤ G') :
            IsRun { record with N := m + 1 } o behind lag H G' R α D₁ d Δt := by
        refine isRun G' m_le F_le' (conc_start G' le) c_start m_le (fun n n_lt P laid tested => ?_)
          (fun n n_lt => ?_) fun n n_lt => (nonneg n (by omega)).2
        · have kept (t : g.shape.Sites) := (kept_le made sized weighs h_pos Y_nonneg d_lt_one.le
              B_pos.le (n := n) (by omega) (fun r r_le => (size r (by omega)).1)
              (fun r r_le => fed_le r (by omega)) t).imp
                (fun mem : _ ∈ Icc 0 most => (⟨mem.1, mem.2.trans (le_max_left _ _)⟩ : _ ∈ Icc 0 A))
                  fun le a => (le a).trans (le_max_left most (max S 0))
          have S_le : S ≤ A := (le_max_left _ _).trans (le_max_right _ _)
          obtain ⟨balances, driven, leaks⟩ := passes δ_nonneg (δ_le_d.trans d_lt_δ₀.le)
            (fit.h_le.trans d_lt_δ₀.le) h_pos laid fit.sheltered (fun t _ => (kept t).1)
              (fun a t _ => (kept t).2 a) (fun i => (stated _ i).1.trans S_le)
                (fun i => (stated _ i).2.trans S_le) tested
          have le : L * δ ≤ d := strict (by linarith) (by linarith)
          exact ⟨balances.mono le, driven.mono le, leaks.trans le⟩
        · rcases Nat.lt_succ_iff_lt_or_eq.mp n_lt with earlier | rfl
          · exact run.moves n earlier
          · exact fun _ reads_le => (advanced (reads_le.trans (le_max_right _ _))).1
      have run' := runs' G F_le conc
      have reads_le := ((facts run' m_le).2.1.2 crowd).2 m m.lt_succ_self
      obtain ⟨-, order', amounts⟩ := advanced (reads_le.trans (B₀_le.trans (le_max_left _ _)))
      have some := (facts run m_lt.le).2.2 stock
      have c_nonneg' : ∀ k i, 0 ≤ record.c (m + 1) k i :=
        run'.toIsRunBy.c_nonneg sized Y_nonneg d_lt_one.le (by
          rw [mul_comm]
          exact shares (x := W) (by linarith)) le_rfl fun n n_lt => size n (by omega)
      refine ⟨runs', fun n n_le => ?_, order', keepsStock_succ d_pos.le stock some amounts⟩
      rcases n_le.eq_or_lt with rfl | earlier
      · exact ⟨c_nonneg', fun k j j_mem => run'.b_nonneg_of_tankResidual m.lt_succ_self j_mem
          (run'.carries m m.lt_succ_self k).laid.D_nonneg (c_nonneg' k)
            ((nonneg m le_rfl).2 k j j_mem) (made.tanks m m_lt k j j_mem)⟩
      · exact nonneg n (by omega)
  obtain ⟨runs, nonneg, order, stock⟩ := all record.N le_rfl
  refine ⟨(nonneg _ le_rfl).1, (nonneg _ le_rfl).2, fun G' F_le' le => ?_⟩
  subst cell_eq
  exact {
    run := ⟨fun lone => absurd lone crowd, fun _ => runs G' F_le' le⟩
    begins := begins (m := record.N)
    ends := by
      change ‖numbersOf (cellWith (start := alike.state) (record.Z record.N)) -
        record.Z record.N‖ ≤ d
      rw [numbersOf_cellWith order, sub_self, norm_zero]
      exact d_pos.le
    r_eq := fun _ => rfl
    mark_eq := fun _ => rfl
    chances_eq := fun _ => rfl
    pressed := fun i => isPressed_cellOf _ i
    unpressed := fun still i => by
      change compressionOf (start := alike.state) (record.Z record.N) i = 0
      simp [compressionOf, still]
    waited_nonneg := fun i => order.waited_nonneg i
    stock := stock
    stocked := fun i s some => div_nonneg some (Rod.B_pos _).le }

/-! ### It finds its stretches -/

omit sound covered crowd in
/-- **The method has what it needs to go on** from the moment `now`: a mesh that follows the depth
of the device up to a tolerance that is positive, and a step that is short beside the mesh for cells
that drag and push by at most `A`. -/
structure Moment.GoesOn (now : Moment model) (H A δ : ℝ) : Prop where
  /-- the grid is a mesh -/
  mesh : IsMesh model now.g now.o now.behind H
  /-- which follows the depth -/
  followed : model.grip.IsFollowed now.g now.o δ
  /-- the solves may leave something -/
  δ_pos : 0 < δ
  /-- the step is short -/
  short : IsBriefOn model now.g now.o now.behind A δ now.Δt

/-- **The method finds a stretch** from every near moment. It makes the steps that are asked for, or
stops where an event is due. -/
theorem Leg.exists_isMade (inRange : ∃ reach, InRange limits reach start)
    (draws : Draws model.names.Chance) {T : ℝ} (T_pos : 0 < T) {lag : ℕ} (lag_pos : 0 < lag)
    {H G F α D₁ least : ℝ} (F_nonneg : 0 ≤ F)
    (H_pos : 0 < H) (α_pos : 0 < α) (least_pos : 0 < least) (least_le : least ≤ 1)
    (inside : ∀ s, least ≤ model.inside s) (α_le : ∀ k, α ≤ model.coupled.D k * least)
    (D₁_ge : ∀ k, model.coupled.D k ≤ D₁) (F_le : F ≤ G) : ∃ A,
      ∀ᶠ now in Moment.near limits start, IsFit limits now.g now.o now.behind H now.d →
        0 < now.Δt → now.Δt ≤ now.d ^ 2 → ∀ δ, δ ≤ now.d ^ 2 → now.GoesOn H A δ →
          (∀ k i, 0 ≤ now.c k i) → (∀ k, ∀ j ∈ model.device.reservoirs.held, 0 ≤ now.b k j) →
          (∀ k, (∀ i, now.c k i ≤ G) ∧ ∀ j ∈ model.device.reservoirs.held, now.b k j ≤ G) →
          ∀ K : ℕ, K * now.Δt ≤ T → ∃ leg : Leg model, leg.first = now ∧
            leg.IsMade draws rule lag F δ ∧ (leg.record.N = K ∨ leg.record.N < K ∧
              ∃ i cause, 0 ≤ leg.excess draws leg.record.N i cause) := by
  obtain ⟨R₀, sounds⟩ := Leg.eventually_isSound sound covered crowd inRange draws T_pos
    (lag := lag) H_pos α_pos least_pos least_le inside α_le D₁_ge F_le
  obtain ⟨_, close⟩ := id inRange
  obtain ⟨R₁, A, near⟩ := Leg.exists_near sound covered close T_pos draws (lag := lag) (G := G)
    (D₁ := D₁) H_pos α_pos
  refine ⟨A, ?_⟩
  filter_upwards [sounds (max R₀ R₁) (le_max_left _ _), (near (max R₀ R₁) (le_max_right _ _)).1,
    Moment.eventually_inRange]
    with now sounds leaves within fit Δt_pos Δt_le δ δ_le goes c_nonneg b_nonneg most K lasts
  classical
  rcases now with ⟨g, o, behind, d, Δt, state, c, b⟩
  dsimp only at sounds leaves within fit Δt_pos Δt_le δ_le goes c_nonneg b_nonneg most lasts
  obtain ⟨mesh, followed, δ_pos, short⟩ := goes
  dsimp only at mesh followed short
  let now : Moment model := ⟨g, o, behind, d, Δt, state, c, b⟩
  obtain ⟨P₀, held₀, laid₀⟩ := mesh.laid
  -- a move from every state, one that solves if there is any
  let still : TransportGrid g.FluidSite :=
    ⟨0, 0, 0, fun _ _ => rfl, fun _ _ => le_rfl, fun _ _ => by simp, fun _ => le_rfl⟩
  let move (n : ℕ) (y : GridState state g) : GridMove state g :=
    if some : ∃ e : GridMove state g, e.Solves y o behind rule δ Δt n then some.choose
    else ⟨held₀, 0, 0, 0, fun _ => still, 0⟩
  have move_solves {n : ℕ} {y : GridState state g}
      (some : ∃ e : GridMove state g, e.Solves y o behind rule δ Δt n) :
      (move n y).Solves y o behind rule δ Δt n := by
    simp only [move, dite_eq_left some]
    exact some.choose_spec
  have move_laid (n : ℕ) (y : GridState state g) : ∃ P, g.IsLaidOver o model.device
      model.environment.device.portAxes P (move n y).held := by
    by_cases some : ∃ e : GridMove state g, e.Solves y o behind rule δ Δt n
    · obtain ⟨P, laid, -⟩ := (move_solves some).flow
      exact ⟨P, laid⟩
    · simp only [move, dite_eq_right some]
      exact ⟨P₀, laid₀⟩
  let x (n : ℕ) : GridState state g := Nat.rec ⟨numbersOf state.cell, c, b, 0⟩
    (fun n y => (move n y).next y o behind Δt) n
  let e (n : ℕ) : GridMove state g := move n (x n)
  let legTo (N : ℕ) : Leg model := ⟨now, recordOf o behind rule Δt x e N, cellWith (x N).Z⟩
  have made {N : ℕ} (solves : ∀ n < N, (e n).Solves (x n) o behind rule δ Δt n)
      (holds : 0 < N → ∀ i, (legTo 0).excess draws 0 i (.inl .joint) < 0)
      (quiet : ∀ n > 0, n < N → ∀ i cause, (legTo 0).excess draws n i cause < 0) :
      (legTo N).IsMade draws rule lag F δ :=
    { made := isMade_recordOf lag_pos rfl (fun _ => by simpa [x] using F_nonneg) (fun _ => rfl)
        (move_laid N (x N)) solves
      c_eq := rfl
      b_eq := rfl
      cell_eq := rfl
      holds := holds
      quiet := quiet }
  by_cases holds : ∀ i, (legTo 0).excess draws 0 i (.inl .joint) < 0
  · let ends (m : ℕ) : Prop := m = K ∨
      (0 < m ∧ m < K ∧ ∃ i cause, 0 ≤ (legTo 0).excess draws m i cause)
    have some : ∃ m, ends m := ⟨K, .inl rfl⟩
    have to_K : Nat.find some ≤ K := Nat.find_min' some (.inl rfl)
    have quiet (n : ℕ) (n_pos : n > 0) (n_lt : n < Nat.find some) (i cause) :
        (legTo 0).excess draws n i cause < 0 := by
      by_contra! past
      exact Nat.find_min some n_lt (.inr ⟨n_pos, n_lt.trans_le to_K, i, cause, past⟩)
    -- each solve finds an answer, since the steps before are those of a run
    have solves (N : ℕ) (N_le : N ≤ Nat.find some) :
        ∀ n < N, (e n).Solves (x n) o behind rule δ Δt n := by
      induction N with
      | zero => omega
      | succ N before =>
        have before := before (by omega)
        intro n n_lt
        rcases Nat.lt_succ_iff_lt_or_eq.mp n_lt with earlier | rfl
        · exact before n earlier
        have short_time : (legTo n).time ≤ T := by
          have : (n : ℝ) ≤ K := by exact_mod_cast (by omega : n ≤ K)
          exact (mul_le_mul_of_nonneg_right this Δt_pos.le).trans lasts
        have made := made before (fun _ => holds) fun m m_pos m_lt => quiet m m_pos (by omega)
        obtain ⟨-, -, sound'⟩ := sounds fit Δt_pos Δt_le δ δ_pos.le δ_le c_nonneg b_nonneg most
          (legTo n) rfl made short_time
        have leaves := (leaves (legTo n) rfl (sound' G F_le most) short_time).2 crowd
        have kept := leaves.resists (fun j => siteWeightAt g o j (x n).Z)
          (fun j => (fit.weighs _ within).spots j _)
            fun j t => siteWeightAt_nonneg mesh.h_pos o j _ t
        exact move_solves (exists_solves sound covered crowd ⟨limits, within⟩ mesh δ_pos followed
          Δt_pos short (x n) kept n rule)
    refine ⟨legTo (Nat.find some), rfl, made (solves _ le_rfl) (fun _ => holds) quiet, ?_⟩
    exact (Nat.find_spec some).imp_right fun found => found.2
  · push Not at holds
    obtain ⟨i, past⟩ := holds
    refine ⟨legTo 0, rfl, made (by omega) (by omega) (by omega), ?_⟩
    rcases K.eq_zero_or_pos with rfl | K_pos
    exacts [.inl rfl, .inr ⟨K_pos, i, _, past⟩]

/-! ### Its events are those of a run -/

omit sound covered crowd in
/-- A cell whose numbers have it due to divide has the room. -/
theorem room_of_excessAt {draws : Draws model.names.Chance} {s : Sensed start} {i : start.alive}
    {kind : model.Condition} (divides : kind.Divides) (due : 0 ≤ excessAt draws s i (.inl kind)) :
    2 * (start.cell i).rest.r ≤ (cellOf s.2 i).pressed.l := by
  change 0 ≤ marginAt s i kind at due
  cases kind with
  | divisionLength =>
    unfold marginAt at due
    cases length : (strainAt i).divisionLength with
    | none =>
      rw [length] at due
      norm_num at due
    | some _ =>
      rw [length] at due
      exact sub_nonneg.mp (le_min_iff.mp due).2
  | divisionCondition => exact sub_nonneg.mp (le_min_iff.mp due).2
  | death | change | joint | detach => exact divides.elim

/-- **What the method is to a run**: from the moment `now` it ends after the steps that lead to the
time `T`, if it has what it needs to go on, and wherever it can end, a run does. The moment is one
of the method with no more than `G` of any signal, its grid is fit, and its steps and tolerances are
small beside its errors. -/
private def MakesRuns (limits : model.Limits) (draws : Draws model.names.Chance)
    (rule : FaceRule) (lag : ℕ)
    (H R α D₁ F T A G : ℝ) (now : Moment model) : Prop :=
  IsFit limits now.g now.o now.behind H now.d → 0 < now.Δt → now.Δt ≤ now.d ^ 2 →
    ∀ δ ≥ 0, δ ≤ now.d ^ 2 → (∀ k i, 0 ≤ now.c k i) →
      (∀ k, ∀ j ∈ model.device.reservoirs.held, 0 ≤ now.b k j) →
      (∀ k, (∀ i, now.c k i ≤ G) ∧ ∀ j ∈ model.device.reservoirs.held, now.b k j ≤ G) →
        ∀ K : ℕ, |now.state.t + K * now.Δt - T| ≤ now.d →
          (now.GoesOn H A δ → ∃ stop, ComputesOn draws rule lag F δ K now stop) ∧
            ∀ stop, ComputesOn draws rule lag F δ K now stop → ∃ legs, ∀ G' ≥ F,
              (∀ k, (∀ i, now.c k i ≤ G') ∧
                ∀ j ∈ model.device.reservoirs.held, now.b k j ≤ G') →
                  Runs limits draws lag H R α D₁ T G' now legs stop

omit sound covered crowd in
/-- It needs no less for cells that drag and push more. -/
private theorem MakesRuns.mono {draws : Draws model.names.Chance} {lag : ℕ}
    {H R α D₁ F T A A' G : ℝ} {now : Moment model}
    (makes : MakesRuns limits draws rule lag H R α D₁ F T A G now) (le : A ≤ A') :
    MakesRuns limits draws rule lag H R α D₁ F T A' G now := by
  intro fit Δt_pos Δt_le δ δ_nonneg δ_le c_nonneg b_nonneg most K ends
  obtain ⟨some, runs⟩ := makes fit Δt_pos Δt_le δ δ_nonneg δ_le c_nonneg b_nonneg most K ends
  exact ⟨fun goes => some { goes with short := IsBriefOn.mono goes.short le }, runs⟩

/-- **The method makes runs** from every near moment, if the history is clean. -/
private theorem eventually_makesRuns {draws : Draws model.names.Chance} {T : ℝ} {n : ℕ}
    {stop : model.State} {lag : ℕ} (lag_pos : 0 < lag) {H F α D₁ least : ℝ} (F_nonneg : 0 ≤ F)
    (H_pos : 0 < H) (α_pos : 0 < α)
    (least_pos : 0 < least) (least_le : least ≤ 1) (inside : ∀ s, least ≤ model.inside s)
    (α_le : ∀ k, α ≤ model.coupled.D k * least) (D₁_ge : ∀ k, model.coupled.D k ≤ D₁)
    (inRange : ∃ reach, InRange limits reach start) (path : Path draws T True start n stop) :
    ∀ G ≥ F, ∃ A, ∀ᶠ R in atTop, ∀ᶠ now in Moment.near limits start,
      MakesRuns limits draws rule lag H R α D₁ F T A G now := by
  induction n generalizing start with
  | zero =>
    intro G F_le
    cases path with
    | rest later quiet =>
    obtain ⟨R₀, _, near⟩ := Leg.exists_rest_near sound covered H_pos α_pos inRange later quiet
      (lag := lag) (G := G) (D₁ := D₁)
    obtain ⟨R₁, sounds⟩ := Leg.eventually_isSound sound covered crowd inRange draws
      (T := T - start.t + 2) (by linarith) (lag := lag) H_pos α_pos least_pos least_le inside α_le
        D₁_ge F_le
    obtain ⟨A, finds⟩ := Leg.exists_isMade sound covered crowd inRange draws (T := T - start.t + 2)
      (by linarith) lag_pos F_nonneg H_pos α_pos least_pos least_le inside α_le D₁_ge F_le
    refine ⟨A, ?_⟩
    filter_upwards [eventually_ge_atTop (max R₀ R₁)] with R R_ge
    have close := inRange
    obtain ⟨_, close⟩ := close
    filter_upwards [near R ((le_max_left _ _).trans R_ge) univ univ_mem,
      sounds R ((le_max_right _ _).trans R_ge), Moment.eventually_d_lt one_pos,
      Moment.eventually_clock close one_pos, finds]
      with now near sounds ⟨d_pos, d_lt⟩ clock finds fit Δt_pos Δt_le δ δ_nonneg δ_le
        c_nonneg b_nonneg most K ends
    have lasts {m : ℕ} (m_le : m ≤ K) : m * now.Δt ≤ T - start.t + 2 ∧
        now.state.t + m * now.Δt ≤ T + now.d := by
      have := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ).mpr m_le) Δt_pos.le
      constructor <;> linarith [(abs_le.mp ends).2, (abs_lt.mp clock).1]
    have none {leg : Leg model} (first_eq : leg.first = now) (made : leg.IsMade draws rule lag F δ)
        (lt : leg.record.N < K) (i cause) : ¬ 0 ≤ leg.excess draws leg.record.N i cause := by
      subst first_eq
      obtain ⟨-, -, sounds⟩ := sounds fit Δt_pos Δt_le δ δ_nonneg δ_le c_nonneg b_nonneg most leg
        rfl made (lasts lt.le).1
      have := (near leg rfl (sounds G F_le most) (lasts lt.le).2).1 i cause
      linarith
    refine ⟨fun goes => ?_, fun stop' computes => ?_⟩
    · obtain ⟨leg, first_eq, made, rfl | ⟨lt, i, cause, due⟩⟩ := finds fit Δt_pos Δt_le δ δ_le goes
        c_nonneg b_nonneg most K (lasts le_rfl).1
      · subst first_eq
        exact ⟨_, .rest made⟩
      · exact absurd due (none first_eq made lt i cause)
    cases computes with
    | @rest leg made =>
      obtain ⟨-, -, sounds⟩ := sounds fit Δt_pos Δt_le δ δ_nonneg δ_le c_nonneg b_nonneg most leg
        rfl made (lasts le_rfl).1
      exact ⟨[leg], fun G' F_le' most' =>
        .rest (sounds G' F_le' most') (made.isQuiet d_pos.le Δt_pos) ends⟩
    | @event _ leg _ made lt i cause due others => exact absurd due (none rfl made lt i cause)
  | succ n step =>
    intro G F_le
    cases path with
    | @event _ _ t name _ t_nonneg quiet due _ passes after' =>
    obtain ⟨passes, before⟩ := passes trivial
    have here : Passes draws (advance start t) := (passes _ .none).1
    have within : ∃ reach, InRange limits reach (advance start t) := by
      obtain ⟨_, inRange⟩ := inRange
      exact inRange.advance sound covered t_nonneg
    have whole := Path.now sound covered within due ⟨passes, before⟩ after'
    obtain ⟨R₀, Y, first⟩ := Leg.exists_first_near sound covered H_pos α_pos inRange t_nonneg quiet
      due here before (lag := lag) (G := G) (D₁ := D₁)
    obtain ⟨R₁, sounds⟩ := Leg.eventually_isSound sound covered crowd inRange draws
      (T := T - start.t + 2) (by linarith) (lag := lag) H_pos α_pos least_pos least_le inside α_le
        D₁_ge F_le
    obtain ⟨A₀, finds⟩ := Leg.exists_isMade sound covered crowd inRange draws
      (T := T - start.t + 2) (by linarith) lag_pos F_nonneg H_pos α_pos least_pos least_le inside
        α_le D₁_ge F_le
    -- the method goes on from near what the event leaves, whichever cell comes first
    have good (i : (advance start t).alive) (cause : model.Condition ⊕ model.names.Chance) :
        ∃ A, ∀ᶠ R in atTop, ∀ᶠ now in Moment.near limits (advance start t),
          0 ≤ excessOf draws (advance start t) i cause → ∀ here : ↑i ∈ now.state.alive,
            (∀ kind : model.Condition, cause = .inl kind → kind.Divides →
              2 * (now.state.cell ⟨i, here⟩).rest.r ≤ (now.state.cell ⟨i, here⟩).pressed.l) →
              MakesRuns limits draws rule lag H R α D₁ F T A (max G Y)
                (now.leaving draws ⟨i, here⟩ cause) := by
      by_cases past : 0 ≤ excessOf draws (advance start t) i cause
      · have due : IsDueTo draws (advance start t) i := ⟨cause, past⟩
        obtain ⟨cause', one, decided, _⟩ := here i due
        obtain rfl := one cause past
        have only (other) (different : other ≠ cause) :
            excessOf draws (advance start t) i other < 0 :=
          not_le.mp fun past => different (one other past)
        obtain ⟨k, same, rest⟩ := whole.of_due sound covered within due
        obtain rfl : n = k := Nat.succ.inj same
        obtain ⟨_, within⟩ := within
        obtain ⟨A, near⟩ := step (within.leave due) rest (max G Y) (F_le.trans (le_max_left _ _))
        rw [leave_eq_leaveFor draws past only] at near
        exact ⟨A, near.mono fun R near =>
          (Moment.eventually_leaving draws within i (decided i rfl) past only near).mono
            fun _ makes _ => makes⟩
      · exact ⟨0, .of_forall fun _ => .of_forall fun _ now => absurd now past⟩
    choose A₁ good using good
    obtain ⟨A₂, A₂_ge⟩ := Finite.exists_le fun t : (advance start t).alive ×
      (model.Condition ⊕ model.names.Chance) => A₁ t.1 t.2
    refine ⟨max A₀ A₂, ?_⟩
    filter_upwards [eventually_ge_atTop (max R₀ R₁), eventually_all.mpr fun i =>
      eventually_all.mpr fun cause => good i cause] with R R_ge good
    have good := eventually_all.mpr fun i => eventually_all.mpr fun cause => good i cause
    have close := inRange
    obtain ⟨_, close⟩ := close
    filter_upwards [first R ((le_max_left _ _).trans R_ge) _ good,
      sounds R ((le_max_right _ _).trans R_ge), Moment.eventually_d_lt one_pos,
      Moment.eventually_clock close one_pos, finds]
      with now first sounds ⟨d_pos, d_lt⟩ clock finds fit Δt_pos Δt_le δ δ_nonneg δ_le
        c_nonneg b_nonneg most K ends
    obtain ⟨alive, first⟩ := first
    have lasts {m : ℕ} (m_le : m ≤ K) : m * now.Δt ≤ T - start.t + 2 ∧
        now.state.t + m * now.Δt ≤ T + now.d := by
      have := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ).mpr m_le) Δt_pos.le
      constructor <;> linarith [(abs_le.mp ends).2, (abs_lt.mp clock).1]
    -- the steps do not get by the event
    have stops {leg : Leg model} (first_eq : leg.first = now)
        (made : leg.IsMade draws rule lag F δ) : leg.record.N ≠ K := by
      subst first_eq
      rintro rfl
      obtain ⟨-, -, sounds⟩ := sounds fit Δt_pos Δt_le δ δ_nonneg δ_le c_nonneg b_nonneg most leg
        rfl made (lasts le_rfl).1
      exact (first leg rfl (sounds G F_le most) (made.isQuiet d_pos.le Δt_pos)).1 ends
    -- and go on after it
    have after {leg : Leg model} (first_eq : leg.first = now) (made : leg.IsMade draws rule lag F δ)
        (lt : leg.record.N < K) {i cause} (due : 0 ≤ leg.excess draws leg.record.N i cause) :
        ((leg.last.leaving draws i cause).GoesOn H (max A₀ A₂) δ → ∃ stop',
          ComputesOn draws rule lag F δ (K - leg.record.N) (leg.last.leaving draws i cause) stop') ∧
        ∀ stop', ComputesOn draws rule lag F δ (K - leg.record.N) (leg.last.leaving draws i cause)
          stop' → ∃ legs, ∀ G' ≥ F, (∀ k, (∀ i, leg.first.c k i ≤ G') ∧
            ∀ j ∈ model.device.reservoirs.held, leg.first.b k j ≤ G') →
              Runs limits draws lag H R α D₁ T G' leg.first legs stop' := by
      subst first_eq
      obtain ⟨c_nonneg', b_nonneg', sounds⟩ := sounds fit Δt_pos Δt_le δ δ_nonneg δ_le c_nonneg
        b_nonneg most leg rfl made (lasts lt.le).1
      have still := made.isQuiet d_pos.le Δt_pos
      have reached : -leg.first.d ≤ leg.excess draws leg.record.N i cause :=
        (neg_nonpos.mpr d_pos.le).trans due
      obtain ⟨near, there, -, leaves⟩ := (first leg rfl (sounds G F_le most) still).2 i cause
        reached
      have room (kind : model.Condition) (same : cause = .inl kind) (divides : kind.Divides) :
          2 * (leg.cell i).rest.r ≤ (leg.cell i).pressed.l := by
        rw [made.cell_eq]
        exact room_of_excessAt divides (by subst same; exact due)
      have remains : (leg.last.leaving draws i cause).state.t +
          (K - leg.record.N : ℕ) * leg.first.Δt = leg.first.state.t + K * leg.first.Δt := by
        have clock : (leg.last.leaving draws i cause).state.t =
            leg.first.state.t + leg.record.N * leg.first.Δt :=
          t_leaveFor draws leg.last.state i cause
        rw [clock, Nat.cast_sub lt.le]
        ring
      have bound (k) : (∀ x, leg.last.c k x ≤ max G Y) ∧
          ∀ j ∈ model.device.reservoirs.held, leg.last.b k j ≤ max G Y :=
        ((leaves crowd).mono (le_max_right G Y)).given.most k
      obtain ⟨some, runs⟩ := (near ⟨i, alive ▸ i.2⟩ cause there i.2 room).mono
        ((A₂_ge (_, _)).trans (le_max_right A₀ A₂)) fit Δt_pos Δt_le δ δ_nonneg δ_le c_nonneg'
          b_nonneg' bound (K - leg.record.N)
          (by
            change |(leg.last.leaving draws i cause).state.t +
              (K - leg.record.N : ℕ) * leg.first.Δt - T| ≤ leg.first.d
            rwa [remains])
      refine ⟨some, fun stop' others => ?_⟩
      obtain ⟨legs, runs⟩ := runs stop' others
      exact ⟨leg :: legs, fun G' F_le' most' => .event (sounds G' F_le' most') still i cause reached
        room (lasts lt.le).2 fun G'' le leaves => runs G'' (F_le'.trans le)
          fun k => (leaves crowd).given.most k⟩
    refine ⟨fun goes => ?_, fun stop' computes => ?_⟩
    · obtain ⟨leg, first_eq, made, whole | ⟨lt, i, cause, due⟩⟩ := finds fit Δt_pos Δt_le δ δ_le
        { goes with short := IsBriefOn.mono goes.short (le_max_left _ _) } c_nonneg b_nonneg most K
          (lasts le_rfl).1
      · exact absurd whole (stops first_eq made)
      · obtain ⟨stop', others⟩ := (after first_eq made lt due).1 (by
          subst first_eq
          exact ⟨goes.mesh, goes.followed, goes.δ_pos, goes.short⟩)
        subst first_eq
        exact ⟨stop', .event made lt i cause due others⟩
    · cases computes with
      | rest made => exact absurd rfl (stops rfl made)
      | event made lt i cause due others => exact (after rfl made lt due).2 stop' others

omit sound covered crowd in
/-- Finitely many positive numbers are at least some positive one. -/
private theorem exists_pos_forall_le {ι : Type*} [Finite ι] {f : ι → ℝ} (pos : ∀ i, 0 < f i) :
    ∃ e > 0, ∀ i, e ≤ f i := by
  cases isEmpty_or_nonempty ι
  · exact ⟨1, one_pos, isEmptyElim⟩
  · obtain ⟨i, le⟩ := Finite.exists_min f
    exact ⟨f i, pos i, le⟩

omit sound covered crowd in
/-- The method asks nothing of how small the errors of a run are. -/
private theorem ComputesOn.with_d {draws : Draws model.names.Chance} {lag K : ℕ} {F δ : ℝ}
    {now stop : Moment model} (computes : ComputesOn draws rule lag F δ K now stop) (d : ℝ) :
    ComputesOn draws rule lag F δ K { now with d := d } { stop with d := d } := by
  induction computes with
  | @rest leg made =>
    exact .rest (leg := ⟨{ leg.first with d := d }, leg.record, leg.cell⟩)
      ⟨made.made, made.c_eq, made.b_eq, made.cell_eq, made.holds, made.quiet⟩
  | @event K leg stop made lt i cause due others after =>
    exact .event (leg := ⟨{ leg.first with d := d }, leg.record, leg.cell⟩)
      ⟨made.made, made.c_eq, made.b_eq, made.cell_eq, made.holds, made.quiet⟩ lt i cause due after

omit sound covered crowd in
/-- **The method on grids approaches the states `outcome`** at the time `T` from `start`. For almost
all draws, wherever the method can end is near the outcome, in the names and the numbers of the
cells and in the amounts of the signals, if the spacings of the mesh, the length of the steps, and
the tolerance of the solves are small, and the method begins with concentrations near the signals.
And it ends somewhere, if the steps are also short beside the mesh and the mesh follows the depth of
the device up to the tolerance, which is positive. The number `G` bounds what the method begins
with, `H` how far apart the walls of a clinging fluid are, and `lag` how many steps the drag of the
cells and the medium around them may stay as they are. -/
def GridStepsApproach (model : Model) (start : model.State) (T : ℝ)
    (outcome : Draws model.names.Chance → model.State) : Prop :=
  ∀ rule : FaceRule, ∀ lag > 0, ∀ H > 0, ∀ G ≥ 0, ∀ᵐ draws ∂Draws.law,
    ∀ U ∈ 𝓝 (outcome draws), ∀ ε > 0, ∃ η > 0,
    ∀ {g : FluidGrid ℝ} {o : ℝ³} {behind : g.FluidSite → Direction → Behind g.FluidSite ℕ},
      IsMesh model g o behind H → ∑ a, g.h a ≤ η → ∃ θ > 0, ∀ Δt > 0, Δt ≤ η → ∀ δ ≥ 0, δ ≤ η →
        ∀ c b, (∀ k i, c k i ∈ Icc 0 G) →
          (∀ k, ∀ j ∈ model.device.reservoirs.held, b k j ∈ Icc 0 G) →
          let now : Moment model := ⟨g, o, behind, 0, Δt, start, c, b⟩
          |now.off start.c| ≤ η →
            (0 < δ → model.grip.IsFollowed g o δ → Δt ≤ θ →
              ∃ stop, ComputesOn draws rule lag G δ ⌈(T - start.t) / Δt⌉₊ now stop) ∧
            ∀ stop, ComputesOn draws rule lag G δ ⌈(T - start.t) / Δt⌉₊ now stop →
              { stop.state with c := (outcome draws).c } ∈ U ∧ |stop.off (outcome draws).c| < ε

/-- **The method on grids converges to the model** wherever almost all histories are clean. -/
theorem gridStepsApproach {T : ℝ} (inRange : ∃ reach, InRange limits reach start)
    {outcome : Draws model.names.Chance → model.State}
    (clean : ∀ᵐ draws ∂Draws.law, ∃ n, Path draws T True start n (outcome draws)) :
    model.GridStepsApproach start T outcome := by
  intro rule lag lag_pos H H_pos G G_nonneg
  have bounded := (isFit_device (opensApart_of_isSound sound)
    (faces_of_isSound sound crowd)).isBounded
  obtain ⟨least, least_pos, least_le, inside⟩ : ∃ least > 0, least ≤ 1 ∧
      ∀ s, least ≤ model.inside s := by
    obtain ⟨e, e_pos, le⟩ := exists_pos_forall_le fun s => (model.inside_mem s).1
    exact ⟨min e 1, by positivity, min_le_right _ _, fun s => (min_le_left _ _).trans (le s)⟩
  obtain ⟨α, α_pos, α_le⟩ := exists_pos_forall_le fun k =>
    mul_pos (model.coupled.D_pos k) least_pos
  have D₁_ge (k) : model.coupled.D k ≤ ∑ k, model.coupled.D k :=
    Finset.single_le_sum (f := model.coupled.D) (fun k _ => (model.coupled.D_pos k).le)
      (Finset.mem_univ k)
  filter_upwards [clean] with draws ⟨n, path⟩
  intro U U_mem ε ε_pos
  obtain ⟨_, ends⟩ := Runs.eventually_near sound covered H_pos α_pos (lag := lag)
    (D₁ := ∑ k, model.coupled.D k) inRange path G
  obtain ⟨A, makes⟩ := eventually_makesRuns sound covered crowd lag_pos G_nonneg H_pos α_pos
    least_pos least_le inside α_le D₁_ge inRange path G le_rfl
  obtain ⟨R, ends, makes⟩ := (ends.and makes).exists
  have near : {now : Moment model | { now.state with c := (outcome draws).c } ∈ U ∧
      |now.off (outcome draws).c| < ε} ∈ Moment.near limits (outcome draws) := by
    have states : Tendsto (fun now : Moment model => { now.state with c := (outcome draws).c })
        (Moment.near limits (outcome draws)) (𝓝[statesInRange limits] (outcome draws)) :=
      tendsto_comap.mono_left (inf_le_right.trans inf_le_left)
    exact inter_mem (states (mem_nhdsWithin_of_mem_nhds U_mem)) (Moment.eventually_off_lt ε_pos)
  obtain ⟨d, d_pos, holds⟩ := Moment.exists_of_near inRange ((ends _ near).and makes)
  obtain ⟨η, η_pos, weighs⟩ := exists_weights_weigh limits bounded d_pos
  obtain ⟨δ₀, δ₀_pos, brief⟩ := exists_isBriefOn sound covered crowd H_pos (le_max_right A 0)
  refine ⟨min (min η δ₀) (min d (d ^ 2)), by positivity, fun {g o behind} mesh h_le => ?_⟩
  have ⟨le₁, le₂⟩ := le_min_iff.mp (le_refl (min (min η δ₀) (min d (d ^ 2))))
  have ⟨to_η, to_δ₀⟩ := le_min_iff.mp le₁
  have ⟨to_d, to_sq⟩ := le_min_iff.mp le₂
  obtain ⟨θ, θ_pos, brief⟩ := brief mesh (h_le.trans to_δ₀)
  refine ⟨θ, θ_pos, ?_⟩
  intro Δt Δt_pos Δt_le δ δ_nonneg δ_le c b c_mem b_mem now off
  obtain ⟨P, held, laid⟩ := mesh.laid
  have rest : MeasureTheory.volume.real (model.device.Ω \ g.filled o) = 0 := by
    have same : (⋃ t ∈ Finset.univ.filter (g.fluid ·), g.tile o t : Set ℝ³) = g.filled o := by
      unfold FluidGrid.filled
      simp [iUnion_subtype]
    rw [MeasureTheory.measureReal_def, (MeasureTheory.ae_le_set.mp
      (same ▸ laid.toFills.iUnion_tile_ae_eq.symm.le)), ENNReal.toReal_zero]
  obtain ⟨ends, makes⟩ := holds (now := { now with d := d }) rfl d_pos le_rfl (off.trans to_d)
  have fit : IsFit limits g o behind H d :=
    { h_pos := mesh.h_pos
      h_le := h_le.trans to_d
      sheltered := mesh.sheltered
      backs := mesh.backs
      rest := rest.trans_le d_pos.le
      weighs := weighs mesh.h_pos laid.inside (h_le.trans to_η) (rest.trans_le η_pos.le) }
  have Δt_le_d := Δt_le.trans to_d
  have rest_nonneg : 0 ≤ (T - start.t) / Δt := div_nonneg (sub_nonneg.mpr path.le) Δt_pos.le
  have low := mul_le_mul_of_nonneg_right (Nat.le_ceil ((T - start.t) / Δt)) Δt_pos.le
  have high := mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one rest_nonneg).le Δt_pos.le
  rw [add_mul, one_mul] at high
  rw [div_mul_cancel₀ _ Δt_pos.ne'] at low high
  have most (k) : (∀ i, c k i ≤ G) ∧ ∀ j ∈ model.device.reservoirs.held, b k j ≤ G :=
    ⟨fun i => (c_mem k i).2, fun j j_mem => (b_mem k j j_mem).2⟩
  obtain ⟨some, runs⟩ := makes fit Δt_pos (Δt_le.trans to_sq) δ δ_nonneg (δ_le.trans to_sq)
    (fun k i => (c_mem k i).1) (fun k j j_mem => (b_mem k j j_mem).1) most
      ⌈(T - start.t) / Δt⌉₊ (abs_le.mpr ⟨by change -d ≤ start.t + _ * Δt - T; linarith,
        by change start.t + _ * Δt - T ≤ d; linarith⟩)
  refine ⟨fun δ_pos followed Δt_short => ?_, fun stop computes => ?_⟩
  · obtain ⟨stop, computes⟩ := some ⟨mesh, followed, δ_pos, IsBriefOn.mono
      (brief Δt Δt_pos Δt_short δ δ_nonneg (δ_le.trans to_δ₀)) (le_max_left _ _)⟩
    exact ⟨_, computes.with_d 0⟩
  · obtain ⟨legs, runs⟩ := runs _ (computes.with_d d)
    exact (ends legs _ (runs G le_rfl most)).2.1

end Runs

/-- The method on grids approaches the histories of a sound document. -/
theorem gridStepsApproach_of_isSound (sound : model.isSound) (covered : model.isCovered)
    (crowd : ¬ model.isLone) (allowed : start ∈ model.starts) {T : ℝ}
    {outcome : Draws model.names.Chance → model.State}
    (clean : model.IsCleanTo start T outcome) : model.GridStepsApproach start T outcome := by
  obtain ⟨limits, inRange⟩ := IsStart.exists_inRange sound allowed
  refine gridStepsApproach sound covered crowd inRange ?_
  filter_upwards [clean] with draws ⟨N, stretch, history, crosses, ends⟩
  exact ⟨N, ends ▸ Path.of_isHistory sound covered inRange history fun _ => crosses⟩

end Model

/-- **The method on grids computes every valid model** that states a signal or a port, wherever
almost all histories are clean. It speaks of grids that fill the device, and a round body leaves
none. -/
theorem everyValidModelIsComputedOnGrids (model : Model) (valid : model.validates)
    (crowd : ¬ model.resolved.isLone) :
    ∀ start ∈ model.resolved.starts, ∀ T outcome, model.resolved.IsCleanTo start T outcome →
      ∃ cap₀, ∀ cap ≥ cap₀, (model.resolved.within cap).GridStepsApproach start T outcome := by
  intro start allowed T outcome clean
  obtain ⟨cap₀, approach⟩ := Model.exists_cap_of_validates
    (Approach := fun model start T outcome =>
      ¬ model.isLone → model.GridStepsApproach start T outcome)
    (fun _ sound covered _ allowed _ _ clean crowd =>
      Model.gridStepsApproach_of_isSound sound covered crowd allowed clean) valid allowed clean
  exact ⟨cap₀, fun cap cap_ge => approach cap cap_ge crowd⟩

end MicroSimulator
