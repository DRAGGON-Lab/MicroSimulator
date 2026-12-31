module

public import MicroSimulator.Convergence.GridMethod /- GridStepsApproach -/
public import MicroSimulator.Coupling.Corners.Stairs /- stairs, isLaidOver -/

/-!
# Every document has fine meshes

The theorem on the method on grids says what it computes on a fine mesh that follows the depth of
the device, `Model.GridStepsApproach`. This module proves that there are such meshes for every
document that passes the check, `Model.exists_isMesh_le`, so the theorem speaks of something. With
the means of the signals over the sites to begin with, the method ends as near as desired to the
state that the model reaches, `everyValidModelIsReachedOnGrids`.

**The mesh.** The fluid of a chamber lies in the box of its lattice, and that of a dish in some box,
since a dish is bounded. All ports are in the sides of the box, `Model.exists_isBoxed`. So the grid
of stairs is laid over the device, `Stairs.isLaidOver`, with as many sites as desired along each
axis. No port lies across the vertical axis, so the grid is sheltered along it. With `n` sites in a
height `L` the walls are `(n + 1) L / n` apart as the grid sees them, at most `2 L`.

**The depth.** The depth over a place is decided by the walls that hang over it. Each hangs over a
convex set. The depth can change only at the boundaries of these sets, and they have no volume,
`Shape.exists_null_depthAt`. In a site that meets none of the boundaries the depth is the same
everywhere. The others lie near the boundaries, so they fill little of a bounded device if the sites
are small, `FluidGrid.exists_follows`.
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open MicroSimulator.Lattice (Direction)

namespace MicroSimulator

/-! ### A field that jumps on a set without volume -/

/-- **A connected set that misses the boundary of another** lies in it or outside of it. -/
theorem iff_of_disjoint_frontier {S A : Set ℝ³} (connected : IsPreconnected S)
    (apart : Disjoint S (frontier A)) {x y : ℝ³} (x_mem : x ∈ S) (y_mem : y ∈ S) :
    x ∈ A ↔ y ∈ A := by
  have either : S ⊆ interior A ∪ (closure A)ᶜ := fun z z_mem => by
    by_cases inside : z ∈ interior A
    · exact .inl inside
    · exact .inr fun near => disjoint_left.mp apart z_mem ⟨near, inside⟩
  have parts : Disjoint (interior A) (closure A)ᶜ :=
    disjoint_compl_right.mono_left interior_subset_closure
  rcases connected.subset_or_subset isOpen_interior isClosed_closure.isOpen_compl parts either
    with inside | outside
  · exact iff_of_true (interior_subset (inside x_mem)) (interior_subset (inside y_mem))
  · exact iff_of_false (fun x_in => outside x_mem (subset_closure x_in))
      fun y_in => outside y_mem (subset_closure y_in)

/-- **Fine grids follow a field that jumps only on a set without volume**, whichever of its values
in a site the site has. -/
theorem FluidGrid.exists_follows {Ω B : Set ℝ³} (bounded : Bornology.IsBounded Ω)
    (closed : IsClosed B) (null : volume B = 0) {f : ℝ³ → ℝ}
    (same : ∀ S, IsPreconnected S → Disjoint S B → ∀ x ∈ S, ∀ y ∈ S, f x = f y) {δ : ℝ}
    (δ_pos : 0 < δ) : ∃ η > 0, ∀ {g : FluidGrid ℝ} {o : ℝ³}, (∀ a, 0 < g.h a) →
      (∀ t, g.fluid t → g.tile o t ⊆ Ω) → ∑ a, g.h a ≤ η → ∀ y : g.shape.Sites → ℝ³,
        (∀ t, y t ∈ g.tile o t) → g.Follows o f (fun t => f (y t)) δ δ := by
  have finite : IsFiniteMeasure (volume.restrict Ω) := ⟨by simpa using bounded.measure_lt_top⟩
  have falls := tendsto_measure_cthickening_of_isClosed (μ := volume.restrict Ω)
    ⟨1, one_pos, measure_ne_top _ _⟩ closed
  rw [nonpos_iff_eq_zero.mp ((Measure.restrict_apply_le Ω B).trans_eq null)] at falls
  obtain ⟨r, less, r_pos⟩ := ((falls.mono_left nhdsWithin_le_nhds).eventually_lt_const
    (ENNReal.ofReal_pos.mpr δ_pos) |>.and self_mem_nhdsWithin).exists (f := 𝓝[>] (0 : ℝ))
  replace r_pos : 0 < r := r_pos
  refine ⟨r, r_pos, fun {g o} h_pos inside h_le y y_mem =>
    ⟨fun t _ => ⟨y t, y_mem t, by simpa using δ_pos.le⟩,
      ENNReal.toReal_le_of_le_ofReal δ_pos.le ?_⟩⟩
  refine (measure_mono (t := Metric.cthickening r B ∩ Ω) ?_).trans
    ((Measure.le_restrict_apply _ _).trans less.le)
  rintro x ⟨t, fluid, x_mem, off⟩
  refine ⟨?_, inside t fluid x_mem⟩
  have meets : ¬Disjoint (g.tile o t) B := fun apart => by
    rw [same _ convex_boxRegion.isPreconnected apart x x_mem _ (y_mem t), sub_self, abs_zero] at off
    exact (δ_pos.trans off).false
  obtain ⟨b, b_mem, b_in⟩ := not_disjoint_iff.mp meets
  exact Metric.mem_cthickening_of_dist_le x b r B b_in
    ((dist_le_of_mem_closure_tile h_pos (subset_closure x_mem) (subset_closure b_mem)).trans h_le)

namespace Document

/-- What a wall hangs over is convex. -/
theorem Wall.convex_covers (wall : Wall) : Convex ℝ {x | wall.covers x} := by
  have strip (i : Fin 3) (a b : ℝ) : Convex ℝ {x : ℝ³ | |x i - a| ≤ b} := by
    have : {x : ℝ³ | |x i - a| ≤ b} =
        (EuclideanSpace.proj i : ℝ³ →L[ℝ] ℝ) ⁻¹' Metric.closedBall a b := by
      ext x
      simp [Real.dist_eq]
    rw [this]
    exact (convex_closedBall a b).linear_preimage (EuclideanSpace.proj i : ℝ³ →L[ℝ] ℝ).toLinearMap
  cases wall with
  | plane | sphere => simpa [covers] using convex_empty
  | box center half holdsCells =>
    cases holdsCells with
    | true => simpa [covers] using convex_empty
    | false => exact (strip 0 _ _).inter (strip 1 _ _)
  | cylinder center radius half holdsCells =>
    cases holdsCells with
    | true => simpa [covers] using convex_empty
    | false =>
      intro x x_mem y y_mem s t s_nonneg t_nonneg sum
      change ‖planar (s • x + t • y - _)‖ ≤ _
      set o : ℝ³ := WithLp.toLp 2 fun i => (center i : ℝ)
      have split : planar (s • x + t • y - o) = s • planar (x - o) + t • planar (y - o) := by
        ext j
        fin_cases j <;> simp [planar] <;> linear_combination (o _) * sum
      rw [split, ← mem_closedBall_zero_iff]
      exact convex_closedBall _ _ (mem_closedBall_zero_iff.mpr x_mem)
        (mem_closedBall_zero_iff.mpr y_mem) s_nonneg t_nonneg sum

/-- **The depth of a device jumps only on a set without volume.** -/
theorem Shape.exists_null_depthAt {names : Vocabulary} (shape : Shape names) :
    ∃ B : Set ℝ³, IsClosed B ∧ volume B = 0 ∧ ∀ S, IsPreconnected S → Disjoint S B →
      ∀ x ∈ S, ∀ y ∈ S, shape.depthAt x = shape.depthAt y := by
  match shape with
  | .chamber walls (some lattice) blocks _ =>
    change ∃ B : Set ℝ³, IsClosed B ∧ volume B = 0 ∧ ∀ S, IsPreconnected S → Disjoint S B →
      ∀ x ∈ S, ∀ y ∈ S, lattice.depthAt (if blocks then walls else []) x =
        lattice.depthAt (if blocks then walls else []) y
    unfold Lattice.depthAt Lattice.under
    generalize (if blocks then walls else []) = walls
    generalize lattice.gap walls = gap
    generalize lattice.depth walls = whole
    induction walls with
    | nil => exact ⟨∅, isClosed_empty, measure_empty, fun _ _ _ _ _ _ _ => rfl⟩
    | cons wall walls each =>
      obtain ⟨B, closed, null, same⟩ := each
      refine ⟨frontier {x | wall.covers x} ∪ B, isClosed_frontier.union closed,
        measure_union_null (wall.convex_covers.addHaar_frontier volume) null,
        fun S connected apart x x_mem y y_mem => ?_⟩
      rw [disjoint_union_right] at apart
      have alike : wall.covers x ↔ wall.covers y :=
        iff_of_disjoint_frontier connected apart.1 x_mem y_mem
      simp only [List.foldr_cons, same S connected apart.2 x x_mem y y_mem]
      by_cases over : wall.covers x
      · rw [ite_eq_left over, ite_eq_left (alike.mp over)]
      · rw [ite_eq_right over, ite_eq_right (alike.not.mp over)]
  | .chamber _ none _ _ | .substrate | .layout .. | .dish .. =>
    exact ⟨∅, isClosed_empty, measure_empty, fun _ _ _ _ _ _ _ => rfl⟩

end Document

namespace Model

open Document FluidGrid

variable {model : Model}

/-! ### The box of a device -/

/-- **The device of a document lies in a box** with its ports in the sides, and none of them across
the vertical axis. -/
theorem exists_isBoxed (opens : model.opensApart) (faces : model.environment.device.facesOneWay) :
    ∃ low high, model.device.IsBoxed low high model.environment.device.portAxes ∧
      ∀ i, (model.device.port i).Nonempty → model.environment.device.portAxes i ≠ 2 := by
  have sides : ∀ port ∈ model.environment.device.ports, port.side.axis ≠ 2 := by
    simp only [opensApart, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at opens
    exact opens.1.1.1.1.2
  suffices ∀ (shape : Document.Shape model.names) (tanks : Reservoirs shape.region.device.port),
      (∀ port ∈ shape.ports, port.side.axis ≠ 2) → shape.facesOneWay →
        ∃ low high, (shape.region.device.withReservoirs tanks).IsBoxed low high shape.portAxes ∧
          ∀ i, ((shape.region.device.withReservoirs tanks).port i).Nonempty →
            shape.portAxes i ≠ 2 from this _ model.tanks sides faces
  intro shape tanks sides faces
  match shape with
  | .chamber walls (some lattice) blocks ports =>
    have listed {i : ℕ} {x : ℝ³} (x_mem : x ∈ ((Document.Shape.chamber walls (some lattice) blocks
        ports).region.device.withReservoirs tanks).port i) :
        ∃ port, ports[i]? = some port ∧ x ∈ lattice.rectangle port := by
      have opened : x ∈ ports[i]?.elim ∅ lattice.rectangle := Wall.port_cutAll_subset _ i x_mem
      cases there : ports[i]? with
      | none => simp [there] at opened
      | some port => exact ⟨port, rfl, by simpa [there] using opened⟩
    have axis_eq {i : ℕ} {port : Port model.names} (there : ports[i]? = some port) :
        (Document.Shape.chamber walls (some lattice) blocks ports).portAxes i = port.side.axis := by
      change portAxis ports i = _
      simp [portAxis, there]
    refine ⟨lattice.low, lattice.high, ⟨lattice.low_lt_high, Wall.cutAll_subset _,
      fun i x x_mem => ?_⟩, fun i ⟨x, x_mem⟩ => ?_⟩
    · obtain ⟨port, there, within⟩ := listed x_mem
      rw [axis_eq there]
      have on := within.2 port.side.axis
      simp only [Lattice.opening, ite_true] at on
      split_ifs at on
      · exact .inr (le_antisymm on.2 on.1)
      · exact .inl (le_antisymm on.2 on.1)
    · obtain ⟨port, there, -⟩ := listed x_mem
      rw [axis_eq there]
      exact sides port (List.mem_of_getElem? there)
  | .dish radius height center =>
    obtain ⟨R, within⟩ := (isBounded_dishRegion (o := WithLp.toLp 2 fun i => (center i : ℝ))
      (W := (radius : ℚ)) (a := ((height : ℚ) : ℝ) / 2)).subset_closedBall 0
    refine ⟨fun _ => -(|R| + 1), fun _ => |R| + 1, ⟨fun _ => by linarith [abs_nonneg R],
      fun x x_mem a => ?_, fun _ _ none => none.elim⟩, fun _ some => (some.ne_empty rfl).elim⟩
    have small := (PiLp.norm_apply_le x a).trans (mem_closedBall_zero_iff.mp (within x_mem))
    rw [Real.norm_eq_abs] at small
    exact abs_lt.mp (by linarith [le_abs_self R])
  | .chamber _ none _ _ | .substrate | .layout .. => simp [Document.Shape.facesOneWay] at faces

/-! ### Its meshes -/

/-- **Every document has meshes as fine as desired** that follow its depth as closely as desired,
with walls at most `H` apart. -/
theorem exists_isMesh_le (sound : model.isSound) (crowd : ¬ model.isLone) :
    ∃ H > 0, ∀ η > 0, ∀ δ > 0, ∃ (g : FluidGrid ℝ) (o : ℝ³)
      (behind : g.FluidSite → Direction → Behind g.FluidSite ℕ),
        IsMesh model g o behind H ∧ ∑ a, g.h a ≤ η ∧ model.grip.IsFollowed g o δ := by
  have opens := opensApart_of_isSound sound
  have faces := faces_of_isSound sound crowd
  have bounded := (isFit_device opens faces).isBounded
  obtain ⟨low, high, boxed, level⟩ := exists_isBoxed opens faces
  refine ⟨2 * (high 2 - low 2), by linarith [boxed.ordered 2], fun η η_pos δ δ_pos => ?_⟩
  obtain ⟨B, closed, null, same⟩ := model.environment.device.exists_null_depthAt
  obtain ⟨η', η'_pos, follows⟩ := FluidGrid.exists_follows bounded closed null
    (f := fun x => 12 / model.environment.device.depthAt x ^ 2)
    (fun S connected apart x x_mem y y_mem => by
      simp only [same S connected apart x x_mem y y_mem]) δ_pos
  obtain ⟨n, many⟩ := exists_nat_gt (max 1 ((∑ a, (high a - low a)) / min η η'))
  have least_pos : 0 < min η η' := lt_min η_pos η'_pos
  have n_gt : 1 < n := by exact_mod_cast (le_max_left _ _).trans_lt many
  have n_pos : 0 < n := by omega
  have n_pos' : (0 : ℝ) < n := Nat.cast_pos.mpr n_pos
  let g := stairs model.device low high n
  have h_pos : ∀ a, 0 < g.h a := Stairs.h_pos boxed n_pos
  have h_le : ∑ a, g.h a ≤ min η η' := by
    change ∑ a, (high a - low a) / n ≤ _
    rw [← Finset.sum_div, div_le_iff₀ n_pos', mul_comm, ← div_le_iff₀ least_pos]
    exact ((le_max_right _ _).trans_lt many).le
  have laid := Stairs.isLaidOver boxed n_pos finite_ports
    (fun i => (model.isCompact_port i).isClosed) (fun _ _ ne => disjoint_ports sound ne) n_gt
  obtain ⟨behind, mesh⟩ := exists_isMesh (H := 2 * (high 2 - low 2)) h_pos laid
    (fun _ => ⟨2, laid.isSheltered level, by
      have whole := Stairs.n_mul_h (device := model.device) (low := low) (high := high) n_pos 2
      have one : g.h 2 ≤ n * g.h 2 := le_mul_of_one_le_left (h_pos 2).le (by exact_mod_cast n_pos)
      rw [Stairs.dim_eq]
      change ((n : ℝ) + 1) * g.h 2 ≤ _
      change (n : ℝ) * g.h 2 = _ at whole
      linarith⟩) Stairs.carries_sideFace
  refine ⟨g, _, behind, mesh, h_le.trans (min_le_left _ _), ?_⟩
  unfold grip
  split_ifs
  · trivial
  · have some (t : g.shape.Sites) : (g.tile (WithLp.toLp 2 low) t).Nonempty :=
      closure_nonempty_iff.mp ⟨_, placeIn_mem_closure_tile h_pos t 0⟩
    choose y y_mem using some
    exact ⟨y, y_mem, follows h_pos laid.inside (h_le.trans (min_le_right _ _)) y y_mem⟩

/-! ### The method on them -/

/-- **The method on grids reaches the states `outcome`** at the time `T` from `start`. For almost
all draws it ends as near to the outcome as desired, on some mesh of the device, with some length of
the steps and some tolerance of the solves. -/
def GridStepsReach (model : Model) (start : model.State) (T : ℝ)
    (outcome : Draws model.names.Chance → model.State) : Prop :=
  ∀ rule : FaceRule, ∀ lag > 0, ∃ H G, ∀ᵐ draws ∂Draws.law,
    ∀ U ∈ 𝓝 (outcome draws), ∀ ε > 0, ∃ (now stop : Moment model) (δ : ℝ),
      IsMesh model now.g now.o now.behind H ∧ now.state = start ∧ 0 < now.Δt ∧ 0 < δ ∧
        ComputesOn draws rule lag G δ ⌈(T - start.t) / now.Δt⌉₊ now stop ∧
          { stop.state with c := (outcome draws).c } ∈ U ∧ |stop.off (outcome draws).c| < ε

/-- **A bounded field has bounded means**, and bounded values at the mouths of the reservoirs. -/
theorem exists_mem_Icc (bounded : Bornology.IsBounded model.device.Ω)
    (c : Lp ℝ 2 model.device.volume) (nonneg : 0 ≤ c)
    (some : c ∈ boundedFields model.device.volume) :
    ∃ G ≥ 0, (∀ {g : FluidGrid ℝ} {o : ℝ³}, (∀ a, 0 < g.h a) →
      (∀ t, g.fluid t → g.tile o t ⊆ model.device.Ω) → ∀ i : g.FluidSite,
        g.siteMean o c i ∈ Icc 0 G) ∧
      ∀ j ∈ model.device.reservoirs.held, c (model.device.reservoirs.mouth j) ∈ Icc 0 G := by
  have finite := model.device.isFiniteMeasure_volume bounded
  obtain ⟨M, le⟩ := some
  have within : ∀ᵐ x ∂model.device.volume, c x ∈ Icc 0 (max M 0) := by
    filter_upwards [le, (Lp.coeFn_nonneg c).mpr nonneg] with x le nonneg
    exact ⟨nonneg, ((le_abs_self _).trans le).trans (le_max_left _ _)⟩
  refine ⟨max M 0, le_max_right _ _, fun {g o} h_pos inside i => ?_,
    fun j j_mem => model.device.reservoirs.of_ae_measure (ae_add_measure_iff.mp within).2 j_mem⟩
  have part : volume.restrict (g.tile o i) ≤ model.device.volume :=
    (Measure.restrict_mono (inside i i.2) le_rfl).trans model.device.restrict_le_volume
  have size : 0 < volume.real (g.tile o i) := by
    rw [volume_tile h_pos]
    exact Finset.prod_pos fun a _ => h_pos a
  exact (convex_Icc 0 (max M 0)).set_average_mem isClosed_Icc (ENNReal.toReal_ne_zero.mp size.ne').1
    (ENNReal.toReal_ne_zero.mp size.ne').2 (ae_mono part within)
      (((Lp.memLp c).integrable one_le_two).mono_measure part)

/-- **The method on grids reaches the histories of a sound document.** -/
theorem gridStepsReach_of_isSound (sound : model.isSound) (covered : model.isCovered)
    (crowd : ¬ model.isLone) {start : model.State} (allowed : start ∈ model.starts) {T : ℝ}
    {outcome : Draws model.names.Chance → model.State}
    (clean : model.IsCleanTo start T outcome) : model.GridStepsReach start T outcome := by
  intro rule lag lag_pos
  obtain ⟨H, H_pos, meshes⟩ := exists_isMesh_le sound crowd
  have bounded := (isFit_device (opensApart_of_isSound sound)
    (faces_of_isSound sound crowd)).isBounded
  choose G G_nonneg means mouths using fun k =>
    exists_mem_Icc bounded (start.c k) (allowed.c_nonneg k) (allowed.c_bounded k)
  have most (k) : G k ≤ ∑ k, G k :=
    Finset.single_le_sum (f := G) (fun k _ => G_nonneg k) (Finset.mem_univ k)
  refine ⟨H, ∑ k, G k, ?_⟩
  filter_upwards [gridStepsApproach_of_isSound sound covered crowd allowed clean rule lag lag_pos H
    H_pos (∑ k, G k) (Finset.sum_nonneg fun k _ => G_nonneg k)] with draws approach U U_mem ε ε_pos
  obtain ⟨η, η_pos, near⟩ := approach U U_mem ε ε_pos
  obtain ⟨g, o, behind, mesh, h_le, followed⟩ := meshes η η_pos η η_pos
  obtain ⟨θ, θ_pos, ends⟩ := near mesh h_le
  obtain ⟨P, held, laid⟩ := mesh.laid
  let now : Moment model := ⟨g, o, behind, 0, min θ η, start,
    fun k i => g.siteMean o (start.c k) i, fun k j => start.c k (model.device.reservoirs.mouth j)⟩
  have off_eq : now.off start.c = 0 := by simp [now, Moment.off, FluidGrid.off, FluidGrid.amount]
  obtain ⟨some, all⟩ := ends (min θ η) (lt_min θ_pos η_pos) (min_le_right _ _) η η_pos.le le_rfl
    now.c now.b (fun k i => Icc_subset_Icc_right (most k) (means k mesh.h_pos laid.inside i))
      (fun k j j_mem => Icc_subset_Icc_right (most k) (mouths k j j_mem))
        (by change |now.off start.c| ≤ η; rw [off_eq, abs_zero]; exact η_pos.le)
  obtain ⟨stop, computes⟩ := some η_pos followed (min_le_left _ _)
  exact ⟨now, stop, η, mesh, rfl, lt_min θ_pos η_pos, η_pos, computes, all stop computes⟩

end Model

/-- **The method on grids reaches the histories of every valid model** that states a signal or a
port, wherever almost all histories are clean. The meshes that it needs exist. -/
theorem everyValidModelIsReachedOnGrids (model : Model) (valid : model.validates)
    (crowd : ¬ model.resolved.isLone) :
    ∀ start ∈ model.resolved.starts, ∀ T outcome, model.resolved.IsCleanTo start T outcome →
      ∃ cap₀, ∀ cap ≥ cap₀, (model.resolved.within cap).GridStepsReach start T outcome := by
  intro start allowed T outcome clean
  obtain ⟨cap₀, reach⟩ := Model.exists_cap_of_validates
    (Approach := fun model start T outcome =>
      ¬ model.isLone → model.GridStepsReach start T outcome)
    (fun _ sound covered _ allowed _ _ clean crowd =>
      Model.gridStepsReach_of_isSound sound covered crowd allowed clean) valid allowed clean
  exact ⟨cap₀, fun cap cap_ge => reach cap cap_ge crowd⟩

end MicroSimulator
