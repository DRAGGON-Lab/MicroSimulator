module

public import MicroSimulator.WellPosedness.Continuity.HistoryPath /- Path.of_isHistory -/
public import MicroSimulator.WellPosedness.Continuity.NearPath /- Path.eventually_near -/

/-!
# A document depends continuously on its start

`Model.eventually_reaches` is the third demand of well-posedness, for every document that passes the
check. A history that crosses its thresholds cleanly is a clean path. Near starts have near paths,
and a history from a near start is one, since a path has only one end.
-/

@[expose] public section

open MeasureTheory Set Filter Topology

namespace MicroSimulator.Model

open Document

variable {model : Model}

/-- A state in the range of some limits is in that of others that have its strains and
properties. -/
theorem InRange.of_marks {limits limits' : model.Limits} {reach : ℝ} {state : model.State}
    (inRange : InRange limits' reach state)
    (marks : ∀ i, ((state.cell i).mark.strain, (state.cell i).mark.property) ∈ limits.marks) :
    ∃ reach, InRange limits reach state := by
  have thin := limits.thinnest_pos
  have scale : 0 < Real.pi * limits.thinnest ^ 2 := by positivity
  let mass := |state.biomass| / (Real.pi * limits.thinnest ^ 2)
  have mass_nonneg : 0 ≤ mass := by positivity
  have reach_nonneg := inRange.reach_nonneg
  have longest := limits.longest_nonneg
  have longest' := limits'.longest_nonneg
  exact ⟨reach + limits.longest + mass, {
    orderly := {
      thick := fun i => (limits.thinnest_le _).trans (inRange.least_radius i)
      pressed := inRange.orderly.pressed
      waited_nonneg := inRange.orderly.waited_nonneg
      apart := inRange.orderly.apart }
    least_radius := inRange.least_radius
    greatest_radius := inRange.greatest_radius
    unpressed := inRange.unpressed
    species_nonneg := inRange.species_nonneg
    c_nonneg := inRange.c_nonneg
    mark_mem := marks
    place_le := fun i => by linarith [inRange.place_le i]
    divisionLength_le := fun i holds => by linarith [inRange.divisionLength_le i holds]
    anchor_le := fun i => by linarith [inRange.anchor_le i]
    biomass_le := by
      have whole : state.biomass ≤ Real.pi * limits.thinnest ^ 2 * mass := by
        rw [mul_div_cancel₀ _ scale.ne']
        exact le_abs_self _
      exact whole.trans (mul_le_mul_of_nonneg_left (by linarith) scale.le) }⟩

/-- **Near starts are in the range of the same limits.** -/
theorem eventually_mem_statesInRange (sound : model.isSound) {limits : model.Limits} {reach : ℝ}
    {start : model.State} (inRange : InRange limits reach start) :
    ∀ᶠ near in 𝓝[model.starts] start, near ∈ statesInRange limits := by
  have marks : ∀ᶠ near : model.State in 𝓝 start,
      ∀ i, ((near.cell i).mark.strain, (near.cell i).mark.property) ∈ limits.marks := by
    rw [State.nhds_eq]
    have each (i : start.alive) : ∀ᶠ p in 𝓝 (start.cell, start.t, start.c),
        ((p.1 i).mark.strain, (p.1 i).mark.property) ∈ limits.marks := by
      have cells := tendsto_pi_nhds.mp (continuous_fst.tendsto (start.cell, start.t, start.c)) i
      filter_upwards [cells.cell_mark.mark_strain, cells.cell_mark.mark_kept]
        with p strain kept
      rw [strain, show (p.1 i).mark.property = _ from congrArg Prod.fst kept]
      exact inRange.mark_mem i
    exact eventually_map.mpr (eventually_all.mpr each)
  filter_upwards [nhdsWithin_le_nhds marks, self_mem_nhdsWithin] with near marks allowed
  obtain ⟨_, _, within⟩ := IsStart.exists_inRange sound allowed
  exact within.of_marks marks

/-- **Continuous dependence.** From a start near that of a history that crosses its thresholds
cleanly, a sound document reaches a state near the end of that history. -/
theorem eventually_reaches (sound : model.isSound) (covered : model.coversDevice) :
    ∀ start ∈ model.starts, ∀ᵐ draws ∂Draws.law, ∀ T ≥ start.t, ∀ N stretch,
      model.coupled.IsHistory draws start T N stretch →
        model.coupled.CrossesCleanly draws N stretch → ∀ U ∈ 𝓝 (stretch N).stop,
          ∀ᶠ near in 𝓝[model.starts] start,
            (∃ stop, model.coupled.Reaches draws near (T + (near.t - start.t)) stop) ∧
              ∀ stop, model.coupled.Reaches draws near (T + (near.t - start.t)) stop →
                stop ∈ U := by
  intro start allowed
  obtain ⟨limits, reach, inRange⟩ := IsStart.exists_inRange sound allowed
  filter_upwards [Draws.ae_isEndless] with draws endless T later N stretch history crosses U U_mem
  have path := Path.of_isHistory sound covered ⟨reach, inRange⟩ history (clean := True)
    fun _ => crosses
  have near := path.eventually_near sound covered ⟨reach, inRange⟩ U_mem
  have times : Tendsto (fun near : model.State => (near, T + (near.t - start.t)))
      (𝓝[model.starts] start) (nearby limits start T) := by
    refine tendsto_inf.mpr ⟨Tendsto.prodMk ?_ ?_, tendsto_principal.mpr (.of_forall fun near => ?_)⟩
    · exact tendsto_nhdsWithin_iff.mpr
        ⟨tendsto_id.mono_left nhdsWithin_le_nhds, eventually_mem_statesInRange sound inRange⟩
    · have clock := ((State.continuous_t.tendsto start).sub_const start.t).const_add T
      rw [sub_self, add_zero] at clock
      exact clock.mono_left nhdsWithin_le_nhds
    · change near.t ≤ T + (near.t - start.t)
      linarith
  filter_upwards [times.eventually near, eventually_mem_statesInRange sound inRange]
    with near ⟨_, stop, path, inside⟩ within
  refine ⟨((proceeds sound covered endless limits).existsUnique_stop within
    (by linarith)).exists, ?_⟩
  rintro _ ⟨_, _, history, rfl⟩
  have path' := Path.of_isHistory sound covered within history (clean := False) nofun
  exact path.unique sound covered within path' ▸ inside

end MicroSimulator.Model
