module

public import Mathlib.Geometry.Manifold.PartitionOfUnity /- a smooth field between closed sets -/
public import MicroSimulator.Transport.Signals.Flows /- combine_mem, Flow -/
public import MicroSimulator.Device.Channel /- exists_cutoff -/

/-!
# Ports that do not touch

A concentration stands at any levels in the ports of a device if no two of them touch,
`Device.exists_isTestSolute`: some smooth field is one near a port and zero near all others, and a
combination of these stands at the levels that are asked for. Where two ports touch there is none if
their levels differ. A concentration with a square-integrable gradient does not jump along an edge,
and fluid between two pressures that meet at an edge would flow around it without bound.

A field of finite energy that stands at the levels of the ports depends on those levels only where
there is a port, `Device.solutes_congr`, and any that is one in every port makes nothing of a flow,
`Flow.inner_slope_one`, since as much fluid leaves as enters.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ContDiff Gradient Manifold RealInnerProductSpace

namespace MicroSimulator.Device

variable {σ : Type*} {device : Device σ}

/-- **Between two closed sets that do not touch** goes a smooth field that is one near the first and
zero near the second. -/
theorem exists_smooth_between {s t : Set ℝ³} (closed_s : IsClosed s) (closed_t : IsClosed t)
    (apart : Disjoint s t) : ∃ φ : ℝ³ → ℝ, ContDiff ℝ ∞ φ ∧ (∀ᶠ x in 𝓝ˢ s, φ x = 1) ∧
      ∀ᶠ x in 𝓝ˢ t, φ x = 0 := by
  obtain ⟨φ, zero, one, -⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (n := ⊤) 𝓘(ℝ, ℝ³)
    closed_t closed_s apart.symm
  exact ⟨φ, contMDiff_iff_contDiff.mp φ.contMDiff, one, zero⟩

/-- **A smooth concentration stands at any levels** in ports that lie in compact sets no two of
which meet, and near all of these sets. All but finitely many ports are closed. In the reservoirs it
is zero. -/
theorem exists_isTestSolute {s : σ → Set ℝ³} (F : Finset σ)
    (closed : ∀ i ∉ F, device.port i = ∅) (within : ∀ i, device.port i ⊆ s i)
    (compact : ∀ i, IsCompact (s i)) (apart : ∀ i ∈ F, ∀ j ∈ F, i ≠ j → Disjoint (s i) (s j))
    (level : σ → ℝ) : ∃ φ, device.IsTestSolute level φ ∧
      ∀ i ∈ F, ∀ᶠ x in 𝓝ˢ (s i), φ x = (device.reservoirs.behind i).elim (level i) 0 := by
  classical
  have each (i : σ) : ∃ φ : ℝ³ → ℝ, ContDiff ℝ ∞ φ ∧ (i ∈ F → (∀ᶠ x in 𝓝ˢ (s i), φ x = 1) ∧
      ∀ j ∈ F, j ≠ i → ∀ᶠ x in 𝓝ˢ (s j), φ x = 0) := by
    by_cases i_mem : i ∈ F
    · obtain ⟨φ, smooth, one, zero⟩ := exists_smooth_between (compact i).isClosed
        (t := ⋃ j ∈ F.erase i, s j)
        ((F.erase i).finite_toSet.isClosed_biUnion fun j _ => (compact j).isClosed)
        (disjoint_iUnion₂_right.mpr fun j j_mem => apart i i_mem j (Finset.mem_of_mem_erase j_mem)
          (Finset.ne_of_mem_erase j_mem).symm)
      exact ⟨φ, smooth, fun _ => ⟨one, fun j j_mem ne => zero.filter_mono (nhdsSet_mono
        (subset_biUnion_of_mem (u := s) (Finset.mem_erase.mpr ⟨ne, j_mem⟩)))⟩⟩
    · exact ⟨0, contDiff_const, fun mem => absurd mem i_mem⟩
  choose φ smooth value using each
  obtain ⟨χ, χ_smooth, χ_compact, χ_one⟩ :=
    exists_cutoff (F.finite_toSet.isCompact_biUnion fun i _ => compact i).isBounded
  set stands : σ → ℝ := fun i => (device.reservoirs.behind i).elim (level i) 0
  have near : ∀ i ∈ F, ∀ᶠ x in 𝓝ˢ (s i), χ x * ∑ i ∈ F, stands i * φ i x = stands i :=
      fun i i_mem => by
    have near : ∀ᶠ x in 𝓝ˢ (s i), χ x = 1 := eventually_nhdsSet_iff_forall.mpr fun x x_mem =>
      χ_one x (mem_biUnion i_mem x_mem)
    have others : ∀ᶠ x in 𝓝ˢ (s i), ∀ j ∈ F, j ≠ i → φ j x = 0 :=
      (eventually_all_finset F).mpr fun j j_mem => by
        by_cases ne : j = i
        · exact .of_forall fun _ other => absurd ne other
        · filter_upwards [((value j) j_mem).2 i i_mem (Ne.symm ne)] with x zero _ using zero
    filter_upwards [near, ((value i) i_mem).1, others] with x one here none
    rw [one, one_mul, Finset.sum_eq_single_of_mem i i_mem fun j j_mem ne => by
      rw [none j j_mem ne, mul_zero], here, mul_one]
  refine ⟨fun x => χ x * ∑ i ∈ F, stands i * φ i x, ⟨χ_smooth.mul
    (.sum fun i _ => contDiff_const.mul (smooth i)), χ_compact.mul_right, 0, fun i => ?_⟩, near⟩
  by_cases i_mem : i ∈ F
  · exact (near i i_mem).filter_mono (nhdsSet_mono (within i))
  · rw [closed i i_mem, nhdsSet_empty]
    exact eventually_bot

/-- **Levels matter only where there is a port.** -/
theorem solutes_congr {level level' : σ → ℝ}
    (same : ∀ i, (device.port i).Nonempty → level i = level' i) :
    device.solutes level = device.solutes level' := by
  have one {level level' : σ → ℝ} (same : ∀ i, (device.port i).Nonempty → level i = level' i)
      {φ : ℝ³ → ℝ} (test : device.IsTestSolute level φ) : device.IsTestSolute level' φ :=
    ⟨test.smooth, test.compact, test.at_port.imp fun ρ at_port i => by
      rcases (device.port i).eq_empty_or_nonempty with none | some
      · rw [none, nhdsSet_empty]
        exact eventually_bot
      · rw [← same i some]
        exact at_port i⟩
  refine congrArg closure (Set.ext fun c => exists_congr fun φ => and_congr ⟨one same, one ?_⟩ .rfl)
  exact fun i some => (same i some).symm

/-- Finite combinations of concentrations are concentrations. -/
theorem sum_mem_solutes {ι : Type*} (F : Finset ι) (a : ι → ℝ) {level : ι → σ → ℝ}
    {c : ι → device.SoluteField} (c_mem : ∀ i ∈ F, c i ∈ device.solutes (level i)) :
    ∑ i ∈ F, a i • c i ∈ device.solutes (∑ i ∈ F, a i • level i) := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    have test : device.IsTestSolute 0 fun _ => 0 :=
      .of_const contDiff_const .zero fun _ => .of_forall fun _ => rfl
    have zero := combine_mem test.pair_mem test.pair_mem 0 0
    simpa using zero
  | insert i F i_notMem known =>
    rw [Finset.sum_insert i_notMem, Finset.sum_insert i_notMem]
    have := combine_mem (c_mem i (Finset.mem_insert_self i F))
      (known fun j j_mem => c_mem j (Finset.mem_insert_of_mem j_mem)) (a i) 1
    simpa using this

/-- The slope of a sum is the sum of the slopes. -/
theorem snd_sum {ι : Type*} (F : Finset ι) (c : ι → device.SoluteField) :
    (∑ i ∈ F, c i).snd = ∑ i ∈ F, (c i).snd := by
  classical
  induction F using Finset.induction_on with
  | empty => rfl
  | insert i F i_notMem known =>
    rw [Finset.sum_insert i_notMem, Finset.sum_insert i_notMem, WithLp.add_snd, known]

/-- **A field that is one in every port makes nothing of a flow**: as much fluid leaves as
enters. -/
theorem Flow.inner_slope_one (bounded : Bornology.IsBounded device.Ω) (w : device.Flow)
    {q : device.SoluteField} (q_mem : q ∈ device.untied.solutes 1) : ⟪q.snd, w.1⟫ = 0 := by
  obtain ⟨χ, smooth, compact, one⟩ := exists_cutoff bounded.closure
  have test : device.untied.IsTestSolute 1 χ := .of_const smooth compact fun i =>
    eventually_nhdsSet_iff_forall.mpr fun x x_mem =>
      one x (frontier_subset_closure (device.port_subset i x_mem))
  have mem : q - test.pair ∈ device.untied.solutes 0 := by
    simpa using Device.sub_mem q_mem test.pair_mem
  have same := Flow.inner_slope w ⟨q - test.pair, mem⟩
  have none : ⟪w.1, test.pair.snd⟫ = 0 := by
    rw [test.inner_slope]
    refine integral_eq_zero_of_ae (device.ae_closure.mono fun x x_mem => ?_)
    have flat : ∇ χ x = 0 :=
      ((one x x_mem).gradient).self_of_nhds.trans (gradient_const x (1 : ℝ))
    exact (congrArg (⟪w.1 x, ·⟫) flat).trans (inner_zero_right _)
  rw [WithLp.sub_snd, inner_sub_right, none, sub_zero] at same
  rw [real_inner_comm, same]

end MicroSimulator.Device
