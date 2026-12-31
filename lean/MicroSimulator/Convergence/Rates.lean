module

public import MicroSimulator.Convergence.Advancing /- exists_eventually_norm_le -/
public import MicroSimulator.Convergence.Record /- Record -/

/-!
# The rates of the random events of a run

How likely two random events are to come in one step depends on how fast they come. A run is calm at
a level `B` if its numbers, what its cells hear, and the rates of all its random events together
are at most `B`, `Model.Record.IsCalm`. The rates follow the numbers of the cells and what they
hear, so near colonies whose numbers have a bound have one for the rates as well,
`Model.Alike.exists_hazard_le`.
-/

@[expose] public section

open Filter Topology

namespace MicroSimulator.Model

variable {model : Model} {limits : model.Limits} {reach : ℝ} {start : model.State}

/-- **How fast random events come at a step**, of all sorts and in all cells. -/
noncomputable def Record.hazard {g : FluidGrid ℝ} (record : Record start g) (n : ℕ) : ℝ :=
  ∑ i, ∑ sort, hazardOf ((record.hear n, record.Z n) : Sensed start) i sort

/-- **A run is calm**: its cells keep to the size `B`, and random events come at most at the rate
`B`. -/
def Record.IsCalm {g : FluidGrid ℝ} (record : Record start g) (B : ℝ) : Prop :=
  ∀ n ≤ record.N, record.Fits B n ∧ record.hazard n ≤ B

/-- What is calm is so at every higher level. -/
theorem Record.IsCalm.mono {g : FluidGrid ℝ} {record : Record start g} {B B' : ℝ}
    (calm : record.IsCalm B) (le : B ≤ B') : record.IsCalm B' :=
  fun n n_le => ⟨(calm n n_le).1.mono le, (calm n n_le).2.trans le⟩

/-- **The rates have a bound** for near colonies whose numbers have one. -/
theorem Alike.exists_hazard_le (sound : model.isSound) (inRange : InRange limits reach start)
    (M : ℝ) :
    ∃ B, ∀ᶠ alike in 𝓝 (Alike.self inRange), ∀ s : Sensed start, ‖s‖ ≤ M →
      ∑ i, ∑ sort, hazardOf (start := alike.state) s i sort ≤ B := by
  obtain ⟨V, rates⟩ := exists_eventually_norm_le (locallyLipschitz_rateBy_alike (limits := limits)
    (reach := reach) (start := start) sound).continuous (Alike.self inRange) (max M 0)
  refine ⟨∑ _ : start.alive, ∑ _ : model.names.Chance, V, rates.mono fun alike rates s s_le => ?_⟩
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun sort _ => ?_
  have all := rates (s, 0) (max_le_max s_le norm_zero.le)
  exact (le_abs_self _).trans ((norm_le_pi_norm (rateBy (start := alike.state) s 0 :
    Number start → ℝ) (i, .waited sort)).trans all)

end MicroSimulator.Model
