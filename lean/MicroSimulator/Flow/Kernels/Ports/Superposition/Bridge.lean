module

public import MicroSimulator.Flow.Kernels.Ports.Superposition.Spec /- superposedVelocity -/
public import MicroSimulator.Flow.Kernels.Ports.Elimination.Bridge /- portStateFlux_of_speed_along,
heldFlux_eq -/

/-!
# The superposition is the combination

The engine has two functions that give the flow of a device for the values its ports hold.
`combine_port_flows` combines a basis it keeps, and `superpose_port_flows` adds up solves it does
not keep. This module proves that over `ℝ` the two compute the same flow.

*The held field.* Over `ℝ` the held velocity is the cells' velocity and the pressure ports' unit
velocities weighted by their weights, `heldVelocity_eq`. The flux through a port is linear in the
field, so the held field carries through a speed port exactly what the combination counts as held,
`heldFlux_held`, and the two functions eliminate the same system, `portSystem_held`.

*The flow.* The weights of the speed ports are therefore the same, `weightAlong_held`, and so are
the velocity, `superposedVelocity_eq`, the pressure, `superposedPressure_eq`, and every port's
pressure, `superposedPortPressure_eq`, along the pivots the elimination chooses. What is proved of
the combination holds of the superposition: it is the flow of the ports' forcings,
`isFlow_combined`, and every speed port carries its stated mean speed, `superposedFlux_of_speed`.
-/

@[expose] public section

namespace MicroSimulator

namespace Flow.Kernels

open Engine

variable {φ ι : Type*} (basis : PortBasis ℝ φ ι) (ports : PortSettings ℝ)

/-- A sum that passes over the terms of the ports that carry a speed is the sum of the others. -/
private theorem foldl_pressure_eq (l : List ℕ) (speed : ℕ → Bool) (w x : ℕ → ℝ) (start : ℝ) :
    l.foldl (fun total k => if speed k then total else total + w k * x k) start =
      start + (l.map fun k => (if speed k then 0 else w k) * x k).sum := by
  induction l generalizing start with
  | nil => simp
  | cons k l step =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    split_ifs
    · rw [step, zero_mul, zero_add]
    · rw [step]
      ring

/-- A sum folded from a start is the start and the sum. -/
private theorem foldl_add_eq (l : List ℕ) (f : ℕ → ℝ) (start : ℝ) :
    l.foldl (fun total k => total + f k) start = start + (l.map f).sum := by
  induction l generalizing start with
  | nil => simp
  | cons k l step =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons, step]
    ring

/-- **The held velocity is the cells' and the weighted unit velocities of the pressure ports.** -/
theorem heldVelocity_eq :
    basis.heldVelocity ports = drivenVelocity basis +
      ∑ k : Fin ports.count,
        (if ports.speed k then 0 else basis.weight ports k) • basis.velocity k := by
  funext face
  have unfolded : basis.heldVelocity ports face = (List.range ports.count).foldl
      (fun total k => if ports.speed k then total
        else total + ports.value k / basis.pressureScale * basis.velocity k face)
      (drivenVelocity basis face) := by
    unfold PortBasis.heldVelocity drivenVelocity
    cases basis.driven <;> rfl
  rw [unfolded, foldl_pressure_eq, sum_map_range, Finset.sum_range]
  simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases speed : ports.speed k = true <;> simp [speed, PortBasis.weight]

/-- **The held pressure is the cells' and the weighted unit pressures of the pressure ports.** -/
theorem heldPressure_eq :
    basis.heldPressure ports = drivenPressure basis +
      ∑ k : Fin ports.count,
        (if ports.speed k then 0 else basis.weight ports k) • basis.pressure k := by
  funext site
  have unfolded : basis.heldPressure ports site = (List.range ports.count).foldl
      (fun total k => if ports.speed k then total
        else total + ports.value k / basis.pressureScale * basis.pressure k site)
      (drivenPressure basis site) := by
    unfold PortBasis.heldPressure drivenPressure
    cases basis.driven <;> rfl
  rw [unfolded, foldl_pressure_eq, sum_map_range, Finset.sum_range]
  simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases speed : ports.speed k = true <;> simp [speed, PortBasis.weight]

/-- **The held field carries what the combination counts as held**: the flux through a port of
what the cells and the pressure ports drive together is the sum of what each carries. -/
theorem heldFlux_held (s : ℕ) :
    (basis.held ports).heldFlux ports.released s = basis.heldFlux ports s := by
  rw [heldFlux_eq, heldFlux_eq]
  have released : ∑ k ∈ Finset.range ports.released.count, (if ports.released.speed k then 0
      else (basis.held ports).weight ports.released k *
        portFlux ((basis.held ports).faces s) ((basis.held ports).signedArea s)
          ((basis.held ports).velocity k)) = 0 := by
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases speed : ports.speed k = true
    · simp [PortSettings.released, speed]
    · simp [PortSettings.released, PortBasis.weight, speed]
  rw [released, add_zero]
  change portFlux (basis.faces s) (basis.signedArea s) (basis.heldVelocity ports) = _
  rw [heldVelocity_eq, portFlux_superposition _ _ _ _
    (fun k => if ports.speed k then 0 else basis.weight ports k) basis.velocity]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  split_ifs <;> ring

/-- **The two functions eliminate the same system**: every row of the speed ports' systems is the
same. -/
theorem portSystem_held {row : ℕ} (row_lt : row < (PortBasis.speedPorts ports).length)
    (column : ℕ) :
    (basis.held ports).portSystem ports.released row column =
      basis.portSystem ports row column := by
  have speed : ports.speed (PortBasis.speedPorts ports)[row]! = true := by
    rw [getElem!_pos _ row row_lt]
    exact (List.mem_filter.mp (List.getElem_mem row_lt)).2
  simp only [PortBasis.portSystem]
  rw [heldFlux_held]
  have speeds : PortBasis.speedPorts ports.released = PortBasis.speedPorts ports := rfl
  rw [speeds]
  by_cases column_lt : column < (PortBasis.speedPorts ports).length
  · rw [ite_eq_left column_lt, ite_eq_left column_lt]
    rfl
  · rw [ite_eq_right column_lt, ite_eq_right column_lt]
    simp only [PortSettings.released, speed, ↓reduceIte]
    rfl

/-- Two systems whose first `n` rows agree are eliminated alike along pivots among those rows. -/
private theorem eliminatedAlong_congr {n : ℕ} {pivots : ℕ → ℕ} {a b : ℕ → ℕ → ℝ}
    (valid : ∀ c < n, pivots c < n) (agree : ∀ r < n, ∀ e, a r e = b r e) (columns : ℕ)
    (columns_le : columns ≤ n) :
    ∀ r < n, ∀ e,
      eliminatedAlong n pivots a columns r e = eliminatedAlong n pivots b columns r e := by
  induction columns with
  | zero => exact agree
  | succ c step =>
    intro r r_lt e
    have earlier := step (by omega)
    have c_lt : c < n := by omega
    have swapped : ∀ r < n, ∀ e,
        swapRows (eliminatedAlong n pivots a c) c (pivots c) r e =
          swapRows (eliminatedAlong n pivots b c) c (pivots c) r e := by
      intro r r_lt e
      unfold swapRows
      split_ifs
      · exact earlier _ (valid c c_lt) e
      · exact earlier _ c_lt e
      · exact earlier _ r_lt e
    rw [eliminatedAlong_succ, eliminatedAlong_succ]
    simp only [eliminateColumnAt, swapped r r_lt, swapped c c_lt]

variable (pivots : ℕ → ℕ)
  (valid : ∀ c < (PortBasis.speedPorts ports).length,
    pivots c < (PortBasis.speedPorts ports).length)
  (chosen : ∀ c < (PortBasis.speedPorts ports).length,
    pivotRow (PortBasis.speedPorts ports).length
      (eliminatedAlong (PortBasis.speedPorts ports).length pivots (basis.portSystem ports) c)
      c = pivots c)

include valid chosen

/-- **The weight of a port is the combination's**, along the pivots the elimination chooses. -/
theorem superposedWeight_eq {port : ℕ} (port_lt : port < ports.count) :
    basis.superposedWeight ports pivots port = basis.weight ports port := by
  by_cases speed : ports.speed port = true
  · have member : port ∈ PortBasis.speedPorts ports :=
      List.mem_filter.mpr ⟨List.mem_range.mpr port_lt, speed⟩
    have row_lt := List.idxOf_lt_length_of_mem member
    have same := eliminatedAlong_congr valid (fun r r_lt => portSystem_held basis ports r_lt)
      (PortBasis.speedPorts ports).length le_rfl _ row_lt
    rw [weight_eq_weightAlong basis ports pivots chosen]
    simp only [PortBasis.superposedWeight, PortBasis.weightAlong, speed, ↓reduceIte,
      PortSettings.released]
    exact congrArg₂ (· / ·) (same _) (same _)
  · simp only [PortBasis.superposedWeight, PortBasis.weight, speed, Bool.false_eq_true,
      ↓reduceIte]

/-- The speed ports' weighted sum of a family is the sum over every port of the terms of those
that carry a speed. -/
private theorem foldl_speedPorts_eq (x : ℕ → ℝ) (start : ℝ) :
    (PortBasis.speedPorts ports).foldl
        (fun total k => total + (basis.held ports).weightAlong ports.released pivots k * x k)
        start =
      start + ∑ k ∈ Finset.range ports.count,
        (if ports.speed k then basis.weight ports k * x k else 0) := by
  rw [foldl_add_eq, PortBasis.speedPorts, sum_map_filter, sum_map_range]
  congr 1
  refine Finset.sum_congr rfl fun k k_mem => ?_
  by_cases speed : ports.speed k = true
  · have weight := superposedWeight_eq basis ports pivots valid chosen (Finset.mem_range.mp k_mem)
    simp only [PortBasis.superposedWeight, speed, ↓reduceIte] at weight
    simp only [speed, ↓reduceIte, weight]
  · simp [speed]

/-- **The superposed velocity is the combined velocity.** -/
theorem superposedVelocity_eq :
    basis.superposedVelocity ports pivots = basis.combinedVelocity ports := by
  funext face
  have folded := foldl_speedPorts_eq basis ports pivots valid chosen
    (fun k => basis.velocity k face) (basis.heldVelocity ports face)
  have unfolded : basis.superposedVelocity ports pivots face =
      (PortBasis.speedPorts ports).foldl (fun total k =>
        total + (basis.held ports).weightAlong ports.released pivots k * basis.velocity k face)
        (basis.heldVelocity ports face) := rfl
  rw [unfolded, folded, heldVelocity_eq, combinedVelocity_eq]
  simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [← Finset.sum_range (fun k => (if ports.speed k then 0 else basis.weight ports k) *
      basis.velocity k face),
    ← Finset.sum_range (fun k => basis.weight ports k * basis.velocity k face), add_assoc,
    ← Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_congr rfl fun k _ => by split_ifs <;> ring

/-- **The superposed pressure is the pressure of the combination.** -/
theorem superposedPressure_eq :
    basis.superposedPressure ports pivots = basis.sitePressure ports := by
  funext site
  have folded := foldl_speedPorts_eq basis ports pivots valid chosen
    (fun k => basis.pressure k site) (basis.heldPressure ports site)
  have unfolded : basis.superposedPressure ports pivots site =
      (PortBasis.speedPorts ports).foldl (fun total k =>
        total + (basis.held ports).weightAlong ports.released pivots k * basis.pressure k site)
        (basis.heldPressure ports site) * basis.pressureScale := rfl
  rw [unfolded, folded, PortBasis.sitePressure, heldPressure_eq, combinedPressure_eq]
  simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [← Finset.sum_range (fun k => (if ports.speed k then 0 else basis.weight ports k) *
      basis.pressure k site),
    ← Finset.sum_range (fun k => basis.weight ports k * basis.pressure k site), add_assoc,
    ← Finset.sum_add_distrib]
  congr 2
  exact Finset.sum_congr rfl fun k _ => by split_ifs <;> ring

/-- **The pressure of a port is the combination's.** -/
theorem superposedPortPressure_eq {port : ℕ} (port_lt : port < ports.count) :
    basis.superposedPortPressure ports pivots port = basis.portPressure ports port := by
  rw [PortBasis.superposedPortPressure, PortBasis.portPressure,
    superposedWeight_eq basis ports pivots valid chosen port_lt]

/-- **The flux through a port is the combination's.** -/
theorem superposedFlux_eq (port : ℕ) :
    basis.superposedFlux ports pivots port = basis.portStateFlux ports port := by
  rw [PortBasis.portStateFlux, ← superposedVelocity_eq basis ports pivots valid chosen]
  rfl

/-- **The mean speed through a port is the combination's.** -/
theorem superposedMeanSpeed_eq (port : ℕ) :
    basis.superposedMeanSpeed ports pivots port = basis.portMeanSpeed ports port := by
  rw [PortBasis.portMeanSpeed, ← superposedFlux_eq basis ports pivots valid chosen]
  rfl

/-- **Every speed port carries its stated mean speed**, where no pivot is zero: the flux of the
superposed velocity through it is its value times its open area. -/
theorem superposedFlux_of_speed (above : ∀ c < (PortBasis.speedPorts ports).length, c ≤ pivots c)
    (nonzero : ∀ c < (PortBasis.speedPorts ports).length,
      eliminatedAlong (PortBasis.speedPorts ports).length pivots (basis.portSystem ports) c
        (pivots c) c ≠ 0)
    {s : ℕ} (s_mem : s ∈ PortBasis.speedPorts ports) :
    basis.superposedFlux ports pivots s =
      ports.value s * openArea (basis.faces s) (basis.signedArea s) := by
  rw [superposedFlux_eq basis ports pivots valid chosen]
  exact portStateFlux_of_speed_along basis ports pivots
    (fun c c_lt => ⟨above c c_lt, valid c c_lt⟩) nonzero chosen s_mem

end Flow.Kernels

end MicroSimulator
