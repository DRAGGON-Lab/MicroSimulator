module

public import MicroSimulator.Flow.Kernels.Ports.Combination.Spec /- Flow.Kernels.PortBasis -/
public import MicroSimulator.Flow.Scheme.Ports.PortSchedule /- StaggeredGrid.IsFlow.add_sum -/

/-!
# The combination of the specification is the superposition of `Ports`

`Flow.Kernels.PortBasis.combinedVelocity` combines a port flow basis as the engine does: from the
cells' field, adding each port's weight times its unit field in order, and passing over a port
of weight zero. Over `ℝ` a weight of zero adds nothing, so the combination is the superposition

  `u = u_c + Σ_k π_k u_k`,   `p = p_c + Σ_k π_k p_k`,

`combinedVelocity_eq` and `combinedPressure_eq`. Where the basis holds flows of a grid, as the
port solves return them, the combination is therefore the flow of the cells' forcing and the
ports' forcings weighted by the same weights, `isFlow_combined`, by `IsFlow.add_sum` of
`PortSchedule`: a fresh solve would return the same velocity.

The weights are what the ports are relied on to hold. A pressure port's weight is its value
over the scale of pressure, so the pressure the engine reports for it is its value,
`portPressure_of_pressure`. A device with one speed port solves a system of one row, and the
weight found delivers the stated mean speed: the flux of the combined velocity through the port
is its value times its open area, `portStateFlux_of_single_speed`, wherever the port's own unit
field carries a flux through it. The engine's flux through a port is the sum of the velocities
on its faces times the signed area of one face, so these hold of the flux the engine reports.

With more than one speed port the weights are found by Gauss-Jordan elimination with partial
pivoting, which `Flow.Kernels.Ports.Elimination.Bridge` proves solves the system.
`existsUnique_speed_port_pressures` of `PortSchedule` proves the system has exactly one solution
where the unit flows are independent.
-/

@[expose] public section

open Matrix

namespace MicroSimulator

namespace Flow.Kernels

open Engine

open Flow.Kernels Engine

variable {φ ι : Type*} (basis : PortBasis ℝ φ ι) (ports : PortSettings ℝ)

/-- **The velocity the cells drive**, or zero where the basis holds none. -/
def drivenVelocity : φ → ℝ :=
  match basis.driven with
  | none => 0
  | some driven => driven.1

/-- **The pressure the cells drive**, or zero where the basis holds none. -/
def drivenPressure : ι → ℝ :=
  match basis.driven with
  | none => 0
  | some driven => driven.2

/-- A sum that passes over a term of weight zero is the whole sum. -/
private theorem foldl_skip_eq (l : List ℕ) (w x : ℕ → ℝ) (start : ℝ) :
    l.foldl (fun total k => if w k = 0 then total else total + w k * x k) start =
      start + (l.map fun k => w k * x k).sum := by
  induction l generalizing start with
  | nil => simp
  | cons k l step =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    split_ifs with zero
    · rw [step, zero, zero_mul, zero_add]
    · rw [step]
      ring

/-- A sum over `List.range` is the sum over `Finset.range`. -/
private theorem sum_map_range (n : ℕ) (f : ℕ → ℝ) :
    ((List.range n).map f).sum = ∑ k ∈ Finset.range n, f k := by
  induction n with
  | zero => simp
  | succ n step => rw [List.range_succ, List.map_append, List.sum_append, step,
      Finset.sum_range_succ, List.map_singleton, List.sum_singleton]

/-- **The combined velocity is the superposition** of the cells' velocity and the unit
velocities, weighted by the ports' weights. -/
theorem combinedVelocity_eq :
    basis.combinedVelocity ports =
      drivenVelocity basis + ∑ k : Fin ports.count, basis.weight ports k • basis.velocity k := by
  funext face
  have folded := foldl_skip_eq (List.range ports.count) (basis.weight ports)
    (fun k => basis.velocity k face) (drivenVelocity basis face)
  have unfolded : basis.combinedVelocity ports face = (List.range ports.count).foldl
      (fun total k => if basis.weight ports k = 0 then total
        else total + basis.weight ports k * basis.velocity k face) (drivenVelocity basis face) := by
    unfold PortBasis.combinedVelocity drivenVelocity
    cases basis.driven <;> rfl
  rw [unfolded, folded, sum_map_range, Finset.sum_range]
  simp [Finset.sum_apply]

/-- **The combined pressure is the superposition** of the cells' pressure and the unit
pressures, weighted by the ports' weights. -/
theorem combinedPressure_eq :
    basis.combinedPressure ports =
      drivenPressure basis + ∑ k : Fin ports.count, basis.weight ports k • basis.pressure k := by
  funext site
  have folded := foldl_skip_eq (List.range ports.count) (basis.weight ports)
    (fun k => basis.pressure k site) (drivenPressure basis site)
  have unfolded : basis.combinedPressure ports site = (List.range ports.count).foldl
      (fun total k => if basis.weight ports k = 0 then total
        else total + basis.weight ports k * basis.pressure k site) (drivenPressure basis site) := by
    unfold PortBasis.combinedPressure drivenPressure
    cases basis.driven <;> rfl
  rw [unfolded, folded, sum_map_range, Finset.sum_range]
  simp [Finset.sum_apply]

/-- **The combination is a flow.** Where the cells' field is the flow of their forcing and each
port's unit field the flow of its forcing `b_k`, the combined velocity and pressure are the flow
of the cells' forcing and the ports' forcings weighted by the weights. -/
theorem isFlow_combined [Fintype φ] [Fintype ι] (grid : StaggeredGrid φ ι)
    {drivenForce : φ → ℝ} {b : ℕ → φ → ℝ}
    (driven : grid.IsFlow drivenForce (drivenVelocity basis) (drivenPressure basis))
    (flows : ∀ k, k < ports.count → grid.IsFlow (b k) (basis.velocity k) (basis.pressure k)) :
    grid.IsFlow (drivenForce + ∑ k : Fin ports.count, basis.weight ports k • b k)
      (basis.combinedVelocity ports) (basis.combinedPressure ports) := by
  rw [combinedVelocity_eq, combinedPressure_eq]
  exact driven.add_sum (fun k : Fin ports.count => flows k k.isLt) fun k => basis.weight ports k

/-- **A pressure port holds its value.** Its weight is its value over the scale of pressure, and
the pressure the engine reports for it is its value. -/
theorem portPressure_of_pressure {port : ℕ} (pressure_port : ports.speed port = false)
    (scale_ne_zero : basis.pressureScale ≠ 0) :
    basis.portPressure ports port = ports.value port := by
  simp only [PortBasis.portPressure, PortBasis.weight, pressure_port, Bool.false_eq_true,
    ↓reduceIte]
  field_simp

/-- The flux of no field through a port is zero. -/
private theorem portFlux_zero (faces : List φ) (a : ℝ) : portFlux faces a (0 : φ → ℝ) = 0 := by
  unfold portFlux
  have folded : ∀ start : ℝ,
      faces.foldl (fun sum face => sum + (0 : φ → ℝ) face) start = start := by
    simp
  rw [folded, zero_mul]

/-- The flux through a port is the sum of the velocities on its faces times the signed area. -/
private theorem portFlux_eq (faces : List φ) (a : ℝ) (v : φ → ℝ) :
    portFlux faces a v = (faces.map v).sum * a := by
  have folded : ∀ start : ℝ,
      faces.foldl (fun sum face => sum + v face) start = start + (faces.map v).sum := by
    induction faces with
    | nil => simp
    | cons face faces step =>
      intro start
      simp only [List.foldl_cons, List.map_cons, List.sum_cons, step]
      ring
  rw [portFlux, folded, zero_add]

/-- **The flux through a port is linear** in the field: of a superposition it is the
superposition of the fluxes. -/
private theorem portFlux_superposition (faces : List φ) (a : ℝ) (n : ℕ) (start : φ → ℝ)
    (w : ℕ → ℝ) (u : ℕ → φ → ℝ) :
    portFlux faces a (start + ∑ k : Fin n, w k • u k) =
      portFlux faces a start + ∑ k ∈ Finset.range n, w k * portFlux faces a (u k) := by
  simp only [portFlux_eq]
  have inner : ∀ l : List φ, (l.map (start + ∑ k : Fin n, w k • u k)).sum =
      (l.map start).sum + ∑ k ∈ Finset.range n, w k * (l.map (u k)).sum := by
    intro l
    induction l with
    | nil => simp
    | cons face l step =>
      simp only [List.map_cons, List.sum_cons, step, Pi.add_apply, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib]
      rw [← Finset.sum_range (fun k => w k * u k face)]
      ring
  rw [inner, add_mul, Finset.sum_mul]
  congr 1
  exact Finset.sum_congr rfl fun k _ => by ring

/-- **One speed port delivers its stated mean speed.** In a device whose only speed port is `s`,
where the unit field of `s` carries a flux through it, the flux of the combined velocity through
`s` is its value times its open area. -/
theorem portStateFlux_of_single_speed {s : ℕ} (single : PortBasis.speedPorts ports = [s])
    (carries : portFlux (basis.faces s) (basis.signedArea s) (basis.velocity s) ≠ 0) :
    basis.portStateFlux ports s =
      ports.value s * openArea (basis.faces s) (basis.signedArea s) := by
  have s_mem : s ∈ (List.range ports.count).filter ports.speed := by
    rw [← PortBasis.speedPorts, single]
    exact List.mem_singleton_self s
  have s_lt : s < ports.count := List.mem_range.mp (List.mem_filter.mp s_mem).1
  have s_speed : ports.speed s = true := (List.mem_filter.mp s_mem).2
  have only_s : ∀ k, k < ports.count → ports.speed k = true → k = s := by
    intro k k_lt k_speed
    have k_mem : k ∈ PortBasis.speedPorts ports :=
      List.mem_filter.mpr ⟨List.mem_range.mpr k_lt, k_speed⟩
    rw [single] at k_mem
    exact List.mem_singleton.mp k_mem
  set F := fun k => portFlux (basis.faces s) (basis.signedArea s) (basis.velocity k) with F_def
  set held := basis.heldFlux ports s with held_def
  set V := ports.value s * openArea (basis.faces s) (basis.signedArea s) with V_def
  -- the weight of `s` solves the system of one row
  have weight_s : basis.weight ports s = (V - held) / F s := by
    simp only [PortBasis.weight, s_speed, ↓reduceIte, single, List.length_singleton,
      List.idxOf_cons_self, eliminated, List.range_one, List.foldl_cons, List.foldl_nil,
      eliminateColumn, pivotRow, zero_add, Nat.sub_self, List.range'_zero, swapRows,
      true_or]
    simp [PortBasis.portSystem, single, F_def, V_def, held_def]
  -- what the cells and the pressure ports carry
  have held_eq : held = portFlux (basis.faces s) (basis.signedArea s) (drivenVelocity basis) +
      ∑ k ∈ Finset.range ports.count,
        (if ports.speed k then 0 else basis.weight ports k * F k) := by
    have folded : ∀ (l : List ℕ) (start : ℝ),
        l.foldl (fun held other =>
            if ports.speed other then held
            else held + ports.value other / basis.pressureScale *
              portFlux (basis.faces s) (basis.signedArea s) (basis.velocity other)) start =
          start + (l.map fun k => if ports.speed k then 0 else basis.weight ports k * F k).sum := by
      intro l
      induction l with
      | nil => simp
      | cons k l step =>
        intro start
        simp only [List.foldl_cons, List.map_cons, List.sum_cons]
        by_cases k_speed : ports.speed k = true
        · simp only [k_speed, ↓reduceIte, step]
          ring
        · simp only [k_speed, Bool.false_eq_true, ↓reduceIte, step, PortBasis.weight, F_def]
          ring
    have unfolded : held = (List.range ports.count).foldl (fun held other =>
            if ports.speed other then held
            else held + ports.value other / basis.pressureScale *
              portFlux (basis.faces s) (basis.signedArea s) (basis.velocity other))
          (portFlux (basis.faces s) (basis.signedArea s) (drivenVelocity basis)) := by
      rw [held_def]
      unfold PortBasis.heldFlux drivenVelocity
      cases basis.driven with
      | none => rw [portFlux_zero]
      | some driven => rfl
    rw [unfolded, folded, sum_map_range]
  -- the weighted fluxes of every port are those of the pressure ports and that of `s`
  have split : ∑ k ∈ Finset.range ports.count, basis.weight ports k * F k =
      ∑ k ∈ Finset.range ports.count, (if ports.speed k then 0 else basis.weight ports k * F k) +
        basis.weight ports s * F s := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_range.mpr s_lt),
      ← Finset.add_sum_erase _ (fun k => if ports.speed k then 0 else basis.weight ports k * F k)
        (Finset.mem_range.mpr s_lt)]
    simp only [s_speed, ↓reduceIte, zero_add]
    rw [add_comm]
    congr 1
    refine Finset.sum_congr rfl fun k k_mem => ?_
    have k_ne : k ≠ s := Finset.ne_of_mem_erase k_mem
    have k_lt : k < ports.count := Finset.mem_range.mp (Finset.mem_of_mem_erase k_mem)
    have k_pressure : ports.speed k = false := by
      by_contra k_speed
      exact k_ne (only_s k k_lt (by simpa using k_speed))
    simp [k_pressure]
  rw [PortBasis.portStateFlux, combinedVelocity_eq, portFlux_superposition]
  change portFlux (basis.faces s) (basis.signedArea s) (drivenVelocity basis) +
    ∑ k ∈ Finset.range ports.count, basis.weight ports k * F k = V
  have F_ne : F s ≠ 0 := carries
  rw [split, ← add_assoc, ← held_eq, weight_s]
  field_simp
  ring

end Flow.Kernels

end MicroSimulator
