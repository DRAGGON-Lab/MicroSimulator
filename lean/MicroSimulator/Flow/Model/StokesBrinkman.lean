module

public import MicroSimulator.Device.Basic /- Device, wall, Meets -/
public import Mathlib.Analysis.Calculus.Gradient.Basic /- ∇ -/
public import Mathlib.Analysis.Calculus.MeanValue /- a field of no gradient is constant -/
public import Mathlib.Analysis.InnerProductSpace.Laplacian /- Δ -/

/-!
# Stokes-Brinkman flow

In a microfluidic device the fluid's inertia is negligible beside its viscosity, and the velocity
`u` and pressure `p` satisfy the Stokes equations. Where cells or a porous region resist the
flow, Brinkman's drag term (Brinkman 1949) is added:

  `μ (Δu - d u + s) - ∇p = 0`,   `div u = 0`.

Here `μ` is the viscosity, `d ≥ 0` is the *drag density*, an inverse permeability with units of
inverse length squared, and `s` is the *source*, the force the cells exert besides, per unit
volume and per unit viscosity. With no cells, `d = 0` and `s = 0`, and these are the Stokes
equations.

At a wall the fluid does not slip, `u = 0`. Through a port the fluid crosses along the normal, and
the pressure is the same over the port: the one it states, or the one that delivers the mean speed
it states. The pressure of a port is the limit of the fluid's own, so ports at different pressures
drive a flow: in a connected device a fluid at rest that no cell pushes is at one pressure at every
port, `pressure_eq_of_rest`.

The equations are linear in `u`, `p`, and `s`. Two flows of one device with the same viscosity
and drag therefore add to a flow, with the sources and the inflows added. This is what lets the
flow for any set of port pressures be assembled from one flow per port.

A flow here is a classical solution: `u` is twice and `p` once continuously differentiable in
`Ω`, and `u` is continuous up to the boundary.
-/

@[expose] public section

open Filter Laplacian MeasureTheory Topology
open scoped Gradient RealInnerProductSpace

namespace MicroSimulator

open Numerics

/-- **The Stokes-Brinkman equations** (Brinkman 1949) in a region `Ω`:
`μ (Δu - d u + s) - ∇p = 0` and `div u = 0` at every point of `Ω`. -/
structure IsStokesBrinkman (Ω : Set ℝ³) (μ : ℝ) (d : ℝ³ → ℝ) (s u : ℝ³ → ℝ³) (p : ℝ³ → ℝ) :
    Prop where
  /-- the balance of momentum -/
  momentum : ∀ x ∈ Ω, μ • (Δ u x - d x • u x + s x) - ∇ p x = 0
  /-- the fluid is incompressible -/
  incompressible : ∀ x ∈ Ω, div u x = 0

/-- **Stokes-Brinkman flow** (Brinkman 1949). A velocity `u` and pressure `p` in a device with
`μ (Δu - d u + s) - ∇p = 0` and `div u = 0`, no slip at the wall, and each port meeting its
condition. -/
structure StokesBrinkmanFlow {σ : Type*} (device : Device σ) where
  /-- `μ`, the viscosity -/
  μ : ℝ
  /-- `d`, the drag density of the cells and of any porous region -/
  d : ℝ³ → ℝ
  /-- `s`, the force the cells exert besides, per unit volume and viscosity -/
  s : ℝ³ → ℝ³
  /-- `u`, the velocity -/
  u : ℝ³ → ℝ³
  /-- `p`, the pressure -/
  p : ℝ³ → ℝ
  /-- what each port holds -/
  condition : σ → PortCondition
  /-- the fluid is viscous -/
  μ_pos : 0 < μ
  /-- drag resists the flow -/
  d_nonneg : ∀ x, 0 ≤ d x
  /-- `u` is twice continuously differentiable in `Ω` -/
  smooth_u : ContDiffOn ℝ 2 u device.Ω
  /-- `p` is continuously differentiable in `Ω` -/
  smooth_p : ContDiffOn ℝ 1 p device.Ω
  /-- `u` is continuous up to the boundary -/
  continuous_u : ContinuousOn u (closure device.Ω)
  /-- the balance of momentum, `μ (Δu - d u + s) - ∇p = 0` -/
  momentum : ∀ x ∈ device.Ω, μ • (Δ u x - d x • u x + s x) - ∇ p x = 0
  /-- the fluid is incompressible, `div u = 0` -/
  incompressible : ∀ x ∈ device.Ω, div u x = 0
  /-- the fluid does not slip at the wall -/
  no_slip : ∀ x ∈ device.wall, u x = 0
  /-- each port meets its condition -/
  at_port : ∀ i, device.Meets i u p (condition i)

namespace StokesBrinkmanFlow

variable {σ : Type*} {device : Device σ}

/-- The velocity and pressure of a flow satisfy the Stokes-Brinkman equations in the device. -/
theorem isStokesBrinkman (flow : StokesBrinkmanFlow device) :
    IsStokesBrinkman device.Ω flow.μ flow.d flow.s flow.u flow.p :=
  ⟨flow.momentum, flow.incompressible⟩

/-- **Flows superpose.** For two flows of one device with the same viscosity and drag, the sums
of their velocities, pressures, and sources satisfy the balance of momentum. -/
theorem momentum_add (a b : StokesBrinkmanFlow device) (same_μ : a.μ = b.μ)
    (same_d : a.d = b.d) :
    ∀ x ∈ device.Ω,
      a.μ • (Δ (a.u + b.u) x - a.d x • (a.u + b.u) x + (a.s + b.s) x) - ∇ (a.p + b.p) x = 0 := by
  intro x x_in_Ω
  have near_x : device.Ω ∈ nhds x := device.open_Ω.mem_nhds x_in_Ω
  have laplacian_sum : Δ (a.u + b.u) x = Δ a.u x + Δ b.u x :=
    (a.smooth_u.contDiffAt near_x).laplacian_add (b.smooth_u.contDiffAt near_x)
  have gradient_a :=
    ((a.smooth_p.contDiffAt near_x).differentiableAt one_ne_zero).hasGradientAt
  have gradient_b :=
    ((b.smooth_p.contDiffAt near_x).differentiableAt one_ne_zero).hasGradientAt
  have gradient_sum : ∇ (a.p + b.p) x = ∇ a.p x + ∇ b.p x := by
    apply HasGradientAt.gradient
    rw [hasGradientAt_iff_hasFDerivAt, map_add]
    exact (hasGradientAt_iff_hasFDerivAt.mp gradient_a).add
      (hasGradientAt_iff_hasFDerivAt.mp gradient_b)
  have momentum_a := a.momentum x x_in_Ω
  have momentum_b := b.momentum x x_in_Ω
  rw [← same_μ, ← same_d] at momentum_b
  have split : a.μ • (Δ (a.u + b.u) x - a.d x • (a.u + b.u) x + (a.s + b.s) x) -
      ∇ (a.p + b.p) x =
      (a.μ • (Δ a.u x - a.d x • a.u x + a.s x) - ∇ a.p x) +
        (a.μ • (Δ b.u x - a.d x • b.u x + b.s x) - ∇ b.p x) := by
    rw [laplacian_sum, gradient_sum]
    simp only [Pi.add_apply]
    module
  rw [split, momentum_a, momentum_b, add_zero]

/-- **Inflows add.** The inflow of a sum of flows through a port is the sum of their inflows,
where each can be integrated over the port. -/
theorem inflow_add (a b : StokesBrinkmanFlow device) (i : σ)
    (integrable_a : IntegrableOn (fun x => ⟪a.u x, -device.n x⟫) (device.port i) device.area)
    (integrable_b : IntegrableOn (fun x => ⟪b.u x, -device.n x⟫) (device.port i) device.area) :
    device.inflow i (a.u + b.u) = device.inflow i a.u + device.inflow i b.u := by
  unfold Device.inflow
  rw [← integral_add integrable_a integrable_b]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only [Pi.add_apply, inner_add_left]

/-- **What leaves a device is what entered.** In a regular device the velocity of a flow carries
no net volume through the boundary. -/
theorem integral_boundary_eq_zero (flow : StokesBrinkmanFlow device) (regular : device.IsRegular) :
    ∫ x, ⟪flow.u x, device.n x⟫ ∂device.area = 0 := by
  have measurable : MeasurableSet device.Ω := device.open_Ω.measurableSet
  have no_divergence : Set.EqOn (fun x => div flow.u x) (fun _ => (0 : ℝ)) device.Ω :=
    fun x x_in_Ω => flow.incompressible x x_in_Ω
  have integrable : IntegrableOn (fun x => div flow.u x) device.Ω :=
    (integrableOn_zero).congr_fun no_divergence.symm measurable
  have theorem_ := regular flow.u (flow.smooth_u.of_le (by norm_num)) flow.continuous_u integrable
  rw [← theorem_, setIntegral_congr_fun measurable no_divergence]
  simp

/-- The limits of the pressure at two ports agree where the gradient of the pressure vanishes. -/
private theorem atPressure_unique {p : ℝ³ → ℝ} (connected : IsPreconnected device.Ω)
    (smooth : DifferentiableOn ℝ p device.Ω) (flat : ∀ x ∈ device.Ω, ∇ p x = 0) {i j : σ}
    {P Q : ℝ} (at_i : device.AtPressure i p P) (at_j : device.AtPressure j p Q)
    (open_i : (device.port i).Nonempty) (open_j : (device.port j).Nonempty) : P = Q := by
  have derivative : Set.EqOn (fderiv ℝ p) 0 device.Ω := by
    intro x x_in_Ω
    have gradient := ((smooth x x_in_Ω).differentiableAt
      (device.open_Ω.mem_nhds x_in_Ω)).hasGradientAt
    rw [flat x x_in_Ω, hasGradientAt_iff_hasFDerivAt, map_zero] at gradient
    exact gradient.fderiv
  obtain ⟨a, constant⟩ :=
    device.open_Ω.exists_is_const_of_fderiv_eq_zero connected smooth derivative
  have limit : ∀ {k : σ} {R : ℝ}, device.AtPressure k p R → (device.port k).Nonempty →
      R = a := by
    intro k R at_k ⟨x, x_in_port⟩
    have touches : x ∈ closure device.Ω := frontier_subset_closure (device.port_subset k x_in_port)
    have near : (𝓝[device.Ω] x).NeBot := mem_closure_iff_nhdsWithin_neBot.mp touches
    refine tendsto_nhds_unique (at_k x x_in_port) (tendsto_const_nhds.congr' ?_)
    exact eventually_nhdsWithin_of_forall fun y y_in_Ω => (constant y y_in_Ω).symm
  rw [limit at_i open_i, limit at_j open_j]

/-- **A fluid at rest is at one pressure at every port.** In a connected device, where the fluid
does not move and no cell pushes on it, two ports with stated pressures state the same one. Ports
at different pressures therefore drive a flow. -/
theorem pressure_eq_of_rest (flow : StokesBrinkmanFlow device)
    (connected : IsPreconnected device.Ω) (rest : ∀ x ∈ device.Ω, flow.u x = 0)
    (no_push : ∀ x ∈ device.Ω, flow.s x = 0) {i j : σ} {P Q : ℝ}
    (holds_i : flow.condition i = .pressure P) (holds_j : flow.condition j = .pressure Q)
    (open_i : (device.port i).Nonempty) (open_j : (device.port j).Nonempty) : P = Q := by
  have at_i := (flow.at_port i).2
  have at_j := (flow.at_port j).2
  rw [holds_i] at at_i
  rw [holds_j] at at_j
  refine atPressure_unique connected (flow.smooth_p.differentiableOn one_ne_zero) ?_ at_i at_j
    open_i open_j
  intro x x_in_Ω
  have near : flow.u =ᶠ[𝓝 x] fun _ => (0 : ℝ³) :=
    eventually_of_mem (device.open_Ω.mem_nhds x_in_Ω) rest
  have no_laplacian : Δ flow.u x = 0 := by
    rw [(InnerProductSpace.laplacian_congr_nhds near).eq_of_nhds]
    simp
  have balance := flow.momentum x x_in_Ω
  rw [no_laplacian, rest x x_in_Ω, no_push x x_in_Ω] at balance
  simpa using balance

end StokesBrinkmanFlow

end MicroSimulator
