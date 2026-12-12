module

public import MicroSimulator.Flow.Kernels.Ports.Elimination.Spec /- PortBasis.weightAlong -/

/-!
# The superposition of port flows

A device whose ports hold constant values is solved without keeping a basis. The engine solves
once for what the cells drive with every port at zero, once with every pressure port at its
pressure at the same time, and once for each speed port held alone at unit pressure. The pressures
of the speed ports are then those that deliver their speeds on top of what the cells and the
pressure ports carry, and the flow is the sum.

The solves are linear, so what the engine's solver returns for pressures `π` is the superposition
`Σ_k π_k u_k` of the unit flows `u_k` of the ports. The specification takes those unit flows, a
`PortBasis`, and states what the function makes of them:

* the *held* field, `heldVelocity` and `heldPressure`: what the cells drive, or zero, plus
  `value_k / s` times the unit field of each pressure port `k`, for the scale of pressure `s`;
* the weights of the speed ports, which solve the system of `PortBasis.portSystem` with the held
  field in the place of the cells' and no pressure ports, `PortBasis.held` and
  `PortSettings.released`, by the elimination of `eliminatedAlong`;
* the velocity and the pressure, the held field plus each speed port's weight times its unit
  field, in order, the pressure times `s`;
* for each port its pressure, its weight times `s`; the flux of the velocity through it; and that
  flux over its open area.

It differs from the combination of a basis, `PortBasis.combinedVelocity`, in the order of its
operations and not in what it computes: `Flow.Kernels.Ports.Superposition.Bridge` proves that over
`ℝ` the two are equal, so that a device solved afresh and one whose kept basis is recombined flow
alike.

The elimination takes its pivots as an input, as `Flow.Kernels.Ports.Elimination.Spec` explains.

The engine computes it in `superpose_port_flows`, in `cpp/core/flow_grid.hpp`, on the host in
binary64, for every backend, over the resolved solver and the depth-averaged one.
-/

@[expose] public section

namespace MicroSimulator

namespace Flow.Kernels

open Engine

variable {K φ ι : Type*}

/-- **The speed ports alone**: the settings with every pressure port at zero. -/
def PortSettings.released [Zero K] (ports : PortSettings K) : PortSettings K where
  count := ports.count
  speed := ports.speed
  value port := if ports.speed port then ports.value port else 0

namespace PortBasis

section Held

variable [Add K] [Mul K] [Div K] [Zero K] (basis : PortBasis K φ ι) (ports : PortSettings K)

/-- **The held velocity** at a face: the cells' velocity, or zero, and then for each pressure port
in order its value over the scale of pressure times its unit velocity. -/
def heldVelocity (face : φ) : K :=
  (List.range ports.count).foldl
    (fun velocity port =>
      if ports.speed port then velocity
      else velocity + ports.value port / basis.pressureScale * basis.velocity port face)
    (match basis.driven with
      | none => 0
      | some driven => driven.1 face)

/-- **The held pressure** at a site, in the units of the solved system: the cells' pressure, or
zero, and then for each pressure port in order its value over the scale of pressure times its unit
pressure. -/
def heldPressure (site : ι) : K :=
  (List.range ports.count).foldl
    (fun pressure port =>
      if ports.speed port then pressure
      else pressure + ports.value port / basis.pressureScale * basis.pressure port site)
    (match basis.driven with
      | none => 0
      | some driven => driven.2 site)

/-- **The basis whose driven field is the held one**, what the cells and the pressure ports drive
together. -/
def held : PortBasis K φ ι :=
  { basis with driven := some (basis.heldVelocity ports, basis.heldPressure ports) }

end Held

variable [Add K] [Sub K] [Mul K] [Div K] [Zero K] [NatCast K] [Max K] [Neg K]
  (basis : PortBasis K φ ι) (ports : PortSettings K) (pivots : ℕ → ℕ)

/-- **The driven velocity with the speed ports' added** at a face: the driven velocity, or zero,
and then each speed port's weight along the pivots times its unit velocity, in order. -/
def speedVelocityAlong (face : φ) : K :=
  (speedPorts ports).foldl
    (fun velocity port =>
      velocity + basis.weightAlong ports pivots port * basis.velocity port face)
    (match basis.driven with
      | none => 0
      | some driven => driven.1 face)

/-- **The driven pressure with the speed ports' added** at a site, in pascal. -/
def speedPressureAlong (site : ι) : K :=
  (speedPorts ports).foldl
    (fun pressure port =>
      pressure + basis.weightAlong ports pivots port * basis.pressure port site)
    (match basis.driven with
      | none => 0
      | some driven => driven.2 site) * basis.pressureScale

/-- **The flux through a port** of the velocity with the speed ports' added. -/
def speedFluxAlong (port : ℕ) : K :=
  portFlux (basis.faces port) (basis.signedArea port) (basis.speedVelocityAlong ports pivots)

/-- **The mean speed through a port**, its flux over its open area. -/
def speedMeanAlong (port : ℕ) : K :=
  basis.speedFluxAlong ports pivots port / openArea (basis.faces port) (basis.signedArea port)

/-- **The superposed velocity** at a face: the held velocity with the speed ports' added. -/
def superposedVelocity (face : φ) : K :=
  (basis.held ports).speedVelocityAlong ports.released pivots face

/-- **The superposed pressure** at a site, in pascal. -/
def superposedPressure (site : ι) : K :=
  (basis.held ports).speedPressureAlong ports.released pivots site

/-- **The weight of a port** in the superposition: a pressure port's value over the scale of
pressure, and a speed port's weight on top of the held field. -/
def superposedWeight (port : ℕ) : K :=
  if ports.speed port then (basis.held ports).weightAlong ports.released pivots port
  else ports.value port / basis.pressureScale

/-- **The pressure of a port** in the superposition, its weight in pascal. -/
def superposedPortPressure (port : ℕ) : K :=
  basis.superposedWeight ports pivots port * basis.pressureScale

/-- **The flux through a port** of the superposed velocity. -/
def superposedFlux (port : ℕ) : K :=
  (basis.held ports).speedFluxAlong ports.released pivots port

/-- **The mean speed through a port** of the superposed velocity. -/
def superposedMeanSpeed (port : ℕ) : K :=
  (basis.held ports).speedMeanAlong ports.released pivots port

end PortBasis

end Flow.Kernels

end MicroSimulator
