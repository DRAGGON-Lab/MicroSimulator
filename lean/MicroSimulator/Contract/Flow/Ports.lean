module

public import MicroSimulator.Contract.Kernel /- KernelContract -/
public import MicroSimulator.Core.Layout /- Shape.faceTotal, Shape.siteTotal -/
public import MicroSimulator.Spec.Flow.Ports /- Spec.Flow.PortBasis -/
public import Mathlib.Algebra.Order.Ring.Rat /- |q| on ℚ -/

/-!
# The contract of the combination of port flows

`combine_port_flows` returns the outputs of `Spec.Flow.PortBasis` for a basis and the values of
the ports. It is host code that every backend shares, so the contract names the CPU's function
alone. The function knows nothing of the grid but the number of its faces and sites: a face is
its flat index, and so is a site. The basis's fields of all the ports are handed as one list,
port by port, each of one value a face or a site, and so are the masks of the faces each port
carries flow through. The faces of a port are its masked faces in increasing order.

The function computes in binary64 from binary32 velocities and binary64 pressures, areas, and
scale, and rounds every output to binary32. The contract counts the roundings in binary64, shows
that they come to less than one rounding of binary32, and states every output in binary32,
`p = 24`, with `u = 2⁻²⁴`.

## The bounds

A pressure port's weight `value / s` is one quotient. A speed port's weight, where it is the only
one, is `N / r`, with

  `N = value * open - flux(u_c) - Σ_{k a pressure port} π_k flux(u_k)`,   `r = flux(u_s)`,

each flux a sum over the port's faces times its signed area. The terms of `N` are
`value * open`, each `u_c f a` and each `π_k u_k f a` over the faces `f` of the port, so its
bound is the sum of their magnitudes `B_N`. Where the velocities of the port's own unit field on
its faces have one sign, the computed `r` is `r` times a product of factors `1 + δ`, and the
weight's bound is `B_π = B_N / |r|`. A pressure port's is `|π_k|`. Then

* the velocity at a face, `u_c + Σ_k π_k u_k`, has the bound `|u_c| + Σ_k B_π_k |u_k|`;
* the pressure at a site, `(p_c + Σ_k π_k p_k) s`, has the bound `(|p_c| + Σ_k B_π_k |p_k|) s`;
* a port's pressure `π_k s` has the bound `B_π_k s`;
* a port's flux, of the velocities on its faces, has the bound `|a|` times the sum of their
  bounds, and its mean speed that over its open area.

## The roundings

For a port of `m` faces in a device of `P` ports, a flux takes `m` roundings, the sum's and the
product's. A pressure port's term of `N` takes the quotient, a flux, the product, and at most `P`
sums, and the subtraction one more; the stated flux `value * open` takes two. The quotient `N / r`
adds `r`'s `m` roundings and its own. So a speed port's weight carries at most `2m + P + 4`
factors `1 + δ`, a velocity two more and `P` sums, `2m + 2P + 6` in all, and a pressure one more
for the scale. With fewer than `2²⁰` ports and `2²⁰` faces to a port, every path takes fewer than
`2²³` roundings in binary64, within `γ_n B < 2⁻²⁹ B` (Higham 2002, lemma 3.1).

The rounding to binary32 adds at most `u` of a value's magnitude, so the velocity, the pressure,
and a port's pressure are within `(u + 2⁻²⁸) B` of the exact value, inside `γ₂ B`: `k = 2`. A
port's flux is summed in binary64 from the binary32 velocities, each within `(u + 2⁻²⁸)` of its
bound, and rounded to binary32 once more: within `(2u + 2⁻²⁷) B`, inside `γ₃ B`: `k = 3`. The mean
speed divides that binary64 flux by the open area, two more roundings in binary64: `k = 3`.

The oracle refuses a case with more than one speed port, for which elimination with pivoting has
no bound of this form; a speed port whose unit velocities on its own faces change sign or carry
no flux; a port with no faces; and a scale of pressure that is not positive.
-/

@[expose] public section

namespace MicroSimulator

namespace Contract

open Spec.Flow

/-- **The buffers of the combination of port flows**, as the probe of `combine_port_flows` is
handed them: the basis, port by port, and what each port holds. -/
structure PortFlowBuffers (K : Type*) where
  /-- `velocities`, the velocity of each port's unit solve on every face, port by port -/
  velocities : Array K
  /-- `pressures`, the pressure of each port's unit solve at every site, port by port -/
  pressures : Array K
  /-- `cells`, whether the basis holds a field the cells drive -/
  cells : Bool
  /-- `driven_velocity`, the velocity the cells drive on every face, read where they drive -/
  drivenVelocity : Array K
  /-- `driven_pressure`, the pressure the cells drive at every site, read where they drive -/
  drivenPressure : Array K
  /-- `port_faces`, whether each face is one a port carries flow through, port by port -/
  portFaces : Array Bool
  /-- `signed_areas`, the area of one face of each port, negative on an upper face -/
  signedAreas : Array K
  /-- `pressure_scale`, what turns a pressure of the solved system into pascal -/
  pressureScale : K
  /-- `speed`, whether each port carries a stated mean speed -/
  speed : Array Bool
  /-- `value`, the mean speed or the pressure of each port -/
  value : Array K

namespace PortFlowBuffers

variable {K : Type*} [Inhabited K] (s : Shape) (buffers : PortFlowBuffers K)

/-- **The basis the buffers hold**, on the flat indices of the faces and sites of a grid. -/
def basis : PortBasis K ℕ ℕ where
  velocity port face := buffers.velocities[port * s.faceTotal + face]!
  pressure port site := buffers.pressures[port * s.siteTotal + site]!
  driven :=
    if buffers.cells then
      some (fun face => buffers.drivenVelocity[face]!, fun site => buffers.drivenPressure[site]!)
    else none
  faces port := (List.range s.faceTotal).filter fun face =>
    buffers.portFaces[port * s.faceTotal + face]!
  signedArea port := buffers.signedAreas[port]!
  pressureScale := buffers.pressureScale

/-- **What the ports hold**, by the buffers. -/
def settings : PortSettings K where
  count := buffers.value.size
  speed port := buffers.speed[port]!
  value port := buffers.value[port]!

end PortFlowBuffers

/-- **A function of an index as a buffer** of `n` values. -/
def indexBuffer {K : Type*} (n : ℕ) (f : ℕ → K) : Array K :=
  Array.ofFn fun k : Fin n => f k

/-- **A function is read back from its buffer** at every index below its length. -/
theorem indexBuffer_getElem {K : Type*} [Inhabited K] {n k : ℕ} (f : ℕ → K) (k_lt : k < n) :
    (indexBuffer n f)[k]! = f k := by
  unfold indexBuffer
  rw [getElem!_pos _ _ (by simpa using k_lt), Array.getElem_ofFn]

section PortFlow

variable {K : Type*} [Inhabited K] [Add K] [Sub K] [Mul K] [Div K] [Zero K] [NatCast K] [Max K]
  [Neg K] [LT K] [DecidableRel (α := K) (· < ·)] [DecidableEq K] (s : Shape)
  (buffers : PortFlowBuffers K)

/-- **The combined velocity on flat buffers**, one value a face. -/
def portFlowVelocityBuffer : Array K :=
  indexBuffer s.faceTotal ((buffers.basis s).combinedVelocity buffers.settings)

/-- **The pressure on flat buffers**, one value a site. -/
def portFlowPressureBuffer : Array K :=
  indexBuffer s.siteTotal ((buffers.basis s).sitePressure buffers.settings)

/-- **The pressure of each port.** -/
def portPressureBuffer : Array K :=
  indexBuffer buffers.value.size ((buffers.basis s).portPressure buffers.settings)

/-- **The flux through each port.** -/
def portFluxBuffer : Array K :=
  indexBuffer buffers.value.size ((buffers.basis s).portStateFlux buffers.settings)

/-- **The mean speed through each port.** -/
def portMeanSpeedBuffer : Array K :=
  indexBuffer buffers.value.size ((buffers.basis s).portMeanSpeed buffers.settings)

/-- **On buffers the velocity is the specification** at the flat index of every face. -/
theorem portFlowVelocityBuffer_getElem {face : ℕ} (face_lt : face < s.faceTotal) :
    (portFlowVelocityBuffer s buffers)[face]! =
      (buffers.basis s).combinedVelocity buffers.settings face :=
  indexBuffer_getElem _ face_lt

/-- **On buffers the pressure is the specification** at the flat index of every site. -/
theorem portFlowPressureBuffer_getElem {site : ℕ} (site_lt : site < s.siteTotal) :
    (portFlowPressureBuffer s buffers)[site]! =
      (buffers.basis s).sitePressure buffers.settings site :=
  indexBuffer_getElem _ site_lt

omit [DecidableEq K] in
/-- **On buffers each port's pressure is the specification.** -/
theorem portPressureBuffer_getElem {port : ℕ} (port_lt : port < buffers.value.size) :
    (portPressureBuffer s buffers)[port]! =
      (buffers.basis s).portPressure buffers.settings port :=
  indexBuffer_getElem _ port_lt

/-- **On buffers each port's flux is the specification.** -/
theorem portFluxBuffer_getElem {port : ℕ} (port_lt : port < buffers.value.size) :
    (portFluxBuffer s buffers)[port]! =
      (buffers.basis s).portStateFlux buffers.settings port :=
  indexBuffer_getElem _ port_lt

/-- **On buffers each port's mean speed is the specification.** -/
theorem portMeanSpeedBuffer_getElem {port : ℕ} (port_lt : port < buffers.value.size) :
    (portMeanSpeedBuffer s buffers)[port]! =
      (buffers.basis s).portMeanSpeed buffers.settings port :=
  indexBuffer_getElem _ port_lt

end PortFlow

/-! ## The bounds -/

namespace PortFlowBuffers

variable (s : Shape) (buffers : PortFlowBuffers ℚ)

/-- **The velocity the cells drive** at a face, or zero. -/
def drivenVelocityAt (face : ℕ) : ℚ :=
  if buffers.cells then buffers.drivenVelocity[face]! else 0

/-- **The pressure the cells drive** at a site, or zero. -/
def drivenPressureAt (site : ℕ) : ℚ :=
  if buffers.cells then buffers.drivenPressure[site]! else 0

/-- **The bound of the weight of a speed port** `s'`, `B_N / |r|`: the magnitudes of the terms of
what remains to deliver, over the magnitude of the flux of its own unit field. -/
def speedWeightBound (port : ℕ) : ℚ :=
  let basis := buffers.basis s
  let faces := basis.faces port
  let area := |basis.signedArea port|
  let pressurePorts := (List.range buffers.value.size).filter fun k => !buffers.speed[k]!
  (|buffers.value[port]!| * openArea faces (basis.signedArea port) +
      area * (faces.map fun face => |buffers.drivenVelocityAt face|).sum +
      (pressurePorts.map fun k => |buffers.value[k]! / buffers.pressureScale| * area *
        (faces.map fun face => |basis.velocity k face|).sum).sum) /
    |portFlux faces (basis.signedArea port) (basis.velocity port)|

/-- **The bound of a port's weight**: `B_N / |r|` for a speed port, `|value / s|` for a pressure
port. -/
def weightBound (port : ℕ) : ℚ :=
  if buffers.speed[port]! then buffers.speedWeightBound s port
  else |buffers.value[port]! / buffers.pressureScale|

/-- **The bound of the velocity at a face**, `|u_c| + Σ_k B_π_k |u_k|`. -/
def velocityBound (face : ℕ) : ℚ :=
  |buffers.drivenVelocityAt face| + ((List.range buffers.value.size).map fun k =>
    buffers.weightBound s k * |(buffers.basis s).velocity k face|).sum

/-- **The bound of the pressure at a site**, `(|p_c| + Σ_k B_π_k |p_k|) s`. -/
def pressureBound (site : ℕ) : ℚ :=
  (|buffers.drivenPressureAt site| + ((List.range buffers.value.size).map fun k =>
    buffers.weightBound s k * |(buffers.basis s).pressure k site|).sum) * buffers.pressureScale

/-- **The bound of a port's flux**, `|a|` times the sum of the bounds of its faces' velocities. -/
def fluxBound (port : ℕ) : ℚ :=
  |(buffers.basis s).signedArea port| *
    (((buffers.basis s).faces port).map (buffers.velocityBound s)).sum

end PortFlowBuffers

/-- **The bounds of the combination of port flows**: of the velocity, the pressure, and each
port's pressure, flux, and mean speed. -/
def portFlowBounds (s : Shape) (buffers : PortFlowBuffers ℚ) :
    Array ℚ × Array ℚ × Array ℚ × Array ℚ × Array ℚ :=
  (indexBuffer s.faceTotal (buffers.velocityBound s),
    indexBuffer s.siteTotal (buffers.pressureBound s),
    indexBuffer buffers.value.size fun port =>
      buffers.weightBound s port * buffers.pressureScale,
    indexBuffer buffers.value.size (buffers.fluxBound s),
    indexBuffer buffers.value.size fun port =>
      buffers.fluxBound s port /
        openArea ((buffers.basis s).faces port) ((buffers.basis s).signedArea port))

/-- **The contract of the combination of port flows.** The host computes it for every backend,
in binary64, and returns binary32. -/
def portFlowContract : KernelContract where
  kernel := "port_flow_combination"
  specification := "MicroSimulator.Spec.Flow.PortBasis.combinedVelocity"
  sources := [⟨"cpu", "cpp/core/flow_grid.hpp", "combine_port_flows", 24⟩]
  arguments := [
    ⟨"velocities", .list, .f32⟩, ⟨"pressures", .list, .f64⟩, ⟨"cells", .scalar, .u8⟩,
    ⟨"driven_velocity", .faces, .f32⟩, ⟨"driven_pressure", .sites, .f64⟩,
    ⟨"port_faces", .list, .u8⟩, ⟨"signed_areas", .list, .f64⟩,
    ⟨"pressure_scale", .scalar, .f64⟩, ⟨"speed", .list, .u8⟩, ⟨"value", .list, .f32⟩]
  outputs := [
    ⟨"velocity", .faces, 2⟩, ⟨"pressure", .sites, 2⟩, ⟨"port_pressure", .list, 2⟩,
    ⟨"port_flux", .list, 3⟩, ⟨"port_mean_speed", .list, 3⟩]

end Contract

end MicroSimulator
