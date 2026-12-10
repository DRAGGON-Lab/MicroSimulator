module

public import Mathlib.Data.Nat.Notation /- ℕ -/

/-!
# The combination of port flows

A device driven through ports is solved once for each port held alone at unit pressure, and once
for what its cells drive with every port at zero. These solves are the port flow *basis*. For any
values the ports hold, the flow is a combination of the basis, with no solve: a port that holds a
pressure is weighted by that pressure, and the ports that carry a stated mean speed are weighted
by the pressures that deliver it. Whenever a port's schedule changes what it holds, the engine
recombines the basis it keeps. This module specifies that combination as a definition that can be
evaluated, from what the engine's function reads: the basis, and the kind and value of each port.

The flux of a field through a port is the sum of its velocities on the port's faces, in the
port's order, times the signed area of one face, positive on a lower face of the grid, where a
positive velocity enters:

  `flux_k(v) = (Σ_{f ∈ faces k} v_f) * a_k`.

The open area of a port is `|a_k|` times its number of faces.

The weight of a pressure port is its value over the scale of pressure, `value_k / s`, which
turns a pressure in pascal into one of the solved system. The weights of the speed ports, in
their order among the ports, solve the system whose row `m`, for the speed port `d_m`, is

  `Σ_j flux_{d_m}(u_{d_j}) π_{d_j} = value_{d_m} * open_{d_m} - held_m`,
  `held_m = flux_{d_m}(u_c) + Σ_{k a pressure port} π_k * flux_{d_m}(u_k)`,

with `u_c` the field the cells drive, where there is one. The function solves it by Gauss-Jordan
elimination with partial pivoting on the augmented matrix: for each column in turn it takes the
first row at or below the diagonal of the largest magnitude in that column, swaps it into place,
and takes its multiple `a_rc / a_cc` from every other row, over the entries from the column to
the last. Each weight is then the last entry of its row over its diagonal entry. The function
stops with an error where a pivot is zero; the specification is stated where none is.

The combined field starts from the cells' field, or zero, and adds `π_k u_k` for each port in
order, passing over a port whose weight is zero; the pressure likewise. The function returns the
velocity, the pressure times `s`, and for each port its weight times `s`, the flux of the
combined velocity through it, and that flux over its open area.

`Theory.Flow.Ports` proves that over `ℝ` the combined field is the superposition of the basis of
the `Scheme` module `Ports`, and so a flow of the grid where the basis is, and that with one
speed port the weight found delivers the port's stated mean speed exactly.

The engine combines the basis in `combine_port_flows`, in `cpp/core/flow_grid.hpp`, on the host
in binary64, for every backend. The model calls it whenever a port's scheduled value changes, and
the solver of a fluid with inertia at every step.
-/

@[expose] public section

namespace MicroSimulator

namespace Spec.Flow

/-- **A port flow basis**, as `FlowPortBasis` holds it: for each port the velocity on every face
and the pressure at every site of its unit solve, what the cells drive where they drive
anything, the faces each port carries flow through, the signed area of one of them, and the scale
of pressure. -/
structure PortBasis (K φ ι : Type*) where
  /-- `velocities`, the velocity of each port's unit solve on every face -/
  velocity : ℕ → φ → K
  /-- `pressures`, the pressure of each port's unit solve at every site -/
  pressure : ℕ → ι → K
  /-- `driven_velocity` and `driven_pressure`, the field the cells drive, where there is one -/
  driven : Option ((φ → K) × (ι → K))
  /-- `faces`, the faces each port carries flow through, in order -/
  faces : ℕ → List φ
  /-- `signed_areas`, the area of one face of each port, negative on an upper face -/
  signedArea : ℕ → K
  /-- `pressure_scale`, what turns a pressure of the solved system into pascal -/
  pressureScale : K

/-- **What the ports hold**, as the `FlowPort`s handed to the combination give it: their number,
which of them carry a stated mean speed, and each one's value, its speed or its pressure. -/
structure PortSettings (K : Type*) where
  /-- the number of ports -/
  count : ℕ
  /-- whether each port carries a stated mean speed, `FlowPortKind::speed` -/
  speed : ℕ → Bool
  /-- `value`, the mean speed or the pressure of each port -/
  value : ℕ → K

variable {K φ ι : Type*}

/-- **The magnitude** `max a (-a)`, as `std::abs` returns it. -/
def magnitude [Max K] [Neg K] (a : K) : K :=
  max a (-a)

/-- **The flux of a field through a port**: the sum of its velocities on the port's faces, from
zero in the port's order, times the signed area of one face. -/
def portFlux [Add K] [Mul K] [Zero K] (faces : List φ) (signedArea : K) (velocity : φ → K) : K :=
  faces.foldl (fun sum face => sum + velocity face) 0 * signedArea

/-- **The open area of a port**, the magnitude of the area of one face times the number of faces. -/
def openArea [Mul K] [Max K] [Neg K] [NatCast K] (faces : List φ) (signedArea : K) : K :=
  magnitude signedArea * (faces.length : K)

/-! ## The elimination -/

section Elimination

variable [Sub K] [Mul K] [Div K] [Max K] [Neg K] [LT K] [DecidableRel (α := K) (· < ·)]

/-- **The pivot of a column**: the first row at or below the diagonal whose entry in the column
has the largest magnitude, of the `n` rows. -/
def pivotRow (n : ℕ) (a : ℕ → ℕ → K) (column : ℕ) : ℕ :=
  (List.range' (column + 1) (n - (column + 1))).foldl
    (fun pivot row => if magnitude (a pivot column) < magnitude (a row column) then row else pivot)
    column

/-- **Two rows swapped.** -/
def swapRows (a : ℕ → ℕ → K) (first second : ℕ) : ℕ → ℕ → K :=
  fun row => if row = first then a second else if row = second then a first else a row

/-- **One column eliminated** from the augmented matrix of `n` rows: the pivot row swapped into
place, and its multiple `a_rc / a_cc` taken from every other row over the entries from the
column to the last, `n`. -/
def eliminateColumn (n : ℕ) (a : ℕ → ℕ → K) (column : ℕ) : ℕ → ℕ → K :=
  let swapped := swapRows a column (pivotRow n a column)
  fun row entry =>
    if row = column ∨ entry < column ∨ n < entry then swapped row entry
    else swapped row entry - swapped row column / swapped column column * swapped column entry

/-- **The eliminated matrix**: every column of the `n` eliminated in order. -/
def eliminated (n : ℕ) (a : ℕ → ℕ → K) : ℕ → ℕ → K :=
  (List.range n).foldl (eliminateColumn n) a

end Elimination

/-! ## The combination -/

namespace PortBasis

variable [Add K] [Sub K] [Mul K] [Div K] [Zero K] [NatCast K] [Max K] [Neg K] [LT K]
  [DecidableRel (α := K) (· < ·)] [DecidableEq K]
  (basis : PortBasis K φ ι) (ports : PortSettings K)

/-- **The speed ports**, in their order among the ports. -/
def speedPorts : List ℕ :=
  (List.range ports.count).filter ports.speed

/-- **What the cells and the pressure ports carry through a port**, `held` of the function: the
flux of the cells' field, or zero, and then for each pressure port in order its weight times the
flux of its unit field. -/
def heldFlux (port : ℕ) : K :=
  (List.range ports.count).foldl
    (fun held other =>
      if ports.speed other then held
      else
        held + ports.value other / basis.pressureScale *
          portFlux (basis.faces port) (basis.signedArea port) (basis.velocity other))
    (match basis.driven with
      | none => 0
      | some driven => portFlux (basis.faces port) (basis.signedArea port) driven.1)

/-- **The augmented system of the speed ports**, `response` of the function: in row `m` and
column `j` below the number of speed ports, the flux through the `m`th speed port of the `j`th
one's unit field, and in the last column what remains to deliver. -/
def portSystem (row column : ℕ) : K :=
  let port := (speedPorts ports)[row]!
  if column < (speedPorts ports).length then
    portFlux (basis.faces port) (basis.signedArea port)
      (basis.velocity (speedPorts ports)[column]!)
  else
    ports.value port * openArea (basis.faces port) (basis.signedArea port) -
      basis.heldFlux ports port

/-- **The weight of a port**, its pressure in the units of the solved system: a pressure port's
value over the scale of pressure, and for a speed port the last entry of its row of the eliminated
system over its diagonal entry. -/
def weight (port : ℕ) : K :=
  if ports.speed port then
    let n := (speedPorts ports).length
    let row := (speedPorts ports).idxOf port
    let solved := eliminated n (basis.portSystem ports)
    solved row n / solved row row
  else ports.value port / basis.pressureScale

/-- **The combined velocity** at a face: the cells' velocity, or zero, and then each port's
weight times its unit velocity, in order, passing over a port of weight zero. -/
def combinedVelocity (face : φ) : K :=
  (List.range ports.count).foldl
    (fun velocity port =>
      if basis.weight ports port = 0 then velocity
      else velocity + basis.weight ports port * basis.velocity port face)
    (match basis.driven with
      | none => 0
      | some driven => driven.1 face)

/-- **The combined pressure** at a site, in the units of the solved system: the cells' pressure,
or zero, and then each port's weight times its unit pressure, in order, passing over a port of
weight zero. -/
def combinedPressure (site : ι) : K :=
  (List.range ports.count).foldl
    (fun pressure port =>
      if basis.weight ports port = 0 then pressure
      else pressure + basis.weight ports port * basis.pressure port site)
    (match basis.driven with
      | none => 0
      | some driven => driven.2 site)

/-- **The pressure** the combination returns at a site, in pascal. -/
def sitePressure (site : ι) : K :=
  basis.combinedPressure ports site * basis.pressureScale

/-- **The pressure of a port**, its weight in pascal. -/
def portPressure (port : ℕ) : K :=
  basis.weight ports port * basis.pressureScale

/-- **The flux through a port** of the combined velocity. -/
def portStateFlux (port : ℕ) : K :=
  portFlux (basis.faces port) (basis.signedArea port) (basis.combinedVelocity ports)

/-- **The mean speed through a port**, its flux over its open area. -/
def portMeanSpeed (port : ℕ) : K :=
  basis.portStateFlux ports port / openArea (basis.faces port) (basis.signedArea port)

end PortBasis

end Spec.Flow

end MicroSimulator
