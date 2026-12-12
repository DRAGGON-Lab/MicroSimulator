module

public import MicroSimulator.Flow.Kernels.Ports.Elimination.Contract /- Approx, enclosesKeeps,
separated, pressureTolerance, binary32_close -/
public import MicroSimulator.Flow.Kernels.Ports.Superposition.Spec /- superposedVelocity -/

/-!
# The contract of the superposition of port flows

`superpose_port_flows` returns the outputs of `Flow.Kernels.PortBasis.superposedVelocity` and its
companions for a solver that is handed the pressure of every port. It is host code that every
backend shares, so the contract names the CPU's function alone. Its buffers are those of the
combination of port flows, `PortFlowBuffers`. The probe hands the function a solver that returns the
superposition of the basis's unit fields for whatever pressures it is asked for, so the fixture
also holds the function to asking for the right ones.

## The bounds

The function computes in binary64 from the binary32 velocities and binary64 pressures its solves
return. The held field is a sum the oracle requires to be exact: each pressure port's
`value / s` is a binary32 number, as the function rounds it to one before it asks the solver to
hold it, and the held velocity and pressure are read exactly. From the held field on, the bound of
every output is the running error of `Approx`, as for the elimination in
`Flow.Kernels.Ports.Elimination.Contract`: each operation of the specification is evaluated on an
exact
value and a bound on the error of computing it in binary64. The function chooses the
specification's pivots whatever its rounding, `pivotRow_portSystem`, and every velocity, pressure,
flux, and mean speed it may compute along them is within the approximation's bound of the exact
one, `speedVelocityAlong_close` and the theorems after it.

Each of these is then rounded to binary32 once, which `binary32_close` holds to the tolerance
`|v| + 2²⁵ E` with `k = 1`. The pressure of a port is rounded twice: its weight to binary32, and
then the weight times the scale. `weightPressureError` bounds the product before the last rounding,
`portPressure_twice_rounded`, and the last rounding is again within `k = 1` of the tolerance.

The oracle refuses a case the elimination's contract would refuse, except that one speed port or
none is allowed, and a case whose held field is not exact.
-/

@[expose] public section

namespace MicroSimulator

namespace Flow.Kernels

open Engine

/-! ## Related arithmetics -/

section Keeps

variable {K L M φ ι : Type*} [Add K] [Sub K] [Mul K] [Div K] [Zero K] [NatCast K] [Max K] [Neg K]
  [Add L] [Sub L] [Mul L] [Div L] [Zero L] [NatCast L] [Max L] [Neg L]
  {R : K → L → Prop} (keeps : Keeps R) {f : M → K} {g : M → L} (mapped : ∀ q, R (f q) (g q))
  (basis : PortBasis M φ ι) (ports : PortSettings M) (pivots : ℕ → ℕ)

include keeps mapped

/-- A related sum of weighted terms, from related starts. -/
private theorem Keeps.foldl_weighted (x : ℕ → M) (l : List ℕ) : ∀ (s : K) (s' : L), R s s' →
    R (l.foldl (fun total k => total +
        (basis.map f).weightAlong (ports.map f) pivots k * f (x k)) s)
      (l.foldl (fun total k => total +
        (basis.map g).weightAlong (ports.map g) pivots k * g (x k)) s') := by
  induction l with
  | nil => exact fun _ _ related => related
  | cons k l step =>
    exact fun _ _ related => step _ _ (keeps.add related
      (keeps.mul (keeps.weightAlong mapped basis ports pivots k) (mapped _)))

/-- **A related velocity** with the speed ports' added. -/
theorem Keeps.speedVelocityAlong (face : φ) :
    R ((basis.map f).speedVelocityAlong (ports.map f) pivots face)
      ((basis.map g).speedVelocityAlong (ports.map g) pivots face) := by
  refine keeps.foldl_weighted mapped basis ports pivots (fun k => basis.velocity k face)
    (PortBasis.speedPorts ports) _ _ ?_
  simp only [PortBasis.map]
  cases basis.driven with
  | none => exact keeps.zero
  | some driven => exact mapped _

/-- **A related pressure** with the speed ports' added. -/
theorem Keeps.speedPressureAlong (site : ι) :
    R ((basis.map f).speedPressureAlong (ports.map f) pivots site)
      ((basis.map g).speedPressureAlong (ports.map g) pivots site) := by
  refine keeps.mul (keeps.foldl_weighted mapped basis ports pivots (fun k => basis.pressure k site)
    (PortBasis.speedPorts ports) _ _ ?_) (mapped _)
  simp only [PortBasis.map]
  cases basis.driven with
  | none => exact keeps.zero
  | some driven => exact mapped _

/-- **A related flux** of the velocity with the speed ports' added. -/
theorem Keeps.speedFluxAlong (port : ℕ) :
    R ((basis.map f).speedFluxAlong (ports.map f) pivots port)
      ((basis.map g).speedFluxAlong (ports.map g) pivots port) :=
  keeps.portFlux _ (mapped _) fun face => keeps.speedVelocityAlong mapped basis ports pivots face

/-- **A related mean speed** of the velocity with the speed ports' added. -/
theorem Keeps.speedMeanAlong (port : ℕ) :
    R ((basis.map f).speedMeanAlong (ports.map f) pivots port)
      ((basis.map g).speedMeanAlong (ports.map g) pivots port) :=
  keeps.div (keeps.speedFluxAlong mapped basis ports pivots port) (keeps.openArea _ (mapped _))

end Keeps

/-! ## The bounds -/

section Bound

variable {u : ℚ} {φ ι : Type*}

/-- **Rounding changes no separated pivot** of the system of the speed ports: the pivot the
function chooses at every column, from every value its rounding may give, is the one given. -/
theorem pivotRow_portSystem (u_nonneg : 0 ≤ u) (basis : PortBasis ℚ φ ι) (ports : PortSettings ℚ)
    (pivots : ℕ → ℕ)
    (separation : separated (PortBasis.speedPorts ports).length pivots
      ((basis.map (Approx.exact (u := u))).portSystem (ports.map Approx.exact)) = true)
    {c : ℕ} (c_lt : c < (PortBasis.speedPorts ports).length) :
    pivotRow (PortBasis.speedPorts ports).length
        (eliminatedAlong (PortBasis.speedPorts ports).length pivots
          ((basis.map (Computed.exact (u := u))).portSystem (ports.map Computed.exact)) c) c =
      pivots c :=
  pivotRow_of_separated u_nonneg separation c_lt
    ((enclosesKeeps u_nonneg).eliminatedAlong _ pivots
      ((enclosesKeeps u_nonneg).portSystem encloses_exact basis ports) c)

/-- A computation an approximation encloses is within its error of the exact value. -/
private theorem superposed_close {exact : ℚ} {approx : Approx u} {computed : Computed u}
    (value : approx.value = exact) (encloses : Encloses computed approx)
    (sound : approx.sound = true) : ∀ z ∈ computed.values, |z - (exact : ℝ)| ≤ approx.error := by
  rw [← value]
  exact encloses.bound sound

/-- **Every velocity the function may compute is within its bound.** -/
theorem speedVelocityAlong_close (u_nonneg : 0 ≤ u) (basis : PortBasis ℚ φ ι)
    (ports : PortSettings ℚ) (pivots : ℕ → ℕ) (face : φ)
    (sound : ((basis.map (Approx.exact (u := u))).speedVelocityAlong (ports.map Approx.exact)
      pivots face).sound = true) :
    ∀ z ∈ ((basis.map (Computed.exact (u := u))).speedVelocityAlong (ports.map Computed.exact)
        pivots face).values,
      |z - (basis.speedVelocityAlong ports pivots face : ℝ)| ≤
        ((basis.map (Approx.exact (u := u))).speedVelocityAlong (ports.map Approx.exact) pivots
          face).error := by
  have value := valueKeeps.speedVelocityAlong (f := id) (g := Approx.exact (u := u))
    (fun _ => rfl) basis ports pivots face
  rw [PortBasis.map_id, PortSettings.map_id] at value
  exact superposed_close value
    ((enclosesKeeps u_nonneg).speedVelocityAlong encloses_exact basis ports pivots face) sound

/-- **Every pressure the function may compute is within its bound.** -/
theorem speedPressureAlong_close (u_nonneg : 0 ≤ u) (basis : PortBasis ℚ φ ι)
    (ports : PortSettings ℚ) (pivots : ℕ → ℕ) (site : ι)
    (sound : ((basis.map (Approx.exact (u := u))).speedPressureAlong (ports.map Approx.exact)
      pivots site).sound = true) :
    ∀ z ∈ ((basis.map (Computed.exact (u := u))).speedPressureAlong (ports.map Computed.exact)
        pivots site).values,
      |z - (basis.speedPressureAlong ports pivots site : ℝ)| ≤
        ((basis.map (Approx.exact (u := u))).speedPressureAlong (ports.map Approx.exact) pivots
          site).error := by
  have value := valueKeeps.speedPressureAlong (f := id) (g := Approx.exact (u := u))
    (fun _ => rfl) basis ports pivots site
  rw [PortBasis.map_id, PortSettings.map_id] at value
  exact superposed_close value
    ((enclosesKeeps u_nonneg).speedPressureAlong encloses_exact basis ports pivots site) sound

/-- **Every flux the function may compute is within its bound.** -/
theorem speedFluxAlong_close (u_nonneg : 0 ≤ u) (basis : PortBasis ℚ φ ι)
    (ports : PortSettings ℚ) (pivots : ℕ → ℕ) (port : ℕ)
    (sound : ((basis.map (Approx.exact (u := u))).speedFluxAlong (ports.map Approx.exact)
      pivots port).sound = true) :
    ∀ z ∈ ((basis.map (Computed.exact (u := u))).speedFluxAlong (ports.map Computed.exact)
        pivots port).values,
      |z - (basis.speedFluxAlong ports pivots port : ℝ)| ≤
        ((basis.map (Approx.exact (u := u))).speedFluxAlong (ports.map Approx.exact) pivots
          port).error := by
  have value := valueKeeps.speedFluxAlong (f := id) (g := Approx.exact (u := u))
    (fun _ => rfl) basis ports pivots port
  rw [PortBasis.map_id, PortSettings.map_id] at value
  exact superposed_close value
    ((enclosesKeeps u_nonneg).speedFluxAlong encloses_exact basis ports pivots port) sound

/-- **Every mean speed the function may compute is within its bound.** -/
theorem speedMeanAlong_close (u_nonneg : 0 ≤ u) (basis : PortBasis ℚ φ ι)
    (ports : PortSettings ℚ) (pivots : ℕ → ℕ) (port : ℕ)
    (sound : ((basis.map (Approx.exact (u := u))).speedMeanAlong (ports.map Approx.exact)
      pivots port).sound = true) :
    ∀ z ∈ ((basis.map (Computed.exact (u := u))).speedMeanAlong (ports.map Computed.exact)
        pivots port).values,
      |z - (basis.speedMeanAlong ports pivots port : ℝ)| ≤
        ((basis.map (Approx.exact (u := u))).speedMeanAlong (ports.map Approx.exact) pivots
          port).error := by
  have value := valueKeeps.speedMeanAlong (f := id) (g := Approx.exact (u := u))
    (fun _ => rfl) basis ports pivots port
  rw [PortBasis.map_id, PortSettings.map_id] at value
  exact superposed_close value
    ((enclosesKeeps u_nonneg).speedMeanAlong encloses_exact basis ports pivots port) sound

/-- **The error of a port's pressure before its last rounding**: of a weight `w` computed within
`e`, rounded to binary32, and multiplied by the scale `s` in binary64. -/
def weightPressureError (w e s : ℚ) : ℚ :=
  Approx.rounded binary64Unit (w * s) (Approx.rounded (1 / 2 ^ 24) w e * |s|)

/-- **A weight rounded to binary32 and scaled is within its error**: for a weight `x` within `e`
of `w`, `y` its binary32 rounding, and `z` the binary64 rounding of `y s`. -/
theorem portPressure_twice_rounded {w e s : ℚ} {x y z : ℝ} (close : |x - w| ≤ e)
    (rounded : |y - x| ≤ 1 / 2 ^ 24 * |x|) (scaled : |z - y * s| ≤ 1 / 2 ^ 53 * |y * s|) :
    |z - ((w * s : ℚ) : ℝ)| ≤ weightPressureError w e s := by
  have first : |y - w| ≤ Approx.rounded (1 / 2 ^ 24) w e :=
    within_rounded (by norm_num) close (by
      simp only [Computed.within, Set.mem_ofPred_eq]
      push_cast
      exact rounded)
  refine within_rounded (by norm_num [binary64Unit]) ?_ (result := y * s) ?_
  · push_cast
    rw [← sub_mul, abs_mul]
    exact mul_le_mul_of_nonneg_right first (abs_nonneg _)
  · simp only [Computed.within, Set.mem_ofPred_eq, binary64Unit]
    push_cast
    exact scaled

end Bound

/-! ## The contract -/

namespace PortFlowBuffers

section Outputs

variable {K : Type*} [Inhabited K] [Add K] [Sub K] [Mul K] [Div K] [Zero K] [NatCast K] [Max K]
  [Neg K] (s : Shape) (buffers : PortFlowBuffers K) (pivots : ℕ → ℕ)

/-- **The outputs of the superposition on flat buffers**: the velocity, the pressure, and each
port's pressure, flux, and mean speed. -/
def superposed : Array K × Array K × Array K × Array K × Array K :=
  let basis := buffers.basis s
  let ports := buffers.settings
  (indexBuffer s.faceTotal (basis.superposedVelocity ports pivots),
    indexBuffer s.siteTotal (basis.superposedPressure ports pivots),
    indexBuffer ports.count (basis.superposedPortPressure ports pivots),
    indexBuffer ports.count (basis.superposedFlux ports pivots),
    indexBuffer ports.count (basis.superposedMeanSpeed ports pivots))

end Outputs

variable (s : Shape) (buffers : PortFlowBuffers ℚ) (pivots : ℕ → ℕ)

/-- **The held basis in approximations**, every value of it exact. -/
def approxHeld : PortBasis (Approx binary64Unit) ℕ ℕ :=
  ((buffers.basis s).held buffers.settings).map Approx.exact

/-- **The speed ports alone in approximations.** -/
def approxReleased : PortSettings (Approx binary64Unit) :=
  buffers.settings.released.map Approx.exact

/-- **The bound of a port's pressure before its last rounding.** A pressure port's weight is
exact in binary32, and a speed port's is within the bound of its approximation. -/
def superposedPressureError (port : ℕ) : ℚ :=
  let error := if buffers.speed[port]! then
      ((buffers.approxHeld s).weightAlong buffers.approxReleased pivots port).error
    else 0
  weightPressureError ((buffers.basis s).superposedWeight buffers.settings pivots port) error
    buffers.pressureScale

/-- **The approximations of the superposition's outputs**, but the ports' pressures: the
velocity, the pressure, the fluxes, and the mean speeds. -/
def approxSuperposed : Array (Approx binary64Unit) × Array (Approx binary64Unit) ×
    Array (Approx binary64Unit) × Array (Approx binary64Unit) :=
  let basis := buffers.approxHeld s
  let ports := buffers.approxReleased
  (indexBuffer s.faceTotal (basis.speedVelocityAlong ports pivots),
    indexBuffer s.siteTotal (basis.speedPressureAlong ports pivots),
    indexBuffer ports.count (basis.speedFluxAlong ports pivots),
    indexBuffer ports.count (basis.speedMeanAlong ports pivots))

/-- **Whether the buffers' bounds hold**: the pivots of the held system are separated, and the
bound of every output holds. -/
def superpositionSound : Bool :=
  let (velocity, pressure, flux, mean) := buffers.approxSuperposed s pivots
  separated (PortBasis.speedPorts buffers.settings).length pivots
      ((buffers.approxHeld s).portSystem buffers.approxReleased) &&
    (PortBasis.speedPorts buffers.settings).all (fun port =>
      ((buffers.approxHeld s).weightAlong buffers.approxReleased pivots port).sound) &&
    (velocity ++ pressure ++ flux ++ mean).all (·.sound)

end PortFlowBuffers

/-- **The bounds of the superposition of port flows**, the tolerance of each output's exact value
and the bound of its computation in binary64: of the velocity, the pressure, and each port's
pressure, flux, and mean speed. -/
def superpositionBounds (s : Shape) (buffers : PortFlowBuffers ℚ) (pivots : ℕ → ℕ) :
    Array ℚ × Array ℚ × Array ℚ × Array ℚ × Array ℚ :=
  let (velocity, pressure, flux, mean) := buffers.approxSuperposed s pivots
  let tolerances := fun (values : Array (Approx binary64Unit)) =>
    values.map fun value => pressureTolerance value.value value.error
  (tolerances velocity, tolerances pressure,
    indexBuffer buffers.value.size fun port =>
      pressureTolerance ((buffers.basis s).superposedPortPressure buffers.settings pivots port)
        (buffers.superposedPressureError s pivots port),
    tolerances flux, tolerances mean)

/-- **The contract of the superposition of port flows.** The host computes it for every backend,
in binary64, and returns binary32. -/
def portSuperpositionContract : KernelContract where
  kernel := "port_superposition"
  specification := ``MicroSimulator.Flow.Kernels.PortBasis.superposedVelocity
  sources := [⟨"cpu", "cpp/core/flow_grid.hpp", "superpose_port_flows", 24⟩]
  arguments := portFlowContract.arguments
  outputs := [
    ⟨"velocity", .faces, 1⟩, ⟨"pressure", .sites, 1⟩, ⟨"port_pressure", .list, 1⟩,
    ⟨"port_flux", .list, 1⟩, ⟨"port_mean_speed", .list, 1⟩]

end Flow.Kernels

end MicroSimulator
