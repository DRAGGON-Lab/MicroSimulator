module

public import MicroSimulator.Flow.Kernels.Ports.Combination.Contract /- PortFlowBuffers,
portFlowContract -/
public import MicroSimulator.Flow.Kernels.Ports.Elimination.Spec /- pivotRow_eq_of_greatest -/
public import Mathlib.Algebra.Order.Round /- ⌈q⌉ -/
public import Mathlib.Basic.Real.Basic /- ℝ -/
public import Mathlib.Data.Rat.Floor /- the floor of ℚ -/
public import Mathlib.Tactic.Ring /- ring_nf -/
public import Mathlib.Tactic.NormNum /- norm_num -/
public import Mathlib.Data.Rat.Cast.Lemmas /- the cast of a power -/
public import Mathlib.Data.Rat.Cast.Order /- (q : ℝ) ≤ (r : ℝ) -/

/-!
# The contract of the elimination of the speed ports

Where two or more ports carry a stated mean speed, `combine_port_flows` finds their pressures by
the elimination of `Flow.Kernels.eliminatedAlong`, and reports every port's pressure in pascal,
`Flow.Kernels.PortBasis.portPressureAlong`. It is host code that every backend shares, so the
contract names the CPU's function alone. Its buffers are those of the combination of port flows,
`PortFlowBuffers`, and its output is the pressure of every port. The function computes in
binary64 from binary32 velocities and values and binary64 areas and scale, and rounds each
pressure to binary32.

## The pivots

The function chooses each pivot by comparing the magnitudes of rounded entries, and the
specification takes the pivots as an input. The oracle takes the pivots `pivotRow` chooses from
the exact stages of the elimination, and refuses a case in which the magnitude of an entry from
the diagonal down is not clear of its pivot's, by `clearOf`, or in which the bounds below do not
separate them: at each column, the pivot's magnitude less its bound must exceed every other
entry's magnitude plus its bound, `separated`. Then the function chooses the same pivots from
every value its rounding may give, `pivotRow_of_separated`, and with those pivots the weights of
`Ports` are the weights along them, `portPressure_eq_portPressureAlong` of
`Flow.Kernels.Ports.Elimination.Bridge`. In exact arithmetic the pivots change nothing, since any
pivots from the diagonal down with entries that are not zero solve the system; what they change is
the rounding, and so the bound is stated along the pivots the function takes.

## The bound

The function is Gauss-Jordan elimination: it clears each column above the diagonal as well as
below it, and divides once at the end. The classical bound of Gaussian elimination, a computed
solution of `(A + ΔA) x̂ = b` with `|ΔA| ≤ γ_{3n} |L̂| |Û|` (Higham 2002, theorem 9.4), is a bound
of the factorization and its two triangular solves, and Gauss-Jordan elimination has no backward
error bound of that form; its forward error is comparable with that of Gaussian elimination with
partial pivoting (Peters and Wilkinson 1975; Higham 2002, section 14.4). Converting a backward
error into a forward one would also need the system's condition. The contract instead bounds
the forward error directly and exactly for each case, by a rigorous running error analysis
(Higham 2002, section 3.3) that the oracle evaluates over `ℚ`.

An `Approx` is an exact value, a bound on the error of computing it, and whether the bound holds.
Each operation of the specification, evaluated on approximations, propagates the bounds of its
operands to that of its exact result and adds its own rounding:

* a sum or a difference, `e_x + e_y`;
* a product, `|x| e_y + |y| e_x + e_x e_y`;
* a quotient, `(|y| e_x + |x| e_y) / ((|y| - e_y) |y|)`, which holds only where `e_y < |y|`;
* and then the rounding, so that the bound of the result `t` is `e (1 + u) + u |t|`, rounded up
  to a dyadic of forty significant bits; a magnitude, a negation, and a maximum add nothing, and
  an input is exact.

A `Computed` value is the set of values a computation may return in the standard model of
floating-point arithmetic, in which every operation returns some value within `u |t|` of its
exact result `t` on the values it is handed (Higham 2002, section 2.2). Taking every such value
covers rounding to nearest and a product fused into the subtraction that follows it, which
rounds once and is the case of the product returned exactly; the compiler may fuse either way.
`enclosesKeeps` proves that every operation keeps the bound, and through `Keeps` the bound holds
through `portSystem`, `eliminatedAlong`, and `weightAlong`: every pressure the function may
compute in binary64, `u = 2⁻⁵³`, is within the approximation's bound `E` of the exact pressure,
`portPressure_close`. The model counts a magnitude, a negation, a maximum, and the number of a
port's faces as exact, as the function's `std::abs`, its comparisons, and its count below `2⁵³`
are, and takes no value out of the normal range of binary64; the fixture's values are within a
few powers of two of one.

## The tolerance

The pressure in binary64 is rounded to binary32 once, `u = 2⁻²⁴`. A value within `E` of the
exact pressure `π s` is then within `u (|π s| + E) + E` of it, which is within `γ₁ B` for the
tolerance

  `B = |π s| + 2²⁵ E`,

rounded up, `binary32_close`: the contract states the pressure in binary32, `p = 24`, with
`k = 1`, and the fixture's bound is `B`. `portPressure_within_tolerance` holds every pressure the
function may report to it. In the fixture `E` is from `2⁻⁵²` to `2⁻⁴²` of `|π s|`, far below
the rounding to binary32, and `B` is a dyadic of at most forty-one significant bits, which the
engine's test reads exactly.

The oracle refuses a case with fewer than two speed ports, which the combination's contract
holds; a pivot that is zero, where the function stops with an error; and a case whose bounds do
not hold or do not separate the pivots.
-/

@[expose] public section

namespace MicroSimulator

namespace Flow.Kernels

open Engine

variable {K L φ ι : Type*}

/-- **A port flow basis in another arithmetic**: every value of the basis mapped by `f`. -/
def PortBasis.map (f : K → L) (basis : PortBasis K φ ι) : PortBasis L φ ι where
  velocity port face := f (basis.velocity port face)
  pressure port site := f (basis.pressure port site)
  driven := basis.driven.map fun driven => (fun face => f (driven.1 face),
    fun site => f (driven.2 site))
  faces := basis.faces
  signedArea port := f (basis.signedArea port)
  pressureScale := f basis.pressureScale

/-- **What the ports hold in another arithmetic**: every value mapped by `f`. -/
def PortSettings.map (f : K → L) (ports : PortSettings K) : PortSettings L where
  count := ports.count
  speed := ports.speed
  value port := f (ports.value port)

end Flow.Kernels

namespace Flow.Kernels

open Engine Flow.Kernels

/-! ## Two arithmetics -/

/-- **A rational rounded up** to a dyadic of about forty significant bits, which keeps the
denominators of the bounds small. Any shift rounds up; the one taken scales the rational to about
`2⁴⁰`. -/
def roundUp (q : ℚ) : ℚ :=
  let shift : ℤ := 40 - ((Nat.log2 q.num.natAbs : ℤ) - Nat.log2 q.den)
  (⌈q * 2 ^ shift⌉ : ℚ) / 2 ^ shift

/-- **Rounding up does not lower a rational.** -/
theorem le_roundUp (q : ℚ) : q ≤ roundUp q := by
  unfold roundUp
  have positive : (0 : ℚ) < 2 ^ (40 - ((Nat.log2 q.num.natAbs : ℤ) - Nat.log2 q.den)) :=
    zpow_pos two_pos _
  rw [le_div_iff₀ positive]
  exact Int.le_ceil _

/-- **An exact value and a bound on the error of computing it**, in arithmetic of unit roundoff
`u`, and whether the bound holds: a quotient's bound holds only where its divisor's error is
below the divisor's magnitude. -/
structure Approx (u : ℚ) where
  /-- the exact value -/
  value : ℚ
  /-- the bound on the error of a computed value -/
  error : ℚ
  /-- whether the bound holds -/
  sound : Bool

namespace Approx

variable {u : ℚ}

/-- **The error of a rounded result** of exact value `t`, whose operands' errors bring the
unrounded result within `e` of it: `e (1 + u) + u |t|`, rounded up. -/
def rounded (u t e : ℚ) : ℚ :=
  roundUp (e * (1 + u) + u * |t|)

/-- **An exact input**, with no error. -/
def exact (q : ℚ) : Approx u := ⟨q, 0, true⟩

instance : Add (Approx u) :=
  ⟨fun x y => ⟨x.value + y.value, rounded u (x.value + y.value) (x.error + y.error),
    x.sound && y.sound⟩⟩

instance : Sub (Approx u) :=
  ⟨fun x y => ⟨x.value - y.value, rounded u (x.value - y.value) (x.error + y.error),
    x.sound && y.sound⟩⟩

instance : Mul (Approx u) :=
  ⟨fun x y => ⟨x.value * y.value,
    rounded u (x.value * y.value) (|x.value| * y.error + |y.value| * x.error + x.error * y.error),
    x.sound && y.sound⟩⟩

instance : Div (Approx u) :=
  ⟨fun x y => ⟨x.value / y.value,
    rounded u (x.value / y.value)
      ((|y.value| * x.error + |x.value| * y.error) / ((|y.value| - y.error) * |y.value|)),
    x.sound && y.sound && decide (y.error < |y.value|)⟩⟩

instance : Neg (Approx u) := ⟨fun x => ⟨-x.value, x.error, x.sound⟩⟩

instance : Max (Approx u) :=
  ⟨fun x y => ⟨max x.value y.value, max x.error y.error, x.sound && y.sound⟩⟩

instance : Zero (Approx u) := ⟨exact 0⟩

instance : NatCast (Approx u) := ⟨fun n => exact n⟩

end Approx

/-- **The values a computation may return** in arithmetic of unit roundoff `u`, in which every
operation returns some value within `u |t|` of its exact result `t` on the values it is handed,
the standard model of floating-point arithmetic (Higham 2002, section 2.2). A magnitude, a
negation, and a maximum are exact, and so is a count. -/
structure Computed (u : ℚ) where
  /-- the values the computation may return -/
  values : Set ℝ

namespace Computed

variable {u : ℚ}

/-- **The values within rounding of `t`.** -/
def within (u : ℚ) (t : ℝ) : Set ℝ := {z | |z - t| ≤ u * |t|}

/-- **An exact input.** -/
def exact (q : ℚ) : Computed u := ⟨{(q : ℝ)}⟩

instance : Add (Computed u) :=
  ⟨fun x y => ⟨{z | ∃ a ∈ x.values, ∃ b ∈ y.values, z ∈ within u (a + b)}⟩⟩

instance : Sub (Computed u) :=
  ⟨fun x y => ⟨{z | ∃ a ∈ x.values, ∃ b ∈ y.values, z ∈ within u (a - b)}⟩⟩

instance : Mul (Computed u) :=
  ⟨fun x y => ⟨{z | ∃ a ∈ x.values, ∃ b ∈ y.values, z ∈ within u (a * b)}⟩⟩

instance : Div (Computed u) :=
  ⟨fun x y => ⟨{z | ∃ a ∈ x.values, ∃ b ∈ y.values, z ∈ within u (a / b)}⟩⟩

instance : Neg (Computed u) := ⟨fun x => ⟨{z | ∃ a ∈ x.values, z = -a}⟩⟩

instance : Max (Computed u) :=
  ⟨fun x y => ⟨{z | ∃ a ∈ x.values, ∃ b ∈ y.values, z = max a b}⟩⟩

instance : Zero (Computed u) := ⟨⟨{0}⟩⟩

instance : NatCast (Computed u) := ⟨fun n => ⟨{(n : ℝ)}⟩⟩

/-- One computation is below another where every value of the first is below every value of the
second. -/
instance : LT (Computed u) := ⟨fun x y => ∀ a ∈ x.values, ∀ b ∈ y.values, a < b⟩

noncomputable instance : DecidableRel (α := Computed u) (· < ·) := fun _ _ => Classical.dec _

end Computed

/-! ## Relations the operations keep -/

/-- **A relation that every operation keeps**: related operands give related results. -/
structure Keeps {K L : Type*} [Add K] [Sub K] [Mul K] [Div K] [Zero K] [NatCast K] [Max K]
    [Neg K] [Add L] [Sub L] [Mul L] [Div L] [Zero L] [NatCast L] [Max L] [Neg L]
    (R : K → L → Prop) : Prop where
  /-- sums of related values are related -/
  add {x x' y y'} : R x x' → R y y' → R (x + y) (x' + y')
  /-- differences of related values are related -/
  sub {x x' y y'} : R x x' → R y y' → R (x - y) (x' - y')
  /-- products of related values are related -/
  mul {x x' y y'} : R x x' → R y y' → R (x * y) (x' * y')
  /-- quotients of related values are related -/
  div {x x' y y'} : R x x' → R y y' → R (x / y) (x' / y')
  /-- negations of related values are related -/
  neg {x x'} : R x x' → R (-x) (-x')
  /-- maxima of related values are related -/
  max {x x' y y'} : R x x' → R y y' → R (max x y) (max x' y')
  /-- the zeros are related -/
  zero : R 0 0
  /-- the counts are related -/
  natCast (n : ℕ) : R n n

section Keeps

variable {K L M φ ι : Type*} [Add K] [Sub K] [Mul K] [Div K] [Zero K] [NatCast K] [Max K] [Neg K]
  [Add L] [Sub L] [Mul L] [Div L] [Zero L] [NatCast L] [Max L] [Neg L]
  {R : K → L → Prop} (keeps : Keeps R)

include keeps

/-- **A related flux.** -/
theorem Keeps.portFlux (faces : List φ) {a : K} {a' : L} (area : R a a') {v : φ → K}
    {v' : φ → L} (velocity : ∀ face, R (v face) (v' face)) :
    R (Flow.Kernels.portFlux faces a v) (Flow.Kernels.portFlux faces a' v') := by
  have folded : ∀ (l : List φ) (s : K) (s' : L), R s s' →
      R (l.foldl (fun sum face => sum + v face) s)
        (l.foldl (fun sum face => sum + v' face) s') := by
    intro l
    induction l with
    | nil => exact fun _ _ related => related
    | cons face l step => exact fun _ _ related => step _ _ (keeps.add related (velocity face))
  exact keeps.mul (folded faces 0 0 keeps.zero) area

/-- **A related magnitude.** -/
theorem Keeps.magnitude {x : K} {x' : L} (related : R x x') :
    R (Engine.magnitude x) (Engine.magnitude x') :=
  keeps.max related (keeps.neg related)

/-- **A related open area.** -/
theorem Keeps.openArea (faces : List φ) {a : K} {a' : L} (area : R a a') :
    R (Flow.Kernels.openArea faces a) (Flow.Kernels.openArea faces a') :=
  keeps.mul (keeps.magnitude area) (keeps.natCast _)

variable {f : M → K} {g : M → L} (mapped : ∀ q, R (f q) (g q)) (basis : PortBasis M φ ι)
  (ports : PortSettings M)

include mapped

/-- **A related held flux**, of a basis and settings mapped into two arithmetics. -/
theorem Keeps.heldFlux (port : ℕ) :
    R ((basis.map f).heldFlux (ports.map f) port) ((basis.map g).heldFlux (ports.map g) port) := by
  have flux : ∀ (k : ℕ) (v : φ → M), R
      (Flow.Kernels.portFlux (basis.faces port) (f (basis.signedArea port)) fun face => f (v face))
      (Flow.Kernels.portFlux (basis.faces port) (g (basis.signedArea port))
        fun face => g (v face)) :=
    fun _ v => keeps.portFlux _ (mapped _) fun face => mapped (v face)
  have folded : ∀ (l : List ℕ) (s : K) (s' : L), R s s' →
      R (l.foldl (fun held other =>
          if ports.speed other then held
          else held + f (ports.value other) / f basis.pressureScale *
            Flow.Kernels.portFlux (basis.faces port) (f (basis.signedArea port))
              fun face => f (basis.velocity other face)) s)
        (l.foldl (fun held other =>
          if ports.speed other then held
          else held + g (ports.value other) / g basis.pressureScale *
            Flow.Kernels.portFlux (basis.faces port) (g (basis.signedArea port))
              fun face => g (basis.velocity other face)) s') := by
    intro l
    induction l with
    | nil => exact fun _ _ related => related
    | cons k l step =>
      intro s s' related
      simp only [List.foldl_cons]
      apply step
      split_ifs
      · exact related
      · exact keeps.add related (keeps.mul (keeps.div (mapped _) (mapped _))
          (flux k (basis.velocity k)))
  unfold PortBasis.heldFlux
  apply folded
  simp only [PortBasis.map]
  cases basis.driven with
  | none => exact keeps.zero
  | some driven => exact flux 0 driven.1

/-- **A related port system.** -/
theorem Keeps.portSystem (row column : ℕ) :
    R ((basis.map f).portSystem (ports.map f) row column)
      ((basis.map g).portSystem (ports.map g) row column) := by
  dsimp only [PortBasis.portSystem]
  by_cases column_lt : column < (PortBasis.speedPorts ports).length
  · rw [ite_eq_left (show column < (PortBasis.speedPorts (ports.map f)).length from column_lt),
      ite_eq_left (show column < (PortBasis.speedPorts (ports.map g)).length from column_lt)]
    exact keeps.portFlux _ (mapped _) fun _ => mapped _
  · rw [ite_eq_right (show ¬column < (PortBasis.speedPorts (ports.map f)).length from column_lt),
      ite_eq_right (show ¬column < (PortBasis.speedPorts (ports.map g)).length from column_lt)]
    exact keeps.sub (keeps.mul (mapped _) (keeps.openArea _ (mapped _)))
      (keeps.heldFlux mapped basis ports _)

omit mapped in
/-- **Related matrices stay related** through the first columns eliminated along any pivots. -/
theorem Keeps.eliminatedAlong (n : ℕ) (pivots : ℕ → ℕ) {a : ℕ → ℕ → K} {a' : ℕ → ℕ → L}
    (related : ∀ r e, R (a r e) (a' r e)) (columns : ℕ) :
    ∀ r e, R (Flow.Kernels.eliminatedAlong n pivots a columns r e)
      (Flow.Kernels.eliminatedAlong n pivots a' columns r e) := by
  induction columns with
  | zero => exact related
  | succ c step =>
    intro r e
    rw [Flow.Kernels.eliminatedAlong_succ, Flow.Kernels.eliminatedAlong_succ]
    have swapped : ∀ r e, R (swapRows (Flow.Kernels.eliminatedAlong n pivots a c) c (pivots c) r e)
        (swapRows (Flow.Kernels.eliminatedAlong n pivots a' c) c (pivots c) r e) := by
      intro r e
      unfold swapRows
      split_ifs <;> exact step _ _
    unfold eliminateColumnAt
    split_ifs
    · exact swapped r e
    · exact keeps.sub (swapped r e)
        (keeps.mul (keeps.div (swapped r c) (swapped c c)) (swapped c e))

/-- **A related weight along any pivots.** -/
theorem Keeps.weightAlong (pivots : ℕ → ℕ) (port : ℕ) :
    R ((basis.map f).weightAlong (ports.map f) pivots port)
      ((basis.map g).weightAlong (ports.map g) pivots port) := by
  have solved := keeps.eliminatedAlong (PortBasis.speedPorts ports).length pivots
    (keeps.portSystem mapped basis ports) (PortBasis.speedPorts ports).length
  dsimp only [PortBasis.weightAlong]
  by_cases speed : ports.speed port = true
  · rw [ite_eq_left (show (ports.map f).speed port = true from speed),
      ite_eq_left (show (ports.map g).speed port = true from speed)]
    exact keeps.div (solved _ _) (solved _ _)
  · rw [ite_eq_right (show ¬(ports.map f).speed port = true from speed),
      ite_eq_right (show ¬(ports.map g).speed port = true from speed)]
    exact keeps.div (mapped _) (mapped _)

/-- **A related pressure of a port along any pivots.** -/
theorem Keeps.portPressureAlong (pivots : ℕ → ℕ) (port : ℕ) :
    R ((basis.map f).portPressureAlong (ports.map f) pivots port)
      ((basis.map g).portPressureAlong (ports.map g) pivots port) :=
  keeps.mul (keeps.weightAlong mapped basis ports pivots port) (mapped _)

end Keeps

/-! ## The exact value -/

section Exact

variable {u : ℚ}

/-- **The value of an approximation is the exact computation.** -/
theorem valueKeeps : Keeps fun (q : ℚ) (a : Approx u) => a.value = q where
  add x y := by rw [← x, ← y]; rfl
  sub x y := by rw [← x, ← y]; rfl
  mul x y := by rw [← x, ← y]; rfl
  div x y := by rw [← x, ← y]; rfl
  neg x := by rw [← x]; rfl
  max x y := by rw [← x, ← y]; rfl
  zero := rfl
  natCast _ := rfl

/-- **The computation over `ℚ` cast to `ℝ` is the computation over `ℝ`.** -/
theorem castKeeps : Keeps fun (q : ℚ) (x : ℝ) => (q : ℝ) = x where
  add x y := by rw [← x, ← y]; push_cast; rfl
  sub x y := by rw [← x, ← y]; push_cast; rfl
  mul x y := by rw [← x, ← y]; push_cast; rfl
  div x y := by rw [← x, ← y]; push_cast; rfl
  neg x := by rw [← x]; push_cast; rfl
  max x y := by rw [← x, ← y]; push_cast; rfl
  zero := by simp
  natCast _ := by simp

variable {φ ι : Type*}

/-- **A basis mapped by the identity is the basis.** -/
theorem PortBasis.map_id (basis : PortBasis ℚ φ ι) : basis.map id = basis := by
  cases basis
  simp [PortBasis.map, Option.map_id']

/-- **Settings mapped by the identity are the settings.** -/
theorem PortSettings.map_id (ports : PortSettings ℚ) : ports.map id = ports := rfl

/-- **The value of the approximation of a port's pressure** is the pressure along the pivots in
exact arithmetic. -/
theorem portPressureAlong_value (basis : PortBasis ℚ φ ι) (ports : PortSettings ℚ)
    (pivots : ℕ → ℕ) (port : ℕ) :
    ((basis.map (Approx.exact (u := u))).portPressureAlong (ports.map Approx.exact) pivots
      port).value = basis.portPressureAlong ports pivots port := by
  have related := valueKeeps.portPressureAlong (f := id) (g := Approx.exact (u := u))
    (fun _ => rfl) basis ports pivots port
  rwa [PortBasis.map_id, PortSettings.map_id] at related

/-- **The pressure along the pivots over `ℚ`, cast to `ℝ`, is the pressure over `ℝ`** of the
basis cast to `ℝ`, of which `Flow.Kernels.Ports.Elimination.Bridge` proves the speed ports carry
their speeds. -/
theorem portPressureAlong_cast (basis : PortBasis ℚ φ ι) (ports : PortSettings ℚ)
    (pivots : ℕ → ℕ) (port : ℕ) :
    ((basis.portPressureAlong ports pivots port : ℚ) : ℝ) =
      (basis.map (fun q : ℚ => (q : ℝ))).portPressureAlong (ports.map fun q : ℚ => (q : ℝ))
        pivots port := by
  have related := castKeeps.portPressureAlong (f := id) (g := fun q : ℚ => (q : ℝ))
    (fun _ => rfl) basis ports pivots port
  rwa [PortBasis.map_id, PortSettings.map_id] at related

end Exact

/-! ## The bound -/

section Bound

variable {u : ℚ}

/-- **An approximation encloses a computation**: the computation returns some value, and where
the approximation's bound holds, every value it may return is within the bound of the exact
value. -/
structure Encloses (x : Computed u) (a : Approx u) : Prop where
  /-- the computation returns some value -/
  nonempty : x.values.Nonempty
  /-- every value is within the bound of the exact value, where the bound holds -/
  bound : a.sound = true → ∀ z ∈ x.values, |z - a.value| ≤ a.error

/-- **A rounded result is within its error**: a value within rounding of a result within `e` of
`t` is within `e (1 + u) + u |t|` of `t`, rounded up. -/
private theorem within_rounded (u_nonneg : 0 ≤ u) {t e : ℚ} {result : ℝ}
    (close : |result - t| ≤ e) {z : ℝ} (z_within : z ∈ Computed.within u result) :
    |z - t| ≤ Approx.rounded u t e := by
  have rounded : ((e * (1 + u) + u * |t| : ℚ) : ℝ) ≤ (Approx.rounded u t e : ℝ) := by
    exact_mod_cast le_roundUp _
  push_cast at rounded
  have u_real : (0 : ℝ) ≤ u := by exact_mod_cast u_nonneg
  have magnitude : |result| ≤ |(t : ℝ)| + e := by
    have := abs_sub_abs_le_abs_sub result t
    linarith
  have step : |z - t| ≤ |z - result| + |result - t| := abs_sub_le z result t
  have rounding : |z - result| ≤ u * |result| := z_within
  nlinarith

/-- The parts of a sum of approximations. -/
private theorem Approx.add_def (x y : Approx u) :
    x + y = ⟨x.value + y.value, Approx.rounded u (x.value + y.value) (x.error + y.error),
      x.sound && y.sound⟩ := rfl

/-- The parts of a difference of approximations. -/
private theorem Approx.sub_def (x y : Approx u) :
    x - y = ⟨x.value - y.value, Approx.rounded u (x.value - y.value) (x.error + y.error),
      x.sound && y.sound⟩ := rfl

/-- The parts of a product of approximations. -/
private theorem Approx.mul_def (x y : Approx u) :
    x * y = ⟨x.value * y.value, Approx.rounded u (x.value * y.value)
      (|x.value| * y.error + |y.value| * x.error + x.error * y.error), x.sound && y.sound⟩ := rfl

/-- The parts of a quotient of approximations. -/
private theorem Approx.div_def (x y : Approx u) :
    x / y = ⟨x.value / y.value, Approx.rounded u (x.value / y.value)
      ((|y.value| * x.error + |x.value| * y.error) / ((|y.value| - y.error) * |y.value|)),
      x.sound && y.sound && decide (y.error < |y.value|)⟩ := rfl

/-- A binary operation of computations returns a value where both operands do. -/
private theorem within_nonempty (u_nonneg : 0 ≤ u) {x y : Computed u} (op : ℝ → ℝ → ℝ)
    (x_nonempty : x.values.Nonempty) (y_nonempty : y.values.Nonempty) :
    ({z | ∃ a ∈ x.values, ∃ b ∈ y.values, z ∈ Computed.within u (op a b)} : Set ℝ).Nonempty := by
  obtain ⟨a, a_mem⟩ := x_nonempty
  obtain ⟨b, b_mem⟩ := y_nonempty
  refine ⟨op a b, a, a_mem, b, b_mem, ?_⟩
  simp only [Computed.within, Set.mem_ofPred_eq, sub_self, abs_zero]
  have : (0 : ℝ) ≤ u := by exact_mod_cast u_nonneg
  positivity

/-- **Every operation keeps an enclosure**, in arithmetic of unit roundoff `u`: the bounds of
`Approx` are the forward error bounds of the standard model, a sum's and a difference's
`e_x + e_y`, a product's `|x| e_y + |y| e_x + e_x e_y`, a quotient's
`(|y| e_x + |x| e_y) / ((|y| - e_y) |y|)` where `e_y < |y|`, each grown by the rounding of the
result, and a magnitude, a negation, and a maximum are exact. -/
theorem enclosesKeeps (u_nonneg : 0 ≤ u) : Keeps (Encloses (u := u)) where
  add {x x' y y'} xe ye := by
    refine ⟨within_nonempty u_nonneg (· + ·) xe.nonempty ye.nonempty, ?_⟩
    intro sound z ⟨a, a_mem, b, b_mem, z_within⟩
    rw [Approx.add_def, Bool.and_eq_true] at sound
    have ea := xe.bound sound.1 a a_mem
    have eb := ye.bound sound.2 b b_mem
    rw [Approx.add_def]
    refine within_rounded u_nonneg ?_ z_within
    push_cast
    calc |a + b - (x'.value + y'.value)| = |(a - x'.value) + (b - y'.value)| := by ring_nf
      _ ≤ |a - x'.value| + |b - y'.value| := abs_add_le _ _
      _ ≤ _ := add_le_add ea eb
  sub {x x' y y'} xe ye := by
    refine ⟨within_nonempty u_nonneg (· - ·) xe.nonempty ye.nonempty, ?_⟩
    intro sound z ⟨a, a_mem, b, b_mem, z_within⟩
    rw [Approx.sub_def, Bool.and_eq_true] at sound
    have ea := xe.bound sound.1 a a_mem
    have eb := ye.bound sound.2 b b_mem
    rw [Approx.sub_def]
    refine within_rounded u_nonneg ?_ z_within
    push_cast
    calc |a - b - (x'.value - y'.value)| = |(a - x'.value) - (b - y'.value)| := by ring_nf
      _ ≤ |a - x'.value| + |b - y'.value| := abs_sub _ _
      _ ≤ _ := add_le_add ea eb
  mul {x x' y y'} xe ye := by
    refine ⟨within_nonempty u_nonneg (· * ·) xe.nonempty ye.nonempty, ?_⟩
    intro sound z ⟨a, a_mem, b, b_mem, z_within⟩
    rw [Approx.mul_def, Bool.and_eq_true] at sound
    have ea := xe.bound sound.1 a a_mem
    have eb := ye.bound sound.2 b b_mem
    rw [Approx.mul_def]
    refine within_rounded u_nonneg ?_ z_within
    push_cast
    have ex : (0 : ℝ) ≤ x'.error := (abs_nonneg _).trans ea
    calc |a * b - x'.value * y'.value| =
          |(a - x'.value) * (b - y'.value) + (a - x'.value) * y'.value +
            x'.value * (b - y'.value)| := by ring_nf
      _ ≤ |a - x'.value| * |b - y'.value| + |a - x'.value| * |(y'.value : ℝ)| +
            |(x'.value : ℝ)| * |b - y'.value| := by
          refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans ?_) ?_) <;>
            simp [abs_mul]
      _ ≤ x'.error * y'.error + x'.error * |(y'.value : ℝ)| + |(x'.value : ℝ)| * y'.error := by
          gcongr
      _ = _ := by ring
  div {x x' y y'} xe ye := by
    refine ⟨within_nonempty u_nonneg (· / ·) xe.nonempty ye.nonempty, ?_⟩
    intro sound z ⟨a, a_mem, b, b_mem, z_within⟩
    rw [Approx.div_def, Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_iff] at sound
    obtain ⟨⟨x_sound, y_sound⟩, below⟩ := sound
    have ea := xe.bound x_sound a a_mem
    have eb := ye.bound y_sound b b_mem
    rw [Approx.div_def]
    refine within_rounded u_nonneg ?_ z_within
    push_cast
    have below_real : (y'.error : ℝ) < |(y'.value : ℝ)| := by exact_mod_cast below
    have ex : (0 : ℝ) ≤ x'.error := (abs_nonneg _).trans ea
    have ey : (0 : ℝ) ≤ y'.error := (abs_nonneg _).trans eb
    have y_pos : 0 < |(y'.value : ℝ)| := by linarith
    have b_far : |(y'.value : ℝ)| - y'.error ≤ |b| := by
      have := abs_sub_abs_le_abs_sub (y'.value : ℝ) b
      rw [abs_sub_comm] at eb
      linarith
    have b_pos : 0 < |b| := by linarith
    have b_ne : b ≠ 0 := abs_pos.mp b_pos
    have y_ne : (y'.value : ℝ) ≠ 0 := abs_pos.mp y_pos
    have split : a / b - x'.value / y'.value =
        ((a - x'.value) * y'.value - x'.value * (b - y'.value)) / (b * y'.value) := by
      field_simp
      ring
    rw [split, abs_div, abs_mul]
    apply div_le_div₀ (by positivity)
    · calc |(a - x'.value) * y'.value - x'.value * (b - y'.value)|
          ≤ |a - x'.value| * |(y'.value : ℝ)| + |(x'.value : ℝ)| * |b - y'.value| := by
            refine (abs_sub _ _).trans ?_
            simp [abs_mul]
        _ ≤ x'.error * |(y'.value : ℝ)| + |(x'.value : ℝ)| * y'.error := by gcongr
        _ = _ := by ring
    · exact mul_pos (by linarith) y_pos
    · exact mul_le_mul_of_nonneg_right b_far (abs_nonneg _)
  neg {x x'} xe := by
    refine ⟨?_, ?_⟩
    · obtain ⟨a, a_mem⟩ := xe.nonempty
      exact ⟨-a, a, a_mem, rfl⟩
    · intro sound z ⟨a, a_mem, z_eq⟩
      have ea := xe.bound sound a a_mem
      change |z - ((-x'.value : ℚ) : ℝ)| ≤ x'.error
      rw [z_eq]
      push_cast
      rwa [show -a - -(x'.value : ℝ) = -(a - x'.value) by ring, abs_neg]
  max {x x' y y'} xe ye := by
    refine ⟨?_, ?_⟩
    · obtain ⟨a, a_mem⟩ := xe.nonempty
      obtain ⟨b, b_mem⟩ := ye.nonempty
      exact ⟨max a b, a, a_mem, b, b_mem, rfl⟩
    · intro sound z ⟨a, a_mem, b, b_mem, z_eq⟩
      change (x'.sound && y'.sound) = true at sound
      rw [Bool.and_eq_true] at sound
      have ea := xe.bound sound.1 a a_mem
      have eb := ye.bound sound.2 b b_mem
      change |z - ((max x'.value y'.value : ℚ) : ℝ)| ≤ ((max x'.error y'.error : ℚ) : ℝ)
      rw [z_eq]
      push_cast
      exact (abs_max_sub_max_le_max _ _ _ _).trans (max_le_max ea eb)
  zero := ⟨⟨0, rfl⟩, fun _ z z_mem => by
    rw [Set.mem_singleton_iff.mp z_mem]
    change |(0 : ℝ) - ((0 : ℚ) : ℝ)| ≤ ((0 : ℚ) : ℝ)
    simp⟩
  natCast n := ⟨⟨n, rfl⟩, fun _ z z_mem => by
    rw [Set.mem_singleton_iff.mp z_mem]
    change |(n : ℝ) - ((n : ℚ) : ℝ)| ≤ ((0 : ℚ) : ℝ)
    simp⟩

/-- **The pivots are separated** along given pivots, in the approximations of the stages of an
elimination of `n` rows: each pivot is from the diagonal down, and at each column the
magnitude of the pivot's entry less its error exceeds the magnitude of every other entry from
the diagonal down plus its error. -/
def separated (n : ℕ) (pivots : ℕ → ℕ) (a : ℕ → ℕ → Approx u) : Bool :=
  (List.range n).all fun c =>
    let stage := eliminatedAlong n pivots a c
    decide (c ≤ pivots c) && decide (pivots c < n) &&
      (List.range' c (n - c)).all fun r =>
        r == pivots c || ((stage r c).sound && (stage (pivots c) c).sound &&
          decide (|(stage r c).value| + (stage r c).error <
            |(stage (pivots c) c).value| - (stage (pivots c) c).error))

/-- **Rounding does not change a separated pivot**: where an approximation encloses a stage of
the elimination and the pivot of its column is separated, `pivotRow` chooses that pivot from
every value the computation may return. -/
theorem pivotRow_of_separated (u_nonneg : 0 ≤ u) {n : ℕ} {pivots : ℕ → ℕ}
    {a : ℕ → ℕ → Approx u} (separation : separated n pivots a = true) {c : ℕ} (c_lt : c < n)
    {stage : ℕ → ℕ → Computed u}
    (encloses : ∀ r e, Encloses (stage r e) (eliminatedAlong n pivots a c r e)) :
    pivotRow n stage c = pivots c := by
  unfold separated at separation
  rw [List.all_eq_true] at separation
  have at_c := separation c (List.mem_range.mpr c_lt)
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true,
    beq_iff_eq] at at_c
  obtain ⟨⟨p_ge, p_lt⟩, rows⟩ := at_c
  set p := pivots c
  set A := eliminatedAlong n pivots a c
  have magnitude := fun r => (enclosesKeeps u_nonneg).magnitude (encloses r c)
  -- the magnitude of an entry is within its error of the exact magnitude
  have bounds : ∀ r, (A r c).sound = true → ∀ z ∈ (Engine.magnitude (stage r c)).values,
      |z - (|((A r c).value : ℝ)|)| ≤ (A r c).error := by
    intro r sound z z_mem
    have close := (magnitude r).bound
      (by change ((A r c).sound && (A r c).sound) = true; simp [sound]) z z_mem
    change |z - ((max (A r c).value (-(A r c).value) : ℚ) : ℝ)| ≤
      ((max (A r c).error (A r c).error : ℚ) : ℝ) at close
    rwa [max_self, ← abs_eq_max_neg, Rat.cast_abs] at close
  -- every value of another row's magnitude is below every value of the pivot's
  have below : ∀ r, c ≤ r → r < n → r ≠ p → ∀ z ∈ (Engine.magnitude (stage r c)).values,
      ∀ w ∈ (Engine.magnitude (stage p c)).values, z < w := by
    intro r r_ge r_lt r_ne z z_mem w w_mem
    obtain ⟨⟨r_sound, p_sound⟩, gap⟩ :=
      (rows r (List.mem_range'.mpr ⟨r - c, by omega, by omega⟩)).resolve_left r_ne
    have z_close := abs_le.mp (bounds r r_sound z z_mem)
    have w_close := abs_le.mp (bounds p p_sound w w_mem)
    have gap_real : (|(A r c).value| + (A r c).error : ℝ) < |(A p c).value| - (A p c).error := by
      exact_mod_cast gap
    push_cast at z_close w_close gap_real
    linarith [z_close.2, w_close.1]
  apply Flow.Kernels.pivotRow_eq_of_greatest n stage p_ge p_lt
  · intro r r_ge r_lt
    exact below r r_ge (by omega) (by omega)
  · intro r r_gt r_lt above
    obtain ⟨w, w_mem⟩ := (magnitude p).nonempty
    obtain ⟨z, z_mem⟩ := (magnitude r).nonempty
    exact lt_asymm (above w w_mem z z_mem) (below r (by omega) r_lt (by omega) z z_mem w w_mem)

end Bound

/-! ## The pressures of the ports -/

section Pressure

variable {u : ℚ} {φ ι : Type*}

/-- An exact input encloses itself. -/
private theorem encloses_exact (q : ℚ) : Encloses (Computed.exact (u := u) q) (Approx.exact q) :=
  ⟨⟨q, rfl⟩, fun _ z z_mem => by
    rw [Set.mem_singleton_iff.mp z_mem]
    change |(q : ℝ) - (q : ℝ)| ≤ ((0 : ℚ) : ℝ)
    simp⟩

/-- **The pressure of a port is within its bound**, whatever the rounding. Where the pivots of
the approximation of the port system are separated and the bound of the port's pressure along
them holds, every pressure the engine's own elimination may compute for the port, with the
pivots it chooses from rounded values, is within that bound of the exact pressure along the
pivots. -/
theorem portPressure_close (u_nonneg : 0 ≤ u) (basis : PortBasis ℚ φ ι) (ports : PortSettings ℚ)
    (pivots : ℕ → ℕ)
    (separation : separated (PortBasis.speedPorts ports).length pivots
      ((basis.map (Approx.exact (u := u))).portSystem (ports.map Approx.exact)) = true)
    (port : ℕ)
    (sound : ((basis.map (Approx.exact (u := u))).portPressureAlong (ports.map Approx.exact)
      pivots port).sound = true) :
    ∀ z ∈ ((basis.map (Computed.exact (u := u))).portPressure (ports.map Computed.exact)
        port).values,
      |z - (basis.portPressureAlong ports pivots port : ℝ)| ≤
        ((basis.map (Approx.exact (u := u))).portPressureAlong (ports.map Approx.exact) pivots
          port).error := by
  have keeps := enclosesKeeps u_nonneg
  have system := keeps.portSystem encloses_exact basis ports
  have chosen : ∀ c < (PortBasis.speedPorts (ports.map (Computed.exact (u := u)))).length,
      pivotRow (PortBasis.speedPorts (ports.map (Computed.exact (u := u)))).length
        (eliminatedAlong (PortBasis.speedPorts (ports.map (Computed.exact (u := u)))).length
          pivots ((basis.map Computed.exact).portSystem (ports.map Computed.exact)) c) c =
        pivots c :=
    fun c c_lt => pivotRow_of_separated u_nonneg separation c_lt
      (keeps.eliminatedAlong (PortBasis.speedPorts ports).length pivots system c)
  rw [Flow.Kernels.portPressure_eq_portPressureAlong _ _ pivots chosen,
    ← portPressureAlong_value basis ports pivots port]
  exact (keeps.portPressureAlong encloses_exact basis ports pivots port).bound sound

/-- **The tolerance of a port's pressure**, `|π s| + 2²⁵ E` rounded up, for its exact pressure
`π s` and the bound `E` of its computation in binary64. -/
def pressureTolerance (exact error : ℚ) : ℚ :=
  roundUp (|exact| + 2 ^ 25 * error)

/-- **One rounding to binary32 stays within `γ₁` of the tolerance**: a value within `E` of the
exact `v`, rounded to binary32, is within `γ₁ (|v| + 2²⁵ E)` of `v`, `γ₁ = u / (1 - u)` for
`u = 2⁻²⁴`. -/
theorem binary32_close {v E : ℚ} {z y : ℝ} (close : |z - v| ≤ E)
    (rounded : |y - z| ≤ 1 / 2 ^ 24 * |z|) :
    |y - v| ≤ 1 / 2 ^ 24 / (1 - 1 / 2 ^ 24) * (pressureTolerance v E : ℝ) := by
  have tolerance : ((|v| + 2 ^ 25 * E : ℚ) : ℝ) ≤ (pressureTolerance v E : ℝ) := by
    exact_mod_cast le_roundUp _
  push_cast at tolerance
  have E_nonneg : (0 : ℝ) ≤ E := (abs_nonneg _).trans close
  have magnitude : |z| ≤ |(v : ℝ)| + E := by
    have := abs_sub_abs_le_abs_sub z v
    linarith
  have triangle : |y - v| ≤ |y - z| + |z - v| := abs_sub_le y z v
  have gamma : (1 : ℝ) / 2 ^ 24 / (1 - 1 / 2 ^ 24) * (|(v : ℝ)| + 2 ^ 25 * E) ≤
      1 / 2 ^ 24 / (1 - 1 / 2 ^ 24) * (pressureTolerance v E : ℝ) :=
    mul_le_mul_of_nonneg_left tolerance (by norm_num)
  have enough : (1 : ℝ) / 2 ^ 24 * (|(v : ℝ)| + E) + E ≤
      1 / 2 ^ 24 / (1 - 1 / 2 ^ 24) * (|(v : ℝ)| + 2 ^ 25 * E) := by
    have v_nonneg := abs_nonneg (v : ℝ)
    have gamma_eq : (1 : ℝ) / 2 ^ 24 / (1 - 1 / 2 ^ 24) = 1 / 16777215 := by norm_num
    rw [gamma_eq]
    linarith
  have rounding : 1 / 2 ^ 24 * |z| ≤ (1 : ℝ) / 2 ^ 24 * (|(v : ℝ)| + E) :=
    mul_le_mul_of_nonneg_left magnitude (by norm_num)
  linarith

/-- **The unit roundoff of binary64**, `2⁻⁵³`. -/
def binary64Unit : ℚ := 1 / 2 ^ 53

/-- **Every pressure the engine may report for a port is within its tolerance** of the exact
pressure along the pivots: computed in binary64 with the pivots it chooses from rounded values,
and rounded to binary32, it is within `γ₁ B` of the exact pressure, with `B` the tolerance of
the exact pressure and the bound of its approximation, in binary32. -/
theorem portPressure_within_tolerance (basis : PortBasis ℚ φ ι) (ports : PortSettings ℚ)
    (pivots : ℕ → ℕ)
    (separation : separated (PortBasis.speedPorts ports).length pivots
      ((basis.map (Approx.exact (u := binary64Unit))).portSystem (ports.map Approx.exact)) = true)
    (port : ℕ)
    (sound : ((basis.map (Approx.exact (u := binary64Unit))).portPressureAlong
      (ports.map Approx.exact) pivots port).sound = true)
    {z : ℝ} (z_mem : z ∈ ((basis.map (Computed.exact (u := binary64Unit))).portPressure
      (ports.map Computed.exact) port).values)
    {y : ℝ} (rounded : |y - z| ≤ 1 / 2 ^ 24 * |z|) :
    |y - (basis.portPressureAlong ports pivots port : ℝ)| ≤
      1 / 2 ^ 24 / (1 - 1 / 2 ^ 24) *
        (pressureTolerance (basis.portPressureAlong ports pivots port)
          ((basis.map (Approx.exact (u := binary64Unit))).portPressureAlong
            (ports.map Approx.exact) pivots port).error : ℝ) :=
  binary32_close (portPressure_close (by norm_num [binary64Unit]) basis ports pivots separation
    port sound z z_mem) rounded

end Pressure

/-! ## The contract -/

section Buffers

variable {K : Type*} [Inhabited K] [Add K] [Sub K] [Mul K] [Div K] [Zero K] [NatCast K] [Max K]
  [Neg K] (s : Shape) (buffers : PortFlowBuffers K) (pivots : ℕ → ℕ)

/-- **The pressure of each port along the pivots on flat buffers.** -/
def portPressureAlongBuffer : Array K :=
  indexBuffer buffers.value.size ((buffers.basis s).portPressureAlong buffers.settings pivots)

/-- **On buffers each port's pressure along the pivots is the specification.** -/
theorem portPressureAlongBuffer_getElem {port : ℕ} (port_lt : port < buffers.value.size) :
    (portPressureAlongBuffer s buffers pivots)[port]! =
      (buffers.basis s).portPressureAlong buffers.settings pivots port :=
  indexBuffer_getElem _ port_lt

end Buffers

namespace PortFlowBuffers

variable (s : Shape) (buffers : PortFlowBuffers ℚ) (pivots : ℕ → ℕ)

/-- **The approximation of the port system** the buffers hold, in binary64. -/
def approxSystem : ℕ → ℕ → Approx binary64Unit :=
  ((buffers.basis s).map Approx.exact).portSystem (buffers.settings.map Approx.exact)

/-- **The approximation of a port's pressure** along the pivots, in binary64. -/
def approxPressure (port : ℕ) : Approx binary64Unit :=
  ((buffers.basis s).map Approx.exact).portPressureAlong (buffers.settings.map Approx.exact)
    pivots port

/-- **Whether the buffers' bounds hold**: the pivots are separated, and the bound of every
port's pressure holds. -/
def eliminationSound : Bool :=
  separated (PortBasis.speedPorts buffers.settings).length pivots (buffers.approxSystem s) &&
    (List.range buffers.value.size).all fun port => (buffers.approxPressure s pivots port).sound

end PortFlowBuffers

/-- **The bound of each port's pressure**, the tolerance of its exact pressure and the bound of
its computation in binary64. -/
def portEliminationBounds (s : Shape) (buffers : PortFlowBuffers ℚ) (pivots : ℕ → ℕ) :
    Array ℚ :=
  indexBuffer buffers.value.size fun port =>
    pressureTolerance ((buffers.basis s).portPressureAlong buffers.settings pivots port)
      (buffers.approxPressure s pivots port).error

/-- **The contract of the elimination of the speed ports.** The host computes it for every
backend, in binary64, and returns each port's pressure in binary32. -/
def portEliminationContract : KernelContract where
  kernel := "port_elimination"
  specification := ``MicroSimulator.Flow.Kernels.PortBasis.portPressureAlong
  sources := [⟨"cpu", "cpp/core/flow_grid.hpp", "combine_port_flows", 24⟩]
  arguments := portFlowContract.arguments
  outputs := [⟨"port_pressure", .list, 1⟩]

end Flow.Kernels

end MicroSimulator
