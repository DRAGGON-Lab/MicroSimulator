module

public import MicroSimulator.Engine.Contract /- KernelContract -/
public import MicroSimulator.Flow.Kernels.Ports.Schedule.Spec /- Flow.Kernels.portValue -/
public import Mathlib.Algebra.Order.Ring.Rat /- |q| on ℚ -/

/-!
# The contract of a port's schedule

`port_value` returns `Flow.Kernels.portValue` at a time. It is host code that every backend shares,
so the contract names the CPU's function alone. It reads the port's speed where it states one and
its pressure otherwise, the schedule's times and values in binary32, whether it ramps, and the
time in binary64. The probe evaluates it at each of a list of times, so the times queried and
the values returned are each a list.

Where no listed time has been reached, or the schedule holds or has run out, the function returns
a value it was handed, unchanged: its bound is zero, and it must be exact. Where it ramps it
computes

  `current + (next - current) * ((time - begin) / (finish - begin))`

in binary64 and rounds the result to binary32. The terms are `current` and the product, so the
bound is

  `B = |current| + |(next - current) * fraction|`.

The binary64 arithmetic takes six roundings: the two differences of times, the quotient, the
difference of values, the product, and the sum. By the standard counting of factors `1 + δ`
(Higham 2002, lemma 3.1), the binary64 result is within `γ₆ B` of the exact value, with
`γ₆ = 6 · 2⁻⁵³ / (1 - 6 · 2⁻⁵³) < 2⁻⁵⁰`. The rounding to binary32 adds at most `2⁻²⁴` of the
result's magnitude, which is at most `(1 + γ₆) B`. In all the error is below
`(2⁻²⁴ + 2⁻⁴⁹) B`, within `γ₂ B` for the unit roundoff `u = 2⁻²⁴` of binary32, `γ₂ ≥ 2u + 4u²`.
So the contract states binary32, `p = 24`, and `k = 2`. A fused multiply and add only removes a
rounding.

The comparisons of the binary search are exact: each listed time is widened to binary64 before
it is compared with the time.
-/

@[expose] public section

namespace MicroSimulator

namespace Flow.Kernels

open Engine

open Flow.Kernels Engine

/-- **The buffers of a port's schedule**, as the probe of `port_value` is handed them: the speed
and whether the port states one, its pressure, the schedule's times and values and whether it
ramps, and the times at which it is evaluated. -/
structure PortScheduleBuffers (K : Type*) where
  /-- `speed`, the mean speed the port states, read where it states one -/
  speed : K
  /-- `has_speed`, whether the port states a speed -/
  hasSpeed : Bool
  /-- `pressure`, the pressure the port holds, read where it states no speed -/
  pressure : K
  /-- `times`, the listed times -/
  times : Array K
  /-- `values`, one value for each listed time -/
  values : Array K
  /-- `ramp`, whether the schedule ramps between listed values -/
  ramp : Bool
  /-- `time`, the times at which the schedule is evaluated -/
  queries : Array K

namespace PortScheduleBuffers

variable {K : Type*} [LT K] [DecidableRel (α := K) (· < ·)] [Add K] [Sub K] [Mul K] [Div K]
  [Inhabited K] (buffers : PortScheduleBuffers K)

/-- **The speed a port states**, where it states one. -/
def statedSpeed : Option K :=
  if buffers.hasSpeed then some buffers.speed else none

/-- **What the port holds at a time**: `Flow.Kernels.portValue` of the buffers. -/
def valueAt (time : K) : K :=
  portValue buffers.statedSpeed buffers.pressure buffers.times.size (fun i => buffers.times[i]!)
    (fun i => buffers.values[i]!) buffers.ramp time

end PortScheduleBuffers

section PortSchedule

variable {K : Type*} [LT K] [DecidableRel (α := K) (· < ·)] [Add K] [Sub K] [Mul K] [Div K]
  [Inhabited K]

/-- **A port's schedule on flat buffers**: what the port holds at each time queried. -/
def portScheduleBuffer (buffers : PortScheduleBuffers K) : Array K :=
  buffers.queries.map buffers.valueAt

/-- **On buffers the schedule is the specification**: at the index of every time queried it is
`Flow.Kernels.portValue` at that time, of the lists the buffers hold. -/
theorem portScheduleBuffer_getElem (buffers : PortScheduleBuffers K) {q : ℕ}
    (q_lt : q < buffers.queries.size) :
    (portScheduleBuffer buffers)[q]! =
      portValue buffers.statedSpeed buffers.pressure buffers.times.size
        (fun i => buffers.times[i]!) (fun i => buffers.values[i]!) buffers.ramp
        buffers.queries[q] := by
  unfold portScheduleBuffer
  rw [getElem!_pos _ _ (by simpa using q_lt), Array.getElem_map]
  rfl

end PortSchedule

/-- **The bound of a port's schedule at a time**: zero where the function returns a value it was
handed, and `|current| + |(next - current) * fraction|` where it ramps. -/
def portScheduleBound (buffers : PortScheduleBuffers ℚ) (time : ℚ) : ℚ :=
  let n := buffers.times.size
  let times := fun i => buffers.times[i]!
  let values := fun i => buffers.values[i]!
  let passed := schedulePassed n times time
  if passed = 0 ∨ buffers.ramp = false ∨ passed = n then 0
  else
    let current := values (passed - 1)
    let fraction := (time - times (passed - 1)) / (times passed - times (passed - 1))
    |current| + |(values passed - current) * fraction|

/-- **The bound of a port's schedule on flat buffers**, at each time queried. -/
def portScheduleBoundBuffer (buffers : PortScheduleBuffers ℚ) : Array ℚ :=
  buffers.queries.map (portScheduleBound buffers)

/-- **The contract of a port's schedule.** The host evaluates it for every backend, in binary64,
and returns binary32. -/
def portScheduleContract : KernelContract where
  kernel := "port_schedule"
  specification := ``MicroSimulator.Flow.Kernels.portValue
  sources := [⟨"cpu", "cpp/core/environment.cpp", "port_value", 24⟩]
  arguments := [
    ⟨"speed", .scalar, .f32⟩, ⟨"has_speed", .scalar, .u8⟩, ⟨"pressure", .scalar, .f32⟩,
    ⟨"times", .list, .f32⟩, ⟨"values", .list, .f32⟩, ⟨"ramp", .scalar, .u8⟩,
    ⟨"time", .list, .f64⟩]
  outputs := [⟨"value", .list, 2⟩]

end Flow.Kernels

end MicroSimulator
