module

public import Mathlib.Data.Nat.Notation /- ℕ -/

/-!
# The schedule of a port

A port's speed, or its pressure where it states no speed, can follow a schedule: `n` model
times, strictly increasing, and one value for each. The engine evaluates it at the model time of
every step, and what it returns is what the port holds for that step. This module specifies that
evaluation as a definition that can be evaluated, from what the engine's function reads: the
value the port states, the two lists, whether the schedule ramps, and the time.

The function first finds the listed times the time has reached, by a binary search for the first
listed time beyond `time`,

  `passed = min {i < n | time < times i}`,   or `n` where there is none,

with the comparison `time < times i` and no other. It then returns, in this order:

* the stated value, where `passed = 0`;
* `values (passed - 1)`, where the schedule does not ramp or `passed = n`;
* otherwise the point of the line from `current = values (passed - 1)` to `values passed`,

    `current + (values passed - current) * fraction`,
    `fraction = (time - times (passed - 1)) / (times passed - times (passed - 1))`,

  in that order of operations.

The value a port states is its speed where it has one, and its pressure otherwise.

`MicroSimulator.scheduled` of the `Scheme` module `PortSchedule` states the same function over
`ℝ`, with the count of the listed times reached in place of the search, and proves what a port
is relied on for: it holds the stated value before its schedule, takes each listed value at its
time, holds between listed times or ramps between them without overshoot, and is continuous
where it ramps. `Flow.Kernels.Ports.Schedule.Bridge` proves that on an increasing list the
definition here is that one.

The engine evaluates a schedule in `scheduled` and a port's value in `port_value`, in
`cpp/core/environment.cpp`, on the host, for every backend. It takes the time in binary64 and
the lists in binary32, computes the line in binary64, and returns binary32.
-/

@[expose] public section

namespace MicroSimulator

namespace Flow.Kernels

variable {K : Type*} [LT K] [DecidableRel (α := K) (· < ·)]

/-- **The listed times a time has reached**, as the binary search of `scheduled` finds them: the
first index below `n` whose listed time lies beyond `time`, or `n` where none does. -/
def schedulePassed (n : ℕ) (times : ℕ → K) (time : K) : ℕ :=
  (List.range n).findIdx fun i => decide (time < times i)

variable [Add K] [Sub K] [Mul K] [Div K]

/-- **The value of a schedule at a time**, as `scheduled` computes it: the stated value `initial`
before the first listed time, a listed value where the schedule holds or has run out, and the
point of the line between two listed values where it ramps. -/
def scheduled (initial : K) (n : ℕ) (times values : ℕ → K) (ramp : Bool) (time : K) : K :=
  let passed := schedulePassed n times time
  if passed = 0 then initial
  else
    let current := values (passed - 1)
    if ramp = false ∨ passed = n then current
    else
      let fraction := (time - times (passed - 1)) / (times passed - times (passed - 1))
      current + (values passed - current) * fraction

/-- **What a port holds at a time**, as `port_value` computes it: its schedule, from its speed
where it states one and from its pressure otherwise. -/
def portValue (speed : Option K) (pressure : K) (n : ℕ) (times values : ℕ → K) (ramp : Bool)
    (time : K) : K :=
  scheduled (speed.getD pressure) n times values ramp time

end Flow.Kernels

end MicroSimulator
