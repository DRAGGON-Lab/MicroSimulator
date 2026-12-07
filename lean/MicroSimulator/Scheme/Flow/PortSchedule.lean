module

public import MicroSimulator.Scheme.Flow.Ports /- isFlow_sum, existsUnique_port_pressures -/
public import MicroSimulator.Scheme.Flow.Stepping /- backwardDifference, extrapolation -/
public import Mathlib.Topology.Algebra.Order.Field /- continuity of a line on ℝ -/
public import Mathlib.Topology.Order.OrderClosed /- closed intervals are closed -/

/-!
# Ports that change over time

A port's speed, or its pressure where it states none, can follow a *schedule*: a list of model
times with one value for each. This module states the schedule as the function of time the
engine evaluates, and what follows from it for the flow: the flow at any time is a combination
of flows solved once, and a port that reverses changes the medium it carries.

## The schedule

A schedule holds `n` times and `n` values. The engine refuses a schedule whose times are not
strictly increasing, so the theorems take the times increasing over the indices below `n`. The
lists are functions on `ℕ` here, of which only the first `n` entries are read.

The kernel counts the listed times that the time has reached,

  `passed = #{i < n | times i ≤ time}`,

which is where a binary search for the first listed time beyond `time` stops in an increasing
list. It then returns, in this order:

* `initial`, where `passed = 0`: the time is before every listed time, or none is listed;
* `values (passed - 1)`, where the schedule does not ramp or `passed = n`: a held schedule keeps
  each value from its time until the next, and every schedule keeps its last value;
* otherwise the point of the line from `values (passed - 1)` to `values passed`,

    `values (passed - 1) + (values passed - values (passed - 1)) * fraction`,
    `fraction = (time - times (passed - 1)) / (times passed - times (passed - 1))`.

A listed time counts as reached at the time itself, so the schedule takes `values i` at
`times i`, and a held schedule is continuous from the right at each of its steps.

A ramped schedule is the linear interpolant on each closed interval between two listed times.
It lies between the two values there, and it is continuous from the first listed time onward.
Before the first listed time it holds `initial`, and at that time it takes `values 0`, so it is
continuous at every time exactly where the two agree; a schedule that does not list the port's
stated value first jumps there, ramped or not.

The arithmetic is over `ℝ`. The kernel takes the time in binary64 and the lists in binary32, and
returns binary32.

## Superposition in time

The flow system of `StaggeredGrid` is linear, so by `isFlow_sum` of `Ports` the flow for any
port pressures is the combination of the flows `(u_k, p_k)` of each port held alone at unit
pressure. What the cells exert on the fluid is a forcing too, with its own flow
`(u_c, p_c)` solved with every port at zero. So for the pressures `π(t)` of a time `t`,

  `u(t) = u_c + Σ_k π_k(t) u_k`,   `p(t) = p_c + Σ_k π_k(t) p_k`

is the flow of the forcing `f_c + Σ_k π_k(t) b_k`, and since a forcing has one velocity, a fresh
solve at time `t` would return this one. Nothing on the right depends on `t` but the weights.

A pressure port's weight is its scheduled value. The ports that state a speed need the pressures
that deliver their scheduled fluxes `q(t)` on top of the field `w` that the cells and the
pressure ports already give, and these exist and are unique for every `q(t)` and every `w`: the
system is that of `existsUnique_port_pressures` with the right-hand side `q_m - b_m · w`, which
is the last column the engine forms. Its matrix holds the conductances of the unit flows alone,
so it does not change with time either.

The cells' drag is part of the momentum operator, not of the forcing. All of this holds while
the operator is unchanged, and a new drag means new unit flows.

## Reversal

The engine gives a port the entering medium where its flux into the device is positive and the
leaving medium otherwise. A port with a flux of exactly zero therefore carries the leaving
medium.

Without the cells' forcing, the fluxes are linear in the port values. Multiplying every value by
a negative number multiplies every port's flux by it, so a port that carried the entering medium
carries the leaving one, and a port with a negative flux carries the entering one. A port with no
flux keeps the leaving medium: "every port switches" holds for the ports that carry flow.

## The step with inertia

A step of a fluid with inertia solves the same system with `σ` added to every face of the
momentum operator, which is `StaggeredGrid.withInertia`, and with what the step inherits on the
right-hand side,

  `A u + σ u + G p = r + Σ_k π_k b_k`,   `D u = 0`.

The inherited `r` holds velocities already known, so the step is linear in the port pressures
and everything above applies to the stepped grid: the unit flows are solved once for each `σ`,
which is once for every step of one length, and each step adds one solve for `r` with the ports
at zero. With `rate = ρ / (μ Δt)` and `ratio = ρ / μ`, the engine's `σ` and `r` are, face by
face, the backward difference of `Stepping` for the velocity and its extrapolation for the
momentum flux:

  `σ u - r = ratio (backwardDifference + extrapolated flux)`.

The momentum flux itself, and the step lengths the engine chooses, are not stated here.

The engine evaluates a schedule in `scheduled` and a port's value in `port_value`, in
`cpp/core/environment.cpp`. The engine combines the stored flows in `combine_port_flows`, in
`cpp/core/flow_grid.hpp`, and chooses each port's medium in `set_boundaries`, in
`cpp/core/model.cpp`. The engine forms the inertia and the inherited right-hand side of a step
in `advance_inertial_port_flow`, in `cpp/core/flow_resolved_system.hpp`. These are shared by the
CPU, CUDA and Metal backends, which differ only in the solves the combination is given.
-/

@[expose] public section

open Matrix

namespace MicroSimulator

/-! ## The schedule -/

/-- **The listed times a time has reached**, `#{i < n | times i ≤ time}`. The kernel `scheduled`
of `cpp/core/environment.cpp` finds it by a binary search of its increasing list. -/
noncomputable def schedulePassed (n : ℕ) (times : ℕ → ℝ) (time : ℝ) : ℕ :=
  ((Finset.range n).filter fun i => times i ≤ time).card

/-- **The value of a schedule at a time.** `initial` until the first listed time, then each
listed value from its time, joined by lines where the schedule ramps. It mirrors `scheduled` of
`cpp/core/environment.cpp`, which every backend uses. -/
noncomputable def scheduled (initial : ℝ) (n : ℕ) (times values : ℕ → ℝ) (ramp : Bool)
    (time : ℝ) : ℝ :=
  if schedulePassed n times time = 0 then initial
  else if ramp = false ∨ schedulePassed n times time = n then
    values (schedulePassed n times time - 1)
  else
    values (schedulePassed n times time - 1) +
      (values (schedulePassed n times time) - values (schedulePassed n times time - 1)) *
        ((time - times (schedulePassed n times time - 1)) /
          (times (schedulePassed n times time) - times (schedulePassed n times time - 1)))

/-- **What a port holds at a time**: its schedule, starting from the speed it states, or from its
pressure where it states no speed. It mirrors `port_value` of `cpp/core/environment.cpp`. -/
noncomputable def portValue (speed : Option ℝ) (pressure : ℝ) (n : ℕ) (times values : ℕ → ℝ)
    (ramp : Bool) (time : ℝ) : ℝ :=
  scheduled (speed.getD pressure) n times values ramp time

variable {initial time : ℝ} {n i : ℕ} {times values : ℕ → ℝ} {ramp : Bool}

/-- The count of the times reached is `k` where exactly the first `k` listed times are reached.
It is the step every branch of the schedule is identified by. -/
theorem schedulePassed_eq {k : ℕ} (k_le : k ≤ n) (reached : ∀ j, j < k → times j ≤ time)
    (ahead : ∀ j, k ≤ j → j < n → time < times j) : schedulePassed n times time = k := by
  have same : ((Finset.range n).filter fun j => times j ≤ time) = Finset.range k := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨j_lt, j_reached⟩
      by_contra not_lt
      exact absurd j_reached (not_le.mpr (ahead j (Nat.le_of_not_lt not_lt) j_lt))
    · intro j_lt
      exact ⟨j_lt.trans_le k_le, reached j j_lt⟩
  rw [schedulePassed, same, Finset.card_range]

/-- From `times i` until the next listed time, an increasing schedule has reached `i + 1` times.
It locates a time in the list as the binary search does. -/
theorem schedulePassed_of_mem (increasing : StrictMonoOn times (Set.Iio n)) (i_lt : i < n)
    (reached : times i ≤ time) (ahead : i + 1 < n → time < times (i + 1)) :
    schedulePassed n times time = i + 1 := by
  refine schedulePassed_eq i_lt (fun j j_lt => ?_) (fun j le_j j_lt => ?_)
  · have ordered := increasing.monotoneOn (Set.mem_Iio.mpr (by omega)) (Set.mem_Iio.mpr i_lt)
      (Nat.lt_succ_iff.mp j_lt)
    exact ordered.trans reached
  · have next_lt : i + 1 < n := by omega
    have ordered := increasing.monotoneOn (Set.mem_Iio.mpr next_lt) (Set.mem_Iio.mpr j_lt) le_j
    exact (ahead next_lt).trans_le ordered

/-- **A schedule that lists nothing is the stated value.** A port without a schedule holds what
it states at every time. -/
theorem scheduled_zero : scheduled initial 0 times values ramp time = initial := by
  simp [scheduled, schedulePassed]

/-- **Before the first listed time a schedule is the stated value.** It says what a port holds
until its schedule begins. -/
theorem scheduled_before (increasing : StrictMonoOn times (Set.Iio n))
    (before : time < times 0) : scheduled initial n times values ramp time = initial := by
  have none_passed : schedulePassed n times time = 0 := by
    refine schedulePassed_eq (Nat.zero_le n) (fun j j_lt => absurd j_lt (Nat.not_lt_zero j))
      (fun j _ j_lt => ?_)
    have ordered := increasing.monotoneOn (Set.mem_Iio.mpr (by omega)) (Set.mem_Iio.mpr j_lt)
      (Nat.zero_le j)
    exact before.trans_le ordered
  simp [scheduled, none_passed]

/-- **A held schedule is constant between listed times.** From `times i` until the next listed
time, and for ever after the last, it is `values i`. -/
theorem scheduled_held (increasing : StrictMonoOn times (Set.Iio n)) (i_lt : i < n)
    (reached : times i ≤ time) (ahead : i + 1 < n → time < times (i + 1)) :
    scheduled initial n times values false time = values i := by
  have passed := schedulePassed_of_mem increasing i_lt reached ahead
  simp [scheduled, passed]

/-- **From the last listed time on, a schedule is its last value**, ramped or not. It says what a
port holds once its schedule has run out. -/
theorem scheduled_last (increasing : StrictMonoOn times (Set.Iio n)) (n_pos : 0 < n)
    (reached : times (n - 1) ≤ time) :
    scheduled initial n times values ramp time = values (n - 1) := by
  have passed : schedulePassed n times time = n - 1 + 1 :=
    schedulePassed_of_mem increasing (by omega) reached fun impossible => by omega
  have all_passed : schedulePassed n times time = n := by omega
  have some_passed : n ≠ 0 := by omega
  simp [scheduled, all_passed, some_passed]

/-- The ramp's formula on the half-open interval where the kernel's interpolating branch runs. -/
private theorem scheduled_ramp_of_lt (increasing : StrictMonoOn times (Set.Iio n))
    (next_lt : i + 1 < n) (reached : times i ≤ time) (ahead : time < times (i + 1)) :
    scheduled initial n times values true time =
      values i + (values (i + 1) - values i) * ((time - times i) / (times (i + 1) - times i)) := by
  have passed := schedulePassed_of_mem increasing (by omega) reached fun _ => ahead
  have not_last : i + 1 ≠ n := by omega
  simp [scheduled, passed, not_last]

/-- **A schedule takes each listed value at its listed time.** It is what makes a schedule say
what its lists say. -/
theorem scheduled_at (increasing : StrictMonoOn times (Set.Iio n)) (i_lt : i < n) :
    scheduled initial n times values ramp (times i) = values i := by
  have ahead : i + 1 < n → times i < times (i + 1) := fun next_lt =>
    increasing (Set.mem_Iio.mpr i_lt) (Set.mem_Iio.mpr next_lt) (Nat.lt_succ_self i)
  cases ramp with
  | false => exact scheduled_held increasing i_lt le_rfl ahead
  | true =>
    by_cases next_lt : i + 1 < n
    · rw [scheduled_ramp_of_lt increasing next_lt le_rfl (ahead next_lt), sub_self, zero_div,
        mul_zero, add_zero]
    · have last : i = n - 1 := by omega
      rw [last]
      exact scheduled_last increasing (by omega) le_rfl

/-- **A ramped schedule is the linear interpolant** of its two neighboring values, on the whole
closed interval between two consecutive listed times. -/
theorem scheduled_ramp (increasing : StrictMonoOn times (Set.Iio n)) (next_lt : i + 1 < n)
    (within : time ∈ Set.Icc (times i) (times (i + 1))) :
    scheduled initial n times values true time =
      values i + (values (i + 1) - values i) * ((time - times i) / (times (i + 1) - times i)) := by
  rcases within.2.lt_or_eq with ahead | at_end
  · exact scheduled_ramp_of_lt increasing next_lt within.1 ahead
  · have longer : times i < times (i + 1) :=
      increasing (Set.mem_Iio.mpr (by omega)) (Set.mem_Iio.mpr next_lt) (Nat.lt_succ_self i)
    have length_ne_zero : times (i + 1) - times i ≠ 0 := (sub_pos.mpr longer).ne'
    rw [at_end, scheduled_at increasing next_lt, div_self length_ne_zero]
    ring

/-- **A ramped schedule lies between its two neighboring values.** A ramp never overshoots what
it lists, so a bound on the listed values bounds the port. -/
theorem scheduled_ramp_mem_uIcc (increasing : StrictMonoOn times (Set.Iio n))
    (next_lt : i + 1 < n) (within : time ∈ Set.Icc (times i) (times (i + 1))) :
    scheduled initial n times values true time ∈ Set.uIcc (values i) (values (i + 1)) := by
  have longer : times i < times (i + 1) :=
    increasing (Set.mem_Iio.mpr (by omega)) (Set.mem_Iio.mpr next_lt) (Nat.lt_succ_self i)
  have fraction_nonneg : 0 ≤ (time - times i) / (times (i + 1) - times i) :=
    div_nonneg (sub_nonneg.mpr within.1) (sub_pos.mpr longer).le
  have fraction_le_one : (time - times i) / (times (i + 1) - times i) ≤ 1 :=
    (div_le_one (sub_pos.mpr longer)).mpr (by linarith [within.2])
  rw [scheduled_ramp increasing next_lt within, Set.mem_uIcc]
  rcases le_total (values i) (values (i + 1)) with rising | falling
  · have rise := sub_nonneg.mpr rising
    exact Or.inl ⟨by nlinarith [mul_nonneg rise fraction_nonneg],
      by nlinarith [mul_nonneg rise (sub_nonneg.mpr fraction_le_one)]⟩
  · have fall := sub_nonneg.mpr falling
    exact Or.inr ⟨by nlinarith [mul_nonneg fall (sub_nonneg.mpr fraction_le_one)],
      by nlinarith [mul_nonneg fall fraction_nonneg]⟩

/-- **A ramped schedule is continuous between consecutive listed times**, ends included. -/
theorem continuousOn_scheduled_ramp_Icc (increasing : StrictMonoOn times (Set.Iio n))
    (next_lt : i + 1 < n) :
    ContinuousOn (scheduled initial n times values true) (Set.Icc (times i) (times (i + 1))) := by
  have line : Continuous fun time : ℝ =>
      values i + (values (i + 1) - values i) * ((time - times i) / (times (i + 1) - times i)) := by
    fun_prop
  exact line.continuousOn.congr fun time within => scheduled_ramp increasing next_lt within

/-- **A ramped schedule is continuous from its first listed time onward.** The port it drives
changes with no jump once the schedule has begun. -/
theorem continuousOn_scheduled_ramp_Ici (increasing : StrictMonoOn times (Set.Iio n))
    (n_pos : 0 < n) :
    ContinuousOn (scheduled initial n times values true) (Set.Ici (times 0)) := by
  have ordered : ∀ j k, j ≤ k → k < n → times j ≤ times k := fun j k j_le k_lt =>
    increasing.monotoneOn (Set.mem_Iio.mpr (by omega)) (Set.mem_Iio.mpr k_lt) j_le
  have up_to : ∀ k, k < n →
      ContinuousOn (scheduled initial n times values true) (Set.Icc (times 0) (times k)) := by
    intro k
    induction k with
    | zero =>
      intro _
      rw [Set.Icc_self]
      exact continuousOn_singleton _ _
    | succ k so_far =>
      intro next_lt
      have joined := (so_far (by omega)).union_of_isClosed
        (continuousOn_scheduled_ramp_Icc (initial := initial) (values := values) increasing
          next_lt) isClosed_Icc isClosed_Icc
      rwa [Set.Icc_union_Icc_eq_Icc (ordered 0 k (Nat.zero_le k) (by omega))
        (ordered k (k + 1) (Nat.le_succ k) next_lt)] at joined
  have after : ContinuousOn (scheduled initial n times values true) (Set.Ici (times (n - 1))) :=
    (continuousOn_const (c := values (n - 1))).congr fun time reached =>
      scheduled_last increasing n_pos reached
  have joined := (up_to (n - 1) (by omega)).union_of_isClosed after isClosed_Icc isClosed_Ici
  rwa [Set.Icc_union_Ici_eq_Ici (ordered 0 (n - 1) (Nat.zero_le _) (by omega))] at joined

/-- **A ramped schedule that lists the stated value first is continuous at every time.** A
schedule that begins elsewhere jumps at its first listed time. -/
theorem continuous_scheduled_ramp (increasing : StrictMonoOn times (Set.Iio n)) (n_pos : 0 < n)
    (begins_at_initial : values 0 = initial) :
    Continuous (scheduled initial n times values true) := by
  have before : ContinuousOn (scheduled initial n times values true) (Set.Iic (times 0)) := by
    refine (continuousOn_const (c := initial)).congr fun time not_after => ?_
    rcases (Set.mem_Iic.mp not_after).lt_or_eq with earlier | at_first
    · exact scheduled_before increasing earlier
    · rw [at_first, scheduled_at increasing n_pos, begins_at_initial]
  have joined := before.union_of_isClosed
    (continuousOn_scheduled_ramp_Ici (initial := initial) (values := values) increasing n_pos)
    isClosed_Iic isClosed_Ici
  rw [Set.Iic_union_Ici] at joined
  exact continuousOn_univ.mp joined

/-! ## Which medium a port carries -/

/-- **The two media a port can carry**: the one that enters the device and the one that leaves
it. -/
inductive PortMedium where
  /-- the medium of the inlet, which the port's flow brings in -/
  | entering
  /-- the medium of the outlet -/
  | leaving
  deriving DecidableEq

/-- **The medium a port carries**, by the flux through it into the device: the entering medium
where the flux is positive, the leaving one otherwise. It mirrors the choice `set_boundaries` of
`cpp/core/model.cpp` makes for a port of a solved flow. -/
noncomputable def portMedium (flux : ℝ) : PortMedium :=
  if 0 < flux then PortMedium.entering else PortMedium.leaving

variable {flux a : ℝ}

/-- **A port carries the entering medium exactly where its flux is positive.** -/
theorem portMedium_eq_entering_iff : portMedium flux = PortMedium.entering ↔ 0 < flux := by
  unfold portMedium
  split_ifs with inward <;> simp [inward]

/-- **A port carries the leaving medium exactly where its flux is not positive.** -/
theorem portMedium_eq_leaving_iff : portMedium flux = PortMedium.leaving ↔ flux ≤ 0 := by
  unfold portMedium
  split_ifs with inward
  · simp [inward]
  · simpa using not_lt.mp inward

/-- **A port with no flux carries the leaving medium.** It records what the engine does at
exactly zero. -/
theorem portMedium_zero : portMedium 0 = PortMedium.leaving :=
  portMedium_eq_leaving_iff.mpr le_rfl

/-- **A flux multiplied by a negative number enters exactly where it left.** -/
theorem portMedium_mul_eq_entering_iff (a_neg : a < 0) :
    portMedium (a * flux) = PortMedium.entering ↔ flux < 0 := by
  rw [portMedium_eq_entering_iff]
  exact ⟨fun positive => by nlinarith, fun negative => mul_pos_of_neg_of_neg a_neg negative⟩

/-- **A port that carries flow switches its medium when its flux is multiplied by a negative
number.** A port that reverses carries the medium of the way it flows. -/
theorem portMedium_mul_ne (a_neg : a < 0) (carries : flux ≠ 0) :
    portMedium (a * flux) ≠ portMedium flux := by
  rcases lt_or_gt_of_ne carries with outward | inward
  · rw [(portMedium_mul_eq_entering_iff a_neg).mpr outward,
      portMedium_eq_leaving_iff.mpr outward.le]
    simp
  · have reversed : a * flux ≤ 0 := by nlinarith
    rw [portMedium_eq_leaving_iff.mpr reversed, portMedium_eq_entering_iff.mpr inward]
    simp

/-- **A port with no flux keeps the leaving medium** whatever its flux is multiplied by. It is
the one case in which a reversal of the ports does not switch a port's medium. -/
theorem portMedium_mul_zero : portMedium (a * 0) = PortMedium.leaving := by
  rw [mul_zero]
  exact portMedium_zero

namespace StaggeredGrid

variable {φ ι : Type*} [Fintype φ] [Fintype ι] {grid : StaggeredGrid φ ι} {κ : Type*} [Fintype κ]
  {b : κ → φ → ℝ} {us : κ → φ → ℝ} {ps : κ → ι → ℝ} {fDriven uDriven : φ → ℝ} {pDriven : ι → ℝ}

/-! ## Superposition in time -/

/-- **The flow of the cells and the ports together.** The flow the cells drive with every port
at zero, added to the unit flows weighted by the port pressures `π`, is the flow of the cells'
forcing with the ports at `π`. It is the field `combine_port_flows` returns, with no solve. -/
theorem IsFlow.add_sum (driven : grid.IsFlow fDriven uDriven pDriven)
    (flows : ∀ k, grid.IsFlow (b k) (us k) (ps k)) (π : κ → ℝ) :
    grid.IsFlow (fDriven + ∑ k, π k • b k) (uDriven + ∑ k, π k • us k)
      (pDriven + ∑ k, π k • ps k) :=
  driven.add (isFlow_sum flows π)

/-- **Superposition in time.** Whatever the ports hold as functions of time, the flow at each
time is the combination of the same stored flows, weighted by what the ports hold then. The
operator is solved against once for each port and once for the cells, and never for a time. -/
theorem isFlow_at_time (driven : grid.IsFlow fDriven uDriven pDriven)
    (flows : ∀ k, grid.IsFlow (b k) (us k) (ps k)) (π : ℝ → κ → ℝ) (time : ℝ) :
    grid.IsFlow (fDriven + ∑ k, π time k • b k) (uDriven + ∑ k, π time k • us k)
      (pDriven + ∑ k, π time k • ps k) :=
  driven.add_sum flows (π time)

/-- **A fresh solve returns the combination.** Any flow of the cells' forcing with the ports at
`π` has the velocity of the combined stored flows, so combining loses nothing to solving
again. -/
theorem IsFlow.u_eq_add_sum {u : φ → ℝ} {p : ι → ℝ}
    (driven : grid.IsFlow fDriven uDriven pDriven) (flows : ∀ k, grid.IsFlow (b k) (us k) (ps k))
    (π : κ → ℝ) (solved : grid.IsFlow (fDriven + ∑ k, π k • b k) u p) :
    u = uDriven + ∑ k, π k • us k :=
  solved.u_unique (driven.add_sum flows π)

/-- **The speed ports' pressures exist and are unique on top of any field.** Where the unit
flows of the speed ports are independent, there is exactly one set of pressures for them whose
flows, added to the field `w` of the cells and the pressure ports, carry the stated flux `q_m`
through every speed port. It is the small dense system of each step, whose matrix does not
depend on `w` or `q`. -/
theorem existsUnique_speed_port_pressures (flows : ∀ k, grid.IsFlow (b k) (us k) (ps k))
    (independent : ∀ x : κ → ℝ, ∑ k, x k • us k = 0 → x = 0) (w : φ → ℝ) (q : κ → ℝ) :
    ∃! π : κ → ℝ, ∀ m, b m ⬝ᵥ (w + ∑ k, π k • us k) = q m := by
  have remaining := existsUnique_port_pressures flows independent fun m => q m - b m ⬝ᵥ w
  simpa only [dotProduct_add, eq_sub_iff_add_eq'] using remaining

/-- **The speed ports' pressures exist and are unique at every time**, for scheduled fluxes
`q time` and a field `w time` that the cells and the scheduled pressure ports give. -/
theorem existsUnique_speed_port_pressures_at_time (flows : ∀ k, grid.IsFlow (b k) (us k) (ps k))
    (independent : ∀ x : κ → ℝ, ∑ k, x k • us k = 0 → x = 0) (w : ℝ → φ → ℝ) (q : ℝ → κ → ℝ)
    (time : ℝ) : ∃! π : κ → ℝ, ∀ m, b m ⬝ᵥ (w time + ∑ k, π k • us k) = q time m :=
  existsUnique_speed_port_pressures flows independent (w time) (q time)

/-! ## Reversal -/

omit [Fintype φ] [Fintype ι] in
/-- The combination of the unit flows is linear in a common factor of the port values. -/
theorem sum_mul_smul (a : ℝ) (π : κ → ℝ) (us : κ → φ → ℝ) :
    ∑ k, (a * π k) • us k = a • ∑ k, π k • us k := by
  rw [Finset.smul_sum]
  exact Finset.sum_congr rfl fun k _ => by rw [mul_smul]

omit [Fintype ι] in
/-- **Port values multiplied by a common factor multiply every port's flux by it**, where the
cells force nothing. -/
theorem flux_sum_mul (j : κ) (a : ℝ) (π : κ → ℝ) :
    b j ⬝ᵥ (∑ k, (a * π k) • us k) = a * (b j ⬝ᵥ ∑ k, π k • us k) := by
  rw [sum_mul_smul, dotProduct_smul, smul_eq_mul]

/-- **Port values multiplied by a common factor drive the flow multiplied by it**, where the
cells force nothing. Reversing every port reverses the whole field. -/
theorem isFlow_sum_mul (flows : ∀ k, grid.IsFlow (b k) (us k) (ps k)) (a : ℝ) (π : κ → ℝ) :
    grid.IsFlow (a • ∑ k, π k • b k) (a • ∑ k, π k • us k) (a • ∑ k, π k • ps k) :=
  (isFlow_sum flows π).smul a

omit [Fintype ι] in
/-- **Reversed ports enter where they left.** With every port value multiplied by a negative
number, a port carries the entering medium exactly where its flux was outward. -/
theorem portMedium_flux_sum_mul_eq_entering_iff (j : κ) (a_neg : a < 0) (π : κ → ℝ) :
    portMedium (b j ⬝ᵥ (∑ k, (a * π k) • us k)) = PortMedium.entering ↔
      b j ⬝ᵥ (∑ k, π k • us k) < 0 := by
  rw [flux_sum_mul, portMedium_mul_eq_entering_iff a_neg]

omit [Fintype ι] in
/-- **Reversal switches the medium of every port that carries flow.** With every port value
multiplied by a negative number, and the cells forcing nothing, a port whose flux is not zero
carries the other medium. -/
theorem portMedium_flux_sum_mul_ne (j : κ) (a_neg : a < 0) (π : κ → ℝ)
    (carries : b j ⬝ᵥ (∑ k, π k • us k) ≠ 0) :
    portMedium (b j ⬝ᵥ (∑ k, (a * π k) • us k)) ≠ portMedium (b j ⬝ᵥ ∑ k, π k • us k) := by
  rw [flux_sum_mul]
  exact portMedium_mul_ne a_neg carries

/-! ## The step with inertia -/

/-- **A step with inertia.** A face field `u` and a site field `p` with
`A u + σ u + G p = f` and `D u = 0`: the flow system with the inertia `σ` of the step on every
face. -/
structure IsInertialStep (grid : StaggeredGrid φ ι) (σ : ℝ) (f u : φ → ℝ) (p : ι → ℝ) :
    Prop where
  /-- the balance of momentum on every face, with the step's inertia -/
  momentum : grid.A *ᵥ u + σ • u + grid.G *ᵥ p = f
  /-- no site gains or loses volume -/
  incompressible : grid.D *ᵥ u = 0

variable {σ : ℝ} {f u : φ → ℝ} {p : ι → ℝ}

/-- **A step with inertia is a flow of the grid with that inertia.** Every theorem about flows
therefore holds for a step. -/
theorem isInertialStep_iff_isFlow_withInertia [DecidableEq φ] (σ_nonneg : 0 ≤ σ) :
    grid.IsInertialStep σ f u p ↔ (grid.withInertia σ σ_nonneg).IsFlow f u p := by
  have stepped : (grid.withInertia σ σ_nonneg).A *ᵥ u = grid.A *ᵥ u + σ • u := by
    change (grid.A + σ • (1 : Matrix φ φ ℝ)) *ᵥ u = _
    rw [add_mulVec, smul_mulVec, one_mulVec]
  constructor
  · intro step
    exact ⟨by rw [stepped]; exact step.momentum, step.incompressible⟩
  · intro flow
    exact ⟨by rw [← stepped]; exact flow.momentum, flow.incompressible⟩

/-- **The ports combine in a step with inertia as in Stokes flow.** The step that the inherited
right-hand side drives with every port at zero, added to the unit steps weighted by the port
pressures, is the step with the ports at those pressures. The unit steps depend on `σ` alone, so
one solve for each port serves every step of one length. -/
theorem IsInertialStep.add_sum {inherited uInherited : φ → ℝ} {pInherited : ι → ℝ}
    (σ_nonneg : 0 ≤ σ) (driven : grid.IsInertialStep σ inherited uInherited pInherited)
    (steps : ∀ k, grid.IsInertialStep σ (b k) (us k) (ps k)) (π : κ → ℝ) :
    grid.IsInertialStep σ (inherited + ∑ k, π k • b k) (uInherited + ∑ k, π k • us k)
      (pInherited + ∑ k, π k • ps k) := by
  classical
  rw [isInertialStep_iff_isFlow_withInertia σ_nonneg] at driven ⊢
  exact driven.add_sum (fun k => (isInertialStep_iff_isFlow_withInertia σ_nonneg).mp (steps k)) π

/-- **A step with inertia has one velocity.** A fresh solve of the step with the ports at `π`
returns the combination of the stored steps. -/
theorem IsInertialStep.u_eq_add_sum {inherited uInherited : φ → ℝ} {pInherited : ι → ℝ}
    (σ_nonneg : 0 ≤ σ) (driven : grid.IsInertialStep σ inherited uInherited pInherited)
    (steps : ∀ k, grid.IsInertialStep σ (b k) (us k) (ps k)) (π : κ → ℝ)
    (solved : grid.IsInertialStep σ (inherited + ∑ k, π k • b k) u p) :
    u = uInherited + ∑ k, π k • us k := by
  classical
  rw [isInertialStep_iff_isFlow_withInertia σ_nonneg] at driven solved
  exact driven.u_eq_add_sum
    (fun k => (isInertialStep_iff_isFlow_withInertia σ_nonneg).mp (steps k)) π solved

/-- **The speed ports' pressures of a step with inertia exist and are unique**, on top of the
field `w` that the step inherits and its pressure ports give. -/
theorem existsUnique_inertial_speed_port_pressures (σ_nonneg : 0 ≤ σ)
    (steps : ∀ k, grid.IsInertialStep σ (b k) (us k) (ps k))
    (independent : ∀ x : κ → ℝ, ∑ k, x k • us k = 0 → x = 0) (w : φ → ℝ) (q : κ → ℝ) :
    ∃! π : κ → ℝ, ∀ m, b m ⬝ᵥ (w + ∑ k, π k • us k) = q m := by
  classical
  exact existsUnique_speed_port_pressures
    (fun k => (isInertialStep_iff_isFlow_withInertia σ_nonneg).mp (steps k)) independent w q

end StaggeredGrid

/-- **The inertia a step adds to every face**: `rate = ρ / (μ Δt)` times the weight its time
difference gives the new velocity, `3/2` for a step that differences over two steps and `1` for
one that differences over one. It mirrors `advance_inertial_port_flow` of
`cpp/core/flow_resolved_system.hpp`. -/
noncomputable def stepInertia (rate : ℝ) (secondOrder : Bool) : ℝ :=
  (if secondOrder then 3 / 2 else 1) * rate

/-- **What a step inherits on one face**, from the velocity `moving` before it and the momentum
flux `carried` of that velocity, and in a step that differences over two steps also the velocity
`before` and the flux `previousCarried` of the step before that, with `ratio = ρ / μ`. It
mirrors `advance_inertial_port_flow` of `cpp/core/flow_resolved_system.hpp`. -/
noncomputable def stepInherited (rate ratio : ℝ) (secondOrder : Bool)
    (moving before carried previousCarried : ℝ) : ℝ :=
  if secondOrder then rate * (2 * moving - 1 / 2 * before) - ratio * (2 * carried - previousCarried)
  else rate * moving - ratio * carried

variable {ratio step new moving before carried previousCarried : ℝ}

/-- **A step over two steps is the backward difference with the extrapolated flux.** What the
inertia takes from the new velocity, less what the step inherits, is `ρ / μ` times the backward
difference of `Stepping` and the momentum flux extrapolated to the new time. -/
theorem stepInertia_mul_sub_stepInherited_secondOrder (step_ne_zero : step ≠ 0) :
    stepInertia (ratio / step) true * new -
        stepInherited (ratio / step) ratio true moving before carried previousCarried =
      ratio *
        (backwardDifference step before moving new + extrapolation previousCarried carried) := by
  unfold stepInertia stepInherited backwardDifference extrapolation
  simp only [ite_true]
  field_simp
  ring

/-- **A first step is the backward difference over one step with the flux of the start**,
`ρ / μ` times `(new - moving) / Δt + carried`. -/
theorem stepInertia_mul_sub_stepInherited_firstOrder (step_ne_zero : step ≠ 0) :
    stepInertia (ratio / step) false * new -
        stepInherited (ratio / step) ratio false moving before carried previousCarried =
      ratio * ((new - moving) / step + carried) := by
  unfold stepInertia stepInherited
  simp only [Bool.false_eq_true, ite_false]
  field_simp
  ring

end MicroSimulator
