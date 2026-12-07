import MicroSimulator.Scheme.Flow.PortSchedule

/-!
# Use of the port schedule

Each statement about a port's schedule, the flow it gives in time, the medium a port carries,
and the step with inertia, at the type the module gives it.
-/

open MicroSimulator Matrix

section Schedule

variable {initial time : ℝ} {n i : ℕ} {times values : ℕ → ℝ} {ramp : Bool}

example : scheduled initial 0 times values ramp time = initial :=
  scheduled_zero

example (increasing : StrictMonoOn times (Set.Iio n)) (before : time < times 0) :
    scheduled initial n times values ramp time = initial :=
  scheduled_before increasing before

example (increasing : StrictMonoOn times (Set.Iio n)) (i_lt : i < n) :
    scheduled initial n times values ramp (times i) = values i :=
  scheduled_at increasing i_lt

example (increasing : StrictMonoOn times (Set.Iio n)) (i_lt : i < n) (reached : times i ≤ time)
    (ahead : i + 1 < n → time < times (i + 1)) :
    scheduled initial n times values false time = values i :=
  scheduled_held increasing i_lt reached ahead

example (increasing : StrictMonoOn times (Set.Iio n)) (n_pos : 0 < n)
    (reached : times (n - 1) ≤ time) :
    scheduled initial n times values ramp time = values (n - 1) :=
  scheduled_last increasing n_pos reached

example (increasing : StrictMonoOn times (Set.Iio n)) (next_lt : i + 1 < n)
    (within : time ∈ Set.Icc (times i) (times (i + 1))) :
    scheduled initial n times values true time =
      values i + (values (i + 1) - values i) * ((time - times i) / (times (i + 1) - times i)) :=
  scheduled_ramp increasing next_lt within

example (increasing : StrictMonoOn times (Set.Iio n)) (next_lt : i + 1 < n)
    (within : time ∈ Set.Icc (times i) (times (i + 1))) :
    scheduled initial n times values true time ∈ Set.uIcc (values i) (values (i + 1)) :=
  scheduled_ramp_mem_uIcc increasing next_lt within

example (increasing : StrictMonoOn times (Set.Iio n)) (next_lt : i + 1 < n) :
    ContinuousOn (scheduled initial n times values true) (Set.Icc (times i) (times (i + 1))) :=
  continuousOn_scheduled_ramp_Icc increasing next_lt

example (increasing : StrictMonoOn times (Set.Iio n)) (n_pos : 0 < n) :
    ContinuousOn (scheduled initial n times values true) (Set.Ici (times 0)) :=
  continuousOn_scheduled_ramp_Ici increasing n_pos

example (increasing : StrictMonoOn times (Set.Iio n)) (n_pos : 0 < n)
    (begins_at_initial : values 0 = initial) :
    Continuous (scheduled initial n times values true) :=
  continuous_scheduled_ramp increasing n_pos begins_at_initial

/-- A pressure port with a held schedule of two values holds the first between its two times. -/
example : portValue none 5 2 (fun i => i) (fun i => 10 * (i + 1)) false (1 / 2) = 10 := by
  have increasing : StrictMonoOn (fun i : ℕ => (i : ℝ)) (Set.Iio 2) :=
    fun _ _ _ _ lt => Nat.cast_lt.mpr lt
  have held := scheduled_held (initial := 5) (values := fun i : ℕ => 10 * ((i : ℝ) + 1))
    (time := 1 / 2) increasing (i := 0) (by norm_num) (by norm_num) (fun _ => by norm_num)
  simpa [portValue] using held

end Schedule

section Medium

variable {flux a : ℝ}

example : portMedium flux = PortMedium.entering ↔ 0 < flux :=
  portMedium_eq_entering_iff

example : portMedium 0 = PortMedium.leaving :=
  portMedium_zero

example (a_neg : a < 0) : portMedium (a * flux) = PortMedium.entering ↔ flux < 0 :=
  portMedium_mul_eq_entering_iff a_neg

example (a_neg : a < 0) (carries : flux ≠ 0) : portMedium (a * flux) ≠ portMedium flux :=
  portMedium_mul_ne a_neg carries

example : portMedium (a * 0) = PortMedium.leaving :=
  portMedium_mul_zero

end Medium

section Flow

open StaggeredGrid

variable {φ ι κ : Type*} [Fintype φ] [Fintype ι] [Fintype κ] {grid : StaggeredGrid φ ι}
  {b : κ → φ → ℝ} {us : κ → φ → ℝ} {ps : κ → ι → ℝ} {fDriven uDriven : φ → ℝ} {pDriven : ι → ℝ}

example (driven : grid.IsFlow fDriven uDriven pDriven)
    (flows : ∀ k, grid.IsFlow (b k) (us k) (ps k)) (π : κ → ℝ) :
    grid.IsFlow (fDriven + ∑ k, π k • b k) (uDriven + ∑ k, π k • us k)
      (pDriven + ∑ k, π k • ps k) :=
  driven.add_sum flows π

example (driven : grid.IsFlow fDriven uDriven pDriven)
    (flows : ∀ k, grid.IsFlow (b k) (us k) (ps k)) (π : ℝ → κ → ℝ) (time : ℝ) :
    grid.IsFlow (fDriven + ∑ k, π time k • b k) (uDriven + ∑ k, π time k • us k)
      (pDriven + ∑ k, π time k • ps k) :=
  isFlow_at_time driven flows π time

example {u : φ → ℝ} {p : ι → ℝ} (driven : grid.IsFlow fDriven uDriven pDriven)
    (flows : ∀ k, grid.IsFlow (b k) (us k) (ps k)) (π : κ → ℝ)
    (solved : grid.IsFlow (fDriven + ∑ k, π k • b k) u p) : u = uDriven + ∑ k, π k • us k :=
  driven.u_eq_add_sum flows π solved

example (flows : ∀ k, grid.IsFlow (b k) (us k) (ps k))
    (independent : ∀ x : κ → ℝ, ∑ k, x k • us k = 0 → x = 0) (w : φ → ℝ) (q : κ → ℝ) :
    ∃! π : κ → ℝ, ∀ m, b m ⬝ᵥ (w + ∑ k, π k • us k) = q m :=
  existsUnique_speed_port_pressures flows independent w q

example (flows : ∀ k, grid.IsFlow (b k) (us k) (ps k))
    (independent : ∀ x : κ → ℝ, ∑ k, x k • us k = 0 → x = 0) (w : ℝ → φ → ℝ) (q : ℝ → κ → ℝ)
    (time : ℝ) : ∃! π : κ → ℝ, ∀ m, b m ⬝ᵥ (w time + ∑ k, π k • us k) = q time m :=
  existsUnique_speed_port_pressures_at_time flows independent w q time

example (j : κ) (a : ℝ) (π : κ → ℝ) :
    b j ⬝ᵥ (∑ k, (a * π k) • us k) = a * (b j ⬝ᵥ ∑ k, π k • us k) :=
  flux_sum_mul j a π

example (flows : ∀ k, grid.IsFlow (b k) (us k) (ps k)) (a : ℝ) (π : κ → ℝ) :
    grid.IsFlow (a • ∑ k, π k • b k) (a • ∑ k, π k • us k) (a • ∑ k, π k • ps k) :=
  isFlow_sum_mul flows a π

example {a : ℝ} (j : κ) (a_neg : a < 0) (π : κ → ℝ) :
    portMedium (b j ⬝ᵥ (∑ k, (a * π k) • us k)) = PortMedium.entering ↔
      b j ⬝ᵥ (∑ k, π k • us k) < 0 :=
  portMedium_flux_sum_mul_eq_entering_iff j a_neg π

example {a : ℝ} (j : κ) (a_neg : a < 0) (π : κ → ℝ)
    (carries : b j ⬝ᵥ (∑ k, π k • us k) ≠ 0) :
    portMedium (b j ⬝ᵥ (∑ k, (a * π k) • us k)) ≠ portMedium (b j ⬝ᵥ ∑ k, π k • us k) :=
  portMedium_flux_sum_mul_ne j a_neg π carries

end Flow

section Inertia

open StaggeredGrid

variable {φ ι κ : Type*} [Fintype φ] [Fintype ι] [Fintype κ] {grid : StaggeredGrid φ ι}
  {b : κ → φ → ℝ} {us : κ → φ → ℝ} {ps : κ → ι → ℝ} {σ : ℝ}
  {inherited uInherited : φ → ℝ} {pInherited : ι → ℝ}

example [DecidableEq φ] {f u : φ → ℝ} {p : ι → ℝ} (σ_nonneg : 0 ≤ σ) :
    grid.IsInertialStep σ f u p ↔ (grid.withInertia σ σ_nonneg).IsFlow f u p :=
  isInertialStep_iff_isFlow_withInertia σ_nonneg

example (σ_nonneg : 0 ≤ σ) (driven : grid.IsInertialStep σ inherited uInherited pInherited)
    (steps : ∀ k, grid.IsInertialStep σ (b k) (us k) (ps k)) (π : κ → ℝ) :
    grid.IsInertialStep σ (inherited + ∑ k, π k • b k) (uInherited + ∑ k, π k • us k)
      (pInherited + ∑ k, π k • ps k) :=
  driven.add_sum σ_nonneg steps π

example {u : φ → ℝ} {p : ι → ℝ} (σ_nonneg : 0 ≤ σ)
    (driven : grid.IsInertialStep σ inherited uInherited pInherited)
    (steps : ∀ k, grid.IsInertialStep σ (b k) (us k) (ps k)) (π : κ → ℝ)
    (solved : grid.IsInertialStep σ (inherited + ∑ k, π k • b k) u p) :
    u = uInherited + ∑ k, π k • us k :=
  driven.u_eq_add_sum σ_nonneg steps π solved

example (σ_nonneg : 0 ≤ σ) (steps : ∀ k, grid.IsInertialStep σ (b k) (us k) (ps k))
    (independent : ∀ x : κ → ℝ, ∑ k, x k • us k = 0 → x = 0) (w : φ → ℝ) (q : κ → ℝ) :
    ∃! π : κ → ℝ, ∀ m, b m ⬝ᵥ (w + ∑ k, π k • us k) = q m :=
  existsUnique_inertial_speed_port_pressures σ_nonneg steps independent w q

example {ratio step new moving before carried previousCarried : ℝ} (step_ne_zero : step ≠ 0) :
    stepInertia (ratio / step) true * new -
        stepInherited (ratio / step) ratio true moving before carried previousCarried =
      ratio *
        (backwardDifference step before moving new + extrapolation previousCarried carried) :=
  stepInertia_mul_sub_stepInherited_secondOrder step_ne_zero

example {ratio step new moving before carried previousCarried : ℝ} (step_ne_zero : step ≠ 0) :
    stepInertia (ratio / step) false * new -
        stepInherited (ratio / step) ratio false moving before carried previousCarried =
      ratio * ((new - moving) / step + carried) :=
  stepInertia_mul_sub_stepInherited_firstOrder step_ne_zero

end Inertia
