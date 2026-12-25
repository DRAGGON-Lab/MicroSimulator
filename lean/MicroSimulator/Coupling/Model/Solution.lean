module

public import MicroSimulator.Coupling.Model.CoupledModel /- CoupledModel -/
public import MicroSimulator.Foundations.Integrates /- Integrates -/

/-!
# Solutions between events

Between two events the same cells are alive, and a colony moves by the laws of its model. A *motion*
is what such a colony does over a stretch of time, and `CoupledModel.IsSolution` says that it obeys
the laws, with one condition for each.

## Rates

The rate at which a quantity changes can jump, when two cells touch for example. The quantity is
still the integral of its rate, and `Integrates` states a law of change in this form.

## Species

Growth dilutes the species of a cell. The law is stated of the amount `q B`, for the concentration
`q` and the biomass `B`, which only the cell's own chemistry changes,

  `d(q B)/dt = e B`,

where `e` is the rate of its rule. Dilution by growth, `dq/dt = e - q (dB/dt) / B`, follows.

## Signals

The law of a signal is weak in space as well: it gives the rate of change of `∫ c φ` for every
smooth `φ` that vanishes near the ports. In the ports the signal stands at its level, by
`Device.solutes`. A concentration is bounded, which is asked apart from the weak equation. The proof
that a signal has one course uses it where the fluid has no greatest speed, as at a corner.
-/

@[expose] public section

open MeasureTheory Set

namespace MicroSimulator

/-- **Motions** of the cells `alive`: all that a colony does over a stretch of time, whose times
count from its start. -/
structure Motion {σ : Type*} (device : Device σ) (κ ξ η M : Type*) (alive : Finset Name) where
  /-- each cell -/
  cell : ℝ → alive → Cell ξ η M
  /-- the rod of each cell under its load -/
  rod : ℝ → alive → Rod
  /-- what contacts do to each cell -/
  g : ℝ → alive → ContactForce
  /-- the velocity of the fluid -/
  u : ℝ → Lp ℝ³ 2 device.volume
  /-- the concentration of each signal, with its gradient -/
  c : ℝ → κ → device.SoluteField

namespace Motion

variable {σ κ ξ η M : Type*} {device : Device σ} {alive : Finset Name}
  (motion : Motion device κ ξ η M alive) (t₀ t : ℝ)

/-- The posture of a motion that starts at `t₀`, after the time `t`. -/
noncomputable def posture : Posture device κ ξ η M where
  t := t₀ + t
  alive := alive
  cell := motion.cell t
  c k := (motion.c t k).fst
  rod := motion.rod t
  g := motion.g t

/-- The instant of a motion that starts at `t₀`, after the time `t`. -/
noncomputable def instant : Instant device κ ξ η M where
  toPosture := motion.posture t₀ t
  u := motion.u t
  dc k := (motion.c t k).snd

end Motion

/-- **Solutions between events.** A motion that starts from `start` and obeys the laws of the model
for the time `T`. -/
structure CoupledModel.IsSolution {σ κ ξ η M : Type*} [DecidableEq η] {device : Device σ}
    (model : CoupledModel device κ ξ η M) (T : ℝ) (start : State device κ ξ η M)
    (motion : Motion device κ ξ η M start.alive) : Prop where
  /-- the cells start as stated -/
  cell_start : motion.cell 0 = start.cell
  /-- the signals start as stated -/
  c_start : ∀ k, (motion.c 0 k).fst = start.c k
  /-- cells keep their marks -/
  mark : ∀ t ∈ Icc 0 T, ∀ i, (motion.cell t i).mark = (start.cell i).mark
  /-- nothing happens to a cell by chance -/
  chances : ∀ t ∈ Icc 0 T, ∀ i, (motion.cell t i).chances = (start.cell i).chances
  /-- cells keep their radius -/
  radius : ∀ t ∈ Icc 0 T, ∀ i, (motion.cell t i).rest.r = (start.cell i).rest.r
  /-- a load does not move the center -/
  rod_x : ∀ t ∈ Icc 0 T, ∀ i, (motion.rod t i).x = (motion.cell t i).rest.x
  /-- a load does not turn the axis -/
  rod_p : ∀ t ∈ Icc 0 T, ∀ i, (motion.rod t i).p = (motion.cell t i).rest.p
  /-- a load takes nothing from the radius -/
  rod_r : ∀ t ∈ Icc 0 T, ∀ i, (motion.rod t i).r = (motion.cell t i).rest.r
  /-- a cell is shorter than at rest by its compression -/
  rod_l : ∀ t ∈ Icc 0 T, ∀ i,
    (motion.rod t i).l = (motion.cell t i).rest.l - (motion.cell t i).C
  /-- no compression is negative -/
  C_nonneg : ∀ t ∈ Icc 0 T, ∀ i, 0 ≤ (motion.cell t i).C
  /-- the contacts obey their law -/
  contact : ∀ t ∈ Icc 0 T,
    model.contact.Exerts (motion.rod t) (fun i => (motion.cell t i).mark) (motion.g t)
  /-- the flow obeys its law among the cells -/
  flow : ∀ᵐ t, t ∈ Icc 0 T →
    model.flow.Solves (start.t + t) (model.body (motion.instant start.t t)) (motion.u t)
  /-- the forces on a cell move it -/
  moves : ∀ i, Integrates T (fun t => (motion.cell t i).rest.x)
    fun t => model.velocity (motion.instant start.t t) i
  /-- the fluid and the contacts of a cell turn it -/
  turns : ∀ i, Integrates T (fun t => (motion.cell t i).rest.p)
    fun t => model.turning (motion.instant start.t t) i
  /-- growth lengthens a cell -/
  elongates : ∀ i, Integrates T (fun t => (motion.cell t i).rest.l)
    fun t => model.elongation (motion.instant start.t t) i
  /-- a load shortens a cell -/
  yields : ∀ i, Integrates T (fun t => (motion.cell t i).C)
    fun t => model.yielding (motion.instant start.t t) i
  /-- the chemistry of a cell changes the amounts of its species -/
  expresses : ∀ i s,
    Integrates T (fun t => (motion.cell t i).q s * (motion.cell t i).rest.B) fun t =>
      model.rules.expression (model.reading (motion.instant start.t t) i)
        (model.gain (motion.instant start.t t) i) s * (motion.cell t i).rest.B
  /-- no level of a species is negative -/
  species_nonneg : ∀ t ∈ Icc 0 T, ∀ i s, 0 ≤ (motion.cell t i).q s
  /-- the wait for a random event passes at the rate of the hazard -/
  waits : ∀ i sort, Integrates T (fun t => (motion.cell t i).waited sort)
    fun t => model.events.hazard (motion.posture start.t t) i sort
  /-- the signals are continuous in time -/
  c_continuous : ∀ k, ContinuousOn (fun t => (motion.c t k).fst) (Icc 0 T)
  /-- the signals and their gradients are square-integrable in time -/
  square_integrable : ∀ k, MemLp (fun t => motion.c t k) 2 (volume.restrict (Icc 0 T))
  /-- the signals stand at their levels in the ports -/
  c_mem : ∀ k, ∀ᵐ t, t ∈ Icc 0 T →
    motion.c t k ∈ device.solutes (model.level k (start.t + t) (motion.u t))
  /-- no concentration is negative -/
  c_nonneg : ∀ k, ∀ t ∈ Icc 0 T, 0 ≤ (motion.c t k).fst
  /-- there is a greatest concentration -/
  c_bounded : ∀ k, ∃ M, ∀ t ∈ Icc 0 T, ∀ᵐ x ∂device.volume, |(motion.c t k).fst x| ≤ M
  /-- the signals obey their law of transport -/
  transports : ∀ k φ, device.IsTestSolute 0 φ →
    Integrates T (fun t => ∫ x, (motion.c t k).fst x * φ x ∂device.volume)
      fun t => model.transport (motion.instant start.t t) k φ

variable {σ κ ξ η M : Type*} [DecidableEq η] {device : Device σ}
  {model : CoupledModel device κ ξ η M} {T : ℝ}
  {start : State device κ ξ η M} {motion : Motion device κ ξ η M start.alive}

/-- The compression of every cell of a solution is in order. -/
theorem CoupledModel.IsSolution.isPressed (solves : model.IsSolution T start motion) {t : ℝ}
    (t_mem : t ∈ Icc 0 T) (i : start.alive) : (motion.cell t i).IsPressed := by
  have l_nonneg := (motion.rod t i).l_nonneg
  rw [solves.rod_l t t_mem i] at l_nonneg
  exact ⟨solves.C_nonneg t t_mem i, sub_nonneg.mp l_nonneg⟩

/-- **The rods of a solution are those of its cells under their loads.** -/
theorem CoupledModel.IsSolution.rod_eq_pressed (solves : model.IsSolution T start motion) {t : ℝ}
    (t_mem : t ∈ Icc 0 T) (i : start.alive) : motion.rod t i = (motion.cell t i).pressed := by
  have x_eq := solves.rod_x t t_mem i
  have p_eq := solves.rod_p t t_mem i
  have r_eq := solves.rod_r t t_mem i
  have l_eq := (solves.rod_l t t_mem i).trans (solves.isPressed t_mem i).l_eq.symm
  generalize motion.rod t i = rod at *
  obtain ⟨x, p, l, r, _, _, _⟩ := rod
  simp only at x_eq p_eq r_eq l_eq
  subst x_eq p_eq r_eq l_eq
  rfl

end MicroSimulator
