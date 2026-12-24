module

public import MicroSimulator.Coupling.Solution /- IsSolution -/
public import MicroSimulator.Integrates /- Integrates.integrable_of_mem -/

/-!
# A solution goes on from each of its states

The laws of a model say how its state changes and not when a run began. So what a solution does
after a time `s` is a solution from the state it has reached, `CoupledModel.IsSolution.restart`. An
event may then be described by the state in which it falls.
-/

@[expose] public section

open MeasureTheory Set

namespace MicroSimulator

/-- **A law of change holds from every time on.** -/
theorem Integrates.restart {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {T s : ℝ}
    {f rate : ℝ → E} (integrates : Integrates T f rate) (s_mem : s ∈ Icc 0 T) :
    Integrates (T - s) (fun t => f (s + t)) fun t => rate (s + t) := by
  have part : IntervalIntegrable rate volume s T :=
    (integrates.integrable_of_mem s_mem).symm.trans
      (integrates.integrable_of_mem ⟨s_mem.1.trans s_mem.2, le_rfl⟩)
  refine ⟨by simpa using part.comp_add_left s, fun t t_mem => ?_⟩
  have now : s + t ∈ Icc 0 T := ⟨add_nonneg s_mem.1 t_mem.1, by linarith [t_mem.2]⟩
  rw [intervalIntegral.integral_comp_add_left (fun t => rate t) s, add_zero,
    integrates.eq _ now, integrates.eq _ s_mem, add_assoc,
    intervalIntegral.integral_add_adjacent_intervals (integrates.integrable_of_mem s_mem)
      ((integrates.integrable_of_mem s_mem).symm.trans (integrates.integrable_of_mem now))]

variable {σ κ ξ M : Type*} {device : Device σ}

/-- **What a motion does after the time `s`.** -/
def Motion.after {alive : Finset Name} (motion : Motion device κ ξ M alive) (s : ℝ) :
    Motion device κ ξ M alive where
  cell t := motion.cell (s + t)
  rod t := motion.rod (s + t)
  g t := motion.g (s + t)
  u t := motion.u (s + t)
  c t := motion.c (s + t)

/-- Its postures are those of the motion, later. -/
theorem Motion.posture_after {alive : Finset Name} (motion : Motion device κ ξ M alive)
    (t₀ s t : ℝ) : (motion.after s).posture (t₀ + s) t = motion.posture t₀ (s + t) := by
  unfold posture
  rw [add_assoc]
  rfl

/-- The instant of a motion after the time `t`, when a clock shows `now`. -/
private noncomputable abbrev Motion.instantAt {alive : Finset Name}
    (motion : Motion device κ ξ M alive) (now t : ℝ) : Instant device κ ξ M where
  toPosture := { motion.posture 0 t with t := now }
  u := motion.u t
  dc k := (motion.c t k).snd

/-- What holds at almost every time holds at almost every time counted from `s`. -/
private theorem ae_after {T s : ℝ} (s_nonneg : 0 ≤ s) {p : ℝ → Prop}
    (all : ∀ᵐ t, t ∈ Icc 0 T → p t) : ∀ᵐ t, t ∈ Icc 0 (T - s) → p (s + t) := by
  filter_upwards [(measurePreserving_add_left volume s).quasiMeasurePreserving.ae all]
    with t holds t_mem
  exact holds ⟨add_nonneg s_nonneg t_mem.1, by linarith [t_mem.2]⟩

/-- **A solution goes on from each of its states.** -/
theorem CoupledModel.IsSolution.restart {model : CoupledModel device κ ξ M} {T s : ℝ}
    {start : State device κ ξ M} {motion : Motion device κ ξ M start.alive}
    (solves : model.IsSolution T start motion) (s_mem : s ∈ Icc 0 T) :
    model.IsSolution (T - s) (motion.posture start.t s).toState (motion.after s) := by
  have later {t : ℝ} (t_mem : t ∈ Icc 0 (T - s)) : s + t ∈ Icc 0 T :=
    ⟨add_nonneg s_mem.1 t_mem.1, by linarith [t_mem.2]⟩
  have length_nonneg : 0 ≤ T - s := sub_nonneg.mpr s_mem.2
  have time (t : ℝ) : start.t + s + t = start.t + (s + t) := add_assoc _ _ _
  refine
    { cell_start := congrArg motion.cell (add_zero s)
      c_start := fun k => congrArg (fun t => (motion.c t k).fst) (add_zero s)
      mark := fun t t_mem i => (solves.mark _ (later t_mem) i).trans (solves.mark s s_mem i).symm
      events := fun t t_mem i =>
        (solves.events _ (later t_mem) i).trans (solves.events s s_mem i).symm
      radius := fun t t_mem i =>
        (solves.radius _ (later t_mem) i).trans (solves.radius s s_mem i).symm
      rod_x := fun t t_mem => solves.rod_x _ (later t_mem)
      rod_p := fun t t_mem => solves.rod_p _ (later t_mem)
      rod_r := fun t t_mem => solves.rod_r _ (later t_mem)
      rod_l := fun t t_mem => solves.rod_l _ (later t_mem)
      C_nonneg := fun t t_mem => solves.C_nonneg _ (later t_mem)
      contact := fun t t_mem => solves.contact _ (later t_mem)
      flow := ?_
      moves := fun i => ?_
      turns := fun i => ?_
      elongates := fun i => ?_
      yields := fun i => ?_
      expresses := fun i q => ?_
      species_nonneg := fun t t_mem => solves.species_nonneg _ (later t_mem)
      waits := fun i => ?_
      c_continuous := fun k => (solves.c_continuous k).comp (f := fun t => s + t)
        (continuous_const.add continuous_id).continuousOn fun _ => later
      square_integrable := fun k => ?_
      c_mem := fun k => ?_
      c_nonneg := fun k t t_mem => solves.c_nonneg k _ (later t_mem)
      transports := fun k φ test => ?_ }
  · filter_upwards [ae_after s_mem.1 solves.flow] with t law t_mem
    change model.flow.Solves (start.t + s + t)
      (model.body (motion.instantAt (start.t + s + t) (s + t))) _
    rw [time]
    exact law t_mem
  · exact ((solves.moves i).restart s_mem).congr length_nonneg fun t _ =>
      congrArg (fun now => model.velocity (motion.instantAt now (s + t)) i) (time t).symm
  · exact ((solves.turns i).restart s_mem).congr length_nonneg fun t _ =>
      congrArg (fun now => model.turning (motion.instantAt now (s + t)) i) (time t).symm
  · exact ((solves.elongates i).restart s_mem).congr length_nonneg fun t _ =>
      congrArg (fun now => model.elongation (motion.instantAt now (s + t)) i) (time t).symm
  · exact ((solves.yields i).restart s_mem).congr length_nonneg fun t _ =>
      congrArg (fun now => model.yielding (motion.instantAt now (s + t)) i) (time t).symm
  · exact ((solves.expresses i q).restart s_mem).congr length_nonneg fun t _ =>
      congrArg (fun now => model.rules.expression (model.reading (motion.instantAt now (s + t)) i)
        (model.gain (motion.instantAt now (s + t)) i) q * (motion.cell (s + t) i).rest.B)
          (time t).symm
  · exact ((solves.waits i).restart s_mem).congr length_nonneg fun t _ =>
      congrArg (fun now => model.events.hazard (motion.instantAt now (s + t)).toPosture i)
        (time t).symm
  · have moved := (solves.square_integrable k).comp_measurePreserving
      ((measurePreserving_add_left volume s).restrict_preimage measurableSet_Icc)
    refine moved.mono_measure (Measure.restrict_mono (fun t t_mem => later t_mem) le_rfl)
  · filter_upwards [ae_after s_mem.1 (solves.c_mem k)] with t inside t_mem
    change motion.c (s + t) k ∈ device.solutes (model.level k (start.t + s + t))
    rw [time]
    exact inside t_mem
  · exact ((solves.transports k φ test).restart s_mem).congr length_nonneg fun t _ =>
      congrArg (fun now => model.transport (motion.instantAt now (s + t)) k φ) (time t).symm

end MicroSimulator
