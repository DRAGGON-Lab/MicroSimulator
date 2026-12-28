module

public import MicroSimulator.Convergence.Advancing /- exists_isAdvanced_near -/
public import MicroSimulator.Convergence.Record /- Record -/
public import MicroSimulator.Foundations.OneStep /- exists_isStepped_near -/

/-!
# Runs of cells that are alone

A document may state no signals and no ports. Its cells grow, push on each other and on walls, swim,
and make species, in open space, on a floor, in a dish, or in a chamber. Its fluid is still, and a
run of it solves nothing on a grid. Each step advances the numbers of the cells where they read no
flow, `Model.IsLoneRun`. Such runs converge to the solution of the
document, `Model.exists_lone_run_near`, whatever the shape of its device.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open MicroSimulator.Lattice (Direction)

namespace MicroSimulator.Model

open Document

variable {model : Model} {start : model.State} {limits : model.Limits} {reach T : ℝ}

/-- There are no signals. -/
theorem isEmpty_of_isLone (lone : model.isLone) : IsEmpty (Fin model.names.signals) := by
  simp only [isLone, Bool.and_eq_true, decide_eq_true_eq] at lone
  exact lone.1 ▸ Fin.isEmpty

/-- **The fluid is still** around cells that are alone, whatever they do. -/
theorem flowOf_of_isLone (sound : model.isSound) (lone : model.isLone) (s : Sensed start)
    (P : model.Settings) : flowOf s P = 0 := by
  simp only [isLone, Bool.and_eq_true, decide_eq_true_eq] at lone
  have ignores : ¬ model.answers := fun answers => by
    have enabled := enabled_of_answers answers
    have forces : model.answersForces := by
      simp only [isSound, Bool.and_eq_true] at sound
      exact sound.1.1.2
    simp [answersForces, enabled, lone.2] at forces
  have none : model.pushes P = 0 := by
    have : IsEmpty model.numbers := by
      rw [lone.2]
      infer_instance
    rw [pushes, Finset.univ_eq_empty, Finset.sum_empty, zero_apply]
  unfold flowOf fluidMotionOf
  rw [dite_eq_right ignores, none, map_zero, map_zero]

/-- So their numbers change at the rates that they have where they read no flow. -/
theorem changeAt_of_isLone (sound : model.isSound) (lone : model.isLone) (P : model.Settings)
    (s : Sensed start) : changeAt P s = rateBy s 0 := by
  refine congrArg (changeOf · s) (funext fun i => ?_)
  rw [feltOf, flowOf_of_isLone sound lone]
  refine (model.felt_zero _).trans ?_
  simp [feltBy]
  rfl

/-- **A record is that of a run of cells that are alone**, with steps of length `Δt` and errors of
at most `d`. -/
structure IsLoneRun {g : FluidGrid ℝ} (record : Record start g) (d Δt : ℝ) : Prop where
  /-- time passes -/
  Δt_pos : 0 < Δt
  /-- the steps are short -/
  Δt_le : Δt ≤ d
  /-- the cells begin with the numbers that they have in the state -/
  begins : ‖record.Z 0 - numbersOf start.cell‖ ≤ d
  /-- a step moves them where the fluid is still, in substeps where they push -/
  moves : ∀ n < record.N, record.Moves 0 d Δt n

/-- **The runs of cells that are alone approach their solution** between two events, from near
starts. -/
theorem exists_lone_run_near (sound : model.isSound) (lone : model.isLone)
    (inRange : InRange limits reach start) (T_nonneg : 0 ≤ T) {motion : MotionFrom start}
    (solves : model.coupled.IsSolution T start motion) {ε : ℝ} (ε_pos : 0 < ε) :
    ∃ d₀ > 0, ∀ᶠ alike in 𝓝 (Alike.self inRange),
      ‖(numbersOf alike.cell : Number start → ℝ) - numbersOf start.cell‖ ≤ d₀ →
        ∀ {g : FluidGrid ℝ} {d Δt : ℝ} {record : Record alike.state g}, d ≤ d₀ →
          IsLoneRun record d Δt → record.N * Δt ≤ T →
            ∀ n ≤ record.N, ‖record.Z n - numbersOf (motion.cell (n * Δt))‖ ≤ ε := by
  have none := isEmpty_of_isLone lone
  let x (t : ℝ) : Number start → ℝ := numbersOf (motion.cell t)
  let f (_ : ℝ) (z : Number start → ℝ) : Number start → ℝ := rateBy ((0, z) : Sensed start) 0
  have law : Integrates T x fun s => f s (x s) := by
    refine integrates_pi.mpr fun j => ?_
    have := numbers_isSolution solves inRange.unpressed T_nonneg (ρ := fun _ => 0)
      (fun _ _ _ k => isEmptyElim k) (fun _ _ _ k => isEmptyElim k) j
    simpa only [changeAt_of_isLone sound lone] using this
  have continuous := law.continuousOn T_nonneg
  have rates : LocallyLipschitz fun z : Number start → ℝ => rateBy ((0, z) : Sensed start) 0 :=
    fun z => (locallyLipschitz_rateBy sound inRange).comp
      ((LocallyLipschitz.prodMk (.const 0) .id).prodMk (.const 0)) z
  obtain ⟨A, x_le⟩ := isCompact_Icc.exists_bound_of_continuousOn continuous
  let R : ℝ := A + 1
  obtain ⟨K, K_nonneg, near⟩ := IsLipschitzWithin.of_locallyLipschitz (R := R) rates
  have within {t : ℝ} (t_mem : t ∈ Icc 0 T) {y : Number start → ℝ} (close : ‖y - x t‖ ≤ 1) :
      ‖y‖ ≤ R := by
    have := norm_le_norm_add_norm_sub' y (x t)
    simp only [R]
    linarith [x_le t t_mem]
  obtain ⟨d', d'_pos, close⟩ := exists_isStepped_near (r := 1) law
    (rates.continuous.comp_continuousOn continuous)
    (fun s s_mem y y_near => near y (x s) (within s_mem y_near) (within s_mem (by simp)))
      T_nonneg K_nonneg one_pos ε_pos
  obtain ⟨e, e_pos, advances⟩ := exists_isAdvanced_near sound inRange R d'_pos
  -- how fast the cells change
  obtain ⟨F, F_nonneg, f_le⟩ := (IsLipschitzWithin.of_locallyLipschitz (R := R) rates).exists_le
  obtain ⟨ν, ν_pos, ν_one, ν_ε, ν_d'⟩ : ∃ ν > 0, ν ≤ 1 ∧ ν ≤ ε ∧ ν ≤ d' :=
    ⟨min 1 (min ε d'), by positivity, min_le_left _ _, (min_le_right _ _).trans (min_le_left _ _),
      (min_le_right _ _).trans (min_le_right _ _)⟩
  let D : ℝ := 4 + 4 * F + 2 * d' + K * F
  have D_pos : 0 < D := by positivity
  refine ⟨min (ν / D) e, by positivity, ?_⟩
  filter_upwards [advances] with alike advances
  intro numbers g d Δt record d_le run ends n n_le
  have ⟨to_D, to_e⟩ := le_min_iff.mp d_le
  have numbers := numbers.trans (min_le_left _ _)
  have Δt_pos := run.Δt_pos
  have Δt_le := run.Δt_le
  have d_nonneg : 0 ≤ d := Δt_pos.le.trans Δt_le
  rw [le_div_iff₀ D_pos] at to_D numbers
  have ⟨h₁, h₂, h₃⟩ : 0 ≤ d * F ∧ 0 ≤ d * d' ∧ 0 ≤ d * (K * F) :=
    ⟨by positivity, by positivity, by positivity⟩
  have parts : 4 * d + 4 * (d * F) + 2 * (d * d') + d * (K * F) ≤ ν := by
    simp only [D] at to_D
    linarith
  have near_start : 4 * ‖(numbersOf alike.cell : Number start → ℝ) - numbersOf start.cell‖ ≤ ν := by
    refine (le_of_eq (mul_comm _ _)).trans ((mul_le_mul_of_nonneg_left ?_
      (norm_nonneg _)).trans numbers)
    simp only [D]
    linarith [mul_nonneg K_nonneg F_nonneg]
  have first : x 0 = numbersOf start.cell := congrArg numbersOf solves.cell_start
  have start_near : ‖record.Z 0 - x 0‖ ≤ d + ν / 4 := by
    have own : ‖record.Z 0 - (numbersOf alike.cell : Number start → ℝ)‖ ≤ d := run.begins
    rw [first]
    exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add own (by linarith))
  have zero_mem : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, T_nonneg⟩
  have steps {n : ℕ} (n_lt : n < record.N) (size : ‖record.Z n‖ ≤ R)
      (own : IsAdvanced (record.hear n, record.Z n) 0 d Δt (record.Z (n + 1))) :
      ‖record.Z (n + 1) - record.Z n - Δt • f (n * Δt) (record.Z n)‖ ≤ Δt * d' := by
    have R_nonneg : 0 ≤ R := (norm_nonneg _).trans size
    have nothing : record.hear n = 0 := funext fun _ => funext fun k => isEmptyElim k
    rw [nothing] at own
    exact advances (0, record.Z n) 0 (record.Z (n + 1)) d Δt (max_le (by simpa) size)
      (by simpa) Δt_pos (Δt_le.trans to_e) to_e own
  rcases n.eq_zero_or_pos with rfl | n_pos
  · rw [Nat.cast_zero, zero_mul]
    exact start_near.trans (by linarith)
  have N_pos : 0 < record.N := n_pos.trans_le n_le
  -- whatever the first step does, it is short, and so is one at the rate where it ends
  have little : ‖record.Z 1 - record.Z 0‖ ≤ d + d * F + d * d' := by
    rcases run.moves 0 N_pos with own | ⟨-, little⟩
    · have size := within zero_mem (y := record.Z 0) (start_near.trans (by linarith))
      have moved := steps N_pos size own
      have rate := mul_le_mul Δt_le (f_le _ size) (norm_nonneg _) d_nonneg
      have := mul_le_mul_of_nonneg_right Δt_le d'_pos.le
      have split : record.Z 1 - record.Z 0 = (record.Z (0 + 1) - record.Z 0 -
          Δt • f ((0 : ℕ) * Δt) (record.Z 0)) + Δt • f ((0 : ℕ) * Δt) (record.Z 0) :=
        (sub_add_cancel _ _).symm
      rw [split]
      refine (norm_add_le_of_le moved (((norm_smul _ _).trans (by
        rw [Real.norm_of_nonneg Δt_pos.le])).trans_le rate)).trans (by linarith)
    · exact little.trans (by linarith)
  have one_near : ‖record.Z 1 - x 0‖ ≤ d + d * F + d * d' + (d + ν / 4) :=
    (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add little start_near)
  have one_size := within zero_mem (one_near.trans (by linarith))
  let v : Number start → ℝ := f 0 (record.Z 1)
  have v_le : ‖Δt • v‖ ≤ d * F := by
    rw [norm_smul, Real.norm_of_nonneg Δt_pos.le]
    exact mul_le_mul Δt_le (f_le _ one_size) (norm_nonneg _) d_nonneg
  let X (n : ℕ) : Number start → ℝ := if n = 0 then record.Z 1 - Δt • v else record.Z n
  have X_zero : X 0 = record.Z 1 - Δt • v := ite_eq_left rfl
  have X_succ (n : ℕ) : X (n + 1) = record.Z (n + 1) := ite_eq_right n.succ_ne_zero
  have starts : ‖X 0 - x 0‖ ≤ ν := by
    rw [X_zero, sub_right_comm]
    exact (norm_sub_le _ _).trans ((add_le_add one_near v_le).trans (by linarith))
  have own := close (N := record.N) (t := fun n => n * Δt) (X := X) {
    t_zero := by simp
    t_le := fun n _ => by push_cast; linarith
    short := fun n _ => by push_cast; linarith
    starts := starts.trans ν_d'
    steps := fun n n_lt here => ?_ } ends n n_le
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero n_pos.ne'
    rwa [X_succ] at own
  · change ‖X (n + 1) - X n - (((n + 1 : ℕ) : ℝ) * Δt - n * Δt) • f (n * Δt) (X n)‖ ≤
      (((n + 1 : ℕ) : ℝ) * Δt - n * Δt) * d'
    rw [show ((n + 1 : ℕ) : ℝ) * Δt - n * Δt = Δt by push_cast; ring, X_succ]
    cases n with
    | zero =>
      have split : record.Z (0 + 1) - X 0 - Δt • f ((0 : ℕ) * Δt) (X 0) =
          Δt • (f 0 (record.Z 1) - f 0 (X 0)) := by
        rw [X_zero, smul_sub]
        change record.Z 1 - (record.Z 1 - Δt • v) - Δt • f 0 _ = Δt • v - Δt • f 0 _
        abel
      rw [split, norm_smul, Real.norm_of_nonneg Δt_pos.le]
      refine mul_le_mul_of_nonneg_left ?_ Δt_pos.le
      refine (near _ _ one_size (within zero_mem (starts.trans ν_one))).trans ?_
      rw [X_zero, sub_sub_cancel]
      refine (mul_le_mul_of_nonneg_left v_le K_nonneg).trans ?_
      linarith
    | succ m =>
      rw [X_succ] at here ⊢
      have t_mem : ((m + 1 : ℕ) : ℝ) * Δt ∈ Icc 0 T := ⟨by positivity,
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr n_lt.le) Δt_pos.le).trans ends⟩
      rcases run.moves (m + 1) n_lt with own | ⟨first, -⟩
      · exact steps n_lt (within t_mem here) own
      · exact absurd first m.succ_ne_zero

/-! ### Runs of either kind -/

/-- **A record is that of a run** of a document: of cells that are alone, or of cells in a flow with
their signals. -/
structure IsAnyRun {g : FluidGrid ℝ} (record : Record start g) (o : ℝ³)
    (behind : g.FluidSite → Direction → Behind g.FluidSite ℕ) (lag : ℕ)
    (H G R α D₁ d Δt : ℝ) : Prop where
  /-- cells that are alone step by themselves -/
  alone : model.isLone → IsLoneRun record d Δt
  /-- others do so with the flow and the signals on the grid -/
  among : ¬ model.isLone → IsRun record o behind lag H G R α D₁ d Δt

namespace IsAnyRun

variable {g : FluidGrid ℝ} {record : Record start g} {o : ℝ³}
  {behind : g.FluidSite → Direction → Behind g.FluidSite ℕ} {lag : ℕ} {H G R α D₁ d Δt : ℝ}
  (run : IsAnyRun record o behind lag H G R α D₁ d Δt)
include run

/-- Time passes. -/
theorem Δt_pos : 0 < Δt := by
  by_cases lone : model.isLone
  exacts [(run.alone lone).Δt_pos, (run.among lone).Δt_pos]

/-- The steps are short. -/
theorem Δt_le : Δt ≤ d := by
  by_cases lone : model.isLone
  exacts [(run.alone lone).Δt_le, (run.among lone).Δt_le]

/-- A run with signals is one on a grid. -/
theorem of_signal (k : Fin model.names.signals) : IsRun record o behind lag H G R α D₁ d Δt :=
  run.among fun lone => (isEmpty_of_isLone lone).false k

end IsAnyRun

end MicroSimulator.Model
