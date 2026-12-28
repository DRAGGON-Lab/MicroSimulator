module

public import MicroSimulator.Coupling.Exchange.KeptSolve /- Grip.exists_lagged_error_le -/
public import MicroSimulator.Foundations.LateError /- exists_late_error_le, exists_lagged_bound -/
public import MicroSimulator.Foundations.OneStep /- Integrates -/

/-!
# A colony and the flow it stirs converge together

Cells hold back the fluid and push it, and the fluid carries them. The flow may be resolved over the
depth of the device or a shallow one, `Grip`. In a device with corners it is a weak flow, whose
gradients have no bound or which has none. A run advances its cells by what they read of the
last solve, and solves for the flow again with the cells where they are then. The solve has the drag
of the cells on its own velocity, but takes their push from the velocity that they read before. It
may keep both for a few steps, while the pressures at the ports go on.

`Stirring.converges` proves that the cells of such a run approach those of the model, and so does
what they read of the flow. Three errors feed each other. The cells are carried by what they read,
the drag and the push of a solve are those of cells that are off their course, and the push comes
from a velocity that is out of date. The last is no small error, but each solve forgets a share of
it (`Grip.exists_lagged_error_le`), and so the errors of all solves together stay small
(`exists_late_error_le`). What the first solve is given need not be right at all, since it is
forgotten too.

A run may move its cells in shorter steps than those that are counted here, by the same reading of
the flow. What that adds to the rate over the whole step is among the errors that go to zero.
-/

@[expose] public section

open MeasureTheory Set Matrix
open scoped Topology

namespace MicroSimulator

/-- **Cells that stir the flow** which carries them. The state `z` of the cells decides the shape
and the place `rod` of each, its drag `ζ`, and its weight at a place. What all of them read of the
flow is `seen`, and what they hear of signals is `heard`. By these and the state, each gives the
fluid beside it the velocity `give`, so that the fluid feels the push `ζ (give - u)`, and the state
changes at the rate `f`. Within the distance `r` of the course all of these follow the state, what
is read, and what is heard, at most at the rate `L`.

An element of `J` is a place where a cell reads the flow, by a kernel of its own. A cell may read it
at several places, such as to either side of it, where the difference turns the cell. Such a place
has no drag. -/
structure Stirring (J E F : Type*) [Fintype J] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [SeminormedAddCommGroup F] {σ : Type*} [DecidableEq σ] (device : Device σ)
    (kernel : J → Kernel device) (T : ℝ) where
  /-- the course of the state -/
  z : ℝ → E
  /-- how the walls hold the fluid -/
  grip : Grip
  /-- the flow -/
  u : ℝ → device.VelocityField
  /-- the ports that state how much enters, and no pressure -/
  stating : Finset σ
  /-- the pressures of the others -/
  P : ℝ → σ → ℝ
  /-- what each cell reads of the flow -/
  seen : ℝ → J → ℝ³
  /-- what the cells hear of signals -/
  heard : ℝ → F
  /-- the shape and the place of a cell -/
  rod : J → E → Rod
  /-- the weight of a cell at a place, up to the walls -/
  weight : J → E → ℝ³ → ℝ
  /-- the drag of a cell -/
  ζ : J → E → ℝ
  /-- the velocity that a cell gives the fluid -/
  give : J → E → (J → ℝ³) → F → ℝ³
  /-- the rate of the state -/
  f : ℝ → E → (J → ℝ³) → F → E
  /-- the viscosity -/
  μ : ℝ
  /-- how far around the course everything follows the state -/
  r : ℝ
  /-- how fast it does -/
  L : ℝ
  /-- the greatest weight -/
  W : ℝ
  /-- the least drag, but for none -/
  least : ℝ
  /-- the fluid is viscous -/
  μ_pos : 0 < μ
  /-- everything follows within some distance -/
  r_pos : 0 < r
  /-- it does so at some speed -/
  L_nonneg : 0 ≤ L
  /-- weights have a bound -/
  W_nonneg : 0 ≤ W
  /-- a drag has a least size -/
  least_pos : 0 < least
  /-- a cell reads the flow by its weights -/
  seen_eq : ∀ t ∈ Icc 0 T, ∀ c, seen t c = (kernel c).read (rod c (z t)) (u t).fst
  /-- the state changes at the rate -/
  law : Integrates T z fun t => f t (z t) (seen t) (heard t)
  /-- the rate has no jump along the course -/
  continuous_rate : ContinuousOn (fun t => f t (z t) (seen t) (heard t)) (Icc 0 T)
  /-- nor has what is heard -/
  continuous_heard : ContinuousOn heard (Icc 0 T)
  /-- nor has the flow -/
  continuous_u : ContinuousOn u (Icc 0 T)
  /-- nor have the pressures -/
  continuous_P : ∀ i, ContinuousOn (fun t => P t i) (Icc 0 T)
  /-- the flow is that of the ports, of the drag of the cells, and of their push -/
  flow : ∀ t ∈ Icc 0 T, grip.IsFlow device stating (P t)
    (fun x => ∑ c, ζ c (z t) * weight c (z t) x / μ)
    (fun x => ∑ c, (ζ c (z t) * weight c (z t) x / μ) • give c (z t) (seen t) (heard t)) (u t)
  /-- the weights are those by which a cell reads -/
  weight_eq : ∀ t ∈ Icc 0 T, ∀ y, ‖y - z t‖ ≤ r → ∀ c, ∀ x ∈ device.Ω,
    (kernel c).w (rod c y) x = weight c y x
  /-- they have a bound -/
  weight_le : ∀ t ∈ Icc 0 T, ∀ y, ‖y - z t‖ ≤ r → ∀ c, ∀ x ∈ closure device.Ω, |weight c y x| ≤ W
  /-- they change little from place to place -/
  weight_steady : ∀ t ∈ Icc 0 T, ∀ y, ‖y - z t‖ ≤ r → ∀ c, ∀ x ∈ closure device.Ω,
    ∀ x' ∈ closure device.Ω, |weight c y x - weight c y x'| ≤ L * dist x x'
  /-- they follow the state -/
  weight_follows : ∀ t ∈ Icc 0 T, ∀ y, ‖y - z t‖ ≤ r → ∀ c, ∀ x ∈ closure device.Ω,
    |weight c y x - weight c (z t) x| ≤ L * ‖y - z t‖
  /-- what reads the flow drags on it by at least that, or not at all -/
  ζ_ge : ∀ c, (∀ y, ζ c y = 0) ∨ ∀ t ∈ Icc 0 T, ∀ y, ‖y - z t‖ ≤ r → least ≤ ζ c y
  /-- the drag follows the state -/
  ζ_follows : ∀ t ∈ Icc 0 T, ∀ y, ‖y - z t‖ ≤ r → ∀ c, |ζ c y - ζ c (z t)| ≤ L * ‖y - z t‖
  /-- the velocity that a cell gives follows the state, what is read, and what is heard -/
  give_follows : ∀ t ∈ Icc 0 T, ∀ y, ‖y - z t‖ ≤ r → ∀ φ h, ‖h - heard t‖ ≤ r → ∀ c,
    ‖give c y φ h - give c (z t) (seen t) (heard t)‖ ≤
      L * (‖y - z t‖ + ‖φ - seen t‖ + ‖h - heard t‖)
  /-- the cells give back no more than they read -/
  give_contracts : ∀ t ∈ Icc 0 T, ∀ y, ‖y - z t‖ ≤ r → ∀ φ φ' h,
    ∑ c, ζ c y * ‖give c y φ h - give c y φ' h‖ ^ 2 ≤ ∑ c, ζ c y * ‖φ c - φ' c‖ ^ 2
  /-- so does the rate -/
  f_follows : ∀ t ∈ Icc 0 T, ∀ y, ‖y - z t‖ ≤ r → ∀ φ h, ‖h - heard t‖ ≤ r →
    ‖f t y φ h - f t (z t) (seen t) (heard t)‖ ≤
      L * (‖y - z t‖ + ‖φ - seen t‖ + ‖h - heard t‖)

namespace Stirring

variable {J E F σ : Type*} [Fintype J] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [SeminormedAddCommGroup F] [DecidableEq σ] {device : Device σ}
  {kernel : J → Kernel device} {T : ℝ} (cells : Stirring J E F device kernel T) {axis : σ → Fin 3}

/-- **A run of the flow that cells stir** over `N` steps of length `Δt`, with errors of at most `d`.
How the cells move is left open. The cells `Z n` have the weights `p n` on the sites. The solve `U
n` is given their drag and the velocities `fed n`, which are those that they made of what they read
of the solve before. In the first step they are anything of a size of at most `G`. A solve may also
keep the drag and the push of a step before it for less than `lag` steps, and in the first of the
run any that are left from before it, of a size of at most `G`. Of signals the cells hear `hear n`.
What the cells make of a reading is known to `d` where it is of a size of at most `R`. -/
structure IsSolvedFor (axis : σ → Fin 3) (g : FluidGrid ℝ) (o : ℝ³)
    (held : ℕ → g.shape.Face → ℝ) (p : ℕ → J → g.FluidSite → ℝ) (lag : ℕ) (H G R d Δt : ℝ) (N : ℕ)
    (fed : ℕ → J → ℝ³) (U : ℕ → g.shape.Face → ℝ) (Q : ℕ → g.shape.Sites → ℝ) (Z : ℕ → E)
    (hear : ℕ → F) : Prop where
  /-- time passes -/
  Δt_pos : 0 < Δt
  /-- the steps are short -/
  Δt_le : Δt ≤ d
  /-- the run ends in time -/
  ends : N * Δt ≤ T
  /-- every spacing is positive -/
  h_pos : ∀ a, 0 < g.h a
  /-- the grid is fine -/
  h_le : ∑ a, g.h a ≤ d
  /-- it is laid over the device, whose ports hold nearly their pressures, or bring in nearly what
  a flow does that is near that of the model -/
  laid : ∀ n ≤ N, ∃ P', g.IsLaidOver o device axis P' (held n) ∧
    ∃ w ∈ cells.grip.motions device, ‖w - cells.u (n * Δt)‖ ≤ d ∧
      (n < N → g.IsDriven o device cells.stating (cells.P (n * Δt))
        (fun i => device.entering i w.fst) P' d (U n))
  /-- where the fluid clings to the walls, there are some at both ends of an axis -/
  sheltered : cells.grip = .clings → ∃ a, g.IsSheltered a ∧ (g.shape.dim a + 1) * g.h a ≤ H
  /-- the cells begin near those of the model -/
  begins : ‖Z 0 - cells.z 0‖ ≤ d
  /-- the weights are those of the cells -/
  weighs : ∀ n < N, ‖Z n - cells.z (n * Δt)‖ ≤ cells.r →
    ∀ c, g.Weighs o device ((kernel c).w (cells.rod c (Z n))) d (p n c)
  /-- no weight is negative -/
  p_nonneg : ∀ n < N, ∀ c t, 0 ≤ p n c t
  /-- those of a cell sum to at most one -/
  p_sum_le : ∀ n < N, ∀ c, ∑ t, p n c t ≤ 1
  /-- what the first solve is given has a bound -/
  starts : ∀ c, ‖fed 0 c‖ ≤ G
  /-- a later one is given what the cells made of the solve before and of what they heard -/
  gives : ∀ n < N, ‖Z n - cells.z (n * Δt)‖ ≤ cells.r →
    ‖hear n - cells.heard (n * Δt)‖ ≤ cells.r →
    ‖fun c => g.siteRead (p n c) (U n)‖ ≤ R → ∀ c,
    ‖fed (n + 1) c - cells.give c (Z n) (fun c => g.siteRead (p n c) (U n)) (hear n)‖ ≤ d
  /-- the solve finds no flow where the grid carries none -/
  idle : ∀ n < N, ∀ x, g.carries x = false → U n x = 0
  /-- its forces balance but for a small residual, with the drag and the push of the cells at a step
  not much earlier, or with those that are left from before the run -/
  balance : ∀ n < N, ∃ drag push, g.Balances cells.grip o drag push (held n) d (U n) (Q n) ∧
    ((∃ r ≤ n, n < r + lag ∧
      drag = g.siteDrag (p r) (fun c => cells.ζ c (Z r)) ((∏ a, g.h a) * cells.μ) ∧
      push = g.sitePush (p r) (fun c => cells.ζ c (Z r)) ((∏ a, g.h a) * cells.μ) (fed r)) ∨
    n < lag ∧ ∀ t, drag t ∈ Icc 0 G ∧ ∀ a, |push a t| ≤ G)
  /-- the fluid is hardly compressed -/
  leaks : ∀ n < N, g.leak (U n) (Q n) ≤ d

/-- **A run of the cells and of the flow they stir**, whose steps advance the cells by what they
read of the solve. The first step may do so by other rules, if the cells change little in it. -/
structure IsRun (axis : σ → Fin 3) (g : FluidGrid ℝ) (o : ℝ³)
    (held : ℕ → g.shape.Face → ℝ) (p : ℕ → J → g.FluidSite → ℝ) (lag : ℕ) (H G R d Δt : ℝ) (N : ℕ)
    (fed : ℕ → J → ℝ³) (U : ℕ → g.shape.Face → ℝ) (Q : ℕ → g.shape.Sites → ℝ) (Z : ℕ → E)
    (hear : ℕ → F) : Prop
    extends cells.IsSolvedFor axis g o held p lag H G R d Δt N fed U Q Z hear where
  /-- a step advances the cells at the rate by what they read of the solve, or it is the first and
  changes them little -/
  moves : ∀ n < N, ‖Z n - cells.z (n * Δt)‖ ≤ cells.r →
    ‖hear n - cells.heard (n * Δt)‖ ≤ cells.r →
    ‖fun c => g.siteRead (p n c) (U n)‖ ≤ R → ‖Z (n + 1) - Z n -
    Δt • cells.f (n * Δt) (Z n) (fun c => g.siteRead (p n c) (U n)) (hear n)‖ ≤ Δt * d ∨
      n = 0 ∧ ‖Z (n + 1) - Z n‖ ≤ d

variable {cells}

/-! ### The course has no jumps -/

/-- No weight of the kernel is above the greatest. -/
private theorem w_le {t : ℝ} (t_mem : t ∈ Icc 0 T) {y : E} (near : ‖y - cells.z t‖ ≤ cells.r)
    (c : J) (x : ℝ³) : (kernel c).w (cells.rod c y) x ≤ cells.W := by
  by_cases inside : x ∈ device.Ω
  · rw [cells.weight_eq t t_mem y near c x inside]
    exact (le_abs_self _).trans (cells.weight_le t t_mem y near c x (subset_closure inside))
  · exact ((kernel c).supported _ x inside).trans_le cells.W_nonneg

/-- The course is near itself. -/
private theorem self_near (t : ℝ) : ‖cells.z t - cells.z t‖ ≤ cells.r := by
  simpa using cells.r_pos.le

/-- **What displaced cells read** of the flow is near what the cells read on their course. -/
private theorem norm_read_sub_seen_le (bounded : Bornology.IsBounded device.Ω) {t : ℝ}
    (t_mem : t ∈ Icc 0 T) {y : E} (near : ‖y - cells.z t‖ ≤ cells.r) (c : J) :
    ‖(kernel c).read (cells.rod c y) (cells.u t).fst - cells.seen t c‖ ≤
      cells.L * ‖y - cells.z t‖ * √(device.volume.real univ) * ‖cells.u t‖ := by
  have := device.isFiniteMeasure_volume bounded
  rw [cells.seen_eq t t_mem c]
  refine ((kernel c).norm_read_sub_le (w_le t_mem near c) (w_le t_mem (self_near t) c) (fun x => ?_)
    (cells.u t).fst).trans (mul_le_mul_of_nonneg_left (Device.norm_pace_le _) (by
      have := cells.L_nonneg
      positivity))
  by_cases inside : x ∈ device.Ω
  · rw [cells.weight_eq t t_mem y near c x inside,
      cells.weight_eq t t_mem _ (self_near t) c x inside]
    exact cells.weight_follows t t_mem y near c x (subset_closure inside)
  · rw [(kernel c).supported _ x inside, (kernel c).supported _ x inside, sub_self, abs_zero]
    exact mul_nonneg cells.L_nonneg (norm_nonneg _)

/-- What the cells read has no jump. -/
theorem continuousOn_seen (bounded : Bornology.IsBounded device.Ω) (T_nonneg : 0 ≤ T) :
    ContinuousOn cells.seen (Icc 0 T) := by
  have := device.isFiniteMeasure_volume bounded
  refine continuousOn_pi.mpr fun c t t_mem => ?_
  set S := √(device.volume.real univ)
  have z_near := cells.law.continuousOn T_nonneg t t_mem
  have u_near := cells.continuous_u t t_mem
  have bound : Filter.Tendsto (fun t' => cells.W * S * ‖cells.u t' - cells.u t‖ +
      cells.L * ‖cells.z t' - cells.z t‖ * S * ‖cells.u t‖) (𝓝[Icc 0 T] t) (𝓝 0) := by
    have one := (u_near.sub_const (cells.u t)).norm
    have two := (z_near.sub_const (cells.z t)).norm
    have both := (one.const_mul (cells.W * S)).add
      (((two.const_mul cells.L).mul_const S).mul_const ‖cells.u t‖)
    simpa using both
  refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero' (.of_forall fun _ => norm_nonneg _)
    ?_ bound)
  have close : ∀ᶠ t' in 𝓝[Icc 0 T] t, ‖cells.z t' - cells.z t‖ < cells.r :=
    (z_near.sub_const (cells.z t)).norm.eventually (gt_mem_nhds (by simpa using cells.r_pos))
  filter_upwards [close, self_mem_nhdsWithin] with t' near t'_mem
  have first : ‖cells.seen t' c - (kernel c).read (cells.rod c (cells.z t')) (cells.u t).fst‖ ≤
      cells.W * S * ‖cells.u t' - cells.u t‖ := by
    rw [cells.seen_eq t' t'_mem c, ← (kernel c).read_sub (w_le t_mem near.le c)]
    exact ((kernel c).norm_read_le (w_le t_mem near.le c) _).trans (mul_le_mul_of_nonneg_left
      (Device.norm_pace_le (cells.u t' - cells.u t))
        (mul_nonneg cells.W_nonneg (Real.sqrt_nonneg _)))
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    (add_le_add first (norm_read_sub_seen_le bounded t_mem near.le c))

/-- What follows the state, what is read, and what is heard has no jump along the course. -/
private theorem continuousOn_of_follows {F' : Type*} [SeminormedAddCommGroup F']
    (bounded : Bornology.IsBounded device.Ω) (T_nonneg : 0 ≤ T) {k : ℝ → F'}
    (follows : ∀ t ∈ Icc 0 T, ∀ t' ∈ Icc 0 T, ‖cells.z t' - cells.z t‖ ≤ cells.r →
      ‖cells.heard t' - cells.heard t‖ ≤ cells.r → ‖k t' - k t‖ ≤ cells.L *
        (‖cells.z t' - cells.z t‖ + ‖cells.seen t' - cells.seen t‖ +
          ‖cells.heard t' - cells.heard t‖)) :
    ContinuousOn k (Icc 0 T) := by
  intro t t_mem
  have z_near := cells.law.continuousOn T_nonneg t t_mem
  have seen_near := continuousOn_seen (cells := cells) bounded T_nonneg t t_mem
  have heard_near := cells.continuous_heard t t_mem
  have bound : Filter.Tendsto (fun t' => cells.L * (‖cells.z t' - cells.z t‖ +
      ‖cells.seen t' - cells.seen t‖ + ‖cells.heard t' - cells.heard t‖))
        (𝓝[Icc 0 T] t) (𝓝 0) := by
    have all := (((z_near.sub_const (cells.z t)).norm.add
      (seen_near.sub_const (cells.seen t)).norm).add
        (heard_near.sub_const (cells.heard t)).norm).const_mul cells.L
    simpa using all
  refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero' (.of_forall fun _ => norm_nonneg _)
    ?_ bound)
  have close : ∀ᶠ t' in 𝓝[Icc 0 T] t, ‖cells.z t' - cells.z t‖ < cells.r :=
    (z_near.sub_const (cells.z t)).norm.eventually (gt_mem_nhds (by simpa using cells.r_pos))
  have close' : ∀ᶠ t' in 𝓝[Icc 0 T] t, ‖cells.heard t' - cells.heard t‖ < cells.r :=
    (heard_near.sub_const (cells.heard t)).norm.eventually
      (gt_mem_nhds (by simpa using cells.r_pos))
  filter_upwards [close, close', self_mem_nhdsWithin] with t' near near' t'_mem
  exact follows t t_mem t' t'_mem near.le near'.le

private theorem continuousOn_ζ (bounded : Bornology.IsBounded device.Ω) (T_nonneg : 0 ≤ T) (c : J) :
    ContinuousOn (fun t => cells.ζ c (cells.z t)) (Icc 0 T) :=
  continuousOn_of_follows (cells := cells) bounded T_nonneg fun t t_mem _ _ near _ =>
    (cells.ζ_follows t t_mem _ near c).trans (mul_le_mul_of_nonneg_left
      (le_add_of_le_of_nonneg (le_add_of_nonneg_right (norm_nonneg _)) (norm_nonneg _))
        cells.L_nonneg)

private theorem continuousOn_give (bounded : Bornology.IsBounded device.Ω) (T_nonneg : 0 ≤ T)
    (c : J) : ContinuousOn (fun t => cells.give c (cells.z t) (cells.seen t) (cells.heard t))
      (Icc 0 T) :=
  continuousOn_of_follows (cells := cells) bounded T_nonneg fun t t_mem _ _ near near' =>
    cells.give_follows t t_mem _ near _ _ near' c

/-- The weights have no jump, by the time and the place together. -/
private theorem continuousOn_weight (T_nonneg : 0 ≤ T) (c : J) :
    ContinuousOn (fun z : ℝ × ℝ³ => cells.weight c (cells.z z.1) z.2)
      (Icc 0 T ×ˢ closure device.Ω) := by
  rintro ⟨t, x⟩ ⟨t_mem, x_mem⟩
  have z_near : ContinuousWithinAt (fun z : ℝ × ℝ³ => cells.z z.1) (Icc 0 T ×ˢ closure device.Ω)
      (t, x) := (cells.law.continuousOn T_nonneg t t_mem).comp continuousWithinAt_fst
        fun z z_mem => z_mem.1
  have x_near : ContinuousWithinAt (fun z : ℝ × ℝ³ => dist z.2 x) (Icc 0 T ×ˢ closure device.Ω)
      (t, x) := (continuous_snd.dist continuous_const).continuousWithinAt
  have bound : Filter.Tendsto (fun z : ℝ × ℝ³ => cells.L * ‖cells.z z.1 - cells.z t‖ +
      cells.L * dist z.2 x) (𝓝[Icc 0 T ×ˢ closure device.Ω] (t, x)) (𝓝 0) := by
    have both := ((z_near.sub_const (cells.z t)).norm.const_mul cells.L).add
      (x_near.const_mul cells.L)
    simpa using both
  refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero' (.of_forall fun _ => norm_nonneg _)
    ?_ bound)
  have close : ∀ᶠ z : ℝ × ℝ³ in 𝓝[Icc 0 T ×ˢ closure device.Ω] (t, x),
      ‖cells.z z.1 - cells.z t‖ < cells.r :=
    (z_near.sub_const (cells.z t)).norm.eventually (gt_mem_nhds (by simpa using cells.r_pos))
  filter_upwards [close, self_mem_nhdsWithin] with z near z_mem
  exact (abs_sub_le _ _ _).trans (add_le_add
    (cells.weight_follows t t_mem _ near.le c _ z_mem.2)
      (cells.weight_steady t t_mem _ (self_near t) c _ z_mem.2 _ x_mem))

/-- One number bounds the flow, the drags, and what the cells give the fluid. -/
private theorem exists_bound (bounded : Bornology.IsBounded device.Ω) (T_nonneg : 0 ≤ T) :
    ∃ D : ℝ, 1 ≤ D ∧ cells.W ≤ D ∧ ∀ t ∈ Icc 0 T, ‖cells.u t‖ ≤ D ∧
      ∀ c, |cells.ζ c (cells.z t)| ≤ D ∧
        ‖cells.give c (cells.z t) (cells.seen t) (cells.heard t)‖ ≤ D := by
  obtain ⟨A, A_le⟩ := isCompact_Icc.exists_bound_of_continuousOn cells.continuous_u
  obtain ⟨B, B_le⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (continuousOn_pi.mpr (continuousOn_ζ (cells := cells) bounded T_nonneg))
  obtain ⟨C, C_le⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (continuousOn_pi.mpr (continuousOn_give (cells := cells) bounded T_nonneg))
  refine ⟨max (max 1 cells.W) (max A (max B C)), le_max_of_le_left (le_max_left _ _),
    le_max_of_le_left (le_max_right _ _), fun t t_mem => ⟨(A_le t t_mem).trans
      (le_max_of_le_right (le_max_left _ _)), fun c => ⟨?_, ?_⟩⟩⟩
  · exact ((norm_le_pi_norm (fun c => cells.ζ c (cells.z t)) c).trans (B_le t t_mem)).trans
      (le_max_of_le_right (le_max_of_le_right (le_max_left _ _)))
  · exact ((norm_le_pi_norm (fun c =>
      cells.give c (cells.z t) (cells.seen t) (cells.heard t)) c).trans
      (C_le t t_mem)).trans (le_max_of_le_right (le_max_of_le_right (le_max_right _ _)))

/-- Over a short time the rate, the state, the drags, and what the cells give the fluid change
little. -/
private theorem exists_steady (bounded : Bornology.IsBounded device.Ω) (T_nonneg : 0 ≤ T) {ω : ℝ}
    (ω_pos : 0 < ω) : ∃ δ > 0, ∀ t ∈ Icc 0 T, ∀ t' ∈ Icc 0 T, |t' - t| ≤ δ →
      ‖cells.f t' (cells.z t') (cells.seen t') (cells.heard t') -
        cells.f t (cells.z t) (cells.seen t) (cells.heard t)‖ ≤ ω ∧
      ‖cells.z t' - cells.z t‖ ≤ ω ∧
        ∀ c, |cells.ζ c (cells.z t') - cells.ζ c (cells.z t)| ≤ ω ∧
          ‖cells.give c (cells.z t') (cells.seen t') (cells.heard t') -
            cells.give c (cells.z t) (cells.seen t) (cells.heard t)‖ ≤ ω := by
  have together := cells.continuous_rate.prodMk ((cells.law.continuousOn T_nonneg).prodMk
    ((continuousOn_pi.mpr (continuousOn_ζ (cells := cells) bounded T_nonneg)).prodMk
      (continuousOn_pi.mpr (continuousOn_give (cells := cells) bounded T_nonneg))))
  obtain ⟨δ, δ_pos, near⟩ := Metric.uniformContinuousOn_iff_le.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous together) ω ω_pos
  refine ⟨δ, δ_pos, fun t t_mem t' t'_mem close => ?_⟩
  have all := near t' t'_mem t t_mem close
  rw [Prod.dist_eq, max_le_iff, Prod.dist_eq, max_le_iff, Prod.dist_eq, max_le_iff, dist_eq_norm,
    dist_eq_norm] at all
  refine ⟨all.1, all.2.1, fun c => ⟨?_, ?_⟩⟩
  · exact (dist_le_pi_dist _ _ c).trans all.2.2.1
  · rw [← dist_eq_norm]
    exact (dist_le_pi_dist _ _ c).trans all.2.2.2

/-! ### What a solve is given -/

/-- No drag is negative near the course. -/
private theorem ζ_nonneg {t : ℝ} (t_mem : t ∈ Icc 0 T) {y : E} (near : ‖y - cells.z t‖ ≤ cells.r)
    (c : J) : 0 ≤ cells.ζ c y :=
  (cells.ζ_ge c).elim (fun none => (none y).ge) fun ge =>
    cells.least_pos.le.trans (ge t t_mem y near)

/-- What the cells of the model push by at a place, along one axis. -/
private theorem push_apply {t : ℝ} (x : ℝ³) (a : Fin 3) :
    (∑ c, (cells.ζ c (cells.z t) * cells.weight c (cells.z t) x / cells.μ) •
      cells.give c (cells.z t) (cells.seen t) (cells.heard t)) a =
        ∑ c, cells.ζ c (cells.z t) * cells.give c (cells.z t) (cells.seen t) (cells.heard t) a *
          cells.weight c (cells.z t) x / cells.μ := by
  rw [WithLp.ofLp_sum, Finset.sum_apply]
  exact Finset.sum_congr rfl fun c _ => by
    rw [PiLp.smul_apply, smul_eq_mul]
    ring

/-- **What the cells of a run spread is near what those of the model do**, at a place `x` where the
means `q` of their weights are near the weights of the model: the drag, and the push along an
axis. -/
private theorem spread_near {D : ℝ} (D_ge : 1 ≤ D) (W_le : cells.W ≤ D) {t : ℝ}
    (t_mem : t ∈ Icc 0 T) (ζ_le : ∀ c, |cells.ζ c (cells.z t)| ≤ D)
    (give_le : ∀ c, ‖cells.give c (cells.z t) (cells.seen t) (cells.heard t)‖ ≤ D) {y : E}
    (near : ‖y - cells.z t‖ ≤ cells.r) {v : J → ℝ³} {β : ℝ} (β_nonneg : 0 ≤ β) (β_le : β ≤ 1)
    (moved : cells.L * ‖y - cells.z t‖ ≤ β)
    (v_near : ∀ c, ‖v c - cells.give c (cells.z t) (cells.seen t) (cells.heard t)‖ ≤ β)
    {V : ℝ} (V_pos : 0 < V)
    {x : ℝ³} (x_mem : x ∈ closure device.Ω) {q : J → ℝ}
    (q_near : ∀ c, |q c - V * cells.weight c (cells.z t) x| ≤ V * β) :
    |∑ c, cells.ζ c y * q c / (V * cells.μ) -
        ∑ c, cells.ζ c (cells.z t) * cells.weight c (cells.z t) x / cells.μ| ≤
          Fintype.card J * (7 * D ^ 2 / cells.μ) * β ∧
      ∀ a, |∑ c, cells.ζ c y * v c a * q c / (V * cells.μ) -
        (∑ c, (cells.ζ c (cells.z t) * cells.weight c (cells.z t) x / cells.μ) •
          cells.give c (cells.z t) (cells.seen t) (cells.heard t)) a| ≤
            Fintype.card J * (7 * D ^ 2 / cells.μ) * β := by
  have ζ_near (c : J) : |cells.ζ c y - cells.ζ c (cells.z t)| ≤ β :=
    (cells.ζ_follows t t_mem y near c).trans moved
  have w_le (c : J) : |cells.weight c (cells.z t) x| ≤ D :=
    (cells.weight_le t t_mem _ (self_near t) c _ x_mem).trans W_le
  constructor
  · have spread := FluidGrid.abs_spread_sub_le (v := fun _ => 1) (v' := fun _ => 1) V_pos
      cells.μ_pos β_nonneg β_le D_ge ζ_le (fun _ => by simpa using D_ge) w_le ζ_near
        (fun _ => by simpa using β_nonneg) q_near
    simpa only [mul_one] using spread
  · intro a
    rw [push_apply]
    exact FluidGrid.abs_spread_sub_le V_pos cells.μ_pos β_nonneg β_le D_ge ζ_le
      (fun c => (PiLp.norm_apply_le _ a).trans (give_le c)) w_le ζ_near
        (fun c => (PiLp.norm_apply_le
          (v c - cells.give c (cells.z t) (cells.seen t) (cells.heard t)) a).trans
          (v_near c)) q_near

/-- **What the cells of a run weigh a site by** is near what those of the model do. -/
private theorem onSites_near {t : ℝ} (t_mem : t ∈ Icc 0 T) {y : E}
    (near : ‖y - cells.z t‖ ≤ cells.r) {g : FluidGrid ℝ} {o : ℝ³} (h_pos : ∀ a, 0 < g.h a)
    {P' : σ → ℝ} {held : g.shape.Face → ℝ} (laid : g.IsLaidOver o device axis P' held)
    {p : J → g.FluidSite → ℝ} {d : ℝ}
    (weighs : ∀ c, g.Weighs o device ((kernel c).w (cells.rod c y)) d (p c)) {t' : g.shape.Sites}
    (fluid : g.fluid t') {x : ℝ³} (x_mem : x ∈ g.tile o t') (c : J) :
    |g.onSites (p c) t' - (∏ a, g.h a) * cells.weight c (cells.z t) x| ≤
      (∏ a, g.h a) * (d + cells.L * ‖y - cells.z t‖) := by
  have V_pos : 0 < ∏ a, g.h a := Finset.prod_pos fun a _ => h_pos a
  have inside := laid.inside t' fluid x_mem
  have own := (weighs c).near ⟨t', fluid⟩ x x_mem
  have value : g.onSites (p c) t' = p c ⟨t', fluid⟩ := dite_eq_left fluid
  rw [cells.weight_eq t t_mem y near c x inside] at own
  rw [value]
  refine (abs_sub_le _ ((∏ a, g.h a) * cells.weight c y x) _).trans ?_
  rw [← mul_sub, abs_mul, abs_of_pos V_pos, mul_add]
  exact add_le_add own (mul_le_mul_of_nonneg_left (cells.weight_follows t t_mem y near c _
    (subset_closure inside)) V_pos.le)

/-- **A solve of a run is one for the flow of the model**, by the drag and the push of cells at the
state `y`, which is near that of the model, and that are fed the velocities `v`, which are near what
the cells of the model give. The solve itself has another `drag` and another `push`, and the
differences make the force that drives it besides. -/
private theorem isSolveBy {D : ℝ} (D_ge : 1 ≤ D) (W_le : cells.W ≤ D) {t : ℝ}
    (t_mem : t ∈ Icc 0 T) (ζ_le : ∀ c, |cells.ζ c (cells.z t)| ≤ D)
    (give_le : ∀ c, ‖cells.give c (cells.z t) (cells.seen t) (cells.heard t)‖ ≤ D) {y : E}
    (near : ‖y - cells.z t‖ ≤ cells.r) {g : FluidGrid ℝ} {o : ℝ³} {held : g.shape.Face → ℝ}
    (h_pos : ∀ a, 0 < g.h a) {P' : σ → ℝ} (laid : g.IsLaidOver o device axis P' held)
    {H d δ : ℝ}
    (sheltered : cells.grip = .clings →
      ∃ a, g.IsSheltered a ∧ (g.shape.dim a + 1) * g.h a ≤ H) (h_le : ∑ a, g.h a ≤ d)
    (d_le : d ≤ δ) {p : J → g.FluidSite → ℝ}
    (weighs : ∀ c, g.Weighs o device ((kernel c).w (cells.rod c y)) d (p c))
    (nonneg : ∀ c t, 0 ≤ p c t) {v : J → ℝ³} {β : ℝ}
    (β_le : β ≤ 1) (far : d + cells.L * d + cells.L * ‖y - cells.z t‖ ≤ β)
    (v_near : ∀ c, ‖v c - cells.give c (cells.z t) (cells.seen t) (cells.heard t)‖ ≤ β)
    {U : g.shape.Face → ℝ} {Q : g.shape.Sites → ℝ} (idle : ∀ x, g.carries x = false → U x = 0)
    {drag : g.shape.Sites → ℝ} {push : Fin 3 → g.shape.Sites → ℝ}
    (balance : g.Balances cells.grip o drag push held d U Q) (leaks : g.leak U Q ≤ d) :
    g.IsSolveBy cells.grip o device axis P'
      (fun x => ∑ c, cells.ζ c (cells.z t) * cells.weight c (cells.z t) x / cells.μ)
      (fun x => ∑ c, (cells.ζ c (cells.z t) * cells.weight c (cells.z t) x / cells.μ) •
        cells.give c (cells.z t) (cells.seen t) (cells.heard t))
      p (fun c => cells.ζ c y) ((∏ a, g.h a) * cells.μ) held v
      (fun x => (g.dragBy cells.grip p (fun c => cells.ζ c y) ((∏ a, g.h a) * cells.μ) x -
        g.onFaces cells.grip drag x) * U x + (g.onFaces cells.grip (push x.1) x -
          g.pushBy cells.grip p (fun c => cells.ζ c y) ((∏ a, g.h a) * cells.μ) v x)) H δ
      (Fintype.card J * (7 * D ^ 2 / cells.μ) * β + d) U Q := by
  set V := ∏ a, g.h a
  have V_pos : 0 < V := Finset.prod_pos fun a _ => h_pos a
  have μ_pos := cells.μ_pos
  have L_nonneg := cells.L_nonneg
  have h_nonneg : 0 ≤ ∑ a, g.h a := Finset.sum_nonneg fun a _ => (h_pos a).le
  have d_nonneg := h_nonneg.trans h_le
  have moved_nonneg : 0 ≤ cells.L * ‖y - cells.z t‖ := by positivity
  have Ld_nonneg : 0 ≤ cells.L * d := by positivity
  have β_nonneg : 0 ≤ β := by linarith
  have C_nonneg : 0 ≤ Fintype.card J * (7 * D ^ 2 / cells.μ) * β := by positivity
  have spread {x : ℝ³} (x_mem : x ∈ closure device.Ω) {q : J → ℝ}
      (q_near : ∀ c, |q c - V * cells.weight c (cells.z t) x| ≤ V * β) :=
    spread_near D_ge W_le t_mem ζ_le give_le near β_nonneg β_le (by linarith) v_near V_pos x_mem
      q_near
  -- the weights at a place, by those of the cells where they are
  have follows {x : ℝ³} (x_mem : x ∈ closure device.Ω) {c : J} {q b : ℝ}
      (own : |q - V * cells.weight c y x| ≤ V * b) (b_le : b + cells.L * ‖y - cells.z t‖ ≤ β) :
      |q - V * cells.weight c (cells.z t) x| ≤ V * β := by
    refine (abs_sub_le _ (V * cells.weight c y x) _).trans ?_
    rw [← mul_sub, abs_mul, abs_of_pos V_pos]
    refine (add_le_add own (mul_le_mul_of_nonneg_left (cells.weight_follows t t_mem y near c _
      x_mem) V_pos.le)).trans ?_
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left b_le V_pos.le
  generalize grip_eq : cells.grip = grip at balance sheltered ⊢
  cases grip with
  | clings =>
    have q_near (x : g.shape.Face) (carries : g.carries x) (c : J) :=
      follows (laid.onFace_mem h_pos carries FluidGrid.middle)
        (FluidGrid.abs_meanBeside_sub_le h_pos laid L_nonneg (weighs c)
          (cells.weight_eq t t_mem y near c) (cells.weight_steady t t_mem y near c) carries) (by
            have := mul_le_mul_of_nonneg_left h_le L_nonneg
            linarith)
    exact {
      h_pos := h_pos
      h_le := h_le.trans d_le
      laid := laid
      sheltered := sheltered rfl
      drag_nonneg := FluidGrid.dragBy_nonneg .clings nonneg (ζ_nonneg t_mem near)
        (mul_pos V_pos μ_pos)
      dragged := fun x carries => by
        rw [FluidGrid.dragBy_clings]
        exact (spread (laid.onFace_mem h_pos carries FluidGrid.middle) (q_near x carries)).1.trans
          (le_add_of_nonneg_right d_nonneg)
      pushed := fun x carries => by
        change |g.pushBy .clings p (fun c => cells.ζ c y) (V * cells.μ) v x - _| ≤ _
        rw [FluidGrid.pushBy_clings]
        exact ((spread (laid.onFace_mem h_pos carries FluidGrid.middle) (q_near x carries)).2
          x.1).trans (le_add_of_nonneg_right d_nonneg)
      idle := idle
      balance := fun x carries => by
        have deep (a : Fin 3) : g.shape.dim a ≠ 1 := (laid.deep a).ne'
        have none : g.meanBeside ((0 : Fin 3 → g.shape.Sites → ℝ) x.1) x = 0 := by
          unfold FluidGrid.meanBeside
          split <;> simp
        have all := balance x carries
        rw [Pi.add_apply, FluidGrid.A_mulVec_eq deep U carries] at all ⊢
        refine (le_of_eq (congrArg abs ?_)).trans (all.trans (le_add_of_nonneg_left C_nonneg))
        simp only [FluidGrid.force, carries, ↓reduceIte, none, FluidGrid.pushBy, FluidGrid.onFaces]
        ring
      leaks := leaks.trans d_le }
  | slips gap =>
    obtain ⟨γ, γ_near, law⟩ := balance
    have q_near (t' : g.shape.Sites) (fluid : g.fluid t') (x : ℝ³) (x_mem : x ∈ g.tile o t')
        (c : J) : |g.onSites (p c) t' - V * cells.weight c (cells.z t) x| ≤ V * β :=
      (onSites_near t_mem near h_pos laid weighs fluid x_mem c).trans
        (mul_le_mul_of_nonneg_left (by linarith) V_pos.le)
    refine ⟨γ, fun t' fluid x x_mem => (γ_near t' fluid x x_mem).trans d_le, ?_⟩
    exact {
      h_pos := h_pos
      h_le := h_le.trans d_le
      fills := laid.toFills
      wide := fun a => one_pos.trans (laid.deep a)
      resists := fun t' fluid x x_mem => by
        have one := (spread (subset_closure (laid.inside t' fluid x_mem))
          (q_near t' fluid x x_mem)).1
        have two := γ_near t' fluid x x_mem
        change |gap x + _ - (γ t' + ∑ c, cells.ζ c y * g.onSites (p c) t' / (V * cells.μ))| ≤ _
        rw [abs_sub_comm, add_sub_add_comm]
        exact (abs_add_le _ _).trans (by linarith)
      pushed := fun t' fluid a x x_mem => by
        rw [abs_sub_comm]
        exact ((spread (subset_closure (laid.inside t' fluid x_mem))
          (q_near t' fluid x x_mem)).2 a).trans (le_add_of_nonneg_right d_nonneg)
      idle := idle
      balance := fun x carries => by
        refine (le_of_eq (congrArg abs ?_)).trans
          ((law x carries).trans (le_add_of_nonneg_left C_nonneg))
        rw [FluidGrid.halvesBeside_add, FluidGrid.halvesBeside_add]
        simp only [FluidGrid.dragBy, FluidGrid.pushBy, FluidGrid.onFaces]
        ring
      leaks := leaks.trans d_le }

/-- The cells of the model slow the fluid. -/
private theorem drag_nonneg {t : ℝ} (t_mem : t ∈ Icc 0 T) {x : ℝ³} (x_mem : x ∈ device.Ω) :
    0 ≤ ∑ c, cells.ζ c (cells.z t) * cells.weight c (cells.z t) x / cells.μ := by
  refine Finset.sum_nonneg fun c _ => div_nonneg (mul_nonneg (ζ_nonneg t_mem (self_near t) c) ?_)
    cells.μ_pos.le
  rw [← cells.weight_eq t t_mem _ (self_near t) c x x_mem]
  exact (kernel c).nonneg _ x

/-! ### The errors of the solves -/

/-- The drag and the push of the model on the fluid have no jump. -/
private theorem continuousOn_spread (bounded : Bornology.IsBounded device.Ω) (T_nonneg : 0 ≤ T) :
    ContinuousOn (fun z : Icc 0 T × ℝ³ => ∑ c, cells.ζ c (cells.z z.1) *
      cells.weight c (cells.z z.1) z.2 / cells.μ) (univ ×ˢ closure device.Ω) ∧
    ContinuousOn (fun z : Icc 0 T × ℝ³ => ∑ c, (cells.ζ c (cells.z z.1) *
      cells.weight c (cells.z z.1) z.2 / cells.μ) •
        cells.give c (cells.z z.1) (cells.seen z.1) (cells.heard z.1))
          (univ ×ˢ closure device.Ω) := by
  have time {F' : Type _} [TopologicalSpace F'] {k : ℝ → F'}
      (continuous : ContinuousOn k (Icc 0 T)) :
      ContinuousOn (fun z : Icc 0 T × ℝ³ => k z.1) (univ ×ˢ closure device.Ω) :=
    continuous.comp (by fun_prop) fun z _ => z.1.2
  have part (c : J) : ContinuousOn (fun z : Icc 0 T × ℝ³ => cells.ζ c (cells.z z.1) *
      cells.weight c (cells.z z.1) z.2 / cells.μ) (univ ×ˢ closure device.Ω) := by
    have weight : ContinuousOn (fun z : Icc 0 T × ℝ³ => cells.weight c (cells.z z.1) z.2)
        (univ ×ˢ closure device.Ω) :=
      (continuousOn_weight (cells := cells) T_nonneg c).comp
        (f := fun z : Icc 0 T × ℝ³ => ((z.1 : ℝ), z.2)) (by fun_prop)
          fun z z_mem => ⟨z.1.2, z_mem.2⟩
    exact ((time (continuousOn_ζ bounded T_nonneg c)).mul weight).div_const _
  exact ⟨continuousOn_finsetSum _ fun c _ => part c, continuousOn_finsetSum _ fun c _ =>
    (part c).smul (time (continuousOn_give bounded T_nonneg c))⟩

/-- A number whose square is at most those of three together is at most their sum. -/
private theorem sqrt_le_add {Y a b c : ℝ} (a_nonneg : 0 ≤ a) (b_nonneg : 0 ≤ b) (c_nonneg : 0 ≤ c)
    (le : Y ≤ a ^ 2 + b ^ 2 + c ^ 2) : √Y ≤ a + b + c := by
  refine Real.sqrt_le_iff.mpr ⟨by positivity, le.trans ?_⟩
  nlinarith [mul_nonneg a_nonneg b_nonneg, mul_nonneg a_nonneg c_nonneg,
    mul_nonneg b_nonneg c_nonneg]

/-- A distance from the course that is small enough for all that follows. -/
private theorem exists_radius {L L₁ least r : ℝ} (L_nonneg : 0 ≤ L) (L₁_nonneg : 0 ≤ L₁)
    (least_pos : 0 < least) (r_pos : 0 < r) :
    ∃ r' > 0, r' ≤ r ∧ L * (3 + L₁) * r' ≤ 1 / 2 ∧ L * r' ≤ least := by
  refine ⟨min r (min (1 / (2 * (L * (3 + L₁) + 1))) (least / (L + 1))), by positivity,
    min_le_left _ _, ?_, ?_⟩
  · refine (mul_le_mul (by linarith : L * (3 + L₁) ≤ L * (3 + L₁) + 1)
      ((min_le_right _ _).trans (min_le_left _ _)) (by positivity) (by positivity)).trans_eq ?_
    field_simp
  · refine (mul_le_mul (by linarith : L ≤ L + 1) ((min_le_right _ _).trans (min_le_right _ _))
      (by positivity) (by positivity)).trans_eq ?_
    field_simp

/-- An error that is small enough for all that follows. -/
private theorem exists_small {M L least η : ℝ} (M_ge : 1 ≤ M) (L_nonneg : 0 ≤ L)
    (least_pos : 0 < least) (η_pos : 0 < η) :
    ∃ ν > 0, ν ≤ 1 ∧ M * ν ≤ η ∧ (3 + 2 * L) * ν ≤ 1 / 2 ∧ ν ≤ least := by
  have M_pos : 0 < M := one_pos.trans_le M_ge
  refine ⟨min (min 1 (η / M)) (min (1 / (2 * (3 + 2 * L))) least), by positivity,
    (min_le_left _ _).trans (min_le_left _ _), ?_, ?_, (min_le_right _ _).trans (min_le_right _ _)⟩
  · exact (mul_le_mul_of_nonneg_left ((min_le_left _ _).trans (min_le_right _ _))
      M_pos.le).trans_eq (mul_div_cancel₀ _ M_pos.ne')
  · refine (mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (min_le_left _ _))
      (by positivity)).trans_eq ?_
    field_simp

/-- **What the cells give by an error in what they read** weighs no more than the error, for drags
that have grown by at most the factor `1 + k` since. -/
private theorem sum_give_sub_le {t : ℝ} (t_mem : t ∈ Icc 0 T) {y : E}
    (near : ‖y - cells.z t‖ ≤ cells.r) {ζ : J → ℝ} {k : ℝ} (k_nonneg : 0 ≤ k)
    (drags : ∀ c, ζ c ≤ (1 + k) * cells.ζ c y) (φ φ' : J → ℝ³) (h : F) :
    ∑ c, ζ c * ‖cells.give c y φ h - cells.give c y φ' h‖ ^ 2 / cells.μ ≤
      (1 + k) * ∑ c, cells.ζ c y * ‖φ c - φ' c‖ ^ 2 / cells.μ := by
  have μ_pos := cells.μ_pos
  have contracts := cells.give_contracts t t_mem y near φ φ' h
  calc _ ≤ ∑ c, (1 + k) * cells.ζ c y * ‖cells.give c y φ h - cells.give c y φ' h‖ ^ 2 /
          cells.μ := by
        gcongr with c
        exact drags c
    _ = (1 + k) * ((∑ c, cells.ζ c y * ‖cells.give c y φ h - cells.give c y φ' h‖ ^ 2) /
          cells.μ) := by
        rw [Finset.sum_div, Finset.mul_sum]
        exact Finset.sum_congr rfl fun c _ => by ring
    _ ≤ (1 + k) * ((∑ c, cells.ζ c y * ‖φ c - φ' c‖ ^ 2) / cells.μ) := by gcongr
    _ = _ := by rw [Finset.sum_div]

/-- **What a solve is fed amiss** for an error in the velocities `U` of the last one, whose cells
had the weights `p` and were at `y`. -/
private theorem sum_lag_le {t : ℝ} (t_mem : t ∈ Icc 0 T) {y : E}
    (near : ‖y - cells.z t‖ ≤ cells.r) {ζ : J → ℝ} {k : ℝ} (k_nonneg : 0 ≤ k)
    (drags : ∀ c, ζ c ≤ (1 + k) * cells.ζ c y) {g : FluidGrid ℝ} {p : J → g.FluidSite → ℝ}
    {U v : g.shape.Face → ℝ} {A : ℝ}
    (error : ∑ c, cells.ζ c y * ‖g.siteRead (p c) (U - v)‖ ^ 2 / cells.μ ≤ A) (h : F) :
    ∑ c, ζ c * ‖cells.give c y (fun c => g.siteRead (p c) U) h -
      cells.give c y (fun c => g.siteRead (p c) v) h‖ ^ 2 / cells.μ ≤ (1 + k) * A := by
  simp only [FluidGrid.siteRead_sub] at error
  exact (sum_give_sub_le t_mem near k_nonneg drags _ _ h).trans
    (mul_le_mul_of_nonneg_left error (by positivity))

/-- What lasts of the error of a solve, by what it owes to that of an earlier one. -/
private theorem sqrt_le_of_owed {q₀ q k a ν F x X E : ℝ} (q₀_nonneg : 0 ≤ q₀) (k_nonneg : 0 ≤ k)
    (k_le : k ≤ 1) (a_nonneg : 0 ≤ a) (ν_nonneg : 0 ≤ ν) (F_nonneg : 0 ≤ F) (x_nonneg : 0 ≤ x)
    (share : q₀ * (1 + k) ≤ q) (energy : E ≤ (1 + k) * (q₀ ^ 2 * X + ν ^ 2 + F * x ^ 2))
    (owed : X ≤ (1 + k) * a ^ 2) : √E ≤ q * a + 2 * ν + 2 * √F * x := by
  have q_nonneg : 0 ≤ q := le_trans (by positivity) share
  refine sqrt_le_add (by positivity) (by positivity) (by positivity) (energy.trans ?_)
  have one := mul_le_mul_of_nonneg_left owed (by positivity : 0 ≤ (1 + k) * q₀ ^ 2)
  have two := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) share 2) (sq_nonneg a)
  have three := mul_le_mul_of_nonneg_right k_le (by positivity : 0 ≤ ν ^ 2 + F * x ^ 2)
  have four : 0 ≤ ν ^ 2 + F * x ^ 2 := by positivity
  have five : (2 * √F * x) ^ 2 = 4 * (F * x ^ 2) := by
    rw [mul_pow, mul_pow, Real.sq_sqrt F_nonneg]
    ring
  rw [five]
  linarith

/-- **What a solve is fed is near what the cells of the model give**, but for what comes of the
error in what they read. -/
private theorem norm_fed_sub_le {t t' : ℝ} (t_mem : t ∈ Icc 0 T) {y : E}
    (near : ‖y - cells.z t‖ ≤ cells.r) {h : F} (hears : ‖h - cells.heard t‖ ≤ cells.r)
    {φ φ' : J → ℝ³} {fed : ℝ³} {c : J} {d e ν : ℝ}
    (gives : ‖fed - cells.give c y φ h‖ ≤ d) (read : ‖φ' - cells.seen t‖ ≤ e)
    (changed : ‖cells.give c (cells.z t') (cells.seen t') (cells.heard t') -
      cells.give c (cells.z t) (cells.seen t) (cells.heard t)‖ ≤ ν) :
    ‖fed - (cells.give c y φ h - cells.give c y φ' h) -
      cells.give c (cells.z t') (cells.seen t') (cells.heard t')‖ ≤
        d + cells.L * (‖y - cells.z t‖ + e + ‖h - cells.heard t‖) + ν := by
  have follows := (cells.give_follows t t_mem y near φ' h hears c).trans
    (mul_le_mul_of_nonneg_left (add_le_add_left (add_le_add_right read _) _) cells.L_nonneg)
  have split : fed - (cells.give c y φ h - cells.give c y φ' h) -
      cells.give c (cells.z t') (cells.seen t') (cells.heard t') = (fed - cells.give c y φ h) +
        (cells.give c y φ' h - cells.give c (cells.z t) (cells.seen t) (cells.heard t)) -
          (cells.give c (cells.z t') (cells.seen t') (cells.heard t') -
            cells.give c (cells.z t) (cells.seen t) (cells.heard t)) := by abel
  rw [split]
  exact (norm_sub_le _ _).trans
    (add_le_add ((norm_add_le _ _).trans (add_le_add gives follows)) changed)

/-- What the cells give has a bound by the greatest drag. -/
private theorem sum_mul_sq_le {ζ : J → ℝ} {x : J → ℝ³} {μ Y X : ℝ} (μ_pos : 0 < μ)
    (Y_nonneg : 0 ≤ Y) (ζ_le : ∀ c, ζ c ≤ Y) (x_le : ∀ c, ‖x c‖ ≤ X) :
    ∑ c, ζ c * ‖x c‖ ^ 2 / μ ≤ Fintype.card J * (Y * X ^ 2 / μ) := by
  refine (Finset.sum_le_card_nsmul _ _ (Y * X ^ 2 / μ) fun c _ => ?_).trans_eq
    (by rw [Finset.card_univ, nsmul_eq_mul])
  exact div_le_div_of_nonneg_right (mul_le_mul (ζ_le c)
    (pow_le_pow_left₀ (norm_nonneg _) (x_le c) 2) (sq_nonneg _) Y_nonneg) μ_pos.le

/-- What the errors of the cells and all small ones add to that of a solve. -/
private theorem added_le {R C L L₁ s M b b' x ν d η : ℝ} (R_nonneg : 0 ≤ R) (C_nonneg : 0 ≤ C)
    (L_nonneg : 0 ≤ L) (L₁_nonneg : 0 ≤ L₁) (s_nonneg : 0 ≤ s) (M_nonneg : 0 ≤ M)
    (b_nonneg : 0 ≤ b) (b'_nonneg : 0 ≤ b') (x_nonneg : 0 ≤ x) (d_le : d ≤ ν)
    (small : (2 + 2 * R * (C * (3 + 2 * (2 * L)) + 1)) * ν ≤ η) :
    2 * ν + 2 * R * (C * (L * b' + L * (1 + L₁) * b + L * x + (3 + 2 * (2 * L)) * ν) + d) ≤
      (2 * R * C * L * (1 + L₁) + s + L₁ + M) * (b + b' + x) + η := by
  have one := mul_le_mul_of_nonneg_left d_le R_nonneg
  have two : 0 ≤ R * C * L * L₁ * (b' + x) := by positivity
  have three : 0 ≤ (s + L₁ + M) * (b + b' + x) := by positivity
  linarith

/-- **Cells that move little change their drag little** on every face. -/
private theorem dragBy_le_add {D : ℝ} (D_ge : 1 ≤ D) (W_le : cells.W ≤ D) {t : ℝ}
    (t_mem : t ∈ Icc 0 T) (ζ_le : ∀ c, |cells.ζ c (cells.z t)| ≤ D)
    (give_le : ∀ c, ‖cells.give c (cells.z t) (cells.seen t) (cells.heard t)‖ ≤ D) {y y' : E}
    (near : ‖y - cells.z t‖ ≤ cells.r) (near' : ‖y' - cells.z t‖ ≤ cells.r) {g : FluidGrid ℝ}
    {o : ℝ³} (h_pos : ∀ a, 0 < g.h a) {P' : σ → ℝ} {held : g.shape.Face → ℝ}
    (laid : g.IsLaidOver o device axis P' held) {p p' : J → g.FluidSite → ℝ} {d β : ℝ}
    (weighs : ∀ c, g.Weighs o device ((kernel c).w (cells.rod c y)) d (p c))
    (weighs' : ∀ c, g.Weighs o device ((kernel c).w (cells.rod c y')) d (p' c)) (d_nonneg : 0 ≤ d)
    (β_le : β ≤ 1) (far : d + cells.L * ‖y - cells.z t‖ ≤ β)
    (far' : d + cells.L * ‖y' - cells.z t‖ ≤ β) (x : g.shape.Face) :
    g.dragBy cells.grip p (fun c => cells.ζ c y) ((∏ a, g.h a) * cells.μ) x ≤
      g.dragBy cells.grip p' (fun c => cells.ζ c y') ((∏ a, g.h a) * cells.μ) x +
        2 * (Fintype.card J * (7 * D ^ 2 / cells.μ) * β) := by
  have V_pos : 0 < ∏ a, g.h a := Finset.prod_pos fun a _ => h_pos a
  have μ_pos := cells.μ_pos
  have L_nonneg := cells.L_nonneg
  have β_nonneg : 0 ≤ β := le_trans (by positivity) far
  have C_nonneg : 0 ≤ Fintype.card J * (7 * D ^ 2 / cells.μ) * β := by positivity
  have each {y : E} (near : ‖y - cells.z t‖ ≤ cells.r) {p : J → g.FluidSite → ℝ}
      (weighs : ∀ c, g.Weighs o device ((kernel c).w (cells.rod c y)) d (p c))
      (far : d + cells.L * ‖y - cells.z t‖ ≤ β) {t' : g.shape.Sites} (fluid : g.fluid t') {x : ℝ³}
      (x_mem : x ∈ g.tile o t') :=
    (spread_near D_ge W_le t_mem ζ_le give_le near β_nonneg β_le (by linarith)
      (v := fun c => cells.give c (cells.z t) (cells.seen t) (cells.heard t)) (fun c => by simpa)
        V_pos (subset_closure (laid.inside t' fluid x_mem))
          (q := fun c => g.onSites (p c) t') fun c =>
            (onSites_near t_mem near h_pos laid weighs fluid x_mem c).trans
              (mul_le_mul_of_nonneg_left far V_pos.le)).1
  have mem := FluidGrid.onFaces_mem (g := g) (f := g.siteDrag p (fun c => cells.ζ c y)
    ((∏ a, g.h a) * cells.μ) - g.siteDrag p' (fun c => cells.ζ c y') ((∏ a, g.h a) * cells.μ))
      (a := -(2 * (Fintype.card J * (7 * D ^ 2 / cells.μ) * β)))
      (b := 2 * (Fintype.card J * (7 * D ^ 2 / cells.μ) * β)) (by linarith) (by linarith)
      (fun t' fluid => by
        obtain ⟨x, x_mem⟩ : (g.tile o t').Nonempty := nonempty_of_measureReal_ne_zero (μ := volume)
          (by rw [FluidGrid.volume_tile h_pos]; exact V_pos.ne')
        have one := abs_le.mp (each near weighs far fluid x_mem)
        have two := abs_le.mp (each near' weighs' far' fluid x_mem)
        simp only [mem_Icc, Pi.sub_apply, FluidGrid.siteDrag]
        exact ⟨by linarith [one.1, two.2], by linarith [one.2, two.1]⟩) cells.grip x
  rw [FluidGrid.onFaces_sub] at mem
  unfold FluidGrid.dragBy
  linarith [mem.2]

/-- What the cells read of an error is bounded by what their drag takes of it. -/
private theorem sum_siteRead_le (grip : Grip) {g : FluidGrid ℝ} (h_pos : ∀ a, 0 < g.h a)
    {p : J → g.FluidSite → ℝ} {ζ : J → ℝ} {μ : ℝ} (μ_pos : 0 < μ) (nonneg : ∀ c t, 0 ≤ p c t)
    (sum_le : ∀ c, ∑ t, p c t ≤ 1) (ζ_nonneg : ∀ c, 0 ≤ ζ c) (e : g.shape.Face → ℝ) :
    ∑ c, ζ c * ‖g.siteRead (p c) e‖ ^ 2 / μ ≤
      g.dragEnergy (g.dragBy grip p ζ ((∏ a, g.h a) * μ)) e := by
  have V_pos : 0 < ∏ a, g.h a := Finset.prod_pos fun a _ => h_pos a
  have energy := mul_le_mul_of_nonneg_left (FluidGrid.sum_siteRead_sq_le_dragBy grip nonneg sum_le
    ζ_nonneg (mul_pos V_pos μ_pos) e) V_pos.le
  refine le_trans (le_of_eq ?_) energy
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun c _ => by field_simp

/-- No drag grows by more than a small share between two states that are near the course, at times
at which the drags of the course are nearly the same. -/
private theorem ζ_le_mul_ζ {k r' ν t t' : ℝ} (k_nonneg : 0 ≤ k) (t_mem : t ∈ Icc 0 T)
    (t'_mem : t' ∈ Icc 0 T) (r'_le : r' ≤ cells.r) (r'_least : cells.L * r' ≤ k * cells.least / 4)
    {y y' : E} (near : ‖y - cells.z t‖ ≤ r') (near' : ‖y' - cells.z t'‖ ≤ r')
    (ν_least : ν ≤ k * cells.least / 2) {c : J}
    (changed : |cells.ζ c (cells.z t') - cells.ζ c (cells.z t)| ≤ ν) :
    cells.ζ c y' ≤ (1 + k) * cells.ζ c y := by
  rcases cells.ζ_ge c with none | ge
  · simp only [none, mul_zero, le_refl]
  have L_nonneg := cells.L_nonneg
  have one := (abs_le.mp (cells.ζ_follows _ t'_mem _ (near'.trans r'_le) c)).2
  have two := (abs_le.mp (cells.ζ_follows _ t_mem _ (near.trans r'_le) c)).1
  have three := (abs_le.mp changed).2
  have four := mul_le_mul_of_nonneg_left near L_nonneg
  have five := mul_le_mul_of_nonneg_left near' L_nonneg
  have six := mul_le_mul_of_nonneg_left (ge _ t_mem _ (near.trans r'_le)) k_nonneg
  linarith

omit [DecidableEq σ] in
/-- **What is read of an error** is bounded by what lasts of it, with a drag or without. -/
private theorem norm_siteRead_le_lasting {g : FluidGrid ℝ} {o : ℝ³} (h_pos : ∀ a, 0 < g.h a)
    (bounded : Bornology.IsBounded device.Ω) (inside : ∀ t, g.fluid t → g.tile o t ⊆ device.Ω)
    {W M : ℝ} (W_nonneg : 0 ≤ W) (M_pos : 0 < M) {p : g.FluidSite → ℝ} (nonneg : ∀ t, 0 ≤ p t)
    (p_le : ∀ t, p t ≤ (∏ a, g.h a) * (W + 1)) (drag e : g.shape.Face → ℝ) :
    ‖g.siteRead p e‖ ≤
      3 * ((W + 1) * √(volume.real device.Ω) * √M) * √(g.lasting M drag e) := by
  refine (FluidGrid.norm_siteRead_le h_pos bounded inside (by positivity : 0 ≤ W + 1)
    (fun t => (abs_of_nonneg (nonneg t)).trans_le (p_le t)) e).trans ?_
  have root : √((∏ a, g.h a) * ∑ x, e x ^ 2) ≤ √M * √(g.lasting M drag e) := by
    rw [← Real.sqrt_mul M_pos.le]
    refine Real.sqrt_le_sqrt ?_
    rw [mul_comm M, ← div_le_iff₀ M_pos]
    exact le_max_right _ _
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left root (by positivity))
    (by norm_num)).trans_eq ?_
  ring

/-- No drag near the course is much more than those on it. -/
private theorem ζ_le_two_mul {D L₁ r' t : ℝ} (D_ge : 1 ≤ D) (L₁_nonneg : 0 ≤ L₁)
    (t_mem : t ∈ Icc 0 T) (r'_le : r' ≤ cells.r) (small : cells.L * (3 + L₁) * r' ≤ 1 / 2)
    {c : J} (ζ_le : |cells.ζ c (cells.z t)| ≤ D) {y : E} (near : ‖y - cells.z t‖ ≤ r') :
    cells.ζ c y ≤ 2 * D := by
  have L_nonneg := cells.L_nonneg
  have r'_nonneg : 0 ≤ r' := (norm_nonneg _).trans near
  have one := (abs_le.mp (cells.ζ_follows t t_mem y (near.trans r'_le) c)).2
  have two := (abs_le.mp ζ_le).2
  have three := mul_le_mul_of_nonneg_left near L_nonneg
  have four : 0 ≤ cells.L * L₁ * r' := by positivity
  have five : 0 ≤ cells.L * r' := by positivity
  linarith

/-- **What drives a solve besides**, if its cells are fed more than what drives the flow, is what
they are fed more. -/
private theorem besides_eq (grip : Grip) {g : FluidGrid ℝ} {p : J → g.FluidSite → ℝ} {ζ : J → ℝ}
    {m : ℝ} {fed v r : J → ℝ³} (fed_eq : fed = v + r) (U : g.shape.Face → ℝ) :
    (fun x => (g.dragBy grip p ζ m x - g.onFaces grip (g.siteDrag p ζ m) x) * U x +
      (g.onFaces grip (g.sitePush p ζ m fed x.1) x - g.pushBy grip p ζ m v x)) =
        g.pushBy grip p ζ m r := by
  funext x
  have parts : g.sitePush p ζ m fed x.1 - g.sitePush p ζ m v x.1 = g.sitePush p ζ m r x.1 := by
    funext t
    rw [Pi.sub_apply, fed_eq, FluidGrid.sitePush_add]
    ring
  unfold FluidGrid.pushBy FluidGrid.dragBy
  rw [sub_self, zero_mul, zero_add, ← FluidGrid.onFaces_sub, parts]

omit [DecidableEq σ] in
/-- **The work of what drives a solve besides**, if it has the drag and the push of other cells, of
a size of at most `G`. -/
private theorem work_besides_le {g : FluidGrid ℝ} {o : ℝ³} (grip : Grip) {P' : σ → ℝ}
    {held : g.shape.Face → ℝ} (laid : g.IsLaidOver o device axis P' held) (h_pos : ∀ a, 0 < g.h a)
    (bounded : Bornology.IsBounded device.Ω) {p : J → g.FluidSite → ℝ} {ζ : J → ℝ} {m : ℝ}
    (m_pos : 0 < m) (nonneg : ∀ c t, 0 ≤ p c t) (ζ_nonneg : ∀ c, 0 ≤ ζ c) {Y D G B : ℝ}
    (D_nonneg : 0 ≤ D) (site_mem : ∀ t, g.siteDrag p ζ m t ∈ Icc 0 Y) {v' : J → ℝ³}
    (v'_le : ∀ c, ‖v' c‖ ≤ D) {drag : g.shape.Sites → ℝ} {push : Fin 3 → g.shape.Sites → ℝ}
    (kept : ∀ t, drag t ∈ Icc 0 G ∧ ∀ a, |push a t| ≤ G) {U v : g.shape.Face → ℝ}
    (idle : ∀ x, g.carries x = false → (U - v) x = 0) (B_nonneg : 0 ≤ B)
    (v_le : (∏ a, g.h a) * ∑ x, v x ^ 2 ≤ B ^ 2) (Y_nonneg : 0 ≤ Y) :
    (∏ a, g.h a) * ∑ x, (U - v) x * ((g.dragBy grip p ζ m x - g.onFaces grip drag x) * U x +
      (g.onFaces grip (push x.1) x - g.pushBy grip p ζ m v' x)) ≤
        g.dragEnergy (g.dragBy grip p ζ m) (U - v) +
          (Y + |G| + D * Y) * (B + 4 * √(3 * volume.real device.Ω)) *
            √((∏ a, g.h a) * ∑ x, (U - v) x ^ 2) := by
  have G_le := le_abs_self G
  have G_nonneg := abs_nonneg G
  have DY : 0 ≤ D * Y := by positivity
  have all_nonneg : 0 ≤ Y + |G| + D * Y := by positivity
  have work := FluidGrid.work_of_other_drag_le laid h_pos bounded (E := U - v)
    (v := v) (drag := g.dragBy grip p ζ m) (drag' := g.onFaces grip drag)
    (push := g.pushBy grip p ζ m v') (push' := fun x => g.onFaces grip (push x.1) x)
    all_nonneg B_nonneg
    (fun x => FluidGrid.onFaces_mem le_rfl all_nonneg (fun t _ => ⟨(site_mem t).1,
      (site_mem t).2.trans (by linarith)⟩) grip x)
    (fun x => FluidGrid.onFaces_mem le_rfl all_nonneg (fun t _ => ⟨(kept t).1.1,
      (kept t).1.2.trans (by linarith)⟩) grip x)
    (fun x => FluidGrid.onFaces_mem (by linarith) all_nonneg (fun t _ => abs_le.mp
      ((FluidGrid.abs_sitePush_le m_pos nonneg ζ_nonneg v'_le x.1 t).trans
        ((mul_le_mul_of_nonneg_left (site_mem t).2 D_nonneg).trans (by linarith)))) grip x)
    (fun x => FluidGrid.onFaces_mem (by linarith) all_nonneg (fun t _ => abs_le.mp
      (((kept t).2 x.1).trans (by linarith))) grip x) idle v_le
  simpa only [Pi.sub_apply, sub_add_cancel] using work

/-- What lasts of an error is bounded by its square, for a drag with a bound. -/
private theorem lasting_le_mul {g : FluidGrid ℝ} (h_pos : ∀ a, 0 < g.h a)
    {drag E : g.shape.Face → ℝ} {Y M X : ℝ} (Y_nonneg : 0 ≤ Y) (M_pos : 0 < M)
    (drag_le : ∀ x, drag x ≤ Y) (le : (∏ a, g.h a) * ∑ x, E x ^ 2 ≤ X) :
    g.lasting M drag E ≤ (Y + 1 / M) * X := by
  have V_nonneg : 0 ≤ ∏ a, g.h a := Finset.prod_nonneg fun a _ => (h_pos a).le
  have X_nonneg : 0 ≤ X := le_trans (mul_nonneg V_nonneg
    (Finset.sum_nonneg fun x _ => sq_nonneg _)) le
  have one : 0 ≤ Y * X := by positivity
  have two : 0 ≤ 1 / M * X := by positivity
  have taken : g.dragEnergy drag E ≤ Y * X := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left le Y_nonneg)
    unfold FluidGrid.dragEnergy
    rw [mul_left_comm Y, Finset.mul_sum _ _ Y]
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ =>
      mul_le_mul_of_nonneg_right (drag_le x) (sq_nonneg _)) V_nonneg
  refine max_le (taken.trans (by linarith)) ?_
  have := div_le_div_of_nonneg_right le M_pos.le
  rw [div_eq_mul_one_div X, mul_comm X] at this
  linarith

/-- The distances at which the drags of two steps are nearly the same. -/
private theorem kept_small {C M k L L₁ r ν : ℝ} (C_nonneg : 0 ≤ C) (M_pos : 0 < M)
    (L_nonneg : 0 ≤ L) (L₁_nonneg : 0 ≤ L₁) (r_nonneg : 0 ≤ r) (ν_pos : 0 < ν)
    (r_small : L * (3 + L₁) * r ≤ 1 / 2) (ν_half : (3 + 2 * (2 * L)) * ν ≤ 1 / 2)
    (r_le : L * r ≤ k / (4 * (C + 1) * M)) (ν_le : ν ≤ k / (4 * (C + 1) * M * (1 + L))) :
    2 * (C * (ν + L * (r + ν))) * M ≤ k ∧ ν + L * (r + ν) ≤ 1 := by
  constructor
  · have one := mul_le_mul_of_nonneg_left r_le (by positivity : 0 ≤ 2 * (C + 1) * M)
    have two := mul_le_mul_of_nonneg_left ν_le (by positivity : 0 ≤ 2 * (C + 1) * M * (1 + L))
    have three : 2 * (C + 1) * M * (k / (4 * (C + 1) * M)) = k / 2 := by
      field_simp
      ring
    have four : 2 * (C + 1) * M * (1 + L) * (k / (4 * (C + 1) * M * (1 + L))) = k / 2 := by
      field_simp
      ring
    have five : 0 ≤ M * (ν + L * (r + ν)) := by positivity
    linarith
  · have : 0 ≤ L * L₁ * r := by positivity
    have : 0 ≤ L * r := by positivity
    have : 0 ≤ L * ν := by positivity
    linarith

/-- A share of an error leaves room for one that is a little greater. -/
private theorem exists_share {q₀ : ℝ} (q₀_nonneg : 0 ≤ q₀) (q₀_lt : q₀ < 1) :
    ∃ q > 0, q < 1 ∧ ∃ k > 0, k ≤ 1 ∧ q₀ * (1 + k) ≤ q := by
  refine ⟨(1 + q₀) / 2, by linarith, by linarith, (1 - q₀) / 2, by linarith, by linarith, ?_⟩
  have := mul_le_mul_of_nonneg_right q₀_lt.le (by linarith : 0 ≤ (1 - q₀) / 2)
  linarith

/-- Cells that are near those of the model give the fluid nearly what those do. -/
private theorem far_le_one {L L₁ r ν d y : ℝ} (L_nonneg : 0 ≤ L) (L₁_nonneg : 0 ≤ L₁)
    (r_nonneg : 0 ≤ r) (ν_nonneg : 0 ≤ ν) (r_small : L * (3 + L₁) * r ≤ 1 / 2)
    (ν_half : (3 + 2 * (2 * L)) * ν ≤ 1 / 2) (d_le : d ≤ ν) (y_le : y ≤ r) :
    d + L * d + L * y ≤ 1 := by
  have one := mul_le_mul_of_nonneg_left y_le L_nonneg
  have two := mul_le_mul_of_nonneg_left d_le L_nonneg
  have : 0 ≤ L * L₁ * r := by positivity
  have : 0 ≤ L * r := by positivity
  have : 0 ≤ L * ν := by positivity
  linarith

/-- What a solve is off by is small, if the cells and what they hear are near those of the model. -/
private theorem off_le_one {L L₁ r ν b b' x : ℝ} (L_nonneg : 0 ≤ L) (L₁_nonneg : 0 ≤ L₁)
    (r_small : L * (3 + L₁) * r ≤ 1 / 2) (ν_half : (3 + 2 * (2 * L)) * ν ≤ 1 / 2) (b_le : b ≤ r)
    (b'_le : b' ≤ r) (x_le : x ≤ r) :
    L * b' + L * (1 + L₁) * b + L * x + (3 + 2 * (2 * L)) * ν ≤ 1 := by
  have one := mul_le_mul_of_nonneg_left b'_le L_nonneg
  have two := mul_le_mul_of_nonneg_left b_le (by positivity : 0 ≤ L * (1 + L₁))
  have three := mul_le_mul_of_nonneg_left x_le L_nonneg
  linarith

/-- **The errors of the solves of a run**, by those of earlier ones. What the cells read is off in
proportion to the error of the solve and to their own error, and the velocities are off from the
means of test velocities by at most a multiple of it in the mean square. A solve keeps a share
`q < 1` of the error of the one whose reading its cells were fed. In the first `lag` steps an error
has only a bound. -/
private theorem exists_lagged_errors (cells : Stirring J E F device kernel T)
    (suits : cells.grip.Suits device axis) (bounded : Bornology.IsBounded device.Ω)
    (few : {i | (device.port i).Nonempty}.Finite)
    (closed : ∀ i, IsCompact (device.port i))
    (apart : ∀ i k, i ≠ k → Disjoint (device.port i) (device.port k))
    (lies : device.LiesAcross axis) (T_nonneg : 0 ≤ T) (lag : ℕ) {H G : ℝ} (H_pos : 0 < H) :
    ∃ q > 0, q < 1 ∧ ∃ K ≥ 0, ∃ A ≥ 0, ∃ r' > 0, r' ≤ cells.r ∧ ∀ η > 0, ∃ d₀ > 0,
      ∃ Φ : Set (ℝ³ → ℝ³), device.IsTestFamily Φ ∧
      ∀ {g : FluidGrid ℝ} {o : ℝ³} {held : ℕ → g.shape.Face → ℝ} {p : ℕ → J → g.FluidSite → ℝ}
        {R d Δt : ℝ} {N : ℕ} {fed : ℕ → J → ℝ³} {U : ℕ → g.shape.Face → ℝ}
        {Q : ℕ → g.shape.Sites → ℝ} {Z : ℕ → E} {hear : ℕ → F}, d ≤ d₀ →
          cells.IsSolvedFor axis g o held p lag H G R d Δt N fed U Q Z hear →
            ∃ e : ℕ → ℝ, (∀ n, 0 ≤ e n) ∧
              ∀ n < N, (∀ i ≤ n, ‖Z i - cells.z (i * Δt)‖ ≤ r') →
                ‖(fun c => g.siteRead (p n c) (U n)) - cells.seen (n * Δt)‖ ≤
                  K * (e n + ‖Z n - cells.z (n * Δt)‖) + η ∧
                (∃ ψ ∈ Φ, ∃ test : device.IsTestVelocity ψ,
                  ‖test.toMotion.fst - device.inFluid (cells.u (n * Δt)).fst‖ ≤ η ∧
                  (∏ a, g.h a) * ∑ x, (U n x - g.faceMean o (fun a x => ψ x a) x) ^ 2 ≤
                    K * e n ^ 2) ∧
                ((∀ i < n, ‖hear i - cells.heard (i * Δt)‖ ≤ r' ∧
                  ‖fun c => g.siteRead (p i c) (U i)‖ ≤ R) → n < lag ∧ e n ≤ A ∨
                    ∃ r, r + 1 ≤ n ∧ n < r + 1 + lag ∧ e n ≤ q * e r +
                      (K * (‖Z r - cells.z (r * Δt)‖ +
                        ‖Z (r + 1) - cells.z ((r + 1 : ℕ) * Δt)‖ +
                          ‖hear r - cells.heard (r * Δt)‖) + η)) := by
  have := device.isFiniteMeasure_volume bounded
  have L_nonneg := cells.L_nonneg
  have W_nonneg := cells.W_nonneg
  have μ_pos := cells.μ_pos
  have r_pos := cells.r_pos
  have least_pos := cells.least_pos
  obtain ⟨D, D_ge, W_le, D_le⟩ := exists_bound (cells := cells) bounded T_nonneg
  have D_pos : 0 < D := one_pos.trans_le D_ge
  set S := √(device.volume.real univ)
  set m : ℝ := (Fintype.card J : ℝ)
  have m_nonneg : 0 ≤ m := Nat.cast_nonneg _
  let L₁ : ℝ := cells.L * S * D
  have L₁_nonneg : 0 ≤ L₁ := by positivity
  let C : ℝ := m * (7 * D ^ 2 / cells.μ)
  have C_nonneg : 0 ≤ C := by positivity
  let Y : ℝ := m * (2 * D * (2 * D) / cells.μ) + 1
  have Y_pos : 0 < Y := by positivity
  obtain ⟨continuous_d, continuous_s⟩ := continuousOn_spread (cells := cells) bounded T_nonneg
  obtain ⟨q₀, q₀_nonneg, q₀_lt, F, F_nonneg, M₀, M₀_pos, S₀, S₀_nonneg, forgets⟩ :=
    cells.grip.exists_lagged_error_le (κ := J) (X := Icc 0 T) suits bounded few closed apart lies
      (P := fun t => cells.P t) (u := fun t => cells.u t)
      (fun i => continuousOn_iff_continuous_domRestrict.mp (cells.continuous_P i))
      continuous_d continuous_s (fun t x x_mem => drag_nonneg t.2 x_mem)
      (continuousOn_iff_continuous_domRestrict.mp cells.continuous_u)
      (fun t => cells.flow t t.2) H_pos W_nonneg Y_pos μ_pos
  -- the share that is kept where the drags change a little
  obtain ⟨q, q_pos, q_lt, k, k_pos, k_le, share⟩ := exists_share q₀_nonneg q₀_lt
  have q₀_sq : q₀ ^ 2 ≤ 1 := pow_le_one₀ q₀_nonneg q₀_lt.le
  obtain ⟨r', r'_pos, r'_le, r'_small, r'_both⟩ := exists_radius L_nonneg L₁_nonneg
    (by positivity : 0 < min (k * cells.least / 4) (k / (4 * (C + 1) * M₀))) r_pos
  have r'_least := r'_both.trans (min_le_left _ _)
  have r'_drag := r'_both.trans (min_le_right _ _)
  let B : ℝ := 3 * ((cells.W + 1) * √(volume.real device.Ω) * √M₀)
  have B_nonneg : 0 ≤ B := by positivity
  let K : ℝ := 2 * √F * C * cells.L * (1 + L₁) + B + L₁ + M₀
  -- what a solve with the drag of other cells is off by
  let v₀ : ℝ := √(12 * ((D + 1) ^ 2 + volume.real device.Ω))
  let Y' : ℝ := Y + |G| + D * Y
  let b₀ : ℝ := Y' * (v₀ + 4 * √(3 * volume.real device.Ω))
  have Y'_nonneg : 0 ≤ Y' := by positivity
  let A₁ : ℝ := (Y + 1 / M₀) * (S₀ * (1 + (C + 1) ^ 2 + b₀ ^ 2))
  let A₂ : ℝ := 2 * (m * (2 * D * (G + D) ^ 2 / cells.μ) + 1 + F * (C + 1) ^ 2)
  have A₁_nonneg : 0 ≤ A₁ := by positivity
  have A₂_nonneg : 0 ≤ A₂ := by positivity
  refine ⟨q, q_pos, q_lt, K, by positivity,
    √(A₁ + A₂), Real.sqrt_nonneg _, r' / 2, by positivity, (half_le_self r'_pos.le).trans r'_le,
      fun η η_pos => ?_⟩
  let M : ℝ := 2 + 2 * √F * (C * (3 + 2 * (2 * cells.L)) + 1)
  have M_ge : 1 ≤ M := by
    have : 0 ≤ 2 * √F * (C * (3 + 2 * (2 * cells.L)) + 1) := by positivity
    simp only [M]
    linarith
  obtain ⟨ν, ν_pos, ν_le_one, ν_small, ν_half, ν_all⟩ := exists_small M_ge
    (by positivity : 0 ≤ 2 * cells.L)
    (by positivity : 0 < min (min (k * cells.least / 2) (r' / 2))
      (k / (4 * (C + 1) * M₀ * (1 + cells.L)))) η_pos
  have ν_least := (ν_all.trans (min_le_left _ _)).trans (min_le_left _ _)
  have ν_r' := (ν_all.trans (min_le_left _ _)).trans (min_le_right _ _)
  have ν_drag := ν_all.trans (min_le_right _ _)
  have ν_le_η : ν ≤ η := (le_mul_of_one_le_left ν_pos.le M_ge).trans ν_small
  have ν_sq : ν ^ 2 ≤ ν := pow_le_of_le_one ν_pos.le ν_le_one two_ne_zero
  have Lν : 0 ≤ cells.L * ν := by positivity
  obtain ⟨δ₁, δ₁_pos, Φ, family, near_flow⟩ := forgets (ν ^ 2) (by positivity)
  obtain ⟨δ₂, δ₂_pos, steady⟩ := exists_steady (cells := cells) bounded T_nonneg ν_pos
  obtain ⟨δ₃, δ₃_pos, even⟩ := family.steady 1 one_pos
  refine ⟨min (min ν δ₃) (min δ₁ (δ₂ / (lag + 1))), by positivity, Φ, family,
    fun {g o held p R d Δt N fed U Q Z hear} d_le run => ?_⟩
  have d_le_ν : d ≤ ν := d_le.trans ((min_le_left _ _).trans (min_le_left _ _))
  have d_le₃ : d ≤ δ₃ := d_le.trans ((min_le_left _ _).trans (min_le_right _ _))
  have d_le₁ : d ≤ δ₁ := d_le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have d_le₂ : (lag + 1) * d ≤ δ₂ :=
    (mul_le_mul_of_nonneg_left (d_le.trans ((min_le_right _ _).trans (min_le_right _ _)))
      (by positivity)).trans_eq (mul_div_cancel₀ _ (by positivity))
  have h_pos := run.h_pos
  have h_le := run.h_le
  have Δt_pos := run.Δt_pos
  have d_nonneg : 0 ≤ d := Δt_pos.le.trans run.Δt_le
  have Ld := mul_le_mul_of_nonneg_left d_le_ν L_nonneg
  set V := ∏ a, g.h a
  have V_pos : 0 < V := Finset.prod_pos fun a _ => h_pos a
  have m_pos : 0 < V * cells.μ := mul_pos V_pos μ_pos
  have time {n : ℕ} (n_le : n ≤ N) : (n : ℝ) * Δt ∈ Icc 0 T :=
    ⟨by positivity, (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr n_le) Δt_pos.le).trans run.ends⟩
  -- the course changes little while a drag is kept
  have changed {s n : ℕ} (s_le : s ≤ n) (n_le : n ≤ s + lag) (n_lt : n < N) :=
    steady _ (time (s_le.trans n_lt.le)) _ (time n_lt.le) (by
      have one : (s : ℝ) ≤ n := Nat.cast_le.mpr s_le
      have two : (n : ℝ) ≤ s + lag := mod_cast n_le
      rw [← sub_mul, abs_of_nonneg (mul_nonneg (sub_nonneg.mpr one) Δt_pos.le)]
      refine le_trans ?_ d_le₂
      exact mul_le_mul (by linarith) run.Δt_le Δt_pos.le (by positivity))
  choose P' laid w w_mem w_near driven using run.laid
  choose φ φ_mem φ_test near_φ using fun n (n_lt : n < N) =>
    near_flow ⟨n * Δt, time n_lt.le⟩ _ (w_mem n n_lt.le) ((w_near n n_lt.le).trans d_le₁)
  classical
  let v (n : ℕ) : g.shape.Face → ℝ :=
    if n_lt : n < N then g.faceMean o fun a x => φ n n_lt x a else 0
  have v_eq {n : ℕ} (n_lt : n < N) : v n = g.faceMean o fun a x => φ n n_lt x a :=
    dite_eq_left n_lt
  let b (n : ℕ) : ℝ := ‖Z n - cells.z (n * Δt)‖
  let drag (n : ℕ) : g.shape.Face → ℝ :=
    g.dragBy cells.grip (p n) (fun c => cells.ζ c (Z n)) (V * cells.μ)
  let e (n : ℕ) : ℝ := √(g.lasting M₀ (drag n) (U n - v n))
  have e_nonneg (n : ℕ) : 0 ≤ e n := Real.sqrt_nonneg _
  have p_le {n : ℕ} (n_lt : n < N) (near : b n ≤ r') (c : J) (t : g.FluidSite) :
      p n c t ≤ V * (cells.W + 1) :=
    (le_abs_self _).trans ((run.weighs n n_lt (near.trans r'_le) c).abs_le h_pos
      (fun x => (abs_of_nonneg ((kernel c).nonneg _ x)).trans_le
        (w_le (time n_lt.le) (near.trans r'_le) c x)) (d_le_ν.trans ν_le_one) t)
  have ζ_nonneg {n : ℕ} (n_lt : n < N) (near : b n ≤ r') (c : J) : 0 ≤ cells.ζ c (Z n) :=
    Stirring.ζ_nonneg (time n_lt.le) (near.trans r'_le) c
  have ζ_le {n : ℕ} (n_lt : n < N) (near : b n ≤ r') (c : J) : cells.ζ c (Z n) ≤ 2 * D :=
    ζ_le_two_mul D_ge L₁_nonneg (time n_lt.le) r'_le r'_small ((D_le _ (time n_lt.le)).2 c).1 near
  have site_le {n : ℕ} (n_lt : n < N) (near : b n ≤ r') (t : g.shape.Sites) :
      g.siteDrag (p n) (fun c => cells.ζ c (Z n)) (V * cells.μ) t ≤ Y := by
    refine (FluidGrid.siteDrag_le V_pos μ_pos (by positivity) (p_le n_lt near) (ζ_nonneg n_lt near)
      (ζ_le n_lt near) t).trans ?_
    have : m * (2 * D * (cells.W + 1) / cells.μ) ≤ m * (2 * D * (2 * D) / cells.μ) := by
      gcongr
      linarith
    exact this.trans (le_add_of_nonneg_right zero_le_one)
  have site_nonneg {n : ℕ} (n_lt : n < N) (near : b n ≤ r') (t : g.shape.Sites) :
      0 ≤ g.siteDrag (p n) (fun c => cells.ζ c (Z n)) (V * cells.μ) t :=
    FluidGrid.siteDrag_nonneg (run.p_nonneg n n_lt) (ζ_nonneg n_lt near) m_pos t
  -- a solve with the drag of step `s`, whose cells were fed `v'`, near what those of the model give
  -- at the step `n`, and `r` besides
  have solved {s n : ℕ} (s_le : s ≤ n) (n_lt : n < N) (own : b s ≤ r')
      (near : ‖Z s - cells.z (n * Δt)‖ ≤ r')
      (balance : g.Balances cells.grip o (g.siteDrag (p s) (fun c => cells.ζ c (Z s)) (V * cells.μ))
        (g.sitePush (p s) (fun c => cells.ζ c (Z s)) (V * cells.μ) (fed s)) (held n) d (U n) (Q n))
      {v' r : J → ℝ³} {β : ℝ} (β_nonneg : 0 ≤ β) (β_le : β ≤ 1)
      (far : d + cells.L * d + cells.L * ‖Z s - cells.z (n * Δt)‖ ≤ β) (fed_eq : fed s = v' + r)
      (v'_near : ∀ c,
        ‖v' c - cells.give c (cells.z (n * Δt)) (cells.seen (n * Δt)) (cells.heard (n * Δt))‖ ≤ β) :
      g.lasting M₀ (drag s) (U n - v n) ≤
        q₀ ^ 2 * (∑ c, cells.ζ c (Z s) * ‖r c‖ ^ 2 / cells.μ) + ν ^ 2 + F * (C * β + d) ^ 2 := by
    have s_lt := s_le.trans_lt n_lt
    have solve := isSolveBy D_ge W_le (time n_lt.le) (fun c => ((D_le _ (time n_lt.le)).2 c).1)
      (fun c => ((D_le _ (time n_lt.le)).2 c).2) (near.trans r'_le) h_pos (laid n n_lt.le)
        run.sheltered h_le d_le₁ (run.weighs s s_lt (own.trans r'_le)) (run.p_nonneg s s_lt)
          β_le far v'_near (run.idle n n_lt) balance (run.leaks n n_lt)
    rw [besides_eq cells.grip fed_eq] at solve
    rw [v_eq n_lt]
    exact (near_φ n n_lt h_pos (h_le.trans d_le₁) (laid n n_lt.le)).2.2
      (by positivity) (run.p_nonneg s s_lt) (run.p_sum_le s s_lt) (p_le s_lt own)
        (ζ_nonneg s_lt own) (site_le s_lt own) ((driven n n_lt.le n_lt).mono d_le₁) solve
  -- what lasts of an error by the drag of step `s` nearly lasts of it by that of step `n`
  have shared {s n : ℕ} (s_le : s ≤ n) (n_lt : n < N) (own : b s ≤ r')
      (near : ‖Z s - cells.z (n * Δt)‖ ≤ b s + ν) (near_s : b s ≤ r' / 2) (near_n : b n ≤ r' / 2) :
      g.lasting M₀ (drag n) (U n - v n) ≤ (1 + k) * g.lasting M₀ (drag s) (U n - v n) := by
    have s_lt := s_le.trans_lt n_lt
    obtain ⟨small, β_le⟩ := kept_small C_nonneg M₀_pos L_nonneg L₁_nonneg r'_pos.le ν_pos r'_small
      ν_half r'_drag ν_drag
    set β : ℝ := ν + cells.L * (r' + ν)
    have β_ge {y : ℝ} (y_le : y ≤ r' + ν) : d + cells.L * y ≤ β :=
      add_le_add d_le_ν (mul_le_mul_of_nonneg_left y_le L_nonneg)
    refine (FluidGrid.lasting_le_of_drag_le M₀_pos (by positivity) h_pos (dragBy_le_add D_ge W_le
      (time n_lt.le) (fun c => ((D_le _ (time n_lt.le)).2 c).1)
        (fun c => ((D_le _ (time n_lt.le)).2 c).2)
          ((near_n.trans (half_le_self r'_pos.le)).trans r'_le)
            ((near.trans (by linarith)).trans r'_le) h_pos (laid n n_lt.le)
              (run.weighs n n_lt ((near_n.trans (half_le_self r'_pos.le)).trans r'_le))
                (run.weighs s s_lt (own.trans r'_le)) d_nonneg β_le
                  (β_ge (near_n.trans (by linarith))) (β_ge (near.trans (by linarith)))) _).trans ?_
    refine mul_le_mul_of_nonneg_right (add_le_add_right small 1) (le_max_of_le_right ?_)
    exact div_nonneg (mul_nonneg V_pos.le (Finset.sum_nonneg fun x _ => sq_nonneg _)) M₀_pos.le
  -- what the cells read of the test velocity, and of the error
  have reads_test {n : ℕ} (n_lt : n < N) (near : b n ≤ r') (c : J) :
      ‖g.siteRead (p n c) (v n) - cells.seen (n * Δt) c‖ ≤ ν + L₁ * b n := by
    have one := (near_φ n n_lt h_pos (h_le.trans d_le₁) (laid n n_lt.le)).1
      (kernel c) (cells.rod c (Z n)) (p n c) (w_le (time n_lt.le) (near.trans r'_le) c)
        ((run.weighs n n_lt (near.trans r'_le) c).mono h_pos d_le₁)
    have two := norm_read_sub_seen_le bounded (time n_lt.le) (near.trans r'_le) c
    have three := mul_le_mul_of_nonneg_left (D_le _ (time n_lt.le)).1
      (by positivity : 0 ≤ cells.L * b n * S)
    rw [v_eq n_lt]
    refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add (one.trans ν_sq)
      (two.trans three)).trans (le_of_eq ?_))
    simp only [L₁]
    ring
  have e_sq (n : ℕ) : e n ^ 2 = g.lasting M₀ (drag n) (U n - v n) :=
    Real.sq_sqrt (le_max_of_le_right (div_nonneg (mul_nonneg V_pos.le
      (Finset.sum_nonneg fun x _ => sq_nonneg _)) M₀_pos.le))
  have reads_error {n : ℕ} (n_lt : n < N) (near : b n ≤ r') :
      ∑ c, cells.ζ c (Z n) * ‖g.siteRead (p n c) (U n - v n)‖ ^ 2 / cells.μ ≤ e n ^ 2 :=
    (sum_siteRead_le cells.grip h_pos μ_pos (run.p_nonneg n n_lt) (run.p_sum_le n n_lt)
      (ζ_nonneg n_lt near) _).trans ((le_max_left _ _).trans (e_sq n).ge)
  refine ⟨e, e_nonneg, fun n n_lt all => ?_⟩
  have near_half := all n le_rfl
  have near : b n ≤ r' := near_half.trans (half_le_self r'_pos.le)
  have b_nonneg (n : ℕ) : 0 ≤ b n := norm_nonneg _
  refine ⟨?_, ?_, fun before => ?_⟩
  · -- what the cells read
    have e_n := e_nonneg n
    have b_n := b_nonneg n
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun c => ?_
    have error : ‖g.siteRead (p n c) (U n - v n)‖ ≤ B * e n :=
      norm_siteRead_le_lasting h_pos bounded (laid n n_lt.le).inside W_nonneg M₀_pos
        (run.p_nonneg n n_lt c) (p_le n_lt near c) _ _
    have split : g.siteRead (p n c) (U n) - cells.seen (n * Δt) c =
        g.siteRead (p n c) (U n - v n) +
          (g.siteRead (p n c) (v n) - cells.seen (n * Δt) c) := by
      rw [FluidGrid.siteRead_sub]
      abel
    change ‖g.siteRead (p n c) (U n) - cells.seen (n * Δt) c‖ ≤ K * (e n + b n) + η
    rw [split]
    refine (norm_add_le _ _).trans ((add_le_add error (reads_test n_lt near c)).trans ?_)
    have one : 0 ≤ (2 * √F * C * cells.L * (1 + L₁) + L₁ + M₀) * e n := by positivity
    have two : 0 ≤ (2 * √F * C * cells.L * (1 + L₁) + B + M₀) * b n := by positivity
    simp only [K]
    linarith
  · -- the velocities
    obtain ⟨test, test_near⟩ := φ_test n n_lt
    refine ⟨_, φ_mem n n_lt, test, test_near.trans (ν_sq.trans ν_le_η), ?_⟩
    have lasts := (le_max_right (g.dragEnergy (drag n) (U n - v n)) _).trans (e_sq n).ge
    rw [div_le_iff₀ M₀_pos, v_eq n_lt] at lasts
    refine lasts.trans (mul_comm (e n ^ 2) M₀ ▸ mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
    have : 0 ≤ 2 * √F * C * cells.L * (1 + L₁) + B + L₁ := by positivity
    simp only [K]
    linarith
  obtain ⟨drag₀, push₀, balance, ⟨r, r_le, n_lt_r, rfl, rfl⟩ | ⟨n_early, kept⟩⟩ :=
    run.balance n n_lt
  swap
  · -- a solve with the drag of cells before the run
    left
    refine ⟨n_early, Real.sqrt_le_sqrt ?_⟩
    have solve := isSolveBy D_ge W_le (time n_lt.le) (fun c => ((D_le _ (time n_lt.le)).2 c).1)
      (fun c => ((D_le _ (time n_lt.le)).2 c).2) (near.trans r'_le) h_pos (laid n n_lt.le)
        run.sheltered h_le d_le₁ (run.weighs n n_lt (near.trans r'_le)) (run.p_nonneg n n_lt)
          (β := 1) le_rfl (far_le_one L_nonneg L₁_nonneg r'_pos.le ν_pos.le r'_small ν_half d_le_ν
            near) (v := fun c => cells.give c (cells.z (n * Δt)) (cells.seen (n * Δt))
              (cells.heard (n * Δt))) (fun c => by simp) (run.idle n n_lt) balance
                (run.leaks n n_lt)
    obtain ⟨test, test_near⟩ := φ_test n n_lt
    have means : V * ∑ x, v n x ^ 2 ≤ v₀ ^ 2 := by
      have own := (laid n n_lt.le).sum_sq_faceMean_le h_pos bounded test fun x y close =>
        even _ (φ_mem n n_lt) x y (close.trans (h_le.trans d_le₃))
      have size : ‖test.toMotion.fst‖ ≤ D + 1 := by
        have one := norm_le_norm_sub_add test.toMotion.fst (device.inFluid (cells.u (n * Δt)).fst)
        have two := (Device.norm_inFluid_le (cells.u (n * Δt)).fst).trans
          ((Device.norm_pace_le (cells.u (n * Δt))).trans (D_le _ (time n_lt.le)).1)
        have three := test_near.trans (ν_sq.trans ν_le_one)
        linarith
      rw [v_eq n_lt]
      simp only [v₀]
      rw [Real.sq_sqrt (by positivity)]
      refine own.trans ?_
      gcongr
    have work := work_besides_le cells.grip (laid n n_lt.le) h_pos bounded m_pos
      (run.p_nonneg n n_lt) (ζ_nonneg n_lt near) D_pos.le
        (fun t => ⟨site_nonneg n_lt near t, site_le n_lt near t⟩)
        (fun c => ((D_le _ (time n_lt.le)).2 c).2) kept (U := U n) (v := v n)
          (fun x still => by simp [v_eq n_lt, FluidGrid.faceMean, still, run.idle n n_lt x still])
            (Real.sqrt_nonneg _) means Y_pos.le
    have stays := (near_φ n n_lt h_pos (h_le.trans d_le₁) (laid n n_lt.le)).2.1
      (by positivity) (run.p_nonneg n n_lt) (ζ_nonneg n_lt near)
        ((driven n n_lt.le n_lt).mono d_le₁) solve (v_eq n_lt ▸ work)
    rw [← v_eq n_lt] at stays
    refine (lasting_le_mul h_pos Y_pos.le M₀_pos (fun x => (FluidGrid.onFaces_mem le_rfl Y_pos.le
      (fun t _ => ⟨site_nonneg n_lt near t, site_le n_lt near t⟩) cells.grip x).2)
        (stays.trans (mul_le_mul_of_nonneg_left (add_le_add_left (add_le_add
          (ν_sq.trans ν_le_one) (pow_le_pow_left₀ (by positivity) ?_ 2)) _) S₀_nonneg))).trans
            (le_add_of_nonneg_right A₂_nonneg)
    change C * 1 + d ≤ C + 1
    linarith
  have r_lt := r_le.trans_lt n_lt
  have own_half := all r r_le
  have own : b r ≤ r' := own_half.trans (half_le_self r'_pos.le)
  have moved : ‖Z r - cells.z (n * Δt)‖ ≤ b r + ν := by
    refine (norm_sub_le_norm_sub_add_norm_sub _ (cells.z (r * Δt)) _).trans (add_le_add_right ?_ _)
    rw [norm_sub_rev]
    exact (changed r_le n_lt_r.le n_lt).2.1
  have there : ‖Z r - cells.z (n * Δt)‖ ≤ r' := moved.trans (by linarith)
  have L_moved := mul_le_mul_of_nonneg_left moved L_nonneg
  have onto := shared r_le n_lt own moved own_half near_half
  rcases Nat.eq_zero_or_pos r with rfl | r_pos'
  · -- a solve with what the first one was given
    left
    refine ⟨by omega, Real.sqrt_le_sqrt (onto.trans (le_trans ?_ (le_add_of_nonneg_left
      A₁_nonneg)))⟩
    have energy := solved r_le n_lt own there balance (β := 1)
      (v' := fun c => cells.give c (cells.z (n * Δt)) (cells.seen (n * Δt)) (cells.heard (n * Δt)))
      (r := fun c => fed 0 c - cells.give c (cells.z (n * Δt)) (cells.seen (n * Δt))
        (cells.heard (n * Δt)))
      zero_le_one le_rfl (far_le_one L_nonneg L₁_nonneg r'_pos.le ν_pos.le r'_small ν_half d_le_ν
        there) (funext fun c => by simp) fun c => by simp
    refine mul_le_mul (by linarith) (energy.trans (add_le_add (add_le_add ?_ ?_) ?_))
      (le_max_of_le_right (div_nonneg (mul_nonneg V_pos.le
        (Finset.sum_nonneg fun x _ => sq_nonneg _)) M₀_pos.le)) zero_le_two
    · refine (mul_le_of_le_one_left (Finset.sum_nonneg fun c _ => div_nonneg (mul_nonneg
        (ζ_nonneg r_lt own c) (sq_nonneg _)) μ_pos.le) q₀_sq).trans ?_
      exact sum_mul_sq_le μ_pos (by positivity) (ζ_le r_lt own) fun c =>
        (norm_sub_le _ _).trans (add_le_add (run.starts c) ((D_le _ (time n_lt.le)).2 c).2)
    · exact ν_sq.trans ν_le_one
    · have : C * 1 + d ≤ C + 1 := by linarith
      gcongr
  -- a solve that was fed what the cells made of an earlier one
  right
  obtain ⟨s, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, by omega⟩
  refine ⟨s, r_le, n_lt_r, ?_⟩
  have s_lt : s < N := by omega
  have near_s : b s ≤ r' := (all s (by omega)).trans (half_le_self r'_pos.le)
  obtain ⟨hears_half, reads_le⟩ := before s (by omega)
  have hears := hears_half.trans (half_le_self r'_pos.le)
  set x := ‖hear s - cells.heard (s * Δt)‖
  have x_nonneg : 0 ≤ x := norm_nonneg _
  have b_s := b_nonneg s
  have b_s' := b_nonneg (s + 1)
  let test : J → ℝ³ := fun c => g.siteRead (p s c) (v s)
  let read : J → ℝ³ := fun c => g.siteRead (p s c) (U s)
  let amiss : J → ℝ³ := fun c => cells.give c (Z s) read (hear s) - cells.give c (Z s) test (hear s)
  let β : ℝ := cells.L * b (s + 1) + cells.L * (1 + L₁) * b s + cells.L * x +
    (3 + 2 * (2 * cells.L)) * ν
  have β_nonneg : 0 ≤ β := by positivity
  have β_le : β ≤ 1 := off_le_one L_nonneg L₁_nonneg r'_small ν_half near_s own hears
  have since := changed (s := s) (n := n) (by omega) (by omega) n_lt
  have test_near : ‖test - cells.seen (s * Δt)‖ ≤ ν + L₁ * b s :=
    (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun c => reads_test s_lt near_s c
  have energy := solved r_le n_lt own there balance (v' := fun c => fed (s + 1) c - amiss c)
    (r := amiss) β_nonneg β_le (by
      have : 0 ≤ cells.L * (1 + L₁) * b s := by positivity
      have : 0 ≤ cells.L * x := by positivity
      simp only [β]
      linarith) (funext fun c => by simp) fun c => by
    refine (norm_fed_sub_le (time s_lt.le) (near_s.trans r'_le) (hears.trans r'_le)
      (run.gives s s_lt (near_s.trans r'_le) (hears.trans r'_le) reads_le c)
        test_near (since.2.2 c).2).trans ?_
    have : 0 ≤ cells.L * b (s + 1) := by positivity
    change d + cells.L * (b s + (ν + L₁ * b s) + x) + ν ≤ β
    simp only [β]
    linarith
  -- what is left of the error of the earlier solve
  have owed := sum_lag_le (time s_lt.le) (near_s.trans r'_le) k_pos.le (fun c => ζ_le_mul_ζ k_pos.le
    (time s_lt.le) (time r_lt.le) r'_le r'_least near_s own ν_least
      ((changed (s := s) (n := s + 1) (by omega) (by omega) r_lt).2.2 c).1)
        (reads_error s_lt near_s) (hear s)
  have total : e n ≤ q * e s + 2 * ν + 2 * √F * (C * β + d) :=
    sqrt_le_of_owed q₀_nonneg k_pos.le k_le (e_nonneg s) ν_pos.le F_nonneg (by positivity) share
      (onto.trans (mul_le_mul_of_nonneg_left energy (by positivity))) owed
  rw [add_assoc] at total
  exact total.trans (add_le_add_right (added_le (Real.sqrt_nonneg _) C_nonneg L_nonneg L₁_nonneg
    B_nonneg M₀_pos.le b_s b_s' x_nonneg d_le_ν ν_small) _)

/-- **The errors of the solves of a run have bounds that fall.** Each bound `a n` keeps the share `q
< 1` of the one before, and to it the errors of the cells and of what they hear add in proportion.
What the cells read is off in proportion to `a n` and to their own error, and the velocities are off
from the means of test velocities by at most a multiple of `a n` in the mean square, as long as the
cells have been near their course and read nothing greater than `R`. The test velocities are near
the flow, and they are of one family for all runs. The share is the greater, the longer a solve may
keep the drag of an earlier step. -/
theorem exists_solve_errors (cells : Stirring J E F device kernel T)
    (suits : cells.grip.Suits device axis) (bounded : Bornology.IsBounded device.Ω)
    (few : {i | (device.port i).Nonempty}.Finite)
    (closed : ∀ i, IsCompact (device.port i))
    (apart : ∀ i k, i ≠ k → Disjoint (device.port i) (device.port k))
    (lies : device.LiesAcross axis) (T_nonneg : 0 ≤ T) (lag : ℕ) {H G : ℝ} (H_pos : 0 < H) :
    ∃ q ≥ 0, q < 1 ∧ ∃ K ≥ 0, ∃ A ≥ 0, ∃ r' > 0, r' ≤ cells.r ∧ ∀ η > 0, ∃ d₀ > 0,
      ∃ Φ : Set (ℝ³ → ℝ³), device.IsTestFamily Φ ∧
      ∀ {g : FluidGrid ℝ} {o : ℝ³} {held : ℕ → g.shape.Face → ℝ} {p : ℕ → J → g.FluidSite → ℝ}
        {R d Δt : ℝ} {N : ℕ} {fed : ℕ → J → ℝ³} {U : ℕ → g.shape.Face → ℝ}
        {Q : ℕ → g.shape.Sites → ℝ} {Z : ℕ → E} {hear : ℕ → F}, d ≤ d₀ →
          cells.IsSolvedFor axis g o held p lag H G R d Δt N fed U Q Z hear →
            ∃ a : ℕ → ℝ, (∀ n, 0 ≤ a n) ∧ a 0 ≤ A ∧
              (∀ n, a (n + 1) ≤ q * a n +
                K * (‖Z n - cells.z (n * Δt)‖ + ‖Z (n + 1) - cells.z ((n + 1 : ℕ) * Δt)‖ +
                  ‖hear n - cells.heard (n * Δt)‖) + η) ∧
              ∀ n < N, (∀ i ≤ n, ‖Z i - cells.z (i * Δt)‖ ≤ r') →
                (∀ i < n, ‖hear i - cells.heard (i * Δt)‖ ≤ r' ∧
                  ‖fun c => g.siteRead (p i c) (U i)‖ ≤ R) →
                ‖(fun c => g.siteRead (p n c) (U n)) - cells.seen (n * Δt)‖ ≤
                  K * (a n + ‖Z n - cells.z (n * Δt)‖) + η ∧
                ∃ ψ ∈ Φ, ∃ test : device.IsTestVelocity ψ,
                  ‖test.toMotion.fst - device.inFluid (cells.u (n * Δt)).fst‖ ≤ η ∧
                  (∏ a, g.h a) * ∑ x, (U n x - g.faceMean o (fun a x => ψ x a) x) ^ 2 ≤
                    K * a n ^ 2 := by
  obtain ⟨q, q_pos, q_lt, K, K_nonneg, A, A_nonneg, r', r'_pos, r'_le, errors⟩ :=
    exists_lagged_errors cells suits bounded few closed apart lies T_nonneg lag (G := G) H_pos
  obtain ⟨ρ, ρ_nonneg, ρ_lt, C, C_nonneg, bounds⟩ := exists_lagged_bound q_pos q_lt lag
  refine ⟨ρ, ρ_nonneg, ρ_lt, K + C * K, by positivity, C * A, by positivity, r', r'_pos, r'_le,
    fun η η_pos => ?_⟩
  have small : C * (η / (C + 1)) ≤ η := by
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    linarith
  have small' : η / (C + 1) ≤ η := div_le_self η_pos.le (by linarith)
  obtain ⟨d₀, d₀_pos, Φ, family, errors⟩ := errors (η / (C + 1)) (by positivity)
  refine ⟨d₀, d₀_pos, Φ, family, fun {g o held p R d Δt N fed U Q Z hear} d_le run => ?_⟩
  obtain ⟨e, e_nonneg, errors⟩ := errors d_le run
  let x (n : ℕ) : ℝ := ‖Z n - cells.z (n * Δt)‖ + ‖Z (n + 1) - cells.z ((n + 1 : ℕ) * Δt)‖ +
    ‖hear n - cells.heard (n * Δt)‖
  have x_nonneg (n : ℕ) : 0 ≤ x n := by positivity
  obtain ⟨a, a_nonneg, a_zero, next, above⟩ := bounds (w := fun n => K * x n + η / (C + 1)) A_nonneg
    fun n => add_nonneg (mul_nonneg K_nonneg (x_nonneg n)) (by positivity)
  refine ⟨a, a_nonneg, a_zero.le, fun n => ?_, fun n n_lt near before => ?_⟩
  · have := mul_nonneg K_nonneg (x_nonneg n)
    change a (n + 1) ≤ ρ * a n + (K + C * K) * x n + η
    rw [next]
    linarith
  have e_le : e n ≤ a n := above fun i i_le =>
    (errors i (i_le.trans_lt n_lt) fun j j_le => near j (j_le.trans i_le)).2.2
      fun j j_lt => before j (j_lt.trans_le i_le)
  obtain ⟨reads, ⟨ψ, ψ_mem, test, test_near, pace⟩, -⟩ := errors n n_lt near
  have more : 0 ≤ C * K := by positivity
  refine ⟨reads.trans (add_le_add ?_ small'), ψ, ψ_mem, test, test_near.trans small',
    pace.trans ?_⟩
  · have := a_nonneg n
    exact mul_le_mul (by linarith) (add_le_add_left e_le _)
      (add_nonneg (e_nonneg n) (norm_nonneg _)) (by positivity)
  · exact mul_le_mul (by linarith) (pow_le_pow_left₀ (e_nonneg n) e_le 2) (sq_nonneg _)
      (by positivity)

/-- **A step of the cells** adds to their error in proportion to the time it takes, to the error
itself, and to those of what they read of the flow and hear of the signals. The first step may add a
little besides. -/
theorem exists_step_le [CompleteSpace E] (cells : Stirring J E F device kernel T)
    (bounded : Bornology.IsBounded device.Ω) (T_nonneg : 0 ≤ T) {η : ℝ} (η_pos : 0 < η) :
    ∃ d₀ > 0, ∀ {g : FluidGrid ℝ} {o : ℝ³} {held : ℕ → g.shape.Face → ℝ}
      {p : ℕ → J → g.FluidSite → ℝ} {lag : ℕ} {H G R d Δt : ℝ} {N : ℕ} {fed : ℕ → J → ℝ³}
      {U : ℕ → g.shape.Face → ℝ} {Q : ℕ → g.shape.Sites → ℝ} {Z : ℕ → E} {hear : ℕ → F}, d ≤ d₀ →
        cells.IsRun axis g o held p lag H G R d Δt N fed U Q Z hear → ∀ n < N,
          ‖Z n - cells.z (n * Δt)‖ ≤ cells.r → ‖fun c => g.siteRead (p n c) (U n)‖ ≤ R →
            ‖hear n - cells.heard (n * Δt)‖ ≤ cells.r →
            ‖Z (n + 1) - cells.z ((n + 1 : ℕ) * Δt)‖ ≤ ‖Z n - cells.z (n * Δt)‖ + Δt * (cells.L *
              (‖Z n - cells.z (n * Δt)‖ + ‖(fun c => g.siteRead (p n c) (U n)) -
                cells.seen (n * Δt)‖ + ‖hear n - cells.heard (n * Δt)‖) + η) +
                  if n = 0 then η else 0 := by
  have L_nonneg := cells.L_nonneg
  obtain ⟨δ, δ_pos, steady⟩ := exists_steady (cells := cells) bounded T_nonneg (half_pos η_pos)
  obtain ⟨δ', δ'_pos, still⟩ := Metric.continuousOn_iff.mp (cells.law.continuousOn T_nonneg) 0
    ⟨le_rfl, T_nonneg⟩ (η / 2) (half_pos η_pos)
  refine ⟨min (min δ (δ' / 2)) (η / 2), by positivity,
    fun {g o held p lag H G R d Δt N fed U Q Z hear} d_le run n n_lt near reads_le hears =>
      ?_⟩
  have Δt_pos := run.Δt_pos
  have d_le₁ : d ≤ δ := d_le.trans ((min_le_left _ _).trans (min_le_left _ _))
  have d_le₂ : d ≤ η / 2 := d_le.trans (min_le_right _ _)
  have d_le₃ : d ≤ δ' / 2 := d_le.trans ((min_le_left _ _).trans (min_le_right _ _))
  have time {n : ℕ} (n_le : n ≤ N) : (n : ℝ) * Δt ∈ Icc 0 T :=
    ⟨by positivity, (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr n_le) Δt_pos.le).trans run.ends⟩
  have mem := time n_lt.le
  have mem' := time n_lt
  have later : ((n + 1 : ℕ) : ℝ) * Δt - n * Δt = Δt := by
    push_cast
    ring
  rcases run.moves n n_lt near hears reads_le with advanced | ⟨rfl, little⟩
  swap
  · have apart := still _ mem' (by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg mem'.1]
      push_cast
      linarith [run.Δt_le])
    rw [dist_eq_norm] at apart
    have first : ((0 : ℕ) : ℝ) * Δt = 0 := by simp
    rw [ite_eq_left rfl, first]
    have split : Z (0 + 1) - cells.z ((0 + 1 : ℕ) * Δt) = (Z 0 - cells.z 0) + (Z (0 + 1) - Z 0) -
        (cells.z ((0 + 1 : ℕ) * Δt) - cells.z 0) := by
      abel
    rw [split]
    refine (norm_sub_le _ _).trans ((add_le_add (norm_add_le_of_le le_rfl little)
      apart.le).trans ?_)
    have : 0 ≤ Δt * (cells.L * (‖Z 0 - cells.z 0‖ + ‖(fun c => g.siteRead (p 0 c) (U 0)) -
      cells.seen 0‖ + ‖hear 0 - cells.heard 0‖) + η) := by positivity
    linarith
  refine le_add_of_le_of_nonneg ?_ (by split_ifs <;> first | exact η_pos.le | exact le_rfl)
  have rate := cells.f_follows _ mem _ near (fun c => g.siteRead (p n c) (U n)) _ hears
  have course := cells.law.norm_sub_sub_le mem mem' (by linarith) fun s s_mem =>
    (steady _ mem s ⟨mem.1.trans s_mem.1, s_mem.2.trans mem'.2⟩ (by
      rw [abs_of_nonneg (sub_nonneg.mpr s_mem.1)]
      linarith [s_mem.2, run.Δt_le.trans d_le₁])).1
  rw [later] at course
  set F := cells.f (n * Δt) (Z n) (fun c => g.siteRead (p n c) (U n)) (hear n)
  set F₀ := cells.f (n * Δt) (cells.z (n * Δt)) (cells.seen (n * Δt)) (cells.heard (n * Δt))
  have split : Z (n + 1) - cells.z ((n + 1 : ℕ) * Δt) =
      (Z n - cells.z (n * Δt)) + Δt • (F - F₀) + (Z (n + 1) - Z n - Δt • F) -
        (cells.z ((n + 1 : ℕ) * Δt) - cells.z (n * Δt) - Δt • F₀) := by
    module
  have followed := (norm_smul Δt (F - F₀)).trans_le
    (mul_le_mul_of_nonneg_left rate (norm_nonneg Δt))
  rw [Real.norm_of_nonneg Δt_pos.le] at followed
  rw [split]
  refine (norm_sub_le _ _).trans ((add_le_add (norm_add_le_of_le
    (norm_add_le_of_le le_rfl followed) advanced) course).trans ?_)
  have := mul_le_mul_of_nonneg_left d_le₂ Δt_pos.le
  linarith

/-- **A colony and the flow it stirs converge together**, in a device that suits the flow, which may
have corners, and between events. There is a share `q < 1`, and for every `ε` a `d`, such that a run
with a spacing, a step, and errors of at most `d` has its cells within `ε` of those of the model
at every step. What the cells read of a solve is within `ε` of what those of the model read, but for
a part that comes from what the first solve was fed and that falls by the factor `q` with every
solve. What the cells hear of signals is known here within `d`. -/
theorem converges [CompleteSpace E] (cells : Stirring J E F device kernel T)
    (suits : cells.grip.Suits device axis) (bounded : Bornology.IsBounded device.Ω)
    (few : {i | (device.port i).Nonempty}.Finite) (closed : ∀ i, IsCompact (device.port i))
    (apart : ∀ i k, i ≠ k → Disjoint (device.port i) (device.port k))
    (lies : device.LiesAcross axis) (T_nonneg : 0 ≤ T) (lag : ℕ) {H G : ℝ} (H_pos : 0 < H) :
    ∃ q ≥ 0, q < 1 ∧ ∃ B ≥ 0, ∃ R, ∀ ε > 0, ∃ d₀ > 0, ∀ {g : FluidGrid ℝ} {o : ℝ³}
      {held : ℕ → g.shape.Face → ℝ} {p : ℕ → J → g.FluidSite → ℝ} {d Δt : ℝ} {N : ℕ}
      {fed : ℕ → J → ℝ³} {U : ℕ → g.shape.Face → ℝ} {Q : ℕ → g.shape.Sites → ℝ} {Z : ℕ → E}
      {hear : ℕ → F}, d ≤ d₀ → cells.IsRun axis g o held p lag H G R d Δt N fed U Q Z hear →
        (∀ n < N, ‖hear n - cells.heard (n * Δt)‖ ≤ d) → ∀ n ≤ N,
          ‖Z n - cells.z (n * Δt)‖ ≤ ε ∧
            (n < N →
              ‖(fun c => g.siteRead (p n c) (U n)) - cells.seen (n * Δt)‖ ≤ ε + B * q ^ n) := by
  obtain ⟨q, q_nonneg, q_lt, K, K_nonneg, A, A_nonneg, r', r'_pos, r'_le, errors⟩ :=
    exists_solve_errors (cells := cells) suits bounded few closed apart lies T_nonneg lag (G := G)
      H_pos
  obtain ⟨S, S_le⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (continuousOn_seen (cells := cells) bounded T_nonneg)
  have L_nonneg := cells.L_nonneg
  have gap : 0 < 1 - q := sub_pos.mpr q_lt
  refine ⟨q, q_nonneg, q_lt, K * A, by positivity, S + 1 + K * A, fun ε ε_pos => ?_⟩
  -- how small the error of the cells has to be
  let Y : ℝ := K * ((2 * K + 1) / (1 - q) + 1)
  have Y_nonneg : 0 ≤ Y := by positivity
  let ε₀ : ℝ := min ε 1
  let ε' : ℝ := min (min ε r') (ε₀ / (2 * (Y + 1)))
  have ε'_pos : 0 < ε' := by positivity
  have ε'_le : ε' ≤ ε := (min_le_left _ _).trans (min_le_left _ _)
  have ε'_le_r' : ε' ≤ r' := (min_le_left _ _).trans (min_le_right _ _)
  have ε'_small : Y * ε' ≤ ε₀ / 2 := by
    refine (mul_le_mul (by linarith : Y ≤ Y + 1) (min_le_right _ _) ε'_pos.le
      (by positivity)).trans_eq ?_
    field_simp
  obtain ⟨η, η_pos, close⟩ := exists_late_error_le (L := cells.L * (1 + K)) (by positivity)
    K_nonneg q_nonneg q_lt T_nonneg A_nonneg ε'_pos
  let ν : ℝ := min (min (ε₀ / 2) r') (η / (2 * cells.L + K + 1))
  have ν_pos : 0 < ν := by positivity
  have ν_small : (2 * cells.L + K + 1) * ν ≤ η :=
    (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)).trans_eq
      (mul_div_cancel₀ _ (by positivity))
  obtain ⟨d₁, d₁_pos, Φ, family, errors⟩ := errors ν ν_pos
  obtain ⟨δ, δ_pos, step⟩ := cells.exists_step_le (axis := axis) bounded T_nonneg ν_pos
  refine ⟨min (min d₁ δ) ν, by positivity,
    fun {g o held p d Δt N fed U Q Z hear} d_le run hears => ?_⟩
  have d_le₁ : d ≤ d₁ := d_le.trans ((min_le_left _ _).trans (min_le_left _ _))
  have d_le₂ : d ≤ δ := d_le.trans ((min_le_left _ _).trans (min_le_right _ _))
  have d_le_ν : d ≤ ν := d_le.trans (min_le_right _ _)
  have Δt_pos := run.Δt_pos
  have Lν : 0 ≤ cells.L * ν := by positivity
  have Kν : 0 ≤ K * ν := by positivity
  have ν_le_η : ν ≤ η := by linarith
  obtain ⟨a, a_nonneg, a_zero, next, reads⟩ := errors d_le₁ run.toIsSolvedFor
  have ν_le_half : ν ≤ ε₀ / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have time {n : ℕ} (n_le : n ≤ N) : (n : ℝ) * Δt ∈ Icc 0 T :=
    ⟨by positivity, (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr n_le) Δt_pos.le).trans run.ends⟩
  set b : ℕ → ℝ := fun n => ‖Z n - cells.z (n * Δt)‖ with b_eq
  -- what the cells read, by the errors
  have near_seen {n : ℕ} (n_lt : n < N)
      (good : ∀ i ≤ n, b i ≤ ε' ∧ a i ≤ q ^ i * A + (2 * K + 1) / (1 - q) * ε') :
      ‖(fun c => g.siteRead (p n c) (U n)) - cells.seen (n * Δt)‖ ≤ K * (a n + b n) + ν ∧
      ‖(fun c => g.siteRead (p n c) (U n)) - cells.seen (n * Δt)‖ ≤ ε₀ + K * A * q ^ n ∧
        ‖fun c => g.siteRead (p n c) (U n)‖ ≤ S + 1 + K * A := by
    induction n using Nat.strong_induction_on with
    | _ n earlier =>
      have own := (reads n n_lt (fun i i_le => (good i i_le).1.trans ε'_le_r') fun i i_lt =>
        ⟨((hears i (i_lt.trans n_lt)).trans d_le_ν).trans
          ((min_le_left _ _).trans (min_le_right _ _)),
          (earlier i i_lt (i_lt.trans n_lt) fun j j_le => good j (j_le.trans i_lt.le)).2.2⟩).1
      have off : ‖(fun c => g.siteRead (p n c) (U n)) - cells.seen (n * Δt)‖ ≤
          ε₀ + K * A * q ^ n := by
        refine own.trans ?_
        have := mul_le_mul_of_nonneg_left (add_le_add (good n le_rfl).2 (good n le_rfl).1) K_nonneg
        simp only [Y] at ε'_small
        linarith
      refine ⟨own, off, ?_⟩
      have share : K * A * q ^ n ≤ K * A :=
        mul_le_of_le_one_right (by positivity) (pow_le_one₀ q_nonneg q_lt.le)
      have := min_le_right ε 1
      linarith [norm_le_norm_sub_add (fun c => g.siteRead (p n c) (U n)) (cells.seen (n * Δt)),
        S_le _ (time n_lt.le)]
  have core : ∀ N' ≤ N, (∀ n < N', b n ≤ ε' ∧ a n ≤ q ^ n * A + (2 * K + 1) / (1 - q) * ε') →
      ∀ n ≤ N', b n ≤ ε' ∧ a n ≤ q ^ n * A + (2 * K + 1) / (1 - q) * ε' := by
    intro N' N'_le before
    refine close (b := b) (a := a) (w := fun n => if n = 0 then ν else 0) Δt_pos
      (run.Δt_le.trans (d_le_ν.trans ν_le_η))
      (time N'_le).2 (fun n => norm_nonneg _) a_nonneg
      (fun n => by split_ifs <;> first | exact ν_pos.le | exact le_rfl)
      (by
        rw [Finset.sum_ite_eq']
        split_ifs <;> first | exact ν_le_η | exact η_pos.le)
      (by simpa [b_eq] using run.begins.trans (d_le_ν.trans ν_le_η)) a_zero (fun n n_lt near => ?_)
      fun n n_lt near near' => ?_
    swap
    · have heard := (hears n (n_lt.trans_le N'_le)).trans d_le_ν
      refine (next n).trans ?_
      have := mul_le_mul_of_nonneg_left heard K_nonneg
      linarith
    -- a step of the cells
    have n_lt' := n_lt.trans_le N'_le
    have heard := (hears n n_lt').trans d_le_ν
    obtain ⟨own, -, bounded_reads⟩ :=
      near_seen n_lt' fun i i_le => before i (i_le.trans_lt n_lt)
    have moved := step d_le₂ run n n_lt' (near.trans (ε'_le_r'.trans r'_le)) bounded_reads
      (heard.trans (((min_le_left _ _).trans (min_le_right _ _)).trans r'_le))
    have one := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (add_le_add (add_le_add_right
      own (b n)) heard) L_nonneg) Δt_pos.le
    have two := mul_le_mul_of_nonneg_left ν_small Δt_pos.le
    have := mul_nonneg Δt_pos.le Kν
    have three : 0 ≤ cells.L * Δt * a n := by
      have := a_nonneg n
      positivity
    linarith
  have all : ∀ N' ≤ N, ∀ n ≤ N', b n ≤ ε' ∧ a n ≤ q ^ n * A + (2 * K + 1) / (1 - q) * ε' := by
    intro N'
    induction N' with
    | zero => exact fun le => core 0 le fun n n_lt => absurd n_lt (Nat.not_lt_zero n)
    | succ N' before =>
      intro le
      exact core (N' + 1) le fun n n_lt => before (by omega) n (by omega)
  intro n n_le
  have both := all N le_rfl n n_le
  exact ⟨both.1.trans ε'_le, fun n_lt => (near_seen n_lt fun i i_le =>
    all N le_rfl i (i_le.trans n_le)).2.1.trans (add_le_add_left (min_le_left _ _) _)⟩

end Stirring

end MicroSimulator
