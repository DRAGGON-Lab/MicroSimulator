module

public import MicroSimulator.Foundations.LocallyLipschitz /- LocallyLipschitz.contDiffAt_comp -/
public import MicroSimulator.Foundations.Nearest /- heldInBall -/
public import MicroSimulator.Mechanics.Contact.Geometry.RodPlace /- RodPlace, poleAt -/
public import MicroSimulator.Mechanics.Links /- bellRate, meanAnchor -/
public import Mathlib.Analysis.InnerProductSpace.Calculus /- ContDiff.inner -/

/-!
# The force of the links of a cell

The links at a pole of a cell hold the end of its centerline at a point of a surface, as `Links`
describes. The `n` links of a pole pull with `n` times the force of one, a spring of stiffness `k`
that carries at most its strength `s`. So where the end of the centerline is at `e` and the links
hold it at `a`, they pull with

  `n · k (a - e)`,  held to the length `n s`.

Each link then carries the same however many there are, `LinkLaw.tension`, and all of them let go
where that reaches their strength.

The force acts at the end of the centerline. It turns the cell by its place there, and it takes
load off the cell by half of what it pulls outwards along the axis, `LinkLaw.pull`. All of this
varies continuously with the place of the cell and with the points that hold it,
`LinkLaw.locallyLipschitz_pull`.
-/

@[expose] public section

open scoped RealInnerProductSpace

namespace MicroSimulator

/-- **What the links of a cell do to it**: the force, its moment along the axis, and the load. -/
abbrev Pull := ℝ³ × ℝ³ × ℝ

/-- **What a force `F` at a pole does** to a cell at the place `x`. -/
noncomputable def pullOf (up : Bool) (F : ℝ³) (x : RodPlace ℝ³) : Pull :=
  (F, (poleSide up * (x.2.2.1 / 2)) • F, -(1 / 2 * (poleSide up * ⟪F, x.2.1⟫)))

/-- **What a law of links states**: the stiffness of one, and the most that it carries. -/
structure LinkLaw where
  /-- `k`, the force of a link per unit of its stretch -/
  k : ℝ
  /-- `s`, the most that a link carries -/
  strength : ℝ
  /-- a link pulls and does not push -/
  k_nonneg : 0 ≤ k
  /-- it carries no less than nothing -/
  strength_nonneg : 0 ≤ strength

namespace LinkLaw

variable (law : LinkLaw)

/-- **What one link would carry** if nothing broke it, where it holds a pole at the point `a`. -/
noncomputable def tension (a : ℝ³) (x : RodPlace ℝ³) (up : Bool) : ℝ :=
  law.k * ‖a - poleAt x up‖

/-- **The force of one link** on the cell. -/
noncomputable def force (a : ℝ³) (x : RodPlace ℝ³) (up : Bool) : ℝ³ :=
  heldInBall law.strength (law.k • (a - poleAt x up))

/-- **The pull of the `n` links at one pole.** -/
noncomputable def pullAt (n : ℕ) (a : ℝ³) (x : RodPlace ℝ³) (up : Bool) : Pull :=
  pullOf up ((n : ℝ) • law.force a x up) x

/-- **What all links of a cell do to it**, for how many there are at each pole and the points that
these hold it at. -/
noncomputable def pull (n : Bool → ℕ) (a : Bool → ℝ³) (x : RodPlace ℝ³) : Pull :=
  ∑ up, law.pullAt (n up) (a up) x up

variable {law}

/-- **A link carries no more than its strength.** -/
theorem norm_force_le (a : ℝ³) (x : RodPlace ℝ³) (up : Bool) :
    ‖law.force a x up‖ ≤ law.strength :=
  norm_heldInBall_le law.strength_nonneg _

/-- **The force of the links has a bound**, for cells that hold at most `M` at each pole. -/
theorem norm_pull_le {n : Bool → ℕ} {M : ℕ} (few : ∀ up, n up ≤ M) (a : Bool → ℝ³)
    (x : RodPlace ℝ³) : ‖(law.pull n a x).1‖ ≤ 2 * (M * law.strength) := by
  have each (up : Bool) : ‖(law.pullAt (n up) (a up) x up).1‖ ≤ M * law.strength := by
    change ‖(n up : ℝ) • law.force (a up) x up‖ ≤ _
    rw [norm_smul, Real.norm_natCast]
    exact mul_le_mul (Nat.cast_le.mpr (few up)) (norm_force_le _ _ _) (norm_nonneg _)
      (Nat.cast_nonneg _)
  unfold pull
  rw [Fintype.sum_bool, Prod.fst_add, two_mul]
  exact norm_add_le_of_le (each true) (each false)

/-- **So has the load that they take off the cell.** -/
theorem abs_pull_load_le {n : Bool → ℕ} {M : ℕ} (few : ∀ up, n up ≤ M) (a : Bool → ℝ³)
    {x : RodPlace ℝ³} (short : ‖x.2.1‖ ≤ 1) : |(law.pull n a x).2.2| ≤ M * law.strength := by
  have each (up : Bool) : |(law.pullAt (n up) (a up) x up).2.2| ≤ 1 / 2 * (M * law.strength) := by
    have size : ‖(n up : ℝ) • law.force (a up) x up‖ ≤ M * law.strength := by
      rw [norm_smul, Real.norm_natCast]
      exact mul_le_mul (Nat.cast_le.mpr (few up)) (norm_force_le _ _ _) (norm_nonneg _)
        (Nat.cast_nonneg _)
    have side : |poleSide up| = 1 := by cases up <;> simp [poleSide]
    change |-(1 / 2 * (poleSide up * ⟪(n up : ℝ) • law.force (a up) x up, x.2.1⟫))| ≤ _
    rw [abs_neg, abs_mul, abs_mul, side, one_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    refine mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm _ _).trans ?_) (by norm_num)
    exact (mul_le_of_le_one_right (norm_nonneg _) short).trans size
  unfold pull
  rw [Fintype.sum_bool, Prod.snd_add, Prod.snd_add]
  exact (abs_add_le _ _).trans (by linarith [each true, each false])

/-- Links that carry nothing do nothing. -/
theorem pull_eq_zero (none : law.strength = 0) (n : Bool → ℕ) (a : Bool → ℝ³) (x : RodPlace ℝ³) :
    law.pull n a x = 0 := by
  have slack (a : ℝ³) (up : Bool) : law.force a x up = 0 :=
    norm_le_zero_iff.mp ((norm_force_le a x up).trans_eq none)
  simp [pull, pullAt, pullOf, slack]

/-! ### Nothing jumps -/

/-- **How far a link is stretched** varies continuously with the point that it holds and the place
of its cell. -/
theorem locallyLipschitz_stretch (up : Bool) :
    LocallyLipschitz fun q : ℝ³ × RodPlace ℝ³ => q.1 - poleAt q.2 up := by
  have smooth : ContDiff ℝ 1 fun q : ℝ³ × RodPlace ℝ³ => q.1 - poleAt q.2 up := by
    unfold poleAt rodPoint
    fun_prop
  exact LocallyLipschitz.contDiffAt_comp
    (φ := fun q : ℝ³ × RodPlace ℝ³ => q.1 - poleAt q.2 up) .id fun _ => smooth.contDiffAt

/-- What a force at a pole does varies continuously with the force and the place of the cell. -/
theorem locallyLipschitz_pullOf (up : Bool) :
    LocallyLipschitz fun q : ℝ³ × RodPlace ℝ³ => pullOf up q.1 q.2 := by
  have along : ContDiff ℝ 1 fun q : ℝ³ × RodPlace ℝ³ => ⟪q.1, q.2.2.1⟫ :=
    contDiff_fst.inner ℝ (contDiff_fst.comp (contDiff_snd.comp contDiff_snd))
  have smooth : ContDiff ℝ 1 fun q : ℝ³ × RodPlace ℝ³ => pullOf up q.1 q.2 := by
    unfold pullOf
    exact contDiff_fst.prodMk (.prodMk (by fun_prop)
      (contDiff_const.mul (contDiff_const.mul along)).neg)
  exact LocallyLipschitz.contDiffAt_comp
    (φ := fun q : ℝ³ × RodPlace ℝ³ => pullOf up q.1 q.2) .id fun _ => smooth.contDiffAt

variable (law) {Y : Type*} [PseudoEMetricSpace Y] {x : Y → RodPlace ℝ³} (hx : LocallyLipschitz x)
include hx

section OnePole

variable {a : Y → ℝ³} (ha : LocallyLipschitz a) (up : Bool)
include ha

omit law in
/-- So does the stretch of a link of a cell that moves. -/
private theorem locallyLipschitz_stretched : LocallyLipschitz fun y => a y - poleAt (x y) up := by
  simpa only [Function.comp_def] using (locallyLipschitz_stretch up).comp (ha.prodMk hx)

/-- **So does its tension.** -/
theorem locallyLipschitz_tension : LocallyLipschitz fun y => law.tension (a y) (x y) up := by
  have norm := lipschitzWith_one_norm.locallyLipschitz.comp (locallyLipschitz_stretched hx ha up)
  exact locallyLipschitz_mul (.const law.k) norm

/-- **So does its force.** -/
theorem locallyLipschitz_force : LocallyLipschitz fun y => law.force (a y) (x y) up := by
  have pull : LocallyLipschitz fun y => law.k • (a y - poleAt (x y) up) :=
    (LocallyLipschitz.const law.k).smul_vector (locallyLipschitz_stretched hx ha up)
  simpa only [Function.comp_def, force] using
    (lipschitzWith_heldInBall law.strength_nonneg).locallyLipschitz.comp pull

/-- What the links at one pole do varies continuously. -/
theorem locallyLipschitz_pullAt (n : ℕ) :
    LocallyLipschitz fun y => law.pullAt n (a y) (x y) up := by
  have force : LocallyLipschitz fun y => (n : ℝ) • law.force (a y) (x y) up :=
    (LocallyLipschitz.const (n : ℝ)).smul_vector (law.locallyLipschitz_force hx ha up)
  simpa only [Function.comp_def, pullAt] using (locallyLipschitz_pullOf up).comp (force.prodMk hx)

end OnePole

/-- **What the links of a cell do to it varies continuously** with the points that they hold and the
place of the cell. -/
theorem locallyLipschitz_pull {a : Y → Bool → ℝ³} (ha : LocallyLipschitz a) (n : Bool → ℕ) :
    LocallyLipschitz fun y => law.pull n (a y) (x y) := by
  have each (up : Bool) : LocallyLipschitz fun y => law.pullAt (n up) (a y up) (x y) up :=
    law.locallyLipschitz_pullAt hx ((LipschitzWith.eval up).locallyLipschitz.comp ha) up (n up)
  unfold pull
  simp only [Fintype.sum_bool]
  exact (each true).add (each false)

end LinkLaw

end MicroSimulator
