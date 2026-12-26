module

public import MicroSimulator.Foundations.OneStep /- IsStepped, exists_isStepped_near -/
public import MicroSimulator.Growth.YieldingLength /- yieldRate -/
public import MicroSimulator.Mechanics.Contact.Force.PairForce /- PairLaw.contactForce -/
public import MicroSimulator.Mechanics.Contact.Problem.ShortStep /- IsSprings, near_springs -/

/-!
# The motion of a colony between events converges

Cells in contact move at velocities that the places of all of them decide, as `PushedColony` says.
The solver advances them by substeps, each of which solves the contact problem of a colony for the
forces at its end. This module proves that the places it finds approach those of the model as the
substeps become short, `exists_isSubstepped_near`, as long as the same cells are alive and no event
changes them.

Two facts carry the proof. The forces of a short substep are near those of springs
(`Contact.Problem.ShortStep`), which are the forces of the model: `isSprings_of` gives the springs
in closed form, and `PairLaw.contactForce_eq` shows that the force of a contact in the model is that
of such a spring. And a method that advances a quantity at nearly its rate stays near it
(`Foundations.OneStep`).

The rows are those of all contacts that the cells may make. One whose gap is open has a spring that
does not push, so a run may leave out any row that stays open.

The overlap `δ` at which a solve stops is one of the errors that have to go to zero. A force is
known only to `δ` over the compliance of its contact, and where little resists a cell, that is a
large part of its velocity. The implicit step of the compression is accurate where the substep is
short beside the delay of the cell (`abs_yielding_sub_le`), which for a bacterium in water is far
shorter than any step that is taken. There the theorem says what the substeps converge to, and no
more about how near they are at a given length.
-/

@[expose] public section

open Set
open scoped RealInnerProductSpace

namespace MicroSimulator

/-! ### The springs of a colony are the forces of the model -/

section Springs

variable {ι l κ : Type*} [Fintype ι] [Fintype l] [Fintype κ] {colony : Colony ι l κ}

/-- **The springs of contacts and links in closed form.** A contact pushes with its overlap over its
compliance and pulls at most with its hold. A group of links pulls toward its anchor with the
distance over its compliance, up to its capacity. -/
theorem isSprings_of {s φ : ι ⊕ l × Fin 3 → ℝ} {c : l → ℝ}
    (springs : ∀ j, 0 < (colony.row (.inl j)).compliance) (c_pos : ∀ group, 0 < c group)
    (alike : ∀ group axis, (colony.row (.inr (group, axis))).compliance = c group)
    (contacts : ∀ j,
      s (.inl j) = max (-φ (.inl j) / (colony.row (.inl j)).compliance) (-colony.hold j))
    (links : ∀ group, groupForce s group =
      limited (colony.capacity group) (0 - (c group)⁻¹ • groupForce φ group)) :
    colony.problem.IsSprings s φ := by
  refine ⟨⟨fun j => (contacts j).symm ▸ le_max_right _ _, fun group => (links group).symm ▸
    norm_limited_le (colony.capacity_nonneg group)⟩, fun g' within => ?_⟩
  rw [dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type]
  refine add_nonneg (Finset.sum_nonneg fun j _ => ?_) (Finset.sum_nonneg fun group _ => ?_)
  · have allowed := within.1 j
    have c_pos := springs j
    simp only [Pi.add_apply, Pi.mul_apply, Pi.sub_apply, Colony.problem]
    rw [contacts j]
    rcases le_total (-φ (.inl j) / (colony.row (.inl j)).compliance) (-colony.hold j) with
      pulls | free
    · rw [max_eq_right pulls]
      rw [div_le_iff₀ c_pos] at pulls
      exact mul_nonneg (by linarith) (by linarith)
    · rw [max_eq_left free, mul_div_cancel₀ _ c_pos.ne']
      simp
  · -- the force of a group is the nearest that its links carry
    have nearest := inner_sub_limited_nonpos (v := 0 - (c group)⁻¹ • groupForce φ group)
      (colony.capacity_nonneg group) (within.2 group)
    rw [← links group] at nearest
    have scaled := mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr (c_pos group).le) nearest
    refine scaled.trans_eq ?_
    have ne := (c_pos group).ne'
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, groupForce, Finset.mul_sum,
      PiLp.sub_apply, PiLp.zero_apply, PiLp.smul_apply, smul_eq_mul, Pi.add_apply, Pi.mul_apply,
      Pi.sub_apply, Colony.problem, alike]
    refine Finset.sum_congr rfl fun axis _ => ?_
    field_simp
    ring

end Springs

/-- **The force of a contact between two cells is that of a spring** that pushes with its overlap
times `k` and pulls at most with the hold at its gap, along the unit vector between its points, for
the share `w` of a full contact. A row scaled by `√w` exerts it, as `scaled_row_force` says. -/
theorem PairLaw.contactForce_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (law : PairLaw) {q : RodPlace E × RodPlace E} (fades : 0 < PairLaw.fade q) (side : ℝ) :
    let v := law.between q side
    let φ := ‖v‖ - PairLaw.width q
    law.contactForce q side = (law.share q * min 1 (‖v‖ / PairLaw.fade q) *
      max (-(law.k * φ)) (-max 0 (law.hold *
        min 1 ((law.reach - φ) * (law.reach - law.hold * law.k⁻¹)⁻¹)))) • ‖v‖⁻¹ • v := by
  intro v φ
  rcases eq_or_ne v 0 with zero | apart
  · have between : law.between q side = 0 := zero
    simp [contactForce, pushForce, pullForce, push, draw, between, zero]
  have length_pos : 0 < ‖v‖ := norm_pos_iff.mpr apart
  have factor : (max ‖v‖ (fade q))⁻¹ = min 1 (‖v‖ / fade q) * ‖v‖⁻¹ := by
    rcases le_total ‖v‖ (fade q) with near | far
    · rw [max_eq_right near, min_eq_right ((div_le_one fades).mpr near)]
      field_simp
    · rw [max_eq_left far, min_eq_left ((one_le_div fades).mpr far), one_mul]
  have parts : law.k * max 0 (width q - ‖v‖) - law.pull φ =
      max (-(law.k * φ)) (-max 0 (law.hold *
        min 1 ((law.reach - φ) * (law.reach - law.hold * law.k⁻¹)⁻¹))) := by
    have flip : width q - ‖v‖ = -φ := (neg_sub _ _).symm
    set H := law.hold * min 1 ((law.reach - φ) * (law.reach - law.hold * law.k⁻¹)⁻¹)
    have k_nonneg := law.k_nonneg
    rw [flip, pull]
    rcases le_total φ 0 with closed | opened
    · have pushed : law.k * φ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos k_nonneg closed
      rw [max_eq_right (by linarith : 0 ≤ -φ), max_eq_left ((min_le_left _ _).trans pushed),
        max_eq_left (by linarith [le_max_left 0 H])]
      ring
    · have pulled : 0 ≤ law.k * φ := mul_nonneg k_nonneg opened
      rw [max_eq_left (by linarith : -φ ≤ 0), mul_zero, zero_sub, max_neg_neg]
      congr 1
      rcases le_total 0 H with holds | none
      · rw [max_eq_right holds, max_eq_right (le_min pulled holds)]
      · rw [max_eq_left none, min_eq_right pulled, max_eq_left ((min_le_right _ _).trans none)]
  change law.share q • law.push q v - law.share q • law.draw q v = _
  rw [push, draw, ← smul_sub, ← sub_smul, ← sub_mul, parts, factor, smul_smul, smul_smul]
  congr 1
  ring

/-- **The implicit step of the compression** goes at nearly the rate of the model where the step
`Δt` is short beside the delay `τ`. -/
theorem abs_yielding_sub_le {L C F K τ Δt : ℝ} (L_pos : 0 < L) (K_pos : 0 < K) (τ_pos : 0 < τ)
    (Δt_nonneg : 0 ≤ Δt) :
    |yieldPerLoad L K Δt τ * (F - heldLoad L C K) - yieldRate L C F K τ| ≤
      Δt / τ * |yieldRate L C F K τ| := by
  have total : 0 < Δt + τ := by positivity
  have same : yieldPerLoad L K Δt τ * (F - heldLoad L C K) - yieldRate L C F K τ =
      -(Δt / (Δt + τ)) * yieldRate L C F K τ := by
    unfold yieldPerLoad heldLoad yieldRate
    field_simp
    ring
  rw [same, abs_mul, abs_neg, abs_of_nonneg (by positivity)]
  gcongr
  linarith

/-! ### A run of substeps -/

/-- **The places of the cells** between events: for each its center, its axis, its length at rest,
and its compression. -/
abbrev Places (κ : Type*) := κ → ℝ³ × ℝ³ × ℝ × ℝ

namespace Colony

variable {ι l κ : Type*} [Fintype ι] [Fintype l]

/-- **How fast the places change** under the multipliers `g`, for cells with the axes `p`. -/
noncomputable def rates (colony : Colony ι l κ) (g : ι ⊕ l × Fin 3 → ℝ) (p : κ → ℝ³) : Places κ :=
  fun b => (colony.velocity g b, torqueOf (colony.angularVelocity g b) (p b),
    colony.ρ b * colony.f b (colony.load g b),
    colony.elastic b * (colony.load g b - colony.held b))

variable [Fintype κ]

/-- **A run of substeps** for cells whose places change at the rate `f` in the model and take the
course `x`: `A` and `c₀` bound the colonies, and `d` the substeps, the error of each solve, and
every error that a substep takes from elsewhere, as long as the run is within `r` of the course. -/
structure IsSubstepped (f : ℝ → Places κ → Places κ) (x : ℝ → Places κ) (T r A c₀ d : ℝ) (N : ℕ)
    (t : ℕ → ℝ) (X : ℕ → Places κ) (colony : ℕ → Colony ι l κ) (g : ℕ → ι ⊕ l × Fin 3 → ℝ) :
    Prop where
  /-- the run starts at the time zero -/
  t_zero : t 0 = 0
  /-- a substep takes the time of its colony -/
  t_succ : ∀ n < N, t (n + 1) = t n + (colony n).h
  /-- it is short -/
  short : ∀ n < N, (colony n).h ≤ d
  /-- the run ends in time -/
  ends : t N ≤ T
  /-- it starts at the places of the model -/
  starts : ‖X 0 - x 0‖ ≤ d
  /-- the axes are unit vectors -/
  unit : ∀ n < N, ∀ b, ‖(X n b).2.1‖ = 1
  /-- the multipliers solve the contact problem but for a small overlap -/
  solves : ∀ n < N, (colony n).problem.IsSolutionWithin (g n) d
  /-- the springs of the rows move the cells as the model says -/
  springs : ∀ n < N, ‖X n - x (t n)‖ ≤ r → ∃ s, (colony n).IsBounded s A c₀ ∧
    (colony n).problem.IsSprings s (fun j => ((colony n).row j).offset) ∧
      ‖(colony n).rates s (fun b => (X n b).2.1) - f (t n) (X n)‖ ≤ d
  /-- the substep moves the cells as its multipliers say, a turn to first order -/
  moves : ∀ n < N, ‖X (n + 1) - X n - (colony n).h • (colony n).rates (g n)
    (fun b => (X n b).2.1)‖ ≤ (colony n).h * d

/-- A torque is at most the product of the arm and the force. -/
private theorem norm_torqueOf_le (a b : ℝ³) : ‖torqueOf a b‖ ≤ ‖a‖ * ‖b‖ := by
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  have lagrange : ‖torqueOf a b‖ ^ 2 = (‖a‖ * ‖b‖) ^ 2 - ⟪a, b⟫ ^ 2 := by
    rw [mul_pow]
    simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs, torqueOf, PiLp.inner_apply,
      RCLike.inner_apply, conj_trivial, Fin.sum_univ_three, cross_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  rw [lagrange]
  linarith [sq_nonneg ⟪a, b⟫]

variable {f : ℝ → Places κ → Places κ} {x : ℝ → Places κ} {T r A c₀ d : ℝ} {N : ℕ} {t : ℕ → ℝ}
  {X : ℕ → Places κ} {colony : ℕ → Colony ι l κ} {g : ℕ → ι ⊕ l × Fin 3 → ℝ}

/-- **What an error of a substep becomes** in the places, for `n` rows. -/
noncomputable def substepFactor (n : ℕ) (A c₀ : ℝ) : ℝ :=
  2 + (1 + A) * (n * (A * (n * (A + 1) / c₀)))

/-- **A run of substeps is a run of a method that advances one step at a time.** -/
theorem IsSubstepped.isStepped (run : IsSubstepped f x T r A c₀ d N t X colony g)
    (A_nonneg : 0 ≤ A) (c₀_pos : 0 < c₀) (d_nonneg : 0 ≤ d) :
    IsStepped f x r (substepFactor (Fintype.card (ι ⊕ l × Fin 3)) A c₀ * d) N t X := by
  set n₀ := Fintype.card (ι ⊕ l × Fin 3)
  let D : ℝ := n₀ * (A + 1) / c₀ * d
  let e : ℝ := n₀ * (A * D)
  have e_nonneg : 0 ≤ e := by positivity
  have most : substepFactor n₀ A c₀ * d = d + d + (1 + A) * e := by
    simp only [substepFactor, e, D]
    ring
  have d_le : d ≤ substepFactor n₀ A c₀ * d := by
    rw [most]
    linarith [mul_nonneg (by linarith : 0 ≤ 1 + A) e_nonneg]
  have length (n : ℕ) (n_lt : n < N) : t (n + 1) - t n = (colony n).h := by
    rw [run.t_succ n n_lt, add_sub_cancel_left]
  refine ⟨run.t_zero, fun n n_lt => ?_, fun n n_lt => ?_, run.starts.trans d_le,
    fun n n_lt within => ?_⟩
  · linarith [length n n_lt, (colony n).h_pos]
  · exact (length n n_lt).trans_le ((run.short n n_lt).trans d_le)
  obtain ⟨s, bounded, springs, agrees⟩ := run.springs n n_lt within
  have h_pos := (colony n).h_pos
  have near (j : ι ⊕ l × Fin 3) : |g n j - s j| ≤ D := by
    refine (abs_sub_le bounded c₀_pos (run.solves n n_lt) springs j).trans ?_
    have : (colony n).h * A + d ≤ (A + 1) * d := by nlinarith [run.short n n_lt]
    calc _ ≤ n₀ * ((A + 1) * d) / c₀ := by gcongr
      _ = D := by
        simp only [D]
        ring
  have rates : ‖(colony n).rates (g n) (fun b => (X n b).2.1) -
      (colony n).rates s (fun b => (X n b).2.1)‖ ≤ (1 + A) * e := by
    have small : e ≤ (1 + A) * e := le_mul_of_one_le_left e_nonneg (by linarith)
    have large : A * e ≤ (1 + A) * e := by gcongr; linarith
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun b => ?_
    obtain ⟨moved, turned, grown, pressed⟩ := near_springs bounded near b
    refine max_le (moved.trans small) (max_le ?_ (max_le (grown.trans large)
      (pressed.trans large)))
    have linear : torqueOf ((colony n).angularVelocity (g n) b) (X n b).2.1 -
        torqueOf ((colony n).angularVelocity s b) (X n b).2.1 =
          torqueOf ((colony n).angularVelocity (g n) b - (colony n).angularVelocity s b)
            (X n b).2.1 := by
      simp [torqueOf]
    refine (congrArg norm linear).trans_le ((norm_torqueOf_le _ _).trans ?_)
    rw [run.unit n n_lt b, mul_one]
    exact turned.trans small
  rw [length n n_lt, most]
  have split : X (n + 1) - X n - (colony n).h • f (t n) (X n) =
      (X (n + 1) - X n - (colony n).h • (colony n).rates (g n) (fun b => (X n b).2.1)) +
        (colony n).h • (((colony n).rates (g n) (fun b => (X n b).2.1) -
          (colony n).rates s (fun b => (X n b).2.1)) +
            ((colony n).rates s (fun b => (X n b).2.1) - f (t n) (X n))) := by
    module
  rw [split]
  refine (norm_add_le_of_le (run.moves n n_lt) ((norm_smul _ _).trans_le
    (mul_le_mul_of_nonneg_left (norm_add_le_of_le rates agrees) (norm_nonneg _)))).trans_eq ?_
  rw [Real.norm_of_nonneg h_pos.le]
  ring

/-- **The substeps converge to the motion of the model.** For every `ε` there is a `d` such that any
run whose substeps, solves, and other errors are within `d` is within `ε` of the course of the model
after every substep. The rate has to follow the places within some distance of the course, as it
does where the forces have no jump. -/
theorem exists_isSubstepped_near (law : Integrates T x fun s => f s (x s))
    (continuous : ContinuousOn (fun s => f s (x s)) (Icc 0 T)) {K : ℝ}
    (follows : FollowsWithin f x T r K) (T_nonneg : 0 ≤ T) (K_nonneg : 0 ≤ K) (r_pos : 0 < r)
    (A_nonneg : 0 ≤ A) (c₀_pos : 0 < c₀) {ε : ℝ} (ε_pos : 0 < ε) :
    ∃ d > 0, ∀ {N : ℕ} {t : ℕ → ℝ} {X : ℕ → Places κ} {colony : ℕ → Colony ι l κ}
      {g : ℕ → ι ⊕ l × Fin 3 → ℝ}, IsSubstepped f x T r A c₀ d N t X colony g →
        ∀ n ≤ N, ‖X n - x (t n)‖ ≤ ε := by
  obtain ⟨d, d_pos, near⟩ :=
    exists_isStepped_near law continuous follows T_nonneg K_nonneg r_pos ε_pos
  set M := substepFactor (Fintype.card (ι ⊕ l × Fin 3)) A c₀ with M_def
  have M_pos : 0 < M := by
    rw [M_def, substepFactor]
    positivity
  refine ⟨d / M, by positivity, fun run => near ?_ run.ends⟩
  have stepped := run.isStepped A_nonneg c₀_pos (by positivity)
  rwa [← M_def, mul_div_cancel₀ _ M_pos.ne'] at stepped

end Colony

end MicroSimulator
