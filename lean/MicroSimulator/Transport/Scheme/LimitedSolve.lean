module

public import MicroSimulator.Transport.Scheme.Relaxed /- relaxed, IsSwept.vanLeer, exists_isSwept -/
public import MicroSimulator.Transport.Scheme.Laid /- IsLaid -/

/-!
# The sweeps of the limited scheme solve a step

The limiter of van Leer makes the step of a signal nonlinear, so its solution is not that of a
linear system. The sweeps still find it if the step is short. What the limiter adds to a face is a
function of two differences, and changes by at most as much as these do together,
`abs_vanLeerIncrement_sub_le`. A face value thus changes by at most five times the largest change of
the concentrations, `abs_vanLeerFaceValue_sub_le`.

A sweep goes half of the way to the balance of a site. Without a flow it draws two fields together.
The flow may drive them apart, by at most five times what passes the faces of a site in the step. If
this is at most one half, that is

  `Δt · ∑_j |u_ij| ≤ 1 / 10`,

a sweep still draws all fields together by a fixed factor. So the changes from sweep to sweep fall
to zero, and what is left of the balance is in proportion to them,
`TransportGrid.exists_isSwept_vanLeer`.

`FaceRule` names the two schemes. The limited one needs the site that is two upwind of a face,
`twoUpwind`. Where there is none, the face carries what is upwind of it.
-/

@[expose] public section

open MicroSimulator.Lattice (Direction)

open Filter Topology

namespace MicroSimulator

/-! ### How fast a face value changes -/

/-- One half of the bound on the increment: it changes no faster than its first difference. -/
private theorem abs_product_over_sum_sub_le {a a' b : ℝ} :
    |(if 0 < a * b then a * b / (a + b) else 0) - if 0 < a' * b then a' * b / (a' + b) else 0| ≤
      |a - a'| := by
  -- turned to a positive `b`
  have main {a a' b : ℝ} (b_pos : 0 < b) :
      |(if 0 < a * b then a * b / (a + b) else 0) -
        if 0 < a' * b then a' * b / (a' + b) else 0| ≤ |a - a'| := by
    have form (x : ℝ) : (if 0 < x * b then x * b / (x + b) else 0) =
        max x 0 * b / (max x 0 + b) := by
      rcases le_or_gt x 0 with le | gt
      · rw [ite_eq_right (by nlinarith), max_eq_right le]
        simp
      · rw [ite_eq_left (mul_pos gt b_pos), max_eq_left gt.le]
    rw [form, form]
    refine le_trans ?_ (abs_max_sub_max_le_abs a a' 0)
    have x_nonneg := le_max_right a 0
    have y_nonneg := le_max_right a' 0
    generalize max a 0 = x at *
    generalize max a' 0 = y at *
    have eq : x * b / (x + b) - y * b / (y + b) = (x - y) * (b * b / ((x + b) * (y + b))) := by
      field_simp
      ring
    have share : b * b / ((x + b) * (y + b)) ≤ 1 := by
      rw [div_le_one (by positivity)]
      nlinarith [mul_nonneg x_nonneg y_nonneg, mul_nonneg x_nonneg b_pos.le,
        mul_nonneg y_nonneg b_pos.le]
    rw [eq, abs_mul, abs_of_nonneg (a := b * b / _) (by positivity)]
    exact mul_le_of_le_one_right (abs_nonneg _) share
  rcases lt_trichotomy b 0 with neg | rfl | pos
  · have turned (x : ℝ) : (if 0 < x * b then x * b / (x + b) else 0) =
        -(if 0 < -x * -b then -x * -b / (-x + -b) else 0) := by
      rw [neg_mul_neg, ← neg_add, div_neg]
      split_ifs <;> simp
    have := main (a := -a) (a' := -a') (neg_pos.mpr neg)
    rw [turned a, turned a', neg_sub_neg, abs_sub_comm]
    refine this.trans_eq ?_
    rw [neg_sub_neg, abs_sub_comm]
  · simp
  · exact main pos

/-- **The increment changes no faster than its two differences** together. -/
theorem abs_vanLeerIncrement_sub_le (upwind downwind far upwind' downwind' far' : ℝ) :
    |vanLeerIncrement upwind downwind far - vanLeerIncrement upwind' downwind' far'| ≤
      |(upwind - far) - (upwind' - far')| + |(downwind - upwind) - (downwind' - upwind')| := by
  unfold vanLeerIncrement
  generalize upwind - far = a
  generalize upwind' - far' = a'
  generalize downwind - upwind = b
  generalize downwind' - upwind' = b'
  refine (abs_sub_le _ (if 0 < a' * b then a' * b / (a' + b) else 0) _).trans
    (add_le_add abs_product_over_sum_sub_le ?_)
  simp only [mul_comm a', add_comm a']
  exact abs_product_over_sum_sub_le

/-- **A face value changes by at most five times** what the concentrations do. -/
theorem abs_vanLeerFaceValue_sub_le {upwind downwind far upwind' downwind' far' E : ℝ}
    (at_upwind : |upwind - upwind'| ≤ E) (at_downwind : |downwind - downwind'| ≤ E)
    (at_far : |far - far'| ≤ E) :
    |vanLeerFaceValue upwind downwind far - vanLeerFaceValue upwind' downwind' far'| ≤ 5 * E := by
  have increment := abs_vanLeerIncrement_sub_le upwind downwind far upwind' downwind' far'
  have first : |(upwind - far) - (upwind' - far')| ≤ 2 * E := by
    rw [abs_le] at *
    constructor <;> linarith
  have second : |(downwind - upwind) - (downwind' - upwind')| ≤ 2 * E := by
    rw [abs_le] at *
    constructor <;> linarith
  have both := increment.trans (add_le_add first second)
  unfold vanLeerFaceValue
  rw [abs_le] at *
  constructor <;> linarith

/-! ### The sweeps draw fields together -/

namespace TransportGrid

variable {ι : Type*} [Fintype ι] {grid : TransportGrid ι} {Δt : ℝ}

/-- **What passes the faces of a site** is counted once for both directions. -/
theorem max_add_max_eq_abs (i j : ι) : max (grid.u i j) 0 + max (grid.u j i) 0 = |grid.u i j| := by
  rw [grid.u_antisymm j i]
  rcases le_total (grid.u i j) 0 with le | ge
  · rw [max_eq_right le, max_eq_left (neg_nonneg.mpr le), abs_of_nonpos le, zero_add]
  · rw [max_eq_left ge, max_eq_right (neg_nonpos.mpr ge), abs_of_nonneg ge, add_zero]

/-- **A sweep of the limited scheme draws two fields together** by a factor below one at each site,
if little passes the faces of the site in the step. -/
theorem abs_relaxed_vanLeer_sub_le (Δt_nonneg : 0 ≤ Δt) (far : ι → ι → ι) {i : ι}
    (slow : Δt * ∑ j, |grid.u i j| ≤ 1 / 10) (rhs c c' : ι → ℝ) {E : ℝ}
    (close : ∀ j, |c j - c' j| ≤ E) :
    |grid.relaxed Δt (1 / 2) (fun i j => vanLeerFaceValue (c i) (c j) (c (far i j))) rhs c i -
      grid.relaxed Δt (1 / 2) (fun i j => vanLeerFaceValue (c' i) (c' j) (c' (far i j))) rhs c' i| ≤
        (1 - 1 / (4 * (1 + Δt * grid.loss i))) * E := by
  have pos := grid.one_add_loss_pos Δt_nonneg i
  have E_nonneg : 0 ≤ E := (abs_nonneg _).trans (close i)
  set φ := fun i j => vanLeerFaceValue (c i) (c j) (c (far i j)) with φ_eq
  set φ' := fun i j => vanLeerFaceValue (c' i) (c' j) (c' (far i j)) with φ'_eq
  have faces (i j) : |φ i j - φ' i j| ≤ 5 * E :=
    abs_vanLeerFaceValue_sub_le (close i) (close j) (close _)
  set K := ∑ j, grid.k i j with K_eq
  -- what the neighbors and the faces bring
  let brought := ∑ j, (grid.k i j * (c j - c' j) - (max (grid.u i j) 0 * (φ i j - φ' i j) -
    max (grid.u j i) 0 * (φ j i - φ' j i)))
  have rates : grid.limitedRate φ c 0 i - grid.limitedRate φ' c' 0 i =
      brought - (K + grid.lam i) * (c i - c' i) := by
    simp only [limitedRate, limitedFlux, Pi.zero_apply, add_zero, brought, K_eq, add_mul,
      Finset.sum_mul]
    rw [sub_sub_sub_comm, ← Finset.sum_sub_distrib, ← sub_sub, ← Finset.sum_sub_distrib]
    refine congrArg₂ _ (Finset.sum_congr rfl fun j _ => by ring) (by ring)
  have brought_le : |brought| ≤ K * E + 5 * E * ∑ j, |grid.u i j| := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [K_eq, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    have one : |grid.k i j * (c j - c' j)| ≤ grid.k i j * E := by
      rw [abs_mul, abs_of_nonneg (grid.k_nonneg i j)]
      exact mul_le_mul_of_nonneg_left (close j) (grid.k_nonneg i j)
    have two : |max (grid.u i j) 0 * (φ i j - φ' i j)| ≤ max (grid.u i j) 0 * (5 * E) := by
      rw [abs_mul, abs_of_nonneg (le_max_right _ _)]
      exact mul_le_mul_of_nonneg_left (faces i j) (le_max_right _ _)
    have three : |max (grid.u j i) 0 * (φ j i - φ' j i)| ≤ max (grid.u j i) 0 * (5 * E) := by
      rw [abs_mul, abs_of_nonneg (le_max_right _ _)]
      exact mul_le_mul_of_nonneg_left (faces j i) (le_max_right _ _)
    rw [← max_add_max_eq_abs]
    rw [abs_le] at *
    constructor <;> linarith
  have K_nonneg : 0 ≤ K := Finset.sum_nonneg fun j _ => grid.k_nonneg i j
  have lam_nonneg := grid.lam_nonneg i
  have loss_ge : K + grid.lam i ≤ grid.loss i := by
    unfold loss
    rw [Finset.sum_add_distrib]
    have : 0 ≤ ∑ j, max (grid.u i j) 0 := Finset.sum_nonneg fun j _ => le_max_right _ _
    linarith
  set L := 1 + Δt * grid.loss i with L_eq
  have own : 1 + Δt * (K + grid.lam i) ≤ L := by
    have := mul_le_mul_of_nonneg_left loss_ge Δt_nonneg
    linarith
  have own_nonneg : 0 ≤ Δt * (K + grid.lam i) := by positivity
  have moved : grid.relaxed Δt (1 / 2) φ rhs c i - grid.relaxed Δt (1 / 2) φ' rhs c' i =
      ((2 * L - (1 + Δt * (K + grid.lam i))) * (c i - c' i) + Δt * brought) / (2 * L) := by
    have : grid.limitedRate φ c 0 i = grid.limitedRate φ' c' 0 i +
        (brought - (K + grid.lam i) * (c i - c' i)) := by linarith
    unfold relaxed
    rw [this, ← L_eq]
    field_simp
    ring
  have first : |(2 * L - (1 + Δt * (K + grid.lam i))) * (c i - c' i)| ≤
      (2 * L - (1 + Δt * (K + grid.lam i))) * E := by
    rw [abs_mul, abs_of_nonneg (by linarith)]
    exact mul_le_mul_of_nonneg_left (close i) (by linarith)
  have second : |Δt * brought| ≤ Δt * K * E + 1 / 2 * E := by
    rw [abs_mul, abs_of_nonneg Δt_nonneg]
    have := mul_le_mul_of_nonneg_left brought_le Δt_nonneg
    have := mul_le_mul_of_nonneg_right slow (by positivity : 0 ≤ 5 * E)
    linarith
  rw [moved, abs_div, abs_of_pos (by positivity : 0 < 2 * L), div_le_iff₀ (by positivity)]
  have right : (1 - 1 / (4 * L)) * E * (2 * L) = 2 * L * E - 1 / 2 * E := by
    field_simp
    ring
  rw [right]
  have := mul_nonneg (mul_nonneg Δt_nonneg lam_nonneg) E_nonneg
  refine (abs_add_le _ _).trans ((add_le_add first second).trans ?_)
  linarith

/-- **Sweeps solve a step of the limited scheme** as exactly as is asked, if little passes the faces
of each site in the step. -/
theorem exists_isSwept_vanLeer (Δt_nonneg : 0 ≤ Δt) (far : ι → ι → ι)
    (slow : ∀ i, Δt * ∑ j, |grid.u i j| ≤ 1 / 10) (rhs c : ι → ℝ) {τ : ℝ} (τ_pos : 0 < τ) :
    ∃ c', grid.IsSwept Δt rhs c c' ∧ ∀ i, |c' i - Δt * grid.limitedRate
      (fun i j => vanLeerFaceValue (c' i) (c' j) (c' (far i j))) c' 0 i - rhs i| ≤ τ := by
  let next (c : ι → ℝ) := grid.relaxed Δt (1 / 2)
    (fun i j => vanLeerFaceValue (c i) (c j) (c (far i j))) rhs c
  have pos := grid.one_add_loss_pos Δt_nonneg
  -- one bound for all sites
  let L := 1 + ∑ i, (1 + Δt * grid.loss i)
  have L_ge (i) : 1 + Δt * grid.loss i ≤ L :=
    (Finset.single_le_sum (f := fun i => 1 + Δt * grid.loss i) (fun i _ => (pos i).le)
      (Finset.mem_univ i)).trans (by simp only [L]; linarith)
  have L_ge_one : 1 ≤ L := by
    have := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => (pos i).le
    simp only [L]
    linarith
  have L_pos : 0 < L := one_pos.trans_le L_ge_one
  let q := 1 - 1 / (4 * L)
  have q_nonneg : 0 ≤ q := by
    have : 1 / (4 * L) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith
    simp only [q]
    linarith
  have q_lt : q < 1 := by
    have : 0 < 1 / (4 * L) := by positivity
    simp only [q]
    linarith
  have step (n : ℕ) (i) : |next^[n + 1] c i - next^[n] c i| ≤ q ^ n * ‖next c - c‖ := by
    induction n generalizing i with
    | zero => simpa using norm_le_pi_norm (next c - c) i
    | succ n before =>
      have drawn := abs_relaxed_vanLeer_sub_le Δt_nonneg far (slow i) rhs (next^[n + 1] c)
        (next^[n] c) before
      rw [Function.iterate_succ_apply' next (n + 1)]
      nth_rw 2 [Function.iterate_succ_apply']
      refine drawn.trans ?_
      rw [pow_succ', mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      have pos := pos i
      have : 1 / (4 * L) ≤ 1 / (4 * (1 + Δt * grid.loss i)) :=
        one_div_le_one_div_of_le (by positivity) (by linarith [L_ge i])
      simp only [q]
      linarith
  have swept (n : ℕ) : grid.IsSwept Δt rhs c (next^[n] c) := by
    induction n with
    | zero => exact .start
    | succ n before =>
      rw [Function.iterate_succ_apply']
      exact before.vanLeer far
  have falls : Tendsto (fun n : ℕ => 2 * L * (q ^ n * ‖next c - c‖)) atTop (𝓝 0) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one q_nonneg q_lt).mul_const _).const_mul
      (2 * L)
  obtain ⟨n, small⟩ := (falls.eventually_lt_const τ_pos).exists
  refine ⟨_, swept n, fun i => le_trans ?_ small.le⟩
  have moved := step n i
  rw [Function.iterate_succ_apply'] at moved
  generalize next^[n] c = c' at moved ⊢
  have pos := pos i
  -- what is left of the balance is in proportion to what the sweep changes
  have left : c' i - Δt * grid.limitedRate
      (fun i j => vanLeerFaceValue (c' i) (c' j) (c' (far i j))) c' 0 i - rhs i =
        -(2 * (1 + Δt * grid.loss i) * (next c' i - c' i)) := by
    simp only [next, relaxed]
    field_simp
    ring
  rw [left, abs_neg, abs_mul, abs_of_pos (by positivity)]
  exact mul_le_mul (by linarith [L_ge i]) moved (abs_nonneg _) (by positivity)

/-- What passes the faces of a site is at most what passes its sides. -/
theorem sum_abs_u_le {σ : Type*} {behind : ι → Direction → Behind ι σ}
    {D w : ι → Direction → ℝ} {h : Fin 3 → ℝ} {lam : ι → ℝ} (laid : IsLaid grid behind D h w lam)
    (i : ι) : ∑ j, |grid.u i j| ≤ ∑ d, |w i d| / h d.1 := by
  classical
  have each (j : ι) : |grid.u i j| ≤ ∑ d, if behind i d = .site j then |w i d| / h d.1 else 0 := by
    rw [laid.u_eq]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun d _ => ?_)
    split_ifs
    · rw [abs_div, abs_of_pos (laid.h_pos _)]
    · simp
  refine (Finset.sum_le_sum fun j _ => each j).trans ?_
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun d _ => ?_
  have nonneg : 0 ≤ |w i d| / h d.1 := div_nonneg (abs_nonneg _) (laid.h_pos _).le
  rcases there : behind i d with j | _ | _
  · simp
  all_goals simpa using nonneg

end TransportGrid

/-! ### The two schemes -/

/-- **What a face between two sites carries.** -/
inductive FaceRule where
  /-- the concentration upwind of it -/
  | upwind
  /-- what the limiter of van Leer makes of it -/
  | vanLeer

section Rule

variable {ι σ : Type*}

open Classical in
/-- **The site that is two upwind of the face** from `i` to `j`: the one behind `i`, on the side
across from `j`. It is `i` itself where a wall or a port is there. -/
noncomputable def twoUpwind (behind : ι → Direction → Behind ι σ) (i j : ι) : ι :=
  if some : ∃ m d, behind i d = .site j ∧ behind i (d.1, !d.2) = .site m then some.choose else i

/-- **The values at the faces** by a rule, where the sites have the concentrations `c`. -/
noncomputable def FaceRule.values (rule : FaceRule) (behind : ι → Direction → Behind ι σ)
    (c : ι → ℝ) (i j : ι) : ℝ :=
  match rule with
  | .upwind => c i
  | .vanLeer => vanLeerFaceValue (c i) (c j) (c (twoUpwind behind i j))

variable {rule : FaceRule} {behind : ι → Direction → Behind ι σ} {c : ι → ℝ} {i j : ι}

/-- A face carries nothing beyond the concentrations on its two sides. -/
theorem FaceRule.values_mem_uIcc : rule.values behind c i j ∈ Set.uIcc (c i) (c j) := by
  cases rule with
  | upwind => exact Set.left_mem_uIcc
  | vanLeer => exact vanLeerFaceValue_mem_uIcc

/-- Where no site has more than the one upwind of a face, both rules agree. -/
theorem FaceRule.values_of_greatest (top : ∀ m, c m ≤ c i) : rule.values behind c i j = c i := by
  cases rule with
  | upwind => rfl
  | vanLeer => exact vanLeerFaceValue_of_greatest (top _) (top _)

/-- **Sweeps solve a step by either rule**, if little passes the sides of each site in it. -/
theorem IsLaid.exists_isSwept [Fintype ι] {grid : TransportGrid ι}
    {behind : ι → Direction → Behind ι σ} {D w : ι → Direction → ℝ} {h : Fin 3 → ℝ} {lam : ι → ℝ}
    (laid : IsLaid grid behind D h w lam) (rule : FaceRule) {Δt : ℝ} (Δt_nonneg : 0 ≤ Δt)
    (slow : ∀ i, Δt * ∑ d, |w i d| / h d.1 ≤ 1 / 10) (rhs c : ι → ℝ) {τ : ℝ} (τ_pos : 0 < τ) :
    ∃ c', grid.IsSwept Δt rhs c c' ∧
      ∀ i, |c' i - Δt * grid.limitedRate (rule.values behind c') c' 0 i - rhs i| ≤ τ := by
  cases rule with
  | upwind => exact grid.exists_isSwept Δt_nonneg rhs c τ_pos
  | vanLeer =>
    exact TransportGrid.exists_isSwept_vanLeer Δt_nonneg (twoUpwind behind) (fun i =>
      (mul_le_mul_of_nonneg_left (TransportGrid.sum_abs_u_le laid i) Δt_nonneg).trans (slow i))
        rhs c τ_pos

end Rule

end MicroSimulator
