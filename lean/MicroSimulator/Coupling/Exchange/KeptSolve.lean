module

public import MicroSimulator.Coupling.Exchange.EitherFlow /- onFaces, dragBy, lasting -/

/-!
# Solves with the drag of other cells

A run may keep the drag and the push of its cells for a few steps, while the pressures at the ports
go on. After an event its solve may even have those of cells that are no longer there. Its
velocities are then not near the flow among the cells of the model, but they have a bound that does
not depend on the grid.

The reason is that a drag only takes from an error. Write the solve as one with the drag of the
cells, which another force drives besides. This force holds the difference of the two drags on the
velocities, and of the two pushes. Its work on the error is at most what the drag of the cells takes
of it, and a multiple of the size of the error, `work_of_other_drag_le`. So the third part of
`Grip.exists_lagged_error_le` bounds the error.
-/

@[expose] public section

open MeasureTheory Set Matrix

namespace MicroSimulator.FluidGrid

variable {σ : Type*} {device : Device σ} {axis : σ → Fin 3} {g : FluidGrid ℝ} {o : ℝ³}
  {P : σ → ℝ} {held : g.shape.Face → ℝ} {J : Type*} [Fintype J]

/-- The drag at the sites has a bound that does not depend on the grid. -/
theorem siteDrag_le {p : J → g.FluidSite → ℝ} {ζ : J → ℝ} {V μ B Y : ℝ}
    (V_pos : 0 < V) (μ_pos : 0 < μ) (B_nonneg : 0 ≤ B) (p_le : ∀ c t, p c t ≤ V * B)
    (ζ_nonneg : ∀ c, 0 ≤ ζ c) (ζ_le : ∀ c, ζ c ≤ Y) (t : g.shape.Sites) :
    g.siteDrag p ζ (V * μ) t ≤ Fintype.card J * (Y * B / μ) := by
  have VB : 0 ≤ V * B := by positivity
  have site (c : J) : g.onSites (p c) t ≤ V * B := by
    unfold onSites
    split_ifs
    exacts [p_le c _, VB]
  refine (Finset.sum_le_card_nsmul _ _ (Y * B / μ) fun c _ => ?_).trans_eq (by
    rw [Finset.card_univ, nsmul_eq_mul])
  have Y_nonneg := (ζ_nonneg c).trans (ζ_le c)
  rw [div_le_iff₀ (by positivity)]
  refine (mul_le_mul_of_nonneg_left (site c) (ζ_nonneg c)).trans
    ((mul_le_mul_of_nonneg_right (ζ_le c) VB).trans_eq ?_)
  field_simp

/-- What the cells push by is at most the velocity they are fed times their drag. -/
theorem abs_sitePush_le {p : J → g.FluidSite → ℝ} {ζ : J → ℝ} {m : ℝ}
    (m_pos : 0 < m) (nonneg : ∀ c t, 0 ≤ p c t) (ζ_nonneg : ∀ c, 0 ≤ ζ c) {v : J → ℝ³} {B : ℝ}
    (v_le : ∀ c, ‖v c‖ ≤ B) (a : Fin 3) (t : g.shape.Sites) :
    |g.sitePush p ζ m v a t| ≤ B * g.siteDrag p ζ m t := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  unfold siteDrag
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun c _ => ?_
  have weight : 0 ≤ ζ c * g.onSites (p c) t / m :=
    div_nonneg (mul_nonneg (ζ_nonneg c) (onSites_nonneg (nonneg c) t)) m_pos.le
  have split : ζ c * v c a * g.onSites (p c) t / m =
      v c a * (ζ c * g.onSites (p c) t / m) := by ring
  rw [split, abs_mul, abs_of_nonneg weight]
  exact mul_le_mul_of_nonneg_right ((PiLp.norm_apply_le (v c) a).trans (v_le c)) weight

/-- **The means of a test velocity over the faces** are bounded by it in the mean square, on a grid
over which it changes by at most one. -/
theorem IsLaidOver.sum_sq_faceMean_le (laid : g.IsLaidOver o device axis P held)
    (h_pos : ∀ a, 0 < g.h a) (bounded : Bornology.IsBounded device.Ω) {φ : ℝ³ → ℝ³}
    (test : device.IsTestVelocity φ) (still : g.IsStillBeside device φ)
    (steady : ∀ x y, dist x y ≤ ∑ a, g.h a → ‖φ x - φ y‖ ≤ 1) :
    (∏ a, g.h a) * ∑ x, g.faceMean o (fun a x => φ x a) x ^ 2 ≤
      12 * (‖test.toMotion.fst‖ ^ 2 + volume.real device.Ω) := by
  have squares := laid.toFills.sum_sq_le_size h_pos (fun a => one_pos.trans (laid.deep a))
    (E := g.faceMean o fun a x => φ x a) fun x closed => by simp [faceMean, closed]
  have size := laid.toFills.size_faceMean_sq_le h_pos bounded test steady still
  rw [Device.norm_sq_eq_setIntegral test.coeFn_fst]
  linarith

/-- **A solve with the drag of other cells** is one with that of these cells, `drag`, which a force
drives besides. The work of this force on an error `E` against the velocities `v` is at most what
the drag of these cells takes of it, and a multiple of its size. Both drags are at most `Y`, and so
are the pushes. -/
theorem work_of_other_drag_le (laid : g.IsLaidOver o device axis P held) (h_pos : ∀ a, 0 < g.h a)
    (bounded : Bornology.IsBounded device.Ω) {drag drag' push push' v E : g.shape.Face → ℝ}
    {Y B : ℝ} (Y_nonneg : 0 ≤ Y) (B_nonneg : 0 ≤ B) (drag_mem : ∀ x, drag x ∈ Icc 0 Y)
    (drag'_mem : ∀ x, drag' x ∈ Icc 0 Y)
    (push_mem : ∀ x, push x ∈ Icc (-Y) Y) (push'_mem : ∀ x, push' x ∈ Icc (-Y) Y)
    (idle : ∀ x, g.carries x = false → E x = 0) (v_le : (∏ a, g.h a) * ∑ x, v x ^ 2 ≤ B ^ 2) :
    (∏ a, g.h a) * ∑ x, E x * ((drag x - drag' x) * (E x + v x) + (push' x - push x)) ≤
      g.dragEnergy drag E + Y * (B + 4 * √(3 * volume.real device.Ω)) *
        √((∏ a, g.h a) * ∑ x, E x ^ 2) := by
  have V_nonneg : 0 ≤ ∏ a, g.h a := Finset.prod_nonneg fun a _ => (h_pos a).le
  have each (x : g.shape.Face) :
      E x * ((drag x - drag' x) * (E x + v x) + (push' x - push x)) ≤
        drag x * E x ^ 2 + (Y * (|v x| * |E x|) + 2 * Y * |E x|) := by
    have one : E x * ((drag x - drag' x) * v x) ≤ Y * (|v x| * |E x|) := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul, abs_mul]
      have : |drag x - drag' x| ≤ Y := abs_le.mpr
        ⟨by linarith [(drag_mem x).1, (drag'_mem x).2], by linarith [(drag_mem x).2,
          (drag'_mem x).1]⟩
      have := mul_le_mul_of_nonneg_right this (by positivity : 0 ≤ |v x| * |E x|)
      linarith
    have two : E x * (push' x - push x) ≤ 2 * Y * |E x| := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul]
      have : |push' x - push x| ≤ 2 * Y := abs_le.mpr
        ⟨by linarith [(push_mem x).2, (push'_mem x).1], by linarith [(push_mem x).1,
          (push'_mem x).2]⟩
      have := mul_le_mul_of_nonneg_right this (abs_nonneg (E x))
      linarith
    have three := mul_nonneg (drag'_mem x).1 (sq_nonneg (E x))
    linarith
  have half : ∑ x, |E x| ≤ 2 * ∑ x, g.halvesBeside 1 x * |E x| := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    by_cases carries : g.carries x
    · have := mul_le_mul_of_nonneg_right (half_le_halvesBeside
        (fun a => one_pos.trans (laid.deep a)) (laid.clear x carries)) (abs_nonneg (E x))
      linarith
    · simp [idle x (by simpa using carries)]
  have smaller : g.size E ≤ √((∏ a, g.h a) * ∑ x, E x ^ 2) := by
    refine Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => ?_) V_nonneg)
    exact mul_le_of_le_one_left (sq_nonneg _)
      (onFaces_mem (f := 1) (b := 1) le_rfl zero_le_one (fun _ _ => by simp) (.slips 0) x).2
  have wide := laid.toFills.sum_abs_le_size h_pos bounded E
  have cauchy : (∏ a, g.h a) * ∑ x, |v x| * |E x| ≤ B * √((∏ a, g.h a) * ∑ x, E x ^ 2) := by
    have own := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun x => |v x|) fun x => |E x|
    simp only [sq_abs] at own
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    rw [mul_pow, mul_pow, Real.sq_sqrt (mul_nonneg V_nonneg (Finset.sum_nonneg fun x _ =>
      sq_nonneg _))]
    calc _ ≤ (∏ a, g.h a) ^ 2 * ((∑ x, v x ^ 2) * ∑ x, E x ^ 2) :=
          mul_le_mul_of_nonneg_left own (sq_nonneg _)
      _ = ((∏ a, g.h a) * ∑ x, v x ^ 2) * ((∏ a, g.h a) * ∑ x, E x ^ 2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right v_le
        (mul_nonneg V_nonneg (Finset.sum_nonneg fun x _ => sq_nonneg _))
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => each x) V_nonneg).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, mul_add,
    mul_add]
  have one := mul_le_mul_of_nonneg_left cauchy Y_nonneg
  have two := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left half V_nonneg) Y_nonneg
  have three := mul_le_mul_of_nonneg_left (wide.trans
    (mul_le_mul_of_nonneg_left smaller (Real.sqrt_nonneg _))) Y_nonneg
  unfold dragEnergy
  linarith

/-- **What lasts of an error changes little with the drag**, since it also counts the square of the
error. -/
theorem lasting_le_of_drag_le {M κ : ℝ} (M_pos : 0 < M) (κ_nonneg : 0 ≤ κ)
    (h_pos : ∀ a, 0 < g.h a) {drag drag' : g.shape.Face → ℝ} (le : ∀ x, drag' x ≤ drag x + κ)
    (e : g.shape.Face → ℝ) : g.lasting M drag' e ≤ (1 + κ * M) * g.lasting M drag e := by
  have V_nonneg : 0 ≤ ∏ a, g.h a := Finset.prod_nonneg fun a _ => (h_pos a).le
  have squares : (∏ a, g.h a) * ∑ x, e x ^ 2 ≤ M * g.lasting M drag e := by
    have := le_max_right (g.dragEnergy drag e) ((∏ a, g.h a) * (∑ x, e x ^ 2) / M)
    rwa [div_le_iff₀ M_pos, mul_comm _ M] at this
  have Y_nonneg : 0 ≤ (∏ a, g.h a) * ∑ x, e x ^ 2 :=
    mul_nonneg V_nonneg (Finset.sum_nonneg fun x _ => sq_nonneg _)
  have nonneg : 0 ≤ g.lasting M drag e := (div_nonneg Y_nonneg M_pos.le).trans (le_max_right _ _)
  have scaled := mul_le_mul_of_nonneg_left squares κ_nonneg
  refine max_le ?_ ((le_max_right (g.dragEnergy drag e) _).trans
    (le_mul_of_one_le_left nonneg (le_add_of_nonneg_right (by positivity))))
  have own : g.dragEnergy drag' e ≤ g.dragEnergy drag e + κ * ((∏ a, g.h a) * ∑ x, e x ^ 2) := by
    unfold dragEnergy
    rw [mul_left_comm κ, ← mul_add, Finset.mul_sum _ _ κ,
      ← Finset.sum_add_distrib]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => ?_) V_nonneg
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (le x) (sq_nonneg _)
  have := le_max_left (g.dragEnergy drag e) ((∏ a, g.h a) * (∑ x, e x ^ 2) / M)
  change g.dragEnergy drag e ≤ g.lasting M drag e at this
  linarith

end MicroSimulator.FluidGrid
