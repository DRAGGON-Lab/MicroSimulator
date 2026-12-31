module

public import MicroSimulator.Transport.Scheme.Exchanged /- sidesOnto, takenFrom -/
public import MicroSimulator.Transport.Scheme.Limited /- limitedRate -/

/-!
# The greatest concentration

Neither the upwind scheme nor the limited one makes a concentration greater than what is already
there, at the ports, or released. At the site with the greatest concentration nothing diffuses in,
each face lets in no more than what is at the site, and out of it goes what the site itself has.
This last part is where the limited scheme might fail, since its face value may lie anywhere between
two sites. But its limiter compares the slope ahead of a site with the slope behind it, and at a
greatest site the two have opposite signs, so the face carries the upwind value there.

What remains is the fluid itself. If more of it enters a site than leaves, the concentration there
can rise, at the rate at which it gathers. So a step multiplies the greatest concentration by a
number near one at most, `IsLaid.limited_le`. A reservoir takes means of its own level and those of
the sites at its ports, and gains only by what flows in beyond that, `tank_le`.
-/

@[expose] public section

open MicroSimulator.Lattice (Direction)

namespace MicroSimulator

variable {ι σ : Type*} [Fintype ι] {grid : TransportGrid ι}
  {behind : ι → Direction → Behind ι σ} {D : ι → Direction → ℝ} {h : Fin 3 → ℝ}
  {w : ι → Direction → ℝ} {lam : ι → ℝ}

/-- **At a greatest site the scheme does no more than to gather the fluid** with what is dissolved
in it, whatever its face values, as long as they lie between the concentrations of the two sites and
the greatest site gives its own. The levels at the ports are no greater. -/
theorem IsLaid.limitedRate_le (laid : IsLaid grid behind D h w lam) (lam_nonneg : ∀ i, 0 ≤ lam i)
    (gathers : ∀ i, -1 ≤ ∑ d, w i d / h d.1) {c : ι → ℝ} {φ : ι → ι → ℝ}
    (between : ∀ i j, φ i j ∈ Set.uIcc (c i) (c j)) {i : ι} (most : ∀ j, c j ≤ c i)
    (peak : ∀ j, φ i j = c i) (c_nonneg : 0 ≤ c i) {level : σ → ℝ} (level_le : ∀ p, level p ≤ c i) :
    grid.limitedRate φ c 0 i + ∑ d, sideFeed (D i) h (w i) level (behind i) d ≤ c i := by
  -- nor would it do more if the same stood everywhere
  have uniform := laid.rate_eq (fun _ => c i) 0 (fun _ => c i) i
  have side (d : Direction) : sideRate (D i d) (h d.1) (w i d) (c i)
      ((behind i d).value (fun _ => c i) (fun _ => c i) (c i)) = -(c i * (w i d / h d.1)) := by
    have same : (behind i d).value (fun _ => c i) (fun _ => c i) (c i) = c i := by
      cases behind i d <;> rfl
    have parts : max (w i d) 0 - max (-w i d) 0 = w i d := max_zero_sub_max_neg_zero_eq_self _
    rw [same, sideRate, sub_self, mul_zero, zero_div, zero_sub, ← sub_mul, parts]
    ring
  simp only [side, Finset.sum_neg_distrib, ← Finset.mul_sum, Pi.zero_apply, zero_add,
    add_zero] at uniform
  have fed : ∑ d, sideFeed (D i) h (w i) level (behind i) d ≤
      ∑ d, sideFeed (D i) h (w i) (fun _ => c i) (behind i) d := by
    refine Finset.sum_le_sum fun d _ => ?_
    unfold sideFeed
    split
    · exact mul_le_mul_of_nonneg_left (level_le _) (add_nonneg
        (div_nonneg (laid.D_nonneg i d) (sq_nonneg _))
        (div_nonneg (le_max_right _ _) (laid.h_pos d.1).le))
    · exact le_rfl
  have pairs : ∑ j, (grid.k i j * (c j - c i) - grid.limitedFlux φ i j) ≤
      ∑ j, (grid.k i j * (c i - c i) - grid.upwindFlux (fun _ => c i) i j) := by
    refine Finset.sum_le_sum fun j _ => ?_
    have into : φ j i ≤ c i := (Set.mem_uIcc.mp (between j i)).elim (·.2) fun mem =>
      mem.2.trans (most j)
    have spread := mul_le_mul_of_nonneg_left (sub_le_sub_right (most j) (c i)) (grid.k_nonneg i j)
    have flow := mul_le_mul_of_nonneg_left into (le_max_right (grid.u j i) 0)
    unfold TransportGrid.limitedFlux TransportGrid.upwindFlux
    rw [peak j]
    linarith
  have whole : grid.rate (fun _ => c i)
      (fun i' => ∑ d, sideFeed (D i') h (w i') (fun _ => c i) (behind i') d) i ≤ c i := by
    rw [uniform]
    have := mul_le_mul_of_nonneg_left (gathers i) c_nonneg
    have := mul_nonneg (lam_nonneg i) c_nonneg
    linarith
  unfold TransportGrid.rate at whole
  unfold TransportGrid.limitedRate
  rw [Pi.zero_apply]
  linarith

/-- **A step raises the greatest concentration by little** besides what is released. Here `X` bounds
the levels at the ports, and `Y` what each site has at first and is given in the step. -/
theorem IsLaid.limited_le (laid : IsLaid grid behind D h w lam) (lam_nonneg : ∀ i, 0 ≤ lam i)
    (gathers : ∀ i, -1 ≤ ∑ d, w i d / h d.1) {c' r : ι → ℝ} {φ : ι → ι → ℝ}
    (between : ∀ i j, φ i j ∈ Set.uIcc (c' i) (c' j))
    (peak : ∀ i, (∀ j, c' j ≤ c' i) → ∀ j, φ i j = c' i) {level : σ → ℝ} {X Y Δt : ℝ}
    (X_nonneg : 0 ≤ X) (level_le : ∀ p, level p ≤ X) (le : X ≤ Y) (r_le : ∀ i, r i ≤ Y)
    (Δt_nonneg : 0 ≤ Δt) (short : Δt ≤ 1 / 2)
    (step : ∀ i, c' i - Δt * grid.limitedRate φ c' 0 i =
      r i + Δt * ∑ d, sideFeed (D i) h (w i) level (behind i) d) (i : ι) :
    c' i ≤ (1 + 2 * Δt) * Y := by
  have : Nonempty ι := ⟨i⟩
  have Y_nonneg := X_nonneg.trans le
  have grows : Y ≤ (1 + 2 * Δt) * Y := le_mul_of_one_le_left Y_nonneg (by linarith)
  obtain ⟨i, most⟩ := Finite.exists_max c'
  refine (most _).trans ?_
  rcases le_or_gt (c' i) X with low | high
  · exact (low.trans le).trans grows
  have rate := laid.limitedRate_le lam_nonneg gathers between most (peak i most)
    (X_nonneg.trans high.le) fun p => (level_le p).trans high.le
  have kept : (1 - Δt) * c' i ≤ Y := by
    linarith [step i, r_le i, mul_le_mul_of_nonneg_left rate Δt_nonneg]
  have one : 1 ≤ (1 + 2 * Δt) * (1 - Δt) := by nlinarith
  calc c' i ≤ (1 + 2 * Δt) * (1 - Δt) * c' i :=
        le_mul_of_one_le_left (X_nonneg.trans high.le) one
    _ = (1 + 2 * Δt) * ((1 - Δt) * c' i) := by ring
    _ ≤ (1 + 2 * Δt) * Y := mul_le_mul_of_nonneg_left kept (by linarith)

/-- **What a reservoir gives and takes in a step** leaves it no higher than the greatest level `Y`,
its own or at its ports, but for the fluid that enters it. -/
theorem tank_le {onto : σ → Option ℕ} {size : ℕ → ℝ} {V Δt Y : ℝ} {c : ι → ℝ} {b : ℕ → ℝ} {j : ℕ}
    (size_pos : 0 < size j) (V_nonneg : 0 ≤ V) (Δt_nonneg : 0 ≤ Δt) (h_pos : ∀ a, 0 < h a)
    (D_nonneg : ∀ i d, 0 ≤ D i d) (c_le : ∀ i, c i ≤ Y) (b_le : b j ≤ Y)
    (takes : Δt * (V * ∑ t ∈ sidesOnto onto behind j,
      (D t.1 t.2 / h t.2.1 ^ 2 + max (-w t.1 t.2) 0 / h t.2.1)) ≤ size j) :
    b j - Δt * takenFrom onto behind size V D h w c b j ≤
      Y * (1 + Δt * (V * (∑ t ∈ sidesOnto onto behind j, w t.1 t.2 / h t.2.1) / size j)) := by
  let gives (t : ι × Direction) : ℝ := D t.1 t.2 / h t.2.1 ^ 2 + max (-w t.1 t.2) 0 / h t.2.1
  let gains (t : ι × Direction) : ℝ := D t.1 t.2 / h t.2.1 ^ 2 + max (w t.1 t.2) 0 / h t.2.1
  have gains_nonneg (t) : 0 ≤ gains t := add_nonneg (div_nonneg (D_nonneg _ _) (sq_nonneg _))
    (div_nonneg (le_max_right _ _) (h_pos _).le)
  have net (t) : gains t = gives t + w t.1 t.2 / h t.2.1 := by
    have parts : max (w t.1 t.2) 0 - max (-w t.1 t.2) 0 = w t.1 t.2 :=
      max_zero_sub_max_neg_zero_eq_self _
    simp only [gains, gives]
    nth_rw 3 [← parts]
    ring
  have enters : b j * ∑ t ∈ sidesOnto onto behind j, gives t -
      Y * ∑ t ∈ sidesOnto onto behind j, gains t ≤ ∑ t ∈ sidesOnto onto behind j,
        sideRate (D t.1 t.2) (h t.2.1) (w t.1 t.2) (c t.1) (b j) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun t _ => ?_
    have := mul_le_mul_of_nonneg_right (c_le t.1) (gains_nonneg t)
    have split : sideRate (D t.1 t.2) (h t.2.1) (w t.1 t.2) (c t.1) (b j) =
        b j * gives t - c t.1 * gains t := by
      simp only [sideRate, gives, gains]
      ring
    linarith
  have total : ∑ t ∈ sidesOnto onto behind j, gains t = ∑ t ∈ sidesOnto onto behind j, gives t +
      ∑ t ∈ sidesOnto onto behind j, w t.1 t.2 / h t.2.1 := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun t _ => net t
  rw [total] at enters
  set A := ∑ t ∈ sidesOnto onto behind j, gives t
  set W := ∑ t ∈ sidesOnto onto behind j, w t.1 t.2 / h t.2.1
  have share : Δt * V * A / size j ≤ 1 := by
    rw [div_le_one size_pos]
    linarith
  have own := mul_le_mul_of_nonneg_left b_le (sub_nonneg.mpr share)
  have scaled := mul_le_mul_of_nonneg_left enters
    (div_nonneg (mul_nonneg Δt_nonneg V_nonneg) size_pos.le)
  unfold takenFrom
  calc _ = b j - Δt * V / size j * ∑ t ∈ sidesOnto onto behind j,
        sideRate (D t.1 t.2) (h t.2.1) (w t.1 t.2) (c t.1) (b j) := by ring
    _ ≤ b j - Δt * V / size j * (b j * A - Y * (A + W)) := sub_le_sub_left scaled _
    _ = (1 - Δt * V * A / size j) * b j + Y * (Δt * V * A / size j + Δt * (V * W / size j)) := by
      ring
    _ ≤ (1 - Δt * V * A / size j) * Y + Y * (Δt * V * A / size j + Δt * (V * W / size j)) := by
      linarith
    _ = _ := by ring

end MicroSimulator
