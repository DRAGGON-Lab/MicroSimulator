module

public import MicroSimulator.Device.Box /- facePoint, boxRegion, Device.box -/

/-!
# Boundless devices

Two devices have no sides. *Space* is fluid everywhere. A *floor* bounds the fluid from below at
`z = 0`. No port of either opens.

The nearest point of a device is where a cell that has left it is taken to feel its surroundings.
For space that is the place itself, for a floor the place raised to it, and for a box each
coordinate held between the two faces of its axis.
-/

@[expose] public section

open MeasureTheory Set

namespace MicroSimulator

/-- **Boundless space**, all of it fluid. -/
def Device.space {σ : Type*} : Device σ where
  Ω := univ
  port _ := ∅
  n _ := 0
  area := 0
  open_Ω := isOpen_univ
  port_subset _ := empty_subset _

/-- **Fluid over a floor** at `z = 0`, with no sides and no ceiling. -/
noncomputable def Device.overFloor {σ : Type*} : Device σ where
  Ω := {x | 0 < x 2}
  port _ := ∅
  n _ := -EuclideanSpace.single 2 1
  area := Measure.map (facePoint 2 0) volume
  open_Ω := isOpen_lt continuous_const (by fun_prop)
  port_subset _ := empty_subset _

/-- **The nearest point over a floor.** -/
noncomputable def nearestOverFloor (x : ℝ³) : ℝ³ :=
  WithLp.toLp 2 ![x 0, x 1, max 0 (x 2)]

/-- The nearest point over a floor is over it or on it. -/
theorem nearestOverFloor_mem {σ : Type*} (x : ℝ³) :
    nearestOverFloor x ∈ closure (Device.overFloor (σ := σ)).Ω := by
  refine Metric.mem_closure_iff.mpr fun ε ε_pos => ?_
  refine ⟨nearestOverFloor x + EuclideanSpace.single 2 (ε / 2), ?_, ?_⟩
  · change 0 < (nearestOverFloor x + EuclideanSpace.single 2 (ε / 2) : ℝ³) 2
    have raised : (0 : ℝ) ≤ max 0 (x 2) := le_max_left _ _
    have height : (nearestOverFloor x + EuclideanSpace.single 2 (ε / 2) : ℝ³) 2 =
        max 0 (x 2) + ε / 2 := by simp [nearestOverFloor]
    rw [height]
    linarith
  · have apart : ‖(EuclideanSpace.single 2 (ε / 2) : ℝ³)‖ = ε / 2 := by
      simp [abs_of_pos ε_pos]
    rw [dist_eq_norm, sub_add_cancel_left, norm_neg, apart]
    linarith

/-- Coordinates that move no farther than those of a point make a point that does not either. -/
theorem dist_le_of_abs_le {x y v w : ℝ³} (le : ∀ i, |v i - w i| ≤ |x i - y i|) :
    dist v w ≤ dist x y := by
  rw [dist_eq_norm, dist_eq_norm, EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ => ?_)
  exact pow_le_pow_left₀ (norm_nonneg _) (le i) 2

/-- **The nearest point over a floor** moves no farther than its point. -/
theorem lipschitzWith_nearestOverFloor : LipschitzWith 1 nearestOverFloor := by
  refine .of_dist_le_mul fun x y => ?_
  rw [NNReal.coe_one, one_mul]
  refine dist_le_of_abs_le fun i => ?_
  fin_cases i
  · exact le_rfl
  · exact le_rfl
  · refine (abs_max_sub_max_le_max 0 (x 2) 0 (y 2)).trans_eq ?_
    rw [sub_self, abs_zero, max_eq_right (abs_nonneg _)]
    rfl

/-- **The nearest point of a box** with corners `a` and `b`. -/
noncomputable def nearestInBox (a b : Fin 3 → ℝ) (x : ℝ³) : ℝ³ :=
  WithLp.toLp 2 fun i => max (a i) (min (x i) (b i))

/-- A cell in a box is at its nearest point. -/
theorem nearestInBox_eq {a b : Fin 3 → ℝ} {x : ℝ³}
    (inside : x ∈ boxRegion a b) : nearestInBox a b x = x := by
  ext i
  change max (a i) (min (x i) (b i)) = x i
  rw [min_eq_left (inside i).2.le, max_eq_right (inside i).1.le]

/-- **The nearest point of a box** moves no farther than its point. -/
theorem lipschitzWith_nearestInBox (a b : Fin 3 → ℝ) : LipschitzWith 1 (nearestInBox a b) := by
  refine .of_dist_le_mul fun x y => ?_
  rw [NNReal.coe_one, one_mul]
  refine dist_le_of_abs_le fun i => ?_
  refine (abs_max_sub_max_le_max (a i) _ (a i) _).trans ?_
  rw [sub_self, abs_zero, max_eq_right (abs_nonneg _)]
  refine (abs_min_sub_min_le_max _ (b i) _ (b i)).trans_eq ?_
  rw [sub_self, abs_zero, max_eq_left (abs_nonneg _)]

/-- The nearest point of a box is in it or on its boundary. -/
theorem nearestInBox_mem {a b : Fin 3 → ℝ} (ordered : ∀ i, a i < b i) (x : ℝ³) :
    nearestInBox a b x ∈ closure (boxRegion a b) := by
  rw [closure_boxRegion ordered]
  exact ⟨fun i => le_max_left _ _, fun i => max_le (ordered i).le (min_le_right _ _)⟩

end MicroSimulator
