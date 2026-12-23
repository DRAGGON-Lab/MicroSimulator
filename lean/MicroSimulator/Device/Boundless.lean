module

public import MicroSimulator.Device.Box /- facePoint, boxRegion, Device.box -/

/-!
# Boundless devices

Two devices have no sides. *Space* is fluid everywhere. A *floor* bounds the fluid from below at
`z = 0`. Neither has ports.

The nearest point of a device is where a cell that has left it is taken to feel its surroundings.
For space that is the place itself, for a floor the place raised to it, and for a box each
coordinate held between the two faces of its axis.
-/

@[expose] public section

open MeasureTheory Set

namespace MicroSimulator

/-- **Boundless space**, all of it fluid. -/
def Device.space : Device Empty where
  Ω := univ
  port := nofun
  n _ := 0
  area := 0
  open_Ω := isOpen_univ
  port_subset := nofun

/-- **Fluid over a floor** at `z = 0`, with no sides and no ceiling. -/
noncomputable def Device.overFloor : Device Empty where
  Ω := {x | 0 < x 2}
  port := nofun
  n _ := -EuclideanSpace.single 2 1
  area := Measure.map (facePoint 2 0) volume
  open_Ω := isOpen_lt continuous_const (by fun_prop)
  port_subset := nofun

/-- **The nearest point over a floor.** -/
noncomputable def nearestOverFloor (x : ℝ³) : ℝ³ :=
  WithLp.toLp 2 ![x 0, x 1, max 0 (x 2)]

/-- The nearest point over a floor is over it or on it. -/
theorem nearestOverFloor_mem (x : ℝ³) : nearestOverFloor x ∈ closure Device.overFloor.Ω := by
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

/-- The nearest point over a floor varies continuously. -/
theorem continuous_nearestOverFloor : Continuous nearestOverFloor := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  fin_cases i
  · exact PiLp.continuous_apply 2 _ 0
  · exact PiLp.continuous_apply 2 _ 1
  · exact continuous_const.max (PiLp.continuous_apply 2 _ 2)

/-- **The nearest point of a box** with corners `a` and `b`. -/
noncomputable def nearestInBox (a b : Fin 3 → ℝ) (x : ℝ³) : ℝ³ :=
  WithLp.toLp 2 fun i => max (a i) (min (x i) (b i))

/-- The nearest point of a box varies continuously. -/
theorem continuous_nearestInBox (a b : Fin 3 → ℝ) : Continuous (nearestInBox a b) :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i =>
    continuous_const.max ((PiLp.continuous_apply 2 _ i).min continuous_const))

/-- The nearest point of a box is in it or on its boundary. -/
theorem nearestInBox_mem {a b : Fin 3 → ℝ} (ordered : ∀ i, a i < b i) (x : ℝ³) :
    nearestInBox a b x ∈ closure (boxRegion a b) := by
  rw [closure_boxRegion ordered]
  exact ⟨fun i => le_max_left _ _, fun i => max_le (ordered i).le (min_le_right _ _)⟩

end MicroSimulator
