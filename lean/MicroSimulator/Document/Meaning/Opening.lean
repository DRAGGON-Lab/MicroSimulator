module

public import MicroSimulator.Document.Check.Supply /- openArea -/
public import MicroSimulator.Document.Meaning.Gap /- mem_gap -/

/-!
# How much a port opens

A port is a rectangle in a side of the lattice, and walls may leave a part of it. What they leave
lies between the floor and the ceiling of the gap, so its area is at most the span of the port times
the depth there, `Shape.portArea_le`.
-/

@[expose] public section

open MeasureTheory Set

namespace MicroSimulator.Document

namespace Wall

variable {device : Device ℕ}

/-- **A wall adds no area** to the boundary of a device. -/
theorem area_cut_le (wall : Wall) {s : Set ℝ³} (s_subset : s ⊆ frontier device.Ω) :
    (wall.cut device).area s ≤ device.area s := by
  cases wall with
  | plane | sphere => exact le_rfl
  | box | cylinder =>
    simp only [cut]
    split_ifs <;> exact device.area_cut_le _ s_subset

/-- Nor do several. -/
theorem area_cutAll_le (walls : List Wall) (n : ℕ) :
    (cutAll device walls).area ((cutAll device walls).port n) ≤
      device.area ((cutAll device walls).port n) := by
  suffices ∀ s ⊆ (cutAll device walls).port n, (cutAll device walls).area s ≤ device.area s from
    this _ subset_rfl
  induction walls with
  | nil => exact fun _ _ => le_rfl
  | cons wall walls less =>
    intro s s_subset
    have within := s_subset.trans (wall.port_cut_subset n)
    exact (wall.area_cut_le (within.trans (Device.port_subset _ n))).trans (less s within)

end Wall

namespace Lattice

variable {names : Vocabulary} (lattice : Lattice) (walls : List Wall)

/-- What a port opens of the gap is no more than its span times the depth. -/
theorem portArea_le {device : Device ℕ} (whole : device.Ω = boxRegion lattice.low lattice.high)
    (area_eq : device.area = boxArea lattice.low lattice.high) {port : Port names} {n : ℕ}
    (opens : device.port n = lattice.rectangle port) (stands : port.side.axis ≠ 2) :
    (Wall.cutAll device walls).portArea n ≤
      ((max 0 ((lattice.opening port port.along).2 - (lattice.opening port port.along).1) *
        max 0 ((lattice.gap walls).2 - (lattice.gap walls).1) : ℚ) : ℝ) := by
  set span := lattice.opening port port.along
  set gap := lattice.gap walls
  set c : ℝ := if port.side.upper then lattice.high port.side.axis else lattice.low port.side.axis
  have between {x : ℝ³} (x_mem : x ∈ (Wall.cutAll device walls).port n) :
      (gap.1 : ℝ) ≤ x 2 ∧ x 2 ≤ gap.2 := by
    have coordinate : Continuous fun x : ℝ³ => x 2 := PiLp.continuous_apply 2 _ 2
    refine closure_minimal (fun y y_mem => ?_) ((isClosed_le continuous_const coordinate).inter
      (isClosed_le coordinate continuous_const))
      (frontier_subset_closure (Device.port_subset _ n x_mem))
    obtain ⟨low, high⟩ := mem_gap whole.subset y_mem
    exact ⟨low.le, high.le⟩
  have axes : ∀ j : Fin 2, port.side.axis.succAbove j = ![port.along, 2] j := by
    unfold Port.along
    generalize port.side.axis = axis at stands
    fin_cases axis
    · decide
    · decide
    · exact absurd rfl stands
  have within : (Wall.cutAll device walls).port n ⊆ {x | x port.side.axis = c ∧ ∀ j : Fin 2,
      ![(span.1 : ℝ), gap.1] j ≤ x (port.side.axis.succAbove j) ∧
        x (port.side.axis.succAbove j) ≤ ![(span.2 : ℝ), gap.2] j} := by
    intro x x_mem
    have open_x : x ∈ lattice.rectangle port := opens ▸ Wall.port_cutAll_subset walls n x_mem
    refine ⟨?_, fun j => ?_⟩
    · have on := open_x.2 port.side.axis
      simp only [opening, ite_true] at on
      simp only [c]
      split_ifs at on ⊢
      exacts [le_antisymm on.2 on.1, le_antisymm on.2 on.1]
    · rw [axes j]
      fin_cases j
      exacts [open_x.2 port.along, between x_mem]
  have less : (Wall.cutAll device walls).area ((Wall.cutAll device walls).port n) ≤
      ENNReal.ofReal (span.2 - span.1) * ENNReal.ofReal (gap.2 - gap.1) := by
    refine (Wall.area_cutAll_le walls n).trans ((measure_mono within).trans ?_)
    rw [area_eq]
    refine (boxArea_rectangle_le lattice.low_lt_high (by
      simp only [c]
      split_ifs
      exacts [.inr rfl, .inl rfl]) _ _).trans_eq ?_
    simp [Fin.prod_univ_two]
  refine (ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
    less).trans_eq ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal', ENNReal.toReal_ofReal']
  push_cast
  rw [max_comm 0, max_comm 0]

end Lattice

/-- **A port opens no more** than its span times the depth of the gap. -/
theorem Shape.portArea_le {names : Vocabulary} (shape : Shape names) {n : ℕ} {port : Port names}
    (port_eq : shape.openings[n]? = some port) (stands : port.side.axis ≠ 2) :
    shape.region.device.portArea n ≤ shape.openArea port := by
  match shape with
  | .chamber walls (some lattice) blocks ports =>
    refine lattice.portArea_le _ rfl rfl ?_ stands
    change ports[n]?.elim ∅ lattice.rectangle = _
    rw [show ports[n]? = some port from port_eq]
    rfl
  | .chamber _ none _ _ | .substrate | .layout .. | .dish .. => simp [openings] at port_eq

end MicroSimulator.Document
