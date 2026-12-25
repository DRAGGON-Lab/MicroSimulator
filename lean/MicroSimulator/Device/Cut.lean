module

public import MicroSimulator.Device.Basic /- Device -/

/-!
# Walls inside a device

A chamber may have walls that stand in its fluid, a pillar or a block, and it may have a wall of
its own shape within the box that is drawn around it. Both leave a part of the box that holds no
fluid, where no signal goes. They are made from one device by cutting it with another, whose region
is the shape of the wall: `Device.carve` keeps what lies outside of the shape, and `Device.within`
what lies inside.

The boundary of what is left has two parts. On the surface of the first device the normal and the
area are those of the first, and on the surface of the shape those of the shape, with the normal
turned around where the fluid is outside. A port that a wall stands in front of is open only where
there is fluid behind it.

A signal does not cross the new walls. No equation says so, since that is what a law tested against
all smooth fields says of a boundary that it does not mention.
-/

@[expose] public section

open MeasureTheory Set

namespace MicroSimulator.Device

variable {σ τ : Type*} (device : Device σ) (shape : Device τ)

open Classical in
/-- **The part `Ω` of a device**, whose boundary is that of the device and, elsewhere, that of a
shape, with the normal of the shape times `sign`. -/
noncomputable def cut (Ω : Set ℝ³) (open_Ω : IsOpen Ω) (sign : ℝ) : Device σ where
  Ω := Ω
  port i := device.port i ∩ frontier Ω
  n x := if x ∈ frontier device.Ω then device.n x else sign • shape.n x
  area := device.area.restrict (frontier Ω) +
    shape.area.restrict (frontier Ω \ frontier device.Ω)
  open_Ω := open_Ω
  port_subset _ := inter_subset_right

/-- **A device with a solid body in it**, of the form of `shape`. -/
noncomputable def carve : Device σ :=
  device.cut shape (device.Ω \ closure shape.Ω) (device.open_Ω.sdiff isClosed_closure) (-1)

/-- **The part of a device inside a wall** of the form of `shape`. -/
noncomputable def within : Device σ :=
  device.cut shape (device.Ω ∩ shape.Ω) (device.open_Ω.inter shape.open_Ω) 1

/-- A solid body leaves a part of a device. -/
theorem carve_subset : (device.carve shape).Ω ⊆ device.Ω := sdiff_subset

/-- A wall leaves a part of a device. -/
theorem within_subset : (device.within shape).Ω ⊆ device.Ω := inter_subset_left

/-- **A cut adds no area** to the boundary of a device. -/
theorem area_cut_le {Ω : Set ℝ³} {open_Ω : IsOpen Ω} {sign : ℝ} {s : Set ℝ³}
    (s_subset : s ⊆ frontier device.Ω) :
    (device.cut shape Ω open_Ω sign).area s ≤ device.area s := by
  have none : (shape.area.restrict (frontier Ω \ frontier device.Ω)) s = 0 := by
    have measurable (s : Set ℝ³) : MeasurableSet (frontier s) := isClosed_frontier.measurableSet
    rw [Measure.restrict_apply' ((measurable _).diff (measurable _)),
      (disjoint_sdiff_right.mono_left s_subset).inter_eq, measure_empty]
  change (device.area.restrict (frontier Ω) + _) s ≤ _
  rw [Measure.add_apply, none, add_zero]
  exact Measure.restrict_apply_le _ _

/-- Of a port of a device, a cut leaves a part. -/
theorem port_cut_subset {Ω : Set ℝ³} {open_Ω : IsOpen Ω} {sign : ℝ} (i : σ) :
    (device.cut shape Ω open_Ω sign).port i ⊆ device.port i := inter_subset_left

end MicroSimulator.Device
