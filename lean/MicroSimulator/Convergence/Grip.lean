module

public import MicroSimulator.Convergence.Snug /- givesWay_device -/
public import MicroSimulator.Coupling.Exchange.EitherFlow /- Grip -/
public import MicroSimulator.Document.Meaning.Resistance /- Clings, free_resistance -/

/-!
# How a document holds its fluid

A document states whether the fluid clings to the walls of its device or slips along them between a
floor and a ceiling. This is its `Model.grip`. The gap resists the more the shallower it is, by
`12 / H²` over the viscosity for the depth `H` at each place.

A chamber whose walls face one way suits either, `Model.suits_device`. Both facts that this needs,
that smooth velocities come near every motion that clings and near every one that slips, are read
from the bounds of its walls and ports.
-/

@[expose] public section

open MeasureTheory Set

namespace MicroSimulator.Model

variable {model : Model}

variable (model) in
open Classical in
/-- **How the walls of a document hold its fluid.** -/
noncomputable def grip : Grip :=
  if model.Clings then .clings else .slips fun x => 12 / model.environment.device.depthAt x ^ 2

/-- **The motions that the document admits** are among those that its walls do. -/
theorem free_subset_motions {U : model.device.VelocityField} (free : U ∈ model.resistance.free) :
    U ∈ model.grip.motions model.device := by
  by_cases clings : model.Clings
  · rw [grip, ite_eq_left clings]
    exact (free_resistance clings).le free
  · rw [grip, ite_eq_right clings]
    rw [resistance, dite_eq_right clings] at free
    exact Device.Flow.passes ⟨U.fst, free.1⟩

/-- **The chamber of a document suits its flow** if its walls face one way. -/
theorem suits_device (sound : model.opensApart)
    (faces : model.environment.device.facesOneWay) :
    model.grip.Suits model.device model.environment.device.portAxes := by
  by_cases clings : model.Clings
  · rw [grip, ite_eq_left clings]
    exact (givesWay_device sound faces).isSnug
  · rw [grip, ite_eq_right clings]
    obtain ⟨least, most, least_pos, mem⟩ := model.environment.device.depthAt_mem
    have most_pos := least_pos.trans_le ((mem 0).1.trans (mem 0).2)
    refine ⟨(givesWay_device sound faces).isApproached,
      measurable_const.div (model.environment.device.measurable_depthAt.pow_const 2),
      12 / most ^ 2, 12 / least ^ 2, by positivity, fun x _ => ⟨?_, ?_⟩⟩
    · have depth_pos := least_pos.trans_le (mem x).1
      beta_reduce
      gcongr
      exact (mem x).2
    · beta_reduce
      gcongr
      exact (mem x).1

end MicroSimulator.Model
