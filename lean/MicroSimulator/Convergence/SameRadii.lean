module

public import MicroSimulator.Convergence.Answers /- dragAt, giveAt -/
public import MicroSimulator.Convergence.SignalLaws /- spreadsAt -/

/-!
# Cells of the same radii

After an event the cells of a run are not quite those of the model. Their numbers are off, and so is
what stays the same until the next event: the length at which each divides, the place where its
lineage is attached, and the points that its links hold. Their radii are the same, since a daughter
has the radius of its parent and a particle that of its strain. The weights by which such colonies
weigh the space around them, their drags, and how much they slow the signals are then the same
functions of their numbers.
-/

@[expose] public section

namespace MicroSimulator.Model.Alike

open Document

variable {model : Model} {start : model.State} {limits : model.Limits} {reach : ℝ}

/-- **The cells of a colony have the radii** of those that it is alike. -/
def HasRadii (alike : Alike limits reach start) : Prop :=
  ∀ i, (alike.cell i).rest.r = (start.cell i).rest.r

namespace HasRadii

variable {alike : Alike limits reach start} (same : alike.HasRadii) (z : Number start → ℝ)
include same

/-- Contacts see them in the same places. -/
theorem placeOf_eq : placeOf (start := alike.state) z = placeOf z :=
  funext fun i => congrArg (fun r => (centerOf z i, heldInBall 1 (axisOf z i), lengthOf z i, r))
    (same i)

/-- The fluid drags on them alike. -/
theorem dragAt_eq (c : Spot start) : dragAt (start := alike.state) c z = dragAt c z :=
  match c with
  | .inl i => congrArg (fun x : start.alive → RodPlace ℝ³ => if model.answers then meanDragIn
      ((model.environment.viscosity : ℚ) : ℝ) (model.crowding x i) (x i) else 0) (same.placeOf_eq z)
  | .inr _ => rfl

/-- They weigh the fluid at their spots alike. -/
theorem weightAt_eq (c : Spot start) : weightAt (start := alike.state) c z = weightAt c z := by
  match c with
  | .inl i =>
    have reach_eq : model.flowReach (alike.cell i).rest = model.flowReach (start.cell i).rest := by
      unfold flowReach
      rw [same i]
    exact congrArg (fun r => tentUpTo model.device r _ 0) reach_eq
  | .inr side =>
    exact congrArg (fun r => tentUpTo model.device (5 / 2 * r) _
      (EuclideanSpace.single side.2.1 (if side.2.2 then r else -r))) (same side.1)

/-- They weigh the signals around them alike. -/
theorem nearAt_eq (i : start.alive) : nearAt (start := alike.state) i z = nearAt i z :=
  congrArg (fun r => tentUpTo model.device (5 / 2 * r) _ 0) (same i)

/-- They fill the space around them alike. -/
theorem fillsAt_eq (i : start.alive) : fillsAt (start := alike.state) i z = fillsAt i z := by
  have volume_eq : (cellOf (start := alike.state) z i).pressed.capsuleVolume =
      (cellOf z i).pressed.capsuleVolume := by
    have length := (pressed_cellOf_l (start := alike.state) z i).trans (pressed_cellOf_l z i).symm
    have radius : (cellOf (start := alike.state) z i).pressed.r = (cellOf z i).pressed.r := same i
    unfold Rod.capsuleVolume
    rw [length, radius]
  exact funext fun x => congrArg (· * aroundAt i z x) volume_eq

/-- Signals diffuse among them alike. -/
theorem spreadsAt_eq (k : Fin model.names.signals) :
    spreadsAt (start := alike.state) k z = spreadsAt k z := by
  funext x
  unfold spreadsAt
  simp only [same.fillsAt_eq z, alike.strain_eq]

/-- The weight at a spot is that of either in the device. -/
theorem kernelAt_eq (bounded : Bornology.IsBounded model.device.Ω) (c : Spot start) :
    (kernelAt (start := alike.state) c).w (rodAt (start := alike.state) c z) =
      (kernelAt c).w (rodAt c z) := by
  funext x
  by_cases inside : x ∈ model.device.Ω
  · obtain ⟨W, -, weights⟩ := exists_weightAt_le (start := start) bounded
    obtain ⟨W', -, weights'⟩ := exists_weightAt_le (start := alike.state) bounded
    rw [(weights c z).1 x inside]
    exact ((weights' c z).1 x inside).trans (congrFun (same.weightAt_eq z c) x)
  · rw [(kernelAt c).supported _ x inside]
    exact (kernelAt (start := alike.state) c).supported _ x inside

end HasRadii

end MicroSimulator.Model.Alike
