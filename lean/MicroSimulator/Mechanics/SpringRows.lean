module

public import MicroSimulator.Mechanics.Convergence /- isSprings_of -/
public import MicroSimulator.Mechanics.PushedColony /- Contacts.on, drift, turn, press -/

/-!
# The rows of a colony

`Rows` states the contact problem of any rows, and `ColonyForce` what cells, walls, links, and
joints do to each cell of a colony. Here are the rows of such a colony, those that a substep solves
for: one for each contact of two cells and of a cell with a wall, and three for the links at a pole
and for a joint (`ColonyLaw.colony`).

Their springs are known in closed form (`ColonyLaw.spring`, `ColonyLaw.isSprings_spring`), and what
they do to a cell is what `Contacts.on` says (`ColonyLaw.force_spring`, `ColonyLaw.torque_spring`,
`ColonyLaw.load_spring`). The proof goes row by row. A contact of the share `w` has its row scaled
by `√w`, so its multiplier and its unit force give the share together. The links at one pole pull as
one spring that is as much stiffer as there are links.

They also move the cells as `PushedCell` says: `ColonyLaw.velocity_spring`,
`ColonyLaw.torqueOf_angularVelocity_spring`, and, for a substep that is short beside the time in
which a cell yields, `ColonyLaw.abs_press_spring_sub_le`.

A row pushes a cell at the centerline. The surface of the cell, where a contact lies, is farther out
by its radius along the direction of the push, and a force has no torque about a point that lies
along it.
-/

@[expose] public section

open scoped RealInnerProductSpace

namespace MicroSimulator

/-! ### Torques -/

section Torque

variable (a b F G : ℝ³) (t : ℝ)

/-- Torques of one arm add. -/
theorem torqueOf_add : torqueOf a (F + G) = torqueOf a F + torqueOf a G := by
  simp [torqueOf]

/-- The torque of a multiple of a force is that multiple. -/
theorem torqueOf_smul : torqueOf a (t • F) = t • torqueOf a F := by
  simp [torqueOf]

/-- A longer arm gives a multiple of the torque. -/
theorem torqueOf_smul_left : torqueOf (t • a) F = t • torqueOf a F := by
  simp [torqueOf]

/-- No force has no torque. -/
@[simp] theorem torqueOf_zero : torqueOf a 0 = 0 := by simp [torqueOf]

/-- The torques of one arm as a linear map. -/
noncomputable def torqueMap : ℝ³ →ₗ[ℝ] ℝ³ where
  toFun := torqueOf a
  map_add' := torqueOf_add a
  map_smul' t F := torqueOf_smul a F t

/-- A torque lies across its arm. -/
theorem inner_torqueOf : ⟪a, torqueOf a F⟫ = 0 := by
  simp only [torqueOf, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_three,
    cross_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

/-- **Turning about a torque of a unit axis moves the axis along the force**, but for the part of
the force along it. -/
theorem torqueOf_torqueOf (unit : ‖a‖ = 1) : torqueOf (torqueOf a F) a = F - ⟪a, F⟫ • a := by
  have square : a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2 = 1 := by
    have := EuclideanSpace.norm_sq_eq a
    rw [unit, Fin.sum_univ_three] at this
    simpa using this.symm
  ext i
  simp only [torqueOf, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_three,
    cross_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  fin_cases i <;> simp <;> linear_combination (F _) * square

end Torque

/-! ### Sums over the rows of a colony -/

section Sums

variable {κ F : Type} [Fintype κ] [AddCommMonoid F]

/-- The pairs of cells, each once. -/
abbrev PairOf (κ : Type) [LinearOrder κ] := {p : κ × κ // p.1 < p.2}

/-- The joints of a colony, by the cells that each holds. -/
abbrev JoinOf (tips : κ → Tips) := {p : κ × κ // (tips p.1).Joins (tips p.2)}

omit [Fintype κ] in
/-- A sum over what has a property. -/
private theorem sum_subtype_ite {α : Type} [Fintype α] (p : α → Prop) [DecidablePred p]
    (f : α → F) : ∑ a : {a // p a}, f a = ∑ a, if p a then f a else 0 := by
  rw [← Finset.sum_filter]
  exact (Finset.sum_subtype _ (fun a => by simp) f).symm

/-- **What the pairs do to a cell**, one pair after another, is what the other cells do to it. -/
theorem sum_pairOf [LinearOrder κ] (first second : κ → κ → RodPlace ℝ³ × RodPlace ℝ³ → F)
    (x : κ → RodPlace ℝ³) (b : κ) :
    ∑ p : PairOf κ, ((if b = p.1.1 then first p.1.1 p.1.2 (x p.1.1, x p.1.2) else 0) +
      if b = p.1.2 then second p.1.1 p.1.2 (x p.1.1, x p.1.2) else 0) =
        pairSum first second x b := by
  rw [sum_subtype_ite (fun p : κ × κ => p.1 < p.2) fun p =>
    (if b = p.1 then first p.1 p.2 (x p.1, x p.2) else 0) +
      if b = p.2 then second p.1 p.2 (x p.1, x p.2) else 0]
  have split (p : κ × κ) : (if p.1 < p.2 then
      (if b = p.1 then first p.1 p.2 (x p.1, x p.2) else 0) +
        (if b = p.2 then second p.1 p.2 (x p.1, x p.2) else 0) else 0) =
      (if b = p.1 then if p.1 < p.2 then first p.1 p.2 (x p.1, x p.2) else 0 else 0) +
        if b = p.2 then if p.1 < p.2 then second p.1 p.2 (x p.1, x p.2) else 0 else 0 := by
    split_ifs <;> simp
  simp only [split, Finset.sum_add_distrib]
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type_right]
  simp only [Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.mem_univ,
    ite_true]
  rw [pairSum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rcases lt_trichotomy b j with before | rfl | after
  · simp [before, before.not_gt]
  · simp
  · simp [after, after.not_gt]

/-- **What the joints do to a cell**, one after another, is their sum. -/
theorem sum_joinOf [DecidableEq κ] (tips : κ → Tips)
    (first second : κ → κ → RodPlace ℝ³ × RodPlace ℝ³ → F) (x : κ → RodPlace ℝ³) (b : κ) :
    ∑ p : JoinOf tips, ((if b = p.1.1 then first p.1.1 p.1.2 (x p.1.1, x p.1.2) else 0) +
      if b = p.1.2 then second p.1.1 p.1.2 (x p.1.1, x p.1.2) else 0) =
        jointSum tips first second x b := by
  rw [sum_subtype_ite (fun p : κ × κ => (tips p.1).Joins (tips p.2)) fun p =>
    (if b = p.1 then first p.1 p.2 (x p.1, x p.2) else 0) +
      if b = p.2 then second p.1 p.2 (x p.1, x p.2) else 0]
  have split (p : κ × κ) : (if (tips p.1).Joins (tips p.2) then
      (if b = p.1 then first p.1 p.2 (x p.1, x p.2) else 0) +
        (if b = p.2 then second p.1 p.2 (x p.1, x p.2) else 0) else 0) =
      (if b = p.1 then if (tips p.1).Joins (tips p.2) then first p.1 p.2 (x p.1, x p.2) else 0
        else 0) + if b = p.2 then if (tips p.1).Joins (tips p.2) then
          second p.1 p.2 (x p.1, x p.2) else 0 else 0 := by
    split_ifs <;> simp
  simp only [split, Finset.sum_add_distrib]
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type_right]
  simp only [Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.mem_univ,
    ite_true]
  rw [jointSum, ← Finset.sum_add_distrib]

/-- **What the contacts with the walls do to a cell** is the sum over them. -/
theorem sum_walls [DecidableEq κ] {T : Type} (touches : List T) (f : T → κ → F) (b : κ) :
    ∑ j : κ × Fin touches.length, (if b = j.1 then f touches[j.2.1] j.1 else 0) =
      (touches.map fun touch => f touch b).sum := by
  rw [Fintype.sum_prod_type]
  simp only [Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.mem_univ,
    ite_true]
  exact Fin.sum_univ_fun_getElem touches fun touch => f touch b

/-- A sum over the contacts of all surfaces is one over the surfaces. -/
theorem sum_flatMap_touches {T : Type} (surfaces : List Surface) (parts : Surface → List T)
    (f : T → F) (whole : Surface → F)
    (made : ∀ surface ∈ surfaces, whole surface = ((parts surface).map f).sum) :
    ((surfaces.flatMap parts).map f).sum = (surfaces.map whole).sum := by
  induction surfaces with
  | nil => rfl
  | cons surface surfaces step =>
    rw [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons,
      made surface List.mem_cons_self,
      step fun other mem => made other (List.mem_cons_of_mem _ mem)]

end Sums

/-! ### The rows -/

/-- **The row of a contact**, which pushes each cell at the `place` along its axis, on the side
`side`: one where it pushes along its direction, minus one where against it, and zero on a cell that
it does not touch. At most the overlap `D` is closed in a substep. -/
noncomputable def Touch.row {κ : Type} (touch : Touch ℝ³) (k_nonneg : 0 ≤ touch.k) {D : ℝ}
    (D_pos : 0 < D) (rod : κ → Rod) (side place : κ → ℝ) : ContactRow κ where
  force b := (√touch.share * side b) • touch.n
  torque b := torqueOf (place b • (rod b).p) ((√touch.share * side b) • touch.n)
  lever b := √touch.share * contactLever (-(side b * ⟪(rod b).p, touch.n⟫)) (place b) (rod b).l
    (shortLength (rod b).r)
  offset := √touch.share * recoveredOffset touch.φ D
  compliance := recoveredCompliance touch.k⁻¹ touch.φ D
  compliance_nonneg := by
    unfold recoveredCompliance
    split_ifs with deep
    · exact div_nonneg (mul_nonneg (inv_nonneg.mpr k_nonneg) D_pos.le) (by linarith)
    · exact inv_nonneg.mpr k_nonneg

/-- **The multiplier of a contact as a spring.** -/
noncomputable def Touch.multiplier (touch : Touch ℝ³) : ℝ :=
  √touch.share * max (-(touch.k * touch.φ)) (-touch.hold)

section Touch

variable {κ : Type} {touch : Touch ℝ³} (sound : touch.IsSound) {k_nonneg : 0 ≤ touch.k} {D : ℝ}
  {D_pos : 0 < D} {rod : κ → Rod} {side place : κ → ℝ} (b : κ)
include sound

/-- The root of a share enters twice. -/
theorem Touch.multiplier_mul_root : touch.multiplier * √touch.share = touch.strength := by
  rw [Touch.multiplier, mul_right_comm, Real.mul_self_sqrt sound.share_nonneg, Touch.strength]

omit sound in
/-- It is that of the spring of its row. -/
theorem Touch.multiplier_eq : touch.multiplier =
    max (-(touch.row k_nonneg D_pos rod side place).offset /
      (touch.row k_nonneg D_pos rod side place).compliance) (-(√touch.share * touch.hold)) := by
  have share := recoveredOffset_div_recoveredCompliance (c := touch.k⁻¹) (φ := touch.φ) D_pos
  rw [div_inv_eq_mul] at share
  change _ = max (-(√touch.share * recoveredOffset touch.φ D) /
    recoveredCompliance touch.k⁻¹ touch.φ D) _
  rw [neg_div, mul_div_assoc, share, Touch.multiplier, mul_max_of_nonneg _ _ (Real.sqrt_nonneg _),
    mul_neg, mul_neg, mul_comm touch.φ]

/-- **The force of the spring** is that of the contact. -/
theorem Touch.multiplier_smul_force : touch.multiplier •
    (touch.row k_nonneg D_pos rod side place).force b = side b • touch.force := by
  change _ • (√touch.share * side b) • touch.n = _
  rw [smul_smul, ← mul_assoc, touch.multiplier_mul_root sound, Touch.force, smul_smul, mul_comm]

/-- **Its torque** is that of the moment of the contact. -/
theorem Touch.multiplier_smul_torque : touch.multiplier •
    (touch.row k_nonneg D_pos rod side place).torque b =
      torqueOf (rod b).p (place b • side b • touch.force) := by
  have force := touch.multiplier_smul_force sound (k_nonneg := k_nonneg) (D_pos := D_pos)
    (rod := rod) (side := side) (place := place) b
  change _ • torqueOf (place b • (rod b).p)
    ((touch.row k_nonneg D_pos rod side place).force b) = _
  rw [← torqueOf_smul, force, torqueOf_smul_left, ← torqueOf_smul]

/-- **Its load** is that of the contact by its lever. -/
theorem Touch.lever_mul_multiplier :
    (touch.row k_nonneg D_pos rod side place).lever b * touch.multiplier =
      touch.strength * contactLever (-(side b * ⟪(rod b).p, touch.n⟫)) (place b) (rod b).l
        (shortLength (rod b).r) := by
  change √touch.share * _ * _ = _
  rw [mul_comm, ← mul_assoc, touch.multiplier_mul_root sound]

end Touch

/-! ### The colony -/

/-- **The laws of a colony**: what pushes and pulls its cells, which are of the kinds `S`, how they
yield and grow under a load, and what the fluid and the walls resist. -/
structure ColonyLaw (S : Type) where
  /-- what the cells, the walls, and the joints do -/
  contacts : Contacts S
  /-- what the links do -/
  links : LinkLaw
  /-- how a load slows growth -/
  response : LoadResponse
  /-- `μ`, the viscosity of the fluid -/
  μ : ℝ
  /-- `κ`, the friction of the walls -/
  friction : ℝ
  /-- `K`, the axial stiffness of a cell -/
  K : ℝ
  /-- `D`, the most overlap that is closed in a substep -/
  D : ℝ
  /-- the walls are made of contacts, for cells of all radii -/
  made : ∀ {thin : ℝ}, 0 < thin → ∀ thick, ∀ surface ∈ contacts.surfaces,
    surface.IsMadeOfTouches thin thick
  /-- a contact of two cells is a spring -/
  pair_pos : ∀ a b, 0 < (contacts.pair a b).k
  /-- so is a joint -/
  joint_pos : ∀ a b, 0 < (contacts.joint a b).k
  /-- so is a link -/
  links_pos : 0 < links.k
  /-- the fluid is viscous -/
  μ_pos : 0 < μ
  /-- walls do not drive a cell -/
  friction_nonneg : 0 ≤ friction
  /-- a cell is stiff along its axis -/
  K_pos : 0 < K
  /-- some overlap is closed -/
  D_pos : 0 < D

/-- **What a substep knows of its cells**: their rods, what they are, what their links hold, and
what moves them beside their contacts. -/
structure ColonyNow (S κ : Type) where
  /-- the rods under their loads -/
  rod : κ → Rod
  /-- the kind and the joints of each -/
  who : κ → S × Tips
  /-- how many links hold each pole -/
  bound : κ → Bool → ℕ
  /-- the points that they hold it at -/
  anchor : κ → Bool → ℝ³
  /-- the cells that are held in place -/
  fixed : κ → Bool
  /-- how crowded each is -/
  crowd : κ → ℝ
  /-- the velocity that carries it -/
  w : κ → ℝ³
  /-- the gradient of the velocity of the fluid -/
  G : κ → ℝ³ →L[ℝ] ℝ³
  /-- the rate at which it would grow longer under no load -/
  ρ : κ → ℝ
  /-- its compression -/
  C : κ → ℝ
  /-- a crowd is not negative -/
  crowd_nonneg : ∀ b, 0 ≤ crowd b
  /-- no cell shrinks -/
  ρ_nonneg : ∀ b, 0 ≤ ρ b

namespace ColonyLaw

variable {S κ : Type} [Fintype κ] [LinearOrder κ] (law : ColonyLaw S)
  (now : ColonyNow S κ)

/-- The contacts of a cell with all walls. -/
def touches : List (RodPlace ℝ³ → ℝ × Touch ℝ³) :=
  law.contacts.surfaces.flatMap (·.touches)

/-- The places of the cells. -/
def _root_.MicroSimulator.ColonyNow.place (b : κ) : RodPlace ℝ³ := (now.rod b).place

/-- **The contacts of a colony**: two of each pair, and those of each cell with the walls. -/
abbrev Contact (κ : Type) [LinearOrder κ] (law : ColonyLaw S) :=
  PairOf κ × Bool ⊕ κ × Fin law.touches.length

/-- **The groups of its rows that pull**: the links at each pole, and the joints. -/
abbrev Group (now : ColonyNow S κ) := κ × Bool ⊕ JoinOf fun b => (now.who b).2

/-- The law between the two cells of a pair. -/
abbrev pairAt (p : κ × κ) : PairLaw := law.contacts.pair (now.who p.1).1 (now.who p.2).1

/-- The law of the joint between two cells. -/
abbrev jointAt (p : κ × κ) : JointLaw := law.contacts.joint (now.who p.1).1 (now.who p.2).1

/-- The places of the two cells of a pair. -/
abbrev _root_.MicroSimulator.ColonyNow.both (p : κ × κ) : RodPlace ℝ³ × RodPlace ℝ³ :=
  (now.place p.1, now.place p.2)

/-- **Each contact.** -/
noncomputable def touchAt : Contact κ law → Touch ℝ³
  | .inl (p, up) => (law.pairAt now p).touch (now.both p) (poleSide up)
  | .inr (b, j) => (law.touches[j.1] (now.place b)).2

/-- The side on which it pushes a cell. -/
noncomputable def sideAt : Contact κ law → κ → ℝ
  | .inl (p, _), b => if b = p.1.1 then -1 else if b = p.1.2 then 1 else 0
  | .inr (c, _), b => if b = c then 1 else 0

/-- Where along the axis of a cell it does so. -/
noncomputable def placeAt : Contact κ law → κ → ℝ
  | .inl (p, up), b => if b = p.1.1 then (law.pairAt now p).firstPlace (now.both p) (poleSide up)
      else (law.pairAt now p).secondPlace (now.both p) (poleSide up)
  | .inr (_, j), b => (law.touches[j.1] (now.place b)).1

omit [Fintype κ] [LinearOrder κ] in
/-- A contact with a wall is in order. -/
theorem isSound_wall (b : κ) (j : Fin law.touches.length) :
    (law.touches[j.1] (now.place b)).2.IsSound := by
  obtain ⟨surface, surface_mem, mem⟩ := List.mem_flatMap.mp (List.getElem_mem j.2)
  have r_pos := (now.rod b).r_pos
  exact (law.made r_pos (now.rod b).r surface surface_mem).isSound _ mem _ r_pos

omit [Fintype κ] in
/-- A contact is a spring. -/
theorem touchAt_k_nonneg : ∀ j, 0 ≤ (law.touchAt now j).k
  | .inl _ => (law.pair_pos _ _).le
  | .inr (b, j) => (law.isSound_wall now b j).k_pos.le

/-- How many links a group has as a spring. A pole that nothing holds counts as one of a link that
carries nothing. -/
def linkCount (n : ℕ) : ℝ := (max n 1 : ℕ)

/-- **The rows of a colony.** -/
noncomputable def row : Contact κ law ⊕ Group now × Fin 3 → ContactRow κ
  | .inl j => (law.touchAt now j).row (law.touchAt_k_nonneg now j) law.D_pos now.rod
      (law.sideAt j) (law.placeAt now j)
  | .inr (.inl (b, up), axis) => linkRow b (now.rod b).p (now.rod b).l (poleSide up) axis
      ((now.anchor b up - poleAt (now.place b) up) axis)
      (linkCount (now.bound b up) * law.links.k)⁻¹
      (inv_nonneg.mpr (mul_nonneg (Nat.cast_nonneg _) law.links_pos.le))
  | .inr (.inr p, axis) => jointRow p.1.1 p.1.2 (now.rod p.1.1).p (now.rod p.1.2).p
      (now.rod p.1.1).L (now.rod p.1.2).L axis (JointLaw.gap (now.both p) axis)
      (law.jointAt now p).k⁻¹ (inv_nonneg.mpr (law.joint_pos _ _).le)

/-- **What pushes and pulls each cell**, by the law of forces. -/
noncomputable def push (b : κ) : ContactForce :=
  law.contacts.on now.who now.place b (law.links.pull (now.bound b) (now.anchor b) (now.place b))

/-- **The velocity of each cell**, zero for one that is held. -/
noncomputable def drifts (b : κ) : ℝ³ :=
  if now.fixed b then 0 else
    drift law.μ law.friction (now.crowd b) (now.place b) (now.w b) (law.push now b)

/-- **How fast its axis turns.** -/
noncomputable def turns (b : κ) : ℝ³ :=
  if now.fixed b then 0 else
    turn law.μ law.friction (now.crowd b) (now.place b) (now.G b) (law.push now b)

/-- **How fast its length at rest grows** under its load. -/
noncomputable def grows (b : κ) : ℝ :=
  now.ρ b * law.response (law.push now b).load

/-- **How fast its load presses it shorter.** -/
noncomputable def presses (b : κ) : ℝ :=
  press law.μ law.K (now.crowd b) (now.place b) (now.C b) (law.push now b)

/-- **What resists each cell.** -/
noncomputable def resistance (b : κ) : Resistance where
  p := (now.rod b).p
  ζAlong := alongIn law.μ (now.rod b).l (now.rod b).r (now.crowd b)
  ζAcross := acrossIn law.μ (now.rod b).l (now.rod b).r (now.crowd b)
  ζSpin := spinIn law.μ (now.rod b).l (now.rod b).r (now.crowd b)
  ζTumble := tumbleIn law.μ (now.rod b).l (now.rod b).r (now.crowd b)
  s := rubbing law.friction (now.place b) (law.push now b)
  L := (now.rod b).L
  r := (now.rod b).r
  unit_p := (now.rod b).unit_p
  ζAlong_pos := alongIn_pos law.μ_pos (now.rod b).l_nonneg (now.rod b).r_pos (now.crowd_nonneg b)
  ζAcross_pos := acrossIn_pos law.μ_pos (now.rod b).l_nonneg (now.rod b).r_pos (now.crowd_nonneg b)
  ζSpin_pos := spinIn_pos law.μ_pos (now.rod b).l_nonneg (now.rod b).r_pos (now.crowd_nonneg b)
  ζTumble_pos := tumbleIn_pos law.μ_pos (now.rod b).l_nonneg (now.rod b).r_pos (now.crowd_nonneg b)
  s_nonneg := by
    have := (now.rod b).l_nonneg
    have := (now.rod b).r_pos
    have := law.friction_nonneg
    unfold rubbing wallFriction
    exact div_nonneg (mul_nonneg (mul_nonneg this (le_max_left _ _))
      (add_nonneg (now.rod b).l_nonneg (mul_nonneg zero_le_two (now.rod b).r_pos.le))) zero_le_two

/-- How long a cell takes to yield. -/
noncomputable def delay (b : κ) : ℝ :=
  yieldDelay (alongIn law.μ (now.rod b).l (now.rod b).r (now.crowd b))
    ((now.rod b).l + 2 * (now.rod b).r) law.K

omit [Fintype κ] [LinearOrder κ] in
/-- That is some time. -/
theorem delay_pos (b : κ) : 0 < law.delay now b := by
  have along := alongIn_pos law.μ_pos (now.rod b).l_nonneg (now.rod b).r_pos (now.crowd_nonneg b)
  have := (now.rod b).l_nonneg
  have := (now.rod b).r_pos
  have := law.K_pos
  unfold delay yieldDelay
  positivity

omit [Fintype κ] [LinearOrder κ] in
/-- **The turning that the fluid gives a cell** at rest, but for its spin, which moves no point of
its axis. -/
noncomputable def _root_.MicroSimulator.ColonyNow.turning (now : ColonyNow S κ) (b : κ) : ℝ³ :=
  torqueOf (now.rod b).p (jefferyRate ((now.rod b).L / (2 * (now.rod b).r)) (now.G b) (now.rod b).p)

/-- **The colony of a substep** of length `h`. -/
noncomputable def colony {h : ℝ} (h_pos : 0 < h) : Colony (Contact κ law) (Group now) κ where
  h := h
  row := law.row now
  hold j := √(law.touchAt now j).share * (law.touchAt now j).hold
  capacity
    | .inl (b, up) => now.bound b up * law.links.strength
    | .inr p => (law.jointAt now p).strength
  resistance := law.resistance now
  fixed := now.fixed
  V b := if now.fixed b then 0 else
    (law.resistance now b).moved (pull law.μ (now.crowd b) (now.place b) (now.w b))
  Ω b := if now.fixed b then 0 else
    (law.resistance now b).turned ((law.resistance now b).ζTumble • now.turning b)
  ρ := now.ρ
  f _ := law.response
  elastic b := yieldPerLoad (now.rod b).l law.K h (law.delay now b)
  held b := heldLoad (now.rod b).l (now.C b) law.K
  h_pos := h_pos
  ρ_nonneg := now.ρ_nonneg
  elastic_nonneg b := by
    have := law.delay_pos now b
    have := law.K_pos
    have := (now.rod b).l_nonneg
    unfold yieldPerLoad
    positivity
  hold_nonneg
    | .inl (_, _) => mul_nonneg (Real.sqrt_nonneg _) (le_max_left _ _)
    | .inr (b, j) => mul_nonneg (Real.sqrt_nonneg _) (law.isSound_wall now b j).hold_nonneg
  capacity_nonneg
    | .inl (_, _) => mul_nonneg (Nat.cast_nonneg _) law.links.strength_nonneg
    | .inr _ => (law.jointAt now _).strength_nonneg

/-- **The springs of its rows**, in closed form. -/
noncomputable def spring : Contact κ law ⊕ Group now × Fin 3 → ℝ
  | .inl j => (law.touchAt now j).multiplier
  | .inr (.inl (b, up), axis) =>
      -((now.bound b up : ℝ) • law.links.force (now.anchor b up) (now.place b) up) axis
  | .inr (.inr p, axis) => -(law.jointAt now p).force (now.both p) axis

section Springs

variable {law now}

omit [Fintype κ] [LinearOrder κ] in
/-- The force of the shared touches fades over some distance. -/
private theorem pair_facts (p : κ × κ) : 0 < PairLaw.fade (now.both p) ∧
    0 ≤ (law.pairAt now p).share (now.both p) ∧ (law.pairAt now p).share (now.both p) ≤ 1 := by
  have first := (now.rod p.1).r_pos
  have second := (now.rod p.2).r_pos
  refine ⟨half_pos (lt_min first second), (law.pairAt now p).share_mem
    (thin := min (now.rod p.1).r (now.rod p.2).r) (thick := max (now.rod p.1).r (now.rod p.2).r)
      (R := max (max ‖(now.rod p.1).x‖ (now.rod p.1).l) (max ‖(now.rod p.2).x‖ (now.rod p.2).l))
        (lt_min first second) ⟨?_, ?_⟩⟩
  · exact ⟨(le_max_left _ _).trans (le_max_left _ _), (now.rod p.1).unit_p.le,
      ⟨(now.rod p.1).l_nonneg, (le_max_right _ _).trans (le_max_left _ _)⟩,
        min_le_left _ _, le_max_left _ _⟩
  · exact ⟨(le_max_left _ _).trans (le_max_right _ _), (now.rod p.2).unit_p.le,
      ⟨(now.rod p.2).l_nonneg, (le_max_right _ _).trans (le_max_right _ _)⟩,
        min_le_right _ _, le_max_right _ _⟩

omit [Fintype κ] in
/-- **Every contact is in order.** -/
theorem isSound_touchAt : ∀ j : Contact κ law, (law.touchAt now j).IsSound
  | .inl (p, _) =>
    have ⟨fades, share_nonneg, share_le⟩ := pair_facts (law := law) (now := now) p.1
    PairLaw.isSound_touch (law.pair_pos _ _) fades share_nonneg share_le
  | .inr (b, j) => law.isSound_wall now b j

/-- **What the springs of the contacts do to a cell**, for a part of what a contact does that is
zero on a cell that it does not push. -/
private theorem sum_contacts {F : Type} [AddCommMonoid F] (b : κ)
    (part : Contact κ law → F) (first second : κ → κ → RodPlace ℝ³ × RodPlace ℝ³ → Bool → F)
    (wall : (RodPlace ℝ³ → ℝ × Touch ℝ³) → RodPlace ℝ³ → F) (whole : Surface → F)
    (pairs : ∀ (p : PairOf κ) up, part (.inl (p, up)) =
      (if b = p.1.1 then first p.1.1 p.1.2 (now.both p.1) up else 0) +
        if b = p.1.2 then second p.1.1 p.1.2 (now.both p.1) up else 0)
    (walls : ∀ c j, part (.inr (c, j)) =
      if b = c then wall law.touches[j.1] (now.place c) else 0)
    (made : ∀ surface ∈ law.contacts.surfaces, whole surface =
      (surface.touches.map fun touch => wall touch (now.place b)).sum) :
    ∑ j, part j = (law.contacts.surfaces.map whole).sum +
      pairSum (fun i j q => first i j q false + first i j q true)
        (fun i j q => second i j q false + second i j q true) now.place b := by
  rw [Fintype.sum_sum_type, add_comm]
  refine congrArg₂ (· + ·) ?_ ?_
  · simp only [walls]
    rw [sum_walls law.touches (fun touch c => wall touch (now.place c)) b]
    exact sum_flatMap_touches _ _ (fun touch => wall touch (now.place b)) _ made
  · rw [← sum_pairOf, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Fintype.sum_bool, pairs, pairs]
    split_ifs with one two
    · exact absurd (one.symm.trans two) p.2.ne
    all_goals simp [add_comm]

/-- **What the springs of the links and joints do to a cell**, for what each group does with its
three rows together. -/
private theorem sum_groups {F : Type} [AddCommMonoid F] (b : κ) (part : Group now × Fin 3 → F)
    (pole : Bool → F) (first second : κ → κ → RodPlace ℝ³ × RodPlace ℝ³ → F)
    (links : ∀ c up, ∑ axis, part (.inl (c, up), axis) = if b = c then pole up else 0)
    (joints : ∀ p : JoinOf fun b => (now.who b).2, ∑ axis, part (.inr p, axis) =
      (if b = p.1.1 then first p.1.1 p.1.2 (now.both p.1) else 0) +
        if b = p.1.2 then second p.1.1 p.1.2 (now.both p.1) else 0) :
    ∑ j, part j = jointSum (fun b => (now.who b).2) first second now.place b + ∑ up, pole up := by
  rw [Fintype.sum_prod_type, Fintype.sum_sum_type, add_comm]
  refine congrArg₂ (· + ·) ?_ ?_
  · simp only [joints]
    exact sum_joinOf _ first second now.place b
  · rw [Fintype.sum_prod_type]
    simp only [links, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true]

/-- A vector is the sum of its parts along the axes. -/
private theorem sum_axes (F : ℝ³) :
    ∑ axis, F axis • (EuclideanSpace.single axis 1 : ℝ³) = F := by
  ext i
  fin_cases i <;> simp [Fin.sum_univ_three]

/-- What the links of a cell do, as sums over its poles. -/
theorem pull_eq (links : LinkLaw) (n : Bool → ℕ) (a : Bool → ℝ³) (x : RodPlace ℝ³) :
    links.pull n a x = (∑ up, (n up : ℝ) • links.force (a up) x up,
      ∑ up, (poleSide up * (x.2.2.1 / 2)) • (n up : ℝ) • links.force (a up) x up,
      ∑ up, -(1 / 2 * (poleSide up * ⟪(n up : ℝ) • links.force (a up) x up, x.2.1⟫))) := by
  simp only [LinkLaw.pull, Fintype.sum_bool]
  rfl

omit [Fintype κ] in
/-- The force of the spring of a contact. -/
private theorem spring_smul_force (j : Contact κ law) (b : κ) :
    law.spring now (.inl j) • (law.row now (.inl j)).force b =
      law.sideAt j b • (law.touchAt now j).force :=
  Touch.multiplier_smul_force (isSound_touchAt j) (k_nonneg := law.touchAt_k_nonneg now j)
    (D_pos := law.D_pos) b

omit [Fintype κ] in
/-- Its torque. -/
private theorem spring_smul_torque (j : Contact κ law) (b : κ) :
    law.spring now (.inl j) • (law.row now (.inl j)).torque b =
      torqueOf (now.rod b).p (law.placeAt now j b • law.sideAt j b • (law.touchAt now j).force) :=
  Touch.multiplier_smul_torque (isSound_touchAt j) (k_nonneg := law.touchAt_k_nonneg now j)
    (D_pos := law.D_pos) b

omit [Fintype κ] in
/-- Its load. -/
private theorem lever_mul_spring (j : Contact κ law) (b : κ) :
    (law.row now (.inl j)).lever b * law.spring now (.inl j) =
      (law.touchAt now j).strength *
        contactLever (-(law.sideAt j b * ⟪(now.rod b).p, (law.touchAt now j).n⟫))
          (law.placeAt now j b) (now.rod b).l (shortLength (now.rod b).r) :=
  Touch.lever_mul_multiplier (isSound_touchAt j) (k_nonneg := law.touchAt_k_nonneg now j)
    (D_pos := law.D_pos) b

/-- **The springs push each cell as the law of forces says.** -/
theorem force_spring {h : ℝ} (h_pos : 0 < h) (b : κ) :
    (law.colony now h_pos).force (law.spring now) b = (law.push now b).F := by
  rw [Colony.force, Fintype.sum_sum_type]
  rw [sum_contacts (law := law) (now := now) b
    (fun j => law.spring now (.inl j) • ((law.colony now h_pos).row (.inl j)).force b)
    (fun i j q up => -((law.pairAt now (i, j)).contactForce q (poleSide up)))
    (fun i j q up => (law.pairAt now (i, j)).contactForce q (poleSide up))
    (fun touch x => (touch x).2.force) (·.F (now.place b)) ?_ ?_ ?_,
    sum_groups (now := now) b
      (fun j => law.spring now (.inr j) • ((law.colony now h_pos).row (.inr j)).force b)
      (fun up => (now.bound b up : ℝ) • law.links.force (now.anchor b up) (now.place b) up)
      (fun i j q => (law.jointAt now (i, j)).force q)
      (fun i j q => -(law.jointAt now (i, j)).force q) ?_ ?_]
  · rw [push, Contacts.on, pull_eq]
    simp only [← add_assoc, poleSide, PairLaw.force, neg_add]
    rfl
  · intro c up
    change ∑ axis, -((now.bound c up : ℝ) • law.links.force _ _ up) axis •
      (if b = c then -EuclideanSpace.single axis 1 else 0 : ℝ³) = _
    split_ifs with own
    · subst own
      simp only [smul_neg, neg_smul, neg_neg]
      exact sum_axes _
    · simp
  · intro p
    change ∑ axis, -(law.jointAt now p).force (now.both p) axis •
      ((if b = p.1.1 then -EuclideanSpace.single axis 1 else 0 : ℝ³) +
        if b = p.1.2 then EuclideanSpace.single axis 1 else 0) = _
    have whole := sum_axes ((law.jointAt now p).force (now.both p))
    split_ifs <;> simp only [smul_neg, neg_smul, neg_neg, smul_zero, add_zero, zero_add, smul_add,
      Finset.sum_add_distrib, Finset.sum_neg_distrib, Finset.sum_const_zero, whole]
  · rintro p up
    refine (spring_smul_force _ b).trans ?_
    have force := PairLaw.force_touch (law := law.pairAt now p) (side := poleSide up)
      (pair_facts (law := law) (now := now) p.1).1
    change (if b = p.1.1 then (-1 : ℝ) else if b = p.1.2 then 1 else 0) • Touch.force
      ((law.pairAt now p).touch (now.both p) (poleSide up)) = _
    rw [force]
    split_ifs with one two
    · exact absurd (one.symm.trans two) p.2.ne
    all_goals simp
  · intro c j
    refine (spring_smul_force _ b).trans ?_
    change (if b = c then (1 : ℝ) else 0) • _ = _
    split_ifs
    · exact one_smul _ _
    · exact zero_smul _ _
  · have r_pos := (now.rod b).r_pos
    exact fun surface mem => (law.made r_pos (now.rod b).r surface mem).F_eq _ r_pos

/-- The moment along the axis of a cell that a row gives it as a spring. -/
private noncomputable def momentAt (now : ColonyNow S κ) (b : κ) :
    Contact κ law ⊕ Group now × Fin 3 → ℝ³
  | .inl j => law.placeAt now j b • law.sideAt j b • (law.touchAt now j).force
  | .inr (.inl (c, up), axis) => if b = c then (poleSide up * ((now.rod c).l / 2)) •
      ((now.bound c up : ℝ) • law.links.force (now.anchor c up) (now.place c) up) axis •
        EuclideanSpace.single axis 1 else 0
  | .inr (.inr p, axis) => (if b = p.1.1 then ((now.rod p.1.1).L / 2) •
      (law.jointAt now p).force (now.both p) axis • EuclideanSpace.single axis 1 else 0) +
        if b = p.1.2 then ((now.rod p.1.2).L / 2) •
          (law.jointAt now p).force (now.both p) axis • EuclideanSpace.single axis 1 else 0

omit [Fintype κ] in
/-- Its torque is that of this moment. -/
private theorem spring_smul_torque_eq (b : κ) : ∀ j, law.spring now j • (law.row now j).torque b =
    torqueOf (now.rod b).p (momentAt (law := law) now b j)
  | .inl j => spring_smul_torque j b
  | .inr (.inl (c, up), axis) => by
    change -((now.bound c up : ℝ) • law.links.force _ _ up) axis •
      (if b = c then torqueOf ((poleSide up * (now.rod c).l / 2) • (now.rod c).p)
        (-EuclideanSpace.single axis 1) else 0) = torqueOf _ (if b = c then _ else 0)
    split_ifs with own
    · subst own
      rw [torqueOf_smul_left, ← torqueOf_smul, ← torqueOf_smul]
      congr 1
      module
    · rw [torqueOf_zero, smul_zero]
  | .inr (.inr p, axis) => by
    change -(law.jointAt now p).force (now.both p) axis •
      ((if b = p.1.1 then torqueOf (((now.rod p.1.1).L / 2) • (now.rod p.1.1).p)
        (-EuclideanSpace.single axis 1) else 0) +
          if b = p.1.2 then torqueOf (-((now.rod p.1.2).L / 2) • (now.rod p.1.2).p)
            (EuclideanSpace.single axis 1) else 0) =
      torqueOf _ ((if b = p.1.1 then _ else 0) + if b = p.1.2 then _ else 0)
    rw [torqueOf_add, smul_add]
    refine congrArg₂ (· + ·) ?_ ?_ <;> split_ifs with own
    on_goal 1 => subst own
    on_goal 3 => rw [own]
    all_goals first
      | rw [torqueOf_zero, smul_zero]
      | (rw [torqueOf_smul_left, ← torqueOf_smul, ← torqueOf_smul]
         congr 1
         module)

/-- **They turn each cell as the law of forces says.** -/
theorem torque_spring {h : ℝ} (h_pos : 0 < h) (b : κ) :
    (law.colony now h_pos).torque (law.spring now) b =
      torqueOf (now.rod b).p (law.push now b).Q := by
  refine (Finset.sum_congr rfl fun j _ => spring_smul_torque_eq (law := law) b j).trans ?_
  refine (map_sum (torqueMap (now.rod b).p) (momentAt now b) _).symm.trans ?_
  refine congrArg (torqueOf (now.rod b).p) ?_
  rw [Fintype.sum_sum_type]
  rw [sum_contacts (law := law) (now := now) b (fun j => momentAt now b (.inl j))
    (fun i j q up => (law.pairAt now (i, j)).firstPlace q (poleSide up) •
      -(law.pairAt now (i, j)).contactForce q (poleSide up))
    (fun i j q up => (law.pairAt now (i, j)).secondPlace q (poleSide up) •
      (law.pairAt now (i, j)).contactForce q (poleSide up))
    (fun touch x => (touch x).1 • (touch x).2.force) (·.Q (now.place b)) ?_ ?_ ?_,
    sum_groups (now := now) b (fun j => momentAt (law := law) now b (.inr j))
      (fun up => (poleSide up * ((now.rod b).l / 2)) •
        (now.bound b up : ℝ) • law.links.force (now.anchor b up) (now.place b) up)
      (fun i j q => (law.jointAt now (i, j)).firstMoment q)
      (fun i j q => (law.jointAt now (i, j)).secondMoment q) ?_ ?_]
  · rw [push, Contacts.on, pull_eq]
    simp only [← add_assoc, poleSide, PairLaw.firstMoment, PairLaw.secondMoment]
    rfl
  · intro c up
    simp only [momentAt]
    split_ifs with own
    · subst own
      rw [← Finset.smul_sum, sum_axes]
    · exact Finset.sum_const_zero
  · intro p
    simp only [momentAt, Finset.sum_add_distrib]
    refine congrArg₂ (· + ·) ?_ ?_ <;> split_ifs
    on_goal 2 => exact Finset.sum_const_zero
    on_goal 3 => exact Finset.sum_const_zero
    all_goals
      rw [← Finset.smul_sum, sum_axes]
      refine congrArg (· • _) ?_
      change ((now.rod _).l + 2 * (now.rod _).r) / 2 = (now.rod _).l / 2 + (now.rod _).r
      ring
  · rintro p up
    have force := PairLaw.force_touch (law := law.pairAt now p) (side := poleSide up)
      (pair_facts (law := law) (now := now) p.1).1
    change (if b = p.1.1 then (law.pairAt now p).firstPlace (now.both p) (poleSide up) else
      (law.pairAt now p).secondPlace (now.both p) (poleSide up)) •
        (if b = p.1.1 then (-1 : ℝ) else if b = p.1.2 then 1 else 0) • Touch.force
          ((law.pairAt now p).touch (now.both p) (poleSide up)) = _
    rw [force]
    split_ifs with one two
    · exact absurd (one.symm.trans two) p.2.ne
    all_goals simp
  · intro c j
    change (law.touches[j.1] (now.place b)).1 • (if b = c then (1 : ℝ) else 0) •
      (law.touches[j.1] (now.place c)).2.force = _
    split_ifs with own
    · subst own
      rw [one_smul]
    · rw [zero_smul, smul_zero]
  · have r_pos := (now.rod b).r_pos
    exact fun surface mem => (law.made r_pos (now.rod b).r surface mem).Q_eq _ r_pos

/-- **And they load it as the law of forces says.** -/
theorem load_spring {h : ℝ} (h_pos : 0 < h) (b : κ) :
    (law.colony now h_pos).load (law.spring now) b = (law.push now b).load := by
  rw [Colony.load, Fintype.sum_sum_type]
  rw [sum_contacts (law := law) (now := now) b
    (fun j => ((law.colony now h_pos).row (.inl j)).lever b * law.spring now (.inl j))
    (fun i j q up => (law.pairAt now (i, j)).firstContactLoad q (poleSide up))
    (fun i j q up => (law.pairAt now (i, j)).secondContactLoad q (poleSide up))
    (fun touch x => (touch x).2.strength * contactLever (-⟪x.2.1, (touch x).2.n⟫) (touch x).1
      x.2.2.1 (shortLength x.2.2.2)) (·.load (now.place b)) ?_ ?_ ?_,
    sum_groups (now := now) b
      (fun j => ((law.colony now h_pos).row (.inr j)).lever b * law.spring now (.inr j))
      (fun up => -(1 / 2 * (poleSide up * ⟪(now.bound b up : ℝ) •
        law.links.force (now.anchor b up) (now.place b) up, (now.rod b).p⟫)))
      (fun i j q => (law.jointAt now (i, j)).firstLoad q)
      (fun i j q => (law.jointAt now (i, j)).secondLoad q) ?_ ?_]
  · rw [push, Contacts.on, pull_eq, max_comm]
    simp only [← add_assoc, poleSide, PairLaw.firstLoad, PairLaw.secondLoad]
    rfl
  · intro c up
    change ∑ axis, (if b = c then poleSide up / 2 * (now.rod c).p axis else 0) *
      -((now.bound c up : ℝ) • law.links.force _ _ up) axis = _
    split_ifs with own
    · subst own
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_three]
      ring
    · simp
  · intro p
    change ∑ axis, ((if b = p.1.1 then (now.rod p.1.1).p axis / 2 else 0) +
      if b = p.1.2 then (now.rod p.1.2).p axis / 2 else 0) *
        -(law.jointAt now p).force (now.both p) axis = (if b = p.1.1 then
          -(1 / 2 * ⟪(law.jointAt now p).force (now.both p), (now.rod p.1.1).p⟫) else 0) +
            if b = p.1.2 then
              -(1 / 2 * ⟪(law.jointAt now p).force (now.both p), (now.rod p.1.2).p⟫) else 0
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_three]
    split_ifs <;> ring
  · rintro p up
    refine (lever_mul_spring _ b).trans ?_
    obtain ⟨fades, share_nonneg, -⟩ := pair_facts (law := law) (now := now) p.1
    obtain ⟨first, second⟩ :=
      PairLaw.load_touch (law := law.pairAt now p) (side := poleSide up) fades share_nonneg
    change _ = (if b = p.1.1 then (law.pairAt now p).firstContactLoad (now.both p) _ else 0) +
      if b = p.1.2 then (law.pairAt now p).secondContactLoad (now.both p) _ else 0
    rw [first, second]
    change _ * contactLever (-((if b = p.1.1 then (-1 : ℝ) else if b = p.1.2 then 1 else 0) * _))
      (if b = p.1.1 then _ else _) _ _ = _
    split_ifs with one two two
    · exact absurd (one.symm.trans two) p.2.ne
    · subst one
      rw [add_zero, neg_one_mul, neg_neg]
      rfl
    · subst two
      rw [zero_add, one_mul]
      rfl
    · rw [zero_mul, neg_zero, contactLever_side, mul_zero, add_zero]
  · intro c j
    refine (lever_mul_spring _ b).trans ?_
    change _ * contactLever (-((if b = c then (1 : ℝ) else 0) * _)) _ _ _ = _
    split_ifs with own
    · subst own
      rw [one_mul]
      rfl
    · rw [zero_mul, neg_zero, contactLever_side, mul_zero]
  · have r_pos := (now.rod b).r_pos
    exact fun surface mem => (law.made r_pos (now.rod b).r surface mem).load_eq _ r_pos

/-! ### They are the springs of the problem -/

/-- **A force held to the limit** of `n` links is `n` times that of one. -/
private theorem limited_smul (n : ℕ) {W : ℝ} (W_nonneg : 0 ≤ W) (v : ℝ³) :
    limited (n * W) (0 - linkCount n • v) = -((n : ℝ) • heldInBall W v) := by
  rcases n.eq_zero_or_pos with rfl | some
  · have small := norm_limited_le (v := 0 - linkCount 0 • v)
      (by simp : (0 : ℝ) ≤ ((0 : ℕ) : ℝ) * W)
    rw [Nat.cast_zero, zero_mul] at small ⊢
    rw [norm_le_zero_iff.mp small, zero_smul, neg_zero]
  have n_pos : (0 : ℝ) < n := Nat.cast_pos.mpr some
  have count : linkCount n = n := by
    rw [linkCount, max_eq_left (Nat.one_le_iff_ne_zero.mpr some.ne')]
  rw [count, zero_sub, limited, norm_neg, norm_smul, Real.norm_of_nonneg n_pos.le]
  rcases le_or_gt ‖v‖ W with inside | outside
  · rw [ite_eq_left (mul_le_mul_of_nonneg_left inside n_pos.le), heldInBall_eq inside]
  · have v_pos : 0 < ‖v‖ := W_nonneg.trans_lt outside
    rw [ite_eq_right (not_le.mpr (mul_lt_mul_of_pos_left outside n_pos)), heldInBall,
      min_eq_right ((mul_inv_le_iff₀ v_pos).mpr (by rw [one_mul]; exact outside.le)), smul_neg,
      smul_smul, smul_smul]
    congr 2
    field_simp

/-- **They are the springs of the contact problem of the colony.** -/
theorem isSprings_spring {h : ℝ} (h_pos : 0 < h) :
    (law.colony now h_pos).problem.IsSprings (law.spring now)
      fun j => ((law.colony now h_pos).row j).offset := by
  refine isSprings_of (c := Sum.elim
      (fun e => (linkCount (now.bound e.1 e.2) * law.links.k)⁻¹) fun p => (law.jointAt now p).k⁻¹)
    (fun j => recoveredCompliance_pos (inv_pos.mpr (isSound_touchAt j).k_pos) law.D_pos) ?_ ?_
      (fun j => Touch.multiplier_eq (k_nonneg := law.touchAt_k_nonneg now j)
        (D_pos := law.D_pos)) ?_
  · rintro (⟨b, up⟩ | p)
    · exact inv_pos.mpr (mul_pos (Nat.cast_pos.mpr (lt_max_of_lt_right one_pos)) law.links_pos)
    · exact inv_pos.mpr (law.joint_pos _ _)
  · rintro (⟨b, up⟩ | p) axis <;> rfl
  · rintro (⟨b, up⟩ | p)
    · have held := limited_smul (now.bound b up) law.links.strength_nonneg
        (law.links.k • (now.anchor b up - poleAt (now.place b) up))
      rw [smul_smul] at held
      refine Eq.trans ?_ (held.symm.trans ?_)
      · ext axis
        rfl
      · change limited _ _ = limited _ (0 - (linkCount _ * _)⁻¹⁻¹ • _)
        rw [inv_inv]
        rfl
    · have held := limited_smul 1 (law.jointAt now p).strength_nonneg
        ((law.jointAt now p).k • JointLaw.gap (now.both p))
      rw [Nat.cast_one, one_mul, one_smul, linkCount, max_self, Nat.cast_one, one_smul] at held
      refine Eq.trans ?_ (held.symm.trans ?_)
      · ext axis
        rfl
      · change limited _ _ = limited _ (0 - (law.jointAt now p).k⁻¹⁻¹ • _)
        rw [inv_inv]
        rfl

/-! ### How they move the cells -/

/-- **The springs move each cell** at the velocity of a pushed cell. -/
theorem velocity_spring {h : ℝ} (h_pos : 0 < h) (b : κ) :
    (law.colony now h_pos).velocity (law.spring now) b = law.drifts now b := by
  rw [Colony.velocity, force_spring, drifts]
  change (if now.fixed b then 0 else (law.resistance now b).moved) _ +
    (if now.fixed b then 0 else (law.resistance now b).moved _) = _
  split_ifs
  · simp
  · rw [← map_add]
    rfl

/-- **They turn its axis** at the rate of a pushed cell. -/
theorem torqueOf_angularVelocity_spring {h : ℝ} (h_pos : 0 < h) (b : κ) :
    torqueOf ((law.colony now h_pos).angularVelocity (law.spring now) b) (now.rod b).p =
      law.turns now b := by
  have unit := (now.rod b).unit_p
  rw [Colony.angularVelocity, torque_spring, turns]
  change torqueOf ((if now.fixed b then 0 else (law.resistance now b).turned) _ +
    (if now.fixed b then 0 else (law.resistance now b).turned _)) _ = _
  split_ifs
  · simp [torqueOf]
  have across (F : ℝ³) : (law.resistance now b).turned (torqueOf (now.rod b).p F) =
      (1 / (law.resistance now b).tumble) • torqueOf (now.rod b).p F := by
    rw [Resistance.turned, axial_apply]
    change _ • ⟪(now.rod b).p, _⟫ • _ + _ • (_ - ⟪(now.rod b).p, _⟫ • _) = _
    rw [inner_torqueOf]
    module
  have none := inner_jefferyRate_self (a := (now.rod b).L / (2 * (now.rod b).r)) (G := now.G b) unit
  rw [← map_add, ColonyNow.turning, ← torqueOf_smul, ← torqueOf_add, across, torqueOf_smul_left,
    torqueOf_torqueOf _ _ unit, inner_add_right, inner_smul_right, none, mul_zero, add_zero, turn]
  refine congrArg (_ • ·) ?_
  rw [add_sub_right_comm, add_comm]
  rfl

/-- **They press it shorter** at nearly the rate of a pushed cell, where the substep is short beside
the time that the cell takes to yield. A cell that is compressed must have a length. -/
theorem abs_press_spring_sub_le {h : ℝ} (h_pos : 0 < h) (b : κ)
    (long : 0 < (now.rod b).l ∨ now.C b = 0) :
    |(law.colony now h_pos).elastic b * ((law.colony now h_pos).load (law.spring now) b -
        (law.colony now h_pos).held b) - law.presses now b| ≤
      h / law.delay now b * |law.presses now b| := by
  rw [load_spring]
  rcases (now.rod b).l_nonneg.eq_or_lt with zero | pos
  · have none : now.C b = 0 := long.resolve_left zero.not_lt
    have still : law.presses now b = 0 := by
      change yieldRate (now.rod b).l (now.C b) _ _ _ = 0
      rw [yieldRate, ← zero, none, zero_mul, zero_div, sub_zero, zero_div]
    change |yieldPerLoad (now.rod b).l _ _ _ * _ - _| ≤ _
    rw [still, yieldPerLoad, ← zero]
    simp
  · exact abs_yielding_sub_le pos law.K_pos (law.delay_pos now b) h_pos.le

end Springs

end ColonyLaw

end MicroSimulator
