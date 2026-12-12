module

public import MicroSimulator.Grid.Lattice /- Lattice, shift -/

/-!
# Sites and faces

A flow is computed with one pressure at each *site* of the grid and one velocity on each *face*.
The faces that carry the velocity component along an axis stand between two sites along that axis,
or between a site and the edge of the grid, so they form a lattice of their own, one longer along
the axis: the `x` faces of a grid of `4 × 3 × 2` sites are a lattice of `5 × 3 × 2`.

A face has a site below it and a site above it, unless it is at the edge of the grid, and a site
has along each axis a lower face and an upper face.
-/

@[expose] public section

namespace MicroSimulator

/-- **The shape of a grid**: its number of sites along each axis. -/
structure Shape where
  /-- the sites along `x` -/
  nx : ℕ
  /-- the sites along `y` -/
  ny : ℕ
  /-- the sites along `z` -/
  nz : ℕ
deriving DecidableEq, Repr

namespace Shape

variable (s : Shape)

/-- **The sites along an axis.** -/
def dim (axis : Fin 3) : ℕ :=
  match axis with
  | 0 => s.nx
  | 1 => s.ny
  | 2 => s.nz

/-- **The sites of the grid.** -/
abbrev Sites : Type := Lattice s.nx s.ny s.nz

/-- **The sites of the grid in order.** -/
def sites : List s.Sites :=
  (List.finRange _).flatMap fun x => (List.finRange _).flatMap fun y =>
    (List.finRange _).map fun z => (x, y, z)

/-- **The faces along an axis** of the lattice of one velocity component: one more than the
sites along the component's own axis, and as many as the sites across it. -/
def faceDim (component axis : Fin 3) : ℕ :=
  s.dim axis + if axis = component then 1 else 0

/-- **The faces of one velocity component**, a lattice of their own. -/
abbrev Faces (component : Fin 3) : Type :=
  Lattice (s.faceDim component 0) (s.faceDim component 1) (s.faceDim component 2)

/-- **The faces of the grid**, of all three velocity components. -/
abbrev Face : Type := (component : Fin 3) × s.Faces component

/-- **A step from a face** to the next face of its component, where there is one. -/
def step {s : Shape} (x : s.Face) (d : Lattice.Direction) : Option s.Face :=
  (Lattice.shift x.2 d.1 d.2).map (Sigma.mk x.1)

/-- **The faces of the grid in order.** -/
def faces : List s.Face :=
  (List.finRange 3).flatMap fun c => (List.finRange _).flatMap fun x =>
    (List.finRange _).flatMap fun y => (List.finRange _).map fun z => ⟨c, x, y, z⟩

/-- **Every face, and then every site**, in order. -/
def places : List (s.Face ⊕ s.Sites) := s.faces.map .inl ++ s.sites.map .inr

/-- A step from a face can be retraced. -/
theorem step_symm {s : Shape} {x y : s.Face} {axis : Fin 3} {up : Bool} :
    step x (axis, up) = some y ↔ step y (axis, !up) = some x := by
  obtain ⟨c, i⟩ := x
  obtain ⟨c', j⟩ := y
  simp only [step, Option.map_eq_some_iff, Sigma.mk.injEq]
  constructor <;> rintro ⟨k, moved, rfl, same⟩ <;> obtain rfl := eq_of_heq same
  · exact ⟨i, Lattice.shift_symm.mp moved, rfl, HEq.rfl⟩
  · exact ⟨j, Lattice.shift_symm.mpr moved, rfl, HEq.rfl⟩

/-- **The site at three coordinates**, if they lie in the grid. -/
def siteOf (coordinate : Fin 3 → ℕ) : Option s.Sites :=
  if inX : coordinate 0 < s.nx then
    if inY : coordinate 1 < s.ny then
      if inZ : coordinate 2 < s.nz then some (⟨_, inX⟩, ⟨_, inY⟩, ⟨_, inZ⟩) else none
    else none
  else none

/-- **The site below a face**, one coordinate lower along the face's own axis; none at the lower end
of the grid. -/
def lowerSite (component : Fin 3) (i : s.Faces component) : Option s.Sites :=
  if 0 < Lattice.coordinate i component then
    s.siteOf fun axis =>
      if axis = component then Lattice.coordinate i axis - 1 else Lattice.coordinate i axis
  else none

/-- **The site above a face**, at the face's own coordinates; none at the upper
end of the grid. -/
def upperSite (component : Fin 3) (i : s.Faces component) : Option s.Sites :=
  if Lattice.coordinate i component < s.dim component then s.siteOf (Lattice.coordinate i)
  else none

/-- **The lower face of a site** along an axis: the face of that axis's lattice with the site's
own coordinates. -/
def lowerFace (component : Fin 3) (i : s.Sites) : s.Faces component :=
  (⟨i.1.val, Nat.lt_add_right _ i.1.isLt⟩, ⟨i.2.1.val, Nat.lt_add_right _ i.2.1.isLt⟩,
    ⟨i.2.2.val, Nat.lt_add_right _ i.2.2.isLt⟩)

/-- **The upper face of a site** along an axis: one more along the axis than the lower face. -/
def upperFace (component : Fin 3) (i : s.Sites) : s.Faces component :=
  (⟨i.1.val + (if (0 : Fin 3) = component then 1 else 0), Nat.add_lt_add_right i.1.isLt _⟩,
    ⟨i.2.1.val + (if (1 : Fin 3) = component then 1 else 0), Nat.add_lt_add_right i.2.1.isLt _⟩,
    ⟨i.2.2.val + (if (2 : Fin 3) = component then 1 else 0), Nat.add_lt_add_right i.2.2.isLt _⟩)

section SitesOfFaces

variable (component : Fin 3) (t : s.Sites)

/-- **A site is above its lower face.** -/
theorem upperSite_lowerFace : s.upperSite component (s.lowerFace component t) = some t := by
  obtain ⟨⟨a, a_lt⟩, ⟨b, b_lt⟩, ⟨e, e_lt⟩⟩ := t
  fin_cases component <;> simp [upperSite, lowerFace, siteOf, Lattice.coordinate, dim, a_lt, b_lt,
    e_lt]

/-- **A site is below its upper face.** -/
theorem lowerSite_upperFace : s.lowerSite component (s.upperFace component t) = some t := by
  obtain ⟨⟨a, a_lt⟩, ⟨b, b_lt⟩, ⟨e, e_lt⟩⟩ := t
  fin_cases component <;> simp [lowerSite, upperFace, siteOf, Lattice.coordinate, a_lt, b_lt, e_lt]

/-- **A site is above exactly its lower face.** -/
theorem upperSite_eq_some {component : Fin 3} {i : s.Faces component} {t : s.Sites} :
    s.upperSite component i = some t ↔ i = s.lowerFace component t := by
  refine ⟨fun above => ?_, fun same => same ▸ s.upperSite_lowerFace component t⟩
  obtain ⟨⟨a, a_lt⟩, ⟨b, b_lt⟩, ⟨e, e_lt⟩⟩ := i
  unfold upperSite siteOf at above
  split_ifs at above
  obtain rfl := Option.some.inj above
  simp [lowerFace, Lattice.coordinate]

/-- **A site is below exactly its upper face.** -/
theorem lowerSite_eq_some {component : Fin 3} {i : s.Faces component} {t : s.Sites} :
    s.lowerSite component i = some t ↔ i = s.upperFace component t := by
  refine ⟨fun below => ?_, fun same => same ▸ s.lowerSite_upperFace component t⟩
  obtain ⟨⟨a, a_lt⟩, ⟨b, b_lt⟩, ⟨e, e_lt⟩⟩ := i
  unfold lowerSite siteOf at below
  split_ifs at below with pos
  obtain rfl := Option.some.inj below
  fin_cases component <;> simp [upperFace, Lattice.coordinate] at pos ⊢ <;> omega

end SitesOfFaces

end Shape

end MicroSimulator
