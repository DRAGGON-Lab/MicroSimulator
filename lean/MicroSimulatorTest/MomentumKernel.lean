import MicroSimulator.Flow.Scheme.Resolved.MomentumKernel

/-!
# The momentum kernel

The momentum kernel of the resolved solver and its stencil, used from outside the library.
-/

open MicroSimulator Matrix Lattice

/-- The momentum kernel is the stencil, on a field that vanishes where no flow is carried. -/
example {nx ny nz : ℕ} (faces : FaceLattice nx ny nz) (x : Lattice nx ny nz → ℝ)
    (vanishes : ∀ j, ¬ faces.active j → x j = 0) (i : Lattice nx ny nz) :
    faces.momentumValue x i = (faces.pressureGrid.stencil faces.e *ᵥ x) i :=
  FaceLattice.momentumValue_eq_stencil vanishes i

/-- The stencil is positive definite where every face reaches one that is held. -/
example {nx ny nz : ℕ} (faces : FaceLattice nx ny nz)
    (reaches : ∀ i, ∃ k,
      Relation.ReflTransGen (fun a b => 0 < faces.w a b) i k ∧ 0 < faces.e k) :
    (faces.pressureGrid.stencil faces.e).PosDef :=
  FaceLattice.posDef_stencil reaches

/-- The flow system of the kernel's stencil has the stencil as its momentum operator. -/
example {nx ny nz : ℕ} {ι : Type*} [Fintype ι] (faces : FaceLattice nx ny nz)
    (D : Matrix ι (Lattice nx ny nz) ℝ)
    (reaches : ∀ i, ∃ k,
      Relation.ReflTransGen (fun a b => 0 < faces.w a b) i k ∧ 0 < faces.e k) :
    (faces.staggeredGrid D reaches).A = faces.pressureGrid.stencil faces.e :=
  rfl

/-- A face's own coefficient is not negative, whatever the sign of the drag it is handed. -/
example {nx ny nz : ℕ} (faces : FaceLattice nx ny nz) (i : Lattice nx ny nz) : 0 ≤ faces.e i :=
  FaceLattice.e_nonneg i

/-- The walls of a face, as stated and as the kernel holds them, add up to the stated ones. -/
example {nx ny nz : ℕ} (h : Fin 3 → ℝ) (component : Fin 3)
    (active present : Lattice nx ny nz → Prop) [DecidablePred active] [DecidablePred present]
    (reach : Lattice nx ny nz → Direction → Option ℝ) (i : Lattice nx ny nz) :
    wallDrag h component active present reach i
        + ∑ d : Direction, hold component active present i d / h d.1 ^ 2 =
      ∑ d : Direction,
        match reach i d with
        | some θ => wallCoefficient θ (h d.1)
        | none => hold component active present i d / h d.1 ^ 2 :=
  wallDrag_add_sum_hold reach i

/-- The coefficient of a face with stated walls is its base drag and `1 / (θ h²)` a wall. -/
example {nx ny nz : ℕ} (component : Fin 3) (h : Fin 3 → ℝ)
    (active present : Lattice nx ny nz → Prop) [DecidablePred active] [DecidablePred present]
    (base : Lattice nx ny nz → ℝ) (reach : Lattice nx ny nz → Direction → Option ℝ)
    (h_pos : ∀ axis, 0 < h axis) (base_nonneg : ∀ i, 0 ≤ base i)
    (reach_pos : ∀ i d θ, reach i d = some θ → 0 < θ)
    (present_of_active : ∀ i, active i → present i) (i : Lattice nx ny nz) (active_i : active i) :
    (FaceLattice.ofWalls component h active present base reach h_pos base_nonneg reach_pos
        present_of_active).e i =
      base i + ∑ d : Direction,
        match reach i d with
        | some θ => wallCoefficient θ (h d.1)
        | none => hold component active present i d / h d.1 ^ 2 :=
  FaceLattice.e_ofWalls active_i

/-- A wall stated a spacing and a half from a face, where the kernel holds one half a spacing
away, lowers the drag the kernel is handed below zero. -/
example : (1 / (3 / 2 : ℝ) - 2) / 1 ^ 2 < 0 := by
  norm_num

/-- On a grid more than one site deep along every axis, the kernel sums over all six
directions. -/
example {nx ny nz : ℕ} (faces : FaceLattice nx ny nz)
    (deep : ∀ axis, siteCount nx ny nz faces.component axis ≠ 1) (x : Lattice nx ny nz → ℝ)
    (i : Lattice nx ny nz) :
    faces.momentumValue x i =
      if faces.active i then
        faces.drag i * x i - ∑ d : Direction, (faces.neighborValue x i d - x i) / faces.h d.1 ^ 2
      else 0 :=
  FaceLattice.momentumValue_of_deep deep x i

/-- On a grid more than one site deep along every axis, the weights are those of all six
directions. -/
example {nx ny nz : ℕ} (faces : FaceLattice nx ny nz)
    (deep : ∀ axis, siteCount nx ny nz faces.component axis ≠ 1) (i j : Lattice nx ny nz) :
    faces.w i j = ∑ d : Direction,
      if shift i d.1 d.2 = some j ∧ faces.active i ∧ faces.active j
        then 1 / faces.h d.1 ^ 2 else 0 :=
  FaceLattice.w_of_deep deep i j

/-- On a grid more than one site deep along every axis, a wall adds `2 / h²`, a held zero
`1 / h²`, and the end of the grid along the face's own axis nothing. -/
example {nx ny nz : ℕ} (faces : FaceLattice nx ny nz)
    (deep : ∀ axis, siteCount nx ny nz faces.component axis ≠ 1) (i : Lattice nx ny nz)
    (d : Direction) :
    faces.wallTerm i d =
      match shift i d.1 d.2 with
      | some j =>
        if faces.active j then 0
        else (if d.1 = faces.component then 1 else if faces.present j then 1 else 2)
          / faces.h d.1 ^ 2
      | none => if d.1 = faces.component then 0 else 2 / faces.h d.1 ^ 2 :=
  FaceLattice.wallTerm_of_deep deep i d

/-- With no stated walls, the drag the kernel is handed is the mean drag and the inertia. -/
example {nx ny nz : ℕ} (component : Fin 3) (h : Fin 3 → ℝ)
    (active present : Lattice nx ny nz → Prop) [DecidablePred active] [DecidablePred present]
    (base : Lattice nx ny nz → ℝ) (h_pos : ∀ axis, 0 < h axis) (base_nonneg : ∀ i, 0 ≤ base i)
    (present_of_active : ∀ i, active i → present i) (i : Lattice nx ny nz) :
    (FaceLattice.ofWalls component h active present base (fun _ _ => none) h_pos base_nonneg
        (fun _ _ _ stated => nomatch stated) present_of_active).drag i = base i :=
  FaceLattice.drag_ofWalls_of_no_reach i

/-- The faces of the `x` velocity on a grid of `2 × 1 × 2` sites form a lattice of `3 × 1 × 2`.
The grid is one site deep along `y`, and that axis contributes nothing: the kernel is the drag
and the differences along `x` and `z`, with no reflected wall on either side across `y`. -/
example (faces : FaceLattice 3 1 2) (along_x : faces.component = 0) (x : Lattice 3 1 2 → ℝ)
    (i : Lattice 3 1 2) (active_i : faces.active i) :
    faces.momentumValue x i =
      faces.drag i * x i
        - ((faces.neighborValue x i (0, true) - x i) / faces.h 0 ^ 2
          + (faces.neighborValue x i (0, false) - x i) / faces.h 0 ^ 2
          + ((faces.neighborValue x i (2, true) - x i) / faces.h 2 ^ 2
            + (faces.neighborValue x i (2, false) - x i) / faces.h 2 ^ 2)) := by
  simp [FaceLattice.momentumValue, active_i, along_x, siteCount, Fintype.sum_prod_type,
    Fin.sum_univ_three]

/-- On a grid of a single site every axis is one site deep, and the kernel is the drag alone. -/
example (faces : FaceLattice 2 1 1) (along_x : faces.component = 0) (x : Lattice 2 1 1 → ℝ)
    (i : Lattice 2 1 1) (active_i : faces.active i) :
    faces.momentumValue x i = faces.drag i * x i := by
  simp [FaceLattice.momentumValue, active_i, along_x, siteCount, Fintype.sum_prod_type,
    Fin.sum_univ_three]
