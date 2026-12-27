module

public import MicroSimulator.Coupling.Corners.FaceDefect /- Backs -/
public import MicroSimulator.Transport.Scheme.LaidLattice /- behind -/

/-!
# What lies behind the sides of a lattice

The transport of a signal asks what lies behind each side of a fluid site: another site, a port, or
a wall. The flow solver knows a grid by the faces that carry flow. Where the grid is laid over a
device and every face between two fluid sites is open, the two agree, `exists_backs`: the neighbor
on the lattice is behind the side, and at the edge of the grid the port in which the face lies.
-/

@[expose] public section

open MicroSimulator.Lattice (Direction shift)

/-- The unit interval. -/
local notation "I" => unitInterval

namespace MicroSimulator

/-- A step on the lattice changes one coordinate by one. -/
private theorem coordinate_shift {nx ny nz : ℕ} {a b : Lattice nx ny nz} {d : Direction}
    (step : shift a d.1 d.2 = some b) (j : Fin 3) : (Lattice.coordinate b j : ℤ) =
      Lattice.coordinate a j + if j = d.1 then if d.2 then 1 else -1 else 0 := by
  obtain ⟨a0, a1, a2⟩ := a
  obtain ⟨b0, b1, b2⟩ := b
  obtain ⟨axis, up⟩ := d
  fin_cases axis <;> cases up <;>
    simp only [shift, Option.map_eq_some_iff, finShift_eq_some, Prod.mk.injEq] at step <;>
    obtain ⟨k, moved, rfl, rfl, rfl⟩ := step <;> fin_cases j <;>
    simp [Lattice.coordinate] at moved ⊢ <;> omega

/-- **A step on the lattice moves every place of a site** by one spacing. -/
theorem placeIn_shift {nx ny nz : ℕ} {a b : Lattice nx ny nz} {d : Direction}
    (step : shift a d.1 d.2 = some b) (h : Fin 3 → ℝ) (o : ℝ³) (θ : Fin 3 → I) :
    placeIn h o (Lattice.coordinate b) θ =
      along (placeIn h o (Lattice.coordinate a) θ) d (h d.1) := by
  ext j
  have moved : (Lattice.coordinate b j : ℝ) = Lattice.coordinate a j +
      if j = d.1 then Difference.sign d else 0 := by
    have := congrArg (Int.cast : ℤ → ℝ) (coordinate_shift step j)
    push_cast at this
    exact this
  change o j + (Lattice.coordinate b j + (θ j : ℝ)) * h j =
    o j + (Lattice.coordinate a j + (θ j : ℝ)) * h j +
      Difference.sign d * h d.1 * (EuclideanSpace.single d.1 (1 : ℝ) : ℝ³) j
  rw [moved, PiLp.single_apply]
  split_ifs with same
  · rw [same]
    ring
  · ring

namespace FluidGrid

variable {σ : Type*} {device : Device σ} {axis : σ → Fin 3} {P : σ → ℝ} {g : FluidGrid ℝ}
  {o : ℝ³} {held : g.shape.Face → ℝ}

/-- **Two neighbors share a face.** -/
theorem sideOf_shift {a b : g.shape.Sites} {d : Direction}
    (step : shift a d.1 d.2 = some b) : g.sideOf b (d.1, !d.2) = g.sideOf a d := by
  obtain ⟨a0, a1, a2⟩ := a
  obtain ⟨b0, b1, b2⟩ := b
  obtain ⟨axis, up⟩ := d
  fin_cases axis <;> cases up <;>
    simp only [shift, Option.map_eq_some_iff, finShift_eq_some, Prod.mk.injEq] at step <;>
    obtain ⟨k, moved, rfl, rfl, rfl⟩ := step <;> simp at moved <;>
    simp [sideOf, Shape.upperFace, Shape.lowerFace, moved]

/-- Beside a face that is clear the neighbor is fluid. -/
private theorem fluid_of_isClear {a b : g.shape.Sites} {d : Direction}
    (step : shift a d.1 d.2 = some b) (clear : g.isClear (g.sideOf a d)) : g.fluid b := by
  rw [← sideOf_shift step] at clear
  obtain ⟨axis, up⟩ := d
  cases up <;> simp only [isClear, sideOf, Bool.not_true, Bool.not_false, ↓reduceIte,
    Bool.false_eq_true, Shape.upperSite_lowerFace, Shape.lowerSite_upperFace, Option.all_some,
    Bool.and_eq_true] at clear
  exacts [clear.1, clear.2]

/-- Where the lattice ends, so do the faces. -/
private theorem step_sideOf {a : g.shape.Sites} {d : Direction}
    (last : shift a d.1 d.2 = none) : Shape.step (g.sideOf a d) d = none := by
  refine Option.map_eq_none_iff.mpr (Option.eq_none_iff_forall_ne_some.mpr fun y next => ?_)
  obtain ⟨⟨a0, a0_lt⟩, ⟨a1, a1_lt⟩, ⟨a2, a2_lt⟩⟩ := a
  obtain ⟨axis, up⟩ := d
  obtain ⟨⟨k0, k0_lt⟩, ⟨k1, k1_lt⟩, ⟨k2, k2_lt⟩⟩ := y
  fin_cases axis <;> cases up <;>
    simp only [shift, Option.map_eq_some_iff, finShift_eq_some, Prod.mk.injEq] at next <;>
    obtain ⟨⟨k, k_lt⟩, moved, -⟩ := next <;>
    simp [shift, finShift, sideOf, Shape.upperFace, Shape.lowerFace, Shape.faceDim, Shape.dim]
      at last moved k_lt <;> omega

open Classical in
/-- **The sides of the sites of a grid that is laid over a device** have behind them what the device
has there, if every face between two fluid sites carries flow. -/
theorem exists_backs (laid : g.IsLaidOver o device axis P held)
    (opened : ∀ (a b : g.FluidSite) (d : Direction), shift a.1 d.1 d.2 = some b.1 →
      g.carries (g.sideFace a d)) :
    ∃ port : g.shape.Sites → Direction → Option σ,
      g.Backs o device (Lattice.behind (fun t => g.fluid t = true) port) := by
  let lies (a : g.shape.Sites) (d : Direction) (p : σ) : Prop :=
    g.carries (g.sideOf a d) = true ∧ ∀ θ, g.onFace o (g.sideOf a d) θ ∈ device.port p
  let port (a : g.shape.Sites) (d : Direction) : Option σ :=
    if some_port : ∃ p, lies a d p then some some_port.choose else none
  refine ⟨port, fun i j d there => ?_, fun i j d there => ?_, fun i d p there => ?_, fun i d => ?_⟩
  · exact placeIn_shift (Lattice.behind_eq_site.mp there) _ _
  · exact sideOf_shift (Lattice.behind_eq_site.mp there)
  · unfold Lattice.behind at there
    split at there
    · split_ifs at there
    · split at there
      · next p' found =>
        obtain rfl : p' = p := by simpa using there
        simp only [port] at found
        split_ifs at found with some_port
        obtain rfl := Option.some.inj found
        exact some_port.choose_spec.2
      · simp at there
  · unfold Lattice.behind
    split
    · next b step =>
      split_ifs with wet
      · simp [opened i ⟨b, wet⟩ d step]
      · simp only [iff_true]
        by_contra carries
        exact wet (fluid_of_isClear step (laid.clear _ ((Bool.not_eq_false _).mp carries)))
    · next last =>
      split
      · next p found =>
        simp only [port] at found
        split_ifs at found with some_port
        have := some_port.choose_spec.1
        simp only [reduceCtorEq, iff_false, Bool.not_eq_false]
        exact this
      · next none =>
        simp only [iff_true]
        by_contra carries
        obtain ⟨p, -, inside⟩ := laid.port (g.sideFace i d) d.2
          ((Bool.not_eq_false _).mp carries) (side_eq_none (step_sideOf last))
        have : ∃ p, lies i d p := ⟨p, (Bool.not_eq_false _).mp carries, inside⟩
        simp [port, this] at none

end FluidGrid

end MicroSimulator
