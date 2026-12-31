module

public import MicroSimulator.Coupling.Exchange.TestedSolve /- IsTested -/
public import MicroSimulator.Flow.Ports.Solvable /- exists_flow -/

/-!
# Some flow passes the tests of a solve

A solve ends when what it has found passes the tests of `FluidGrid.IsTested`. This module shows that
something does, at any tolerance and on every fine grid that is laid over the device: the exact
answer of the equations, `Grip.exists_tested`. It loses no volume at all. Where the fluid slips
along the side walls the solve takes one depth for each site, and this has to be near the depth
everywhere in the site, but for a few sites.
-/

@[expose] public section

open MeasureTheory Set Matrix

namespace MicroSimulator

variable {σ : Type*} {device : Device σ} {axis : σ → Fin 3} {T : Finset σ}

/-- **A grid follows the depth** up to `δ` where the fluid slips: the gap resists the fluid
everywhere in a site nearly as it does at one place in it, but in a volume of at most `δ`. The depth
jumps at the edge of a wall that hangs from the ceiling, and a site may lie across it. -/
def Grip.IsFollowed (grip : Grip) (g : FluidGrid ℝ) (o : ℝ³) (δ : ℝ) : Prop :=
  match grip with
  | .clings => True
  | .slips gap => ∃ y : g.shape.Sites → ℝ³, (∀ t, y t ∈ g.tile o t) ∧
    g.Follows o gap (fun t => gap (y t)) δ δ

/-- A grid that follows the depth closely follows it loosely. -/
theorem Grip.IsFollowed.mono {grip : Grip} {g : FluidGrid ℝ} {o : ℝ³} {δ δ' : ℝ}
    (followed : grip.IsFollowed g o δ) (le : δ ≤ δ') : grip.IsFollowed g o δ' := by
  cases grip with
  | clings => trivial
  | slips gap =>
    obtain ⟨y, y_mem, follows⟩ := followed
    exact ⟨y, y_mem, follows.mono le le⟩

/-- **Some flow passes the tests of a solve** on every fine grid, whatever is stated at the ports
and whatever the cells do to the fluid, at every tolerance that the grid can follow. It loses no
volume. -/
theorem Grip.exists_tested [DecidableEq σ] {grip : Grip} (suits : grip.Suits device axis)
    (few : {i | (device.port i).Nonempty}.Finite) (closed : ∀ i, IsCompact (device.port i))
    (apart : ∀ i k, i ≠ k → Disjoint (device.port i) (device.port k))
    (through : ∀ i ∈ T, ∃ V ∈ grip.motions device,
      ∀ k ∈ T, device.entering k V.fst = (Pi.single i 1 : σ → ℝ) k) :
    ∃ δ₀ > 0, ∀ {g : FluidGrid ℝ} {o : ℝ³} {stated asked P₀ : σ → ℝ} {held₀ : g.shape.Face → ℝ}
      {drag : g.shape.Sites → ℝ} {push : Fin 3 → g.shape.Sites → ℝ} {δ : ℝ}, 0 ≤ δ →
      (∀ a, 0 < g.h a) → ∑ a, g.h a ≤ δ₀ → g.IsLaidOver o device axis P₀ held₀ →
      (grip = .clings → ∃ a, g.IsSheltered a) → grip.IsFollowed g o δ → (∀ t, 0 ≤ drag t) →
        ∃ P held U Q, g.IsLaidOver o device axis P held ∧
          g.IsTested grip o device T stated asked drag push held δ P U Q ∧ g.D *ᵥ U = 0 := by
  have entered := grip.exists_entering suits through
  let F : Finset σ := few.toFinset ∪ T
  have none (i : σ) (i_notMem : i ∉ F) : device.port i = ∅ :=
    not_nonempty_iff_eq_empty.mp fun some =>
      i_notMem (Finset.mem_union_left _ (by simpa using some))
  obtain ⟨δ₀, δ₀_pos, brought⟩ := FluidGrid.exists_brings (T := T) none closed apart entered
  refine ⟨δ₀, δ₀_pos, fun {g o stated asked P₀ held₀ drag push δ} δ_nonneg h_pos h_le laid sheltered
    followed drag_nonneg => ?_⟩
  have some := brought laid.toFills h_pos h_le asked
  have room (P : σ → ℝ) : 0 ≤ 1 + ∑ i ∈ T, |P i| :=
    add_nonneg zero_le_one (Finset.sum_nonneg fun i _ => abs_nonneg _)
  have wide (a : Fin 3) : 0 < g.shape.dim a := one_pos.trans (laid.deep a)
  -- it is enough to solve for a resistance
  have solved {M : Matrix g.shape.Face g.shape.Face ℝ} (posDef : M.PosDef)
      (idle : ∀ x, g.carries x = false → ∀ u, (M *ᵥ u) x = u x) :=
    laid.toFills.exists_flow h_pos none apart Finset.subset_union_right posDef idle stated some
      fun x => g.onFaces grip (push x.1) x
  have tested {P : σ → ℝ} {U : g.shape.Face → ℝ} {Q : g.shape.Sites → ℝ}
      (holds : ∀ i ∉ T, P i = stated i) (conserves : g.D *ᵥ U = 0)
      (brings : ∀ i ∈ T, g.inflow o device i U = asked i) :
      (∀ i ∉ T, |P i - stated i| ≤ δ) ∧
        (∀ i ∈ T, |g.inflow o device i U - asked i| ≤ δ * (1 + ∑ i ∈ T, |P i|)) ∧
          g.leak U Q ≤ δ * (1 + ∑ i ∈ T, |P i|) ^ 2 := by
    refine ⟨fun i i_notMem => ?_, fun i i_mem => ?_, ?_⟩
    · rwa [holds i i_notMem, sub_self, abs_zero]
    · rw [brings i i_mem, sub_self, abs_zero]
      exact mul_nonneg δ_nonneg (room P)
    · have kept : g.leak U Q = 0 := by simp [FluidGrid.leak, conserves]
      rw [kept]
      exact mul_nonneg δ_nonneg (sq_nonneg _)
  cases grip with
  | clings =>
    obtain ⟨a, sheltered⟩ := sheltered rfl
    have dragged (x : g.shape.Face) : 0 ≤ g.meanBeside drag x := by
      unfold FluidGrid.meanBeside
      split
      · exact div_nonneg (add_nonneg (drag_nonneg _) (drag_nonneg _)) zero_le_two
      · exact drag_nonneg _
      · exact drag_nonneg _
      · exact le_rfl
    obtain ⟨P, held, U, Q, fills, holds, idle, balance, conserves, brings⟩ :=
      solved (sheltered.posDef_A h_pos dragged) fun x closed u =>
        FluidGrid.A_mulVec_of_not_carries closed u
    obtain ⟨holds, brings, leaks⟩ := tested (Q := Q) holds conserves brings
    refine ⟨P, held, U, Q, { laid with toFills := fills }, ⟨idle, fun x carries => ?_, holds,
      brings, leaks⟩, conserves⟩
    rw [balance x carries]
    refine (abs_eq_zero.mpr (sub_self _)).trans_le (mul_nonneg δ_nonneg (room P))
  | slips gap =>
    obtain ⟨-, -, least, most, least_pos, gap_mem⟩ := suits
    obtain ⟨y, y_mem, follows⟩ := followed
    let γ (t : g.shape.Sites) : ℝ := gap (y t)
    let r (x : g.shape.Face) : ℝ := if g.carries x then g.halvesBeside (γ + drag) x else 1
    have r_pos (x : g.shape.Face) : 0 < r x := by
      by_cases carries : g.carries x
      swap
      · exact one_pos.trans_eq (ite_eq_right carries).symm
      rw [show r x = _ from ite_eq_left carries]
      have half := FluidGrid.half_le_halvesBeside wide (laid.clear x carries)
      have side (s : Option g.shape.Sites) :
          least * (s.filter g.fluid).elim 0 1 ≤ (s.filter g.fluid).elim 0 (γ + drag) := by
        cases s with
        | none => simp
        | some t =>
          by_cases fluid : g.fluid t
          · have := (gap_mem _ (laid.inside t fluid (y_mem t))).1
            simpa [Option.filter, fluid, γ] using this.trans
              (le_add_of_nonneg_right (drag_nonneg t))
          · simp [Option.filter, fluid]
      unfold FluidGrid.halvesBeside at half ⊢
      have below := side (g.shape.lowerSite x.1 x.2)
      have above := side (g.shape.upperSite x.1 x.2)
      nlinarith
    obtain ⟨P, held, U, Q, fills, holds, idle, balance, conserves, brings⟩ :=
      solved (posDef_diagonal_iff.mpr r_pos) fun x closed u => by
        rw [mulVec_diagonal, show r x = 1 from ite_eq_right (by simp [closed]), one_mul]
    obtain ⟨holds, brings, leaks⟩ := tested (Q := Q) holds conserves brings
    refine ⟨P, held, U, Q, { laid with toFills := fills }, ⟨idle, ⟨γ, follows,
      fun x carries => ?_⟩, holds, brings, leaks⟩, conserves⟩
    have law := balance x carries
    rw [Pi.add_apply, mulVec_diagonal, show r x = _ from ite_eq_left carries] at law
    rw [law]
    exact (abs_eq_zero.mpr (sub_self _)).trans_le (mul_nonneg δ_nonneg (room P))

end MicroSimulator
