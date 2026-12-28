module

public import MicroSimulator.Convergence.Grip /- suits_device, free_subset_motions -/
public import MicroSimulator.Coupling.Exchange.TestedSolve /- exists_tested_le -/
public import MicroSimulator.Convergence.Record /- heldAt, broughtAt -/
public import MicroSimulator.WellPosedness.Equations.InRange /- hasWays_of_isCovered -/

/-!
# A tolerance on each solve is enough

A run of a document has to solve its flow with small errors, and two of them count by the pressures
that the solve itself finds, `Model.IsRunBy.leaks` and `Model.IsRunBy.laid`. A solver cannot
promise this by a tolerance on each of its solves alone, unless these pressures have a bound.

They do in every document that passes the check. It asks that fluid gets through from each port that
states a speed to one that holds a pressure, and so each speed takes a pressure that does not grow
as the grid is refined. The conditions of a run then follow from the tests of the solver, with one
number for all grids, `Model.exists_tested_le`.
-/

@[expose] public section

open MeasureTheory Set

namespace MicroSimulator.Model

open Document

variable {model : Model}

/-- **What a run asks of a flow follows from the tests of its solves**, in every document that
passes the check: that the forces balance, that the ports hold or bring in what they state, and that
hardly any fluid is lost. All three are at most a number `L` times the tolerance `δ`. -/
theorem exists_tested_le (sound : model.isSound) (covered : model.isCovered)
    (faces : model.environment.device.facesOneWay) {H B : ℝ} (H_pos : 0 < H) (B_nonneg : 0 ≤ B) :
    ∃ L ≥ 1, ∃ δ₀ > 0, ∀ {g : FluidGrid ℝ} {o : ℝ³} {now : model.Statement} {P : ℕ → ℝ}
      {held U : g.shape.Face → ℝ} {drag Q : g.shape.Sites → ℝ}
      {push : Fin 3 → g.shape.Sites → ℝ} {δ : ℝ}, 0 ≤ δ → δ ≤ δ₀ → ∑ a, g.h a ≤ δ₀ →
        (∀ a, 0 < g.h a) → g.IsLaidOver o model.device model.environment.device.portAxes P held →
        (model.grip = .clings → ∃ a, g.IsSheltered a ∧ (g.shape.dim a + 1) * g.h a ≤ H) →
        (∀ t, g.fluid t → drag t ∈ Icc 0 B) → (∀ a t, g.fluid t → |push a t| ≤ B) →
        (∀ i, |(((model.environment.viscosity : ℚ) : ℝ)⁻¹ • heldAt now.1) i| ≤ B) →
        (∀ i, |broughtAt now.1 i| ≤ B) →
        g.IsTested model.grip o model.device model.stating
          (((model.environment.viscosity : ℚ) : ℝ)⁻¹ • heldAt now.1) (broughtAt now.1)
            drag push held δ P U Q →
          g.Balances model.grip o drag push held (L * δ) U Q ∧
            g.IsDriven o model.device model.stating
              (((model.environment.viscosity : ℚ) : ℝ)⁻¹ • heldAt now.1) (broughtAt now.1)
                P (L * δ) U ∧ g.leak U Q ≤ L * δ := by
  have opens := opensApart_of_isSound sound
  have fit := isFit_device opens faces
  obtain ⟨L, L_ge, δ₀, δ₀_pos, all⟩ := Grip.exists_tested_le (T := model.stating)
    (suits_device opens faces) finite_ports model.isCompact_port fit.isBounded
      (fun _ _ ne => disjoint_ports sound ne) fit.liesAcross (fun i i_mem => by
        obtain ⟨W, enters⟩ := admits_of_hasWays opens (hasWays_of_isCovered covered) i_mem
        exact ⟨W.1, free_subset_motions W.2, enters⟩) H_pos B_nonneg
  exact ⟨L, L_ge, δ₀, δ₀_pos, all⟩

end MicroSimulator.Model
