module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic /- ℝ as an ordered field -/

/-!
# A length that yields to load

What grows is a cell's *length at rest* `R`. Under an axial load `F`, the cell is shorter than
that by what the load presses out of it,

  `L = R(1 - F / K)`,

where `K` is the *axial stiffness*, the stiffness of the cell's wall times its cross-section.
This is the elastic rod that Tuson and colleagues (2012) fitted to *E. coli* growing in gels.

The *compression* `R - L = RF / K` is part of a cell's state. A cell held by a wall keeps a load
that its compression carries, and a cell whose load is taken away recovers its length at rest.
-/

@[expose] public section

namespace MicroSimulator

/-- **Length under load** (Tuson et al. 2012), `L = R(1 - F / K)` for length at rest `R`, axial
load `F`, and axial stiffness `K`. -/
noncomputable def lengthUnderLoad (R F K : ℝ) : ℝ :=
  R * (1 - F / K)

/-- **Compression**, `R - L`: what the load presses out of the length at rest. -/
noncomputable def compression (R F K : ℝ) : ℝ :=
  R - lengthUnderLoad R F K

variable {R F K : ℝ}

/-- **Compression is proportional to load**, `R - L = RF / K`. -/
theorem compression_eq : compression R F K = R * F / K := by
  unfold compression lengthUnderLoad
  ring

/-- **A cell without load has its length at rest.** -/
theorem lengthUnderLoad_zero : lengthUnderLoad R 0 K = R := by
  simp [lengthUnderLoad]

/-- **A load never lengthens a cell.** -/
theorem lengthUnderLoad_le (R_nonneg : 0 ≤ R) (F_nonneg : 0 ≤ F) (K_pos : 0 < K) :
    lengthUnderLoad R F K ≤ R := by
  have ratio_nonneg : 0 ≤ F / K := div_nonneg F_nonneg K_pos.le
  unfold lengthUnderLoad
  nlinarith

end MicroSimulator
