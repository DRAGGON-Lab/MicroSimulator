module

public import MicroSimulator.Growth.LoadResponse /- LoadResponse -/

/-!
# A length that yields to load

What grows is a cell's *length at rest* `R`. Under an axial load `F`, the cell is shorter than
that by what the load presses out of it,

  `L = R(1 - F / K)`,

where `K` is the *axial stiffness*, the stiffness of the cell's wall times its cross-section.
This is the elastic rod that Tuson and colleagues (2012) fitted to *E. coli* growing in gels.

The *compression* `R - L = RF / K` is part of a cell's state. A cell held by a wall keeps a load
that its compression carries, and a cell whose load is taken away recovers its length at rest.

## A step under load

A step of length `Δt` under the load `F` grows the length at rest by `Δt ρ f(F)`, for the nominal
rate `ρ` and the load response `f`, and leaves the cell shorter than that by its compression under
`F`. So growth never reverses, a stalled cell keeps its length at rest, and the length changes at
the rate

  `ρ f(F) - e (F - held)`,   `e = R / (K Δt)`,   `held = K C / R`,

where `C` is the compression as the step begins. This is the rate at which the contact problem
(`Mechanics.Contact.Complementarity`) lengthens a cell, so solving it for the loads advances the
growth of the cells as well.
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

/-! ## A step of growth under load -/

/-- **A cell that grows under load**, over a step of length `Δt`. -/
structure LoadedGrowth where
  /-- `R`, the length at rest as the step begins -/
  R : ℝ
  /-- `C`, the compression as the step begins -/
  C : ℝ
  /-- `K`, the axial stiffness -/
  K : ℝ
  /-- `ρ`, the nominal elongation rate -/
  ρ : ℝ
  /-- `f`, the response of growth to load -/
  f : LoadResponse
  /-- `Δt`, the length of the step -/
  Δt : ℝ
  /-- the cell has a length at rest -/
  R_pos : 0 < R
  /-- the cell is stiff -/
  K_pos : 0 < K
  /-- the cell elongates -/
  ρ_nonneg : 0 ≤ ρ
  /-- the step has a length -/
  Δt_pos : 0 < Δt

namespace LoadedGrowth

variable (cell : LoadedGrowth) {F : ℝ}

/-- **The length at rest after the step**, `R + Δt ρ f(F)`: only growth changes it. -/
noncomputable def R' (F : ℝ) : ℝ :=
  cell.R + cell.Δt * (cell.ρ * cell.f F)

/-- **The length after the step**: the new length at rest, less what the load presses out of the
length at rest that the step began with. -/
noncomputable def L' (F : ℝ) : ℝ :=
  cell.R' F - compression cell.R F cell.K

/-- **How fast the length yields** per unit of load, `R / (K Δt)`. -/
noncomputable def elastic : ℝ :=
  cell.R / (cell.K * cell.Δt)

/-- **The load the compression holds** as the step begins, `K C / R`. -/
noncomputable def held : ℝ :=
  cell.K * cell.C / cell.R

/-- **Growth never reverses, and never exceeds its nominal rate.** -/
theorem R'_mem (F_nonneg : 0 ≤ F) : cell.R' F ∈ Set.Icc cell.R (cell.R + cell.Δt * cell.ρ) := by
  have ρ_nonneg := cell.ρ_nonneg
  have Δt_pos := cell.Δt_pos
  have f_nonneg := cell.f.nonneg F F_nonneg
  have grown := mul_le_of_le_one_right ρ_nonneg (cell.f.le_one F F_nonneg)
  unfold R'
  exact ⟨le_add_of_nonneg_right (by positivity), by gcongr⟩

/-- **A stalled cell keeps its length at rest.** -/
theorem R'_of_stalled (stalled : cell.f F = 0) : cell.R' F = cell.R := by
  simp [R', stalled]

/-- **A stalled cell has exactly its length under load**, `R (1 - F / K)`. -/
theorem L'_of_stalled (stalled : cell.f F = 0) : cell.L' F = lengthUnderLoad cell.R F cell.K := by
  rw [L', cell.R'_of_stalled stalled, compression, sub_sub_cancel]

/-- **A cell freed of its load recovers its length at rest.** -/
theorem L'_zero : cell.L' 0 = cell.R' 0 := by
  simp [L', compression_eq]

/-- **The length changes at the rate `ρ f(F) - e (F - held)`**, for the rate of yield `e` and the
held load of the cell: the rate that the contact problem gives a cell under the load `F`. -/
theorem L'_sub (F : ℝ) :
    cell.L' F - (cell.R - cell.C) =
      cell.Δt * (cell.ρ * cell.f F - cell.elastic * (F - cell.held)) := by
  have R_ne := cell.R_pos.ne'
  have K_ne := cell.K_pos.ne'
  have Δt_ne := cell.Δt_pos.ne'
  unfold L' R' elastic held
  rw [compression_eq]
  field_simp
  ring

end LoadedGrowth

end MicroSimulator
