module

public import MicroSimulator.Growth.LoadResponse /- LoadResponse -/
public import Mathlib.Analysis.Calculus.Deriv.MeanValue /- monotoneOn_of_deriv_nonneg -/

/-!
# A length that yields to load

What grows is a cell's *length at rest* `R`. Under a steady axial load `F`, the cell comes to be
shorter than that by what the load presses out of it,

  `L = R / (1 + F / K)`,

where `K` is the *axial stiffness*, the stiffness of the cell's wall times its cross-section. At
small loads this is the elastic rod that Tuson and colleagues (2012) fitted to *E. coli* growing in
gels, which is shorter than `R` by the fraction `F / K`. No load presses a cell to nothing
(`lengthUnderLoad_pos`).

## The delay

The *compression* `C = R - L` is part of a cell's state, and follows the load with a delay `τ`,

  `dC/dt = (LF / K - C) / τ`,   `τ = ζ (L + 2r) / (12 K)`.

The delay is that of the fluid. A cell that shortens moves each part of itself towards its middle,
at a speed in proportion to how far from the middle the part is. For the drag `ζ` along the axis,
spread evenly, the drag on the shortening is the mean of the squares of these speeds, `ζ / 12`. It
is a few billionths of a second for a bacterium in water.

However short, the delay is what gives a cell one length. Were the length to follow the load at
once, a cell deep in a neighbour could have two (`TwoLengths`). With it, the
load is that of the length the cell has, and says only how fast the length changes. A compression
is never negative (`compression_nonneg`), and a cell that has a length keeps one
(`compression_lt_rest`).

## A step under load

A step of length `Δt` under the load `F` grows the length at rest by `Δt ρ f(F)`, for the nominal
rate `ρ` and the load response `f`. It takes the compression from `C` to the `C'` of an implicit
step of its law, `(C' - C) / Δt = (LF / K - C') / τ`, for the length `L` that the step began with.
So growth never reverses, a stalled cell keeps its length at rest, and the length changes at the
rate

  `ρ f(F) - e (F - held)`,   `e = L / (K (Δt + τ))`,   `held = K C / L`.

This is the rate at which the contact problem (`Complementarity`) lengthens a
cell, so solving it for the loads advances the growth of the cells as well.

A cell without a length holds no load, since a load presses out a multiple of the length there is.
It still recovers its compression, at the rate `C / (Δt + τ)` whatever its load
(`recoveryRate_sub`). That is also what `e held` is for a cell with a length
(`yieldPerLoad_mul_heldLoad`).
-/

@[expose] public section

namespace MicroSimulator

/-- **Length under a steady load**, `L = R / (1 + F / K)` for length at rest `R`, axial load `F`,
and axial stiffness `K`. -/
noncomputable def lengthUnderLoad (R F K : ℝ) : ℝ :=
  R / (1 + F / K)

/-- **Compression**, `R - L`: what the load presses out of the length at rest. -/
noncomputable def compression (R F K : ℝ) : ℝ :=
  R - lengthUnderLoad R F K

section Law

variable {R F K : ℝ}

/-- **Compression is the length times the load** over the stiffness, `R - L = LF / K`. -/
theorem compression_eq (F_nonneg : 0 ≤ F) (K_pos : 0 < K) :
    compression R F K = lengthUnderLoad R F K * F / K := by
  have : 0 < K + F := by positivity
  unfold compression lengthUnderLoad
  field_simp
  ring

/-- **A cell without load has its length at rest.** -/
theorem lengthUnderLoad_zero : lengthUnderLoad R 0 K = R := by
  simp [lengthUnderLoad]

/-- **No load presses a cell to nothing.** -/
theorem lengthUnderLoad_pos (R_pos : 0 < R) (F_nonneg : 0 ≤ F) (K_pos : 0 < K) :
    0 < lengthUnderLoad R F K := by
  unfold lengthUnderLoad
  positivity

/-- **A load never lengthens a cell.** -/
theorem lengthUnderLoad_le (R_nonneg : 0 ≤ R) (F_nonneg : 0 ≤ F) (K_pos : 0 < K) :
    lengthUnderLoad R F K ≤ R :=
  div_le_self R_nonneg (le_add_of_nonneg_right (div_nonneg F_nonneg K_pos.le))

/-- **A cell is shorter by at most the fraction `F / K`**, which is what the elastic rod of small
loads gives. -/
theorem le_lengthUnderLoad (R_nonneg : 0 ≤ R) (F_nonneg : 0 ≤ F) (K_pos : 0 < K) :
    R * (1 - F / K) ≤ lengthUnderLoad R F K := by
  have ratio_nonneg : 0 ≤ F / K := div_nonneg F_nonneg K_pos.le
  unfold lengthUnderLoad
  rw [le_div_iff₀ (by positivity)]
  nlinarith [mul_nonneg R_nonneg (sq_nonneg (F / K))]

end Law

/-! ## The delay, and a step of growth under load -/

section Definitions

variable {K : Type*} [Mul K] [Div K]

/-- **The delay** with which a cell of full length `L` follows its load, `ζ L / (12 K)`, for the
drag `ζ` of the fluid along its axis and the axial stiffness `K`. -/
def yieldDelay [OfNat K 12] (ζ L stiffness : K) : K := ζ * L / (12 * stiffness)

/-- **How fast a compression follows its load**, `(LF / K - C) / τ`, for the length `L`, the
compression `C`, the load `F`, the axial stiffness `K`, and the delay `τ`. -/
def yieldRate [Sub K] (L C F stiffness τ : K) : K := (L * F / stiffness - C) / τ

/-- **How fast a length yields** per unit of load over a step of length `Δt`, `L / (K (Δt + τ))`,
for the length `L` as the step begins, the axial stiffness `K`, and the delay `τ`. -/
def yieldPerLoad [Add K] (L stiffness Δt τ : K) : K := L / (stiffness * (Δt + τ))

/-- **The load a compression holds**, `K C / L`. -/
def heldLoad (L C stiffness : K) : K := stiffness * C / L

/-- **How fast a compression recovers** over a step of length `Δt`, `C / (Δt + τ)`. -/
def recoveryRate [Add K] (C Δt τ : K) : K := C / (Δt + τ)

/-- **What a step leaves of the compression**: how far the length at rest `R'` after the step
exceeds the length `L'`. A length beyond the length at rest is no compression. -/
def remainingCompression [Zero K] [Sub K] [Max K] (R' L' : K) : K := max (R' - L') 0

end Definitions

/-! ## A compression in time -/

section Delay

variable {K : ℝ}

/-- A quantity that rises wherever it is negative, and starts as nothing less than zero, is never
negative. -/
theorem nonneg_of_rises {x x' : ℝ → ℝ} (law : ∀ t, 0 ≤ t → HasDerivAt x (x' t) t)
    (rises : ∀ t, 0 ≤ t → x t < 0 → 0 ≤ x' t) (start : 0 ≤ x 0) {t : ℝ} (t_nonneg : 0 ≤ t) :
    0 ≤ x t := by
  by_contra! below
  have cont : ContinuousOn x (Set.Icc 0 t) := fun s s_mem =>
    (law s s_mem.1).continuousAt.continuousWithinAt
  -- the last time at which the quantity is not negative
  let good := Set.Icc 0 t ∩ x ⁻¹' Set.Ici 0
  have closed : IsClosed good := cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have compact : IsCompact good := isCompact_Icc.of_isClosed_subset closed Set.inter_subset_left
  obtain ⟨s, ⟨s_mem, s_good⟩, last⟩ := compact.exists_isGreatest ⟨0, ⟨le_rfl, t_nonneg⟩, start⟩
  have after : ∀ u ∈ Set.Ioc s t, x u < 0 := fun u u_mem => by
    by_contra! u_good
    exact absurd (last ⟨⟨s_mem.1.trans u_mem.1.le, u_mem.2⟩, u_good⟩) (not_le.mpr u_mem.1)
  have mono : MonotoneOn x (Set.Icc s t) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc s t)
      (cont.mono (Set.Icc_subset_Icc_left s_mem.1)) (fun u u_mem => ?_) fun u u_mem => ?_
    all_goals rw [interior_Icc] at u_mem
    · exact (law u (s_mem.1.trans u_mem.1.le)).differentiableAt.differentiableWithinAt
    · rw [(law u (s_mem.1.trans u_mem.1.le)).deriv]
      exact rises u (s_mem.1.trans u_mem.1.le) (after u ⟨u_mem.1, u_mem.2.le⟩)
  have := mono ⟨le_rfl, s_mem.2⟩ ⟨s_mem.2, le_rfl⟩ s_mem.2
  have s_nonneg : 0 ≤ x s := s_good
  linarith

/-- **A compression is never negative**: no load leaves a cell longer than it is at rest. -/
theorem compression_nonneg (K_pos : 0 < K) {L C F τ : ℝ → ℝ} (L_nonneg : ∀ t, 0 ≤ t → 0 ≤ L t)
    (F_nonneg : ∀ t, 0 ≤ t → 0 ≤ F t) (τ_pos : ∀ t, 0 ≤ t → 0 < τ t)
    (law : ∀ t, 0 ≤ t → HasDerivAt C (yieldRate (L t) (C t) (F t) K (τ t)) t) (start : 0 ≤ C 0)
    {t : ℝ} (t_nonneg : 0 ≤ t) : 0 ≤ C t :=
  nonneg_of_rises law (fun s s_nonneg negative => div_nonneg (by
    have := div_nonneg (mul_nonneg (L_nonneg s s_nonneg) (F_nonneg s s_nonneg)) K_pos.le
    linarith) (τ_pos s s_nonneg).le) start t_nonneg

/-- **A cell that has a length keeps one**: the compression stays below the length at rest, which
growth never lowers. -/
theorem compression_lt_rest (K_pos : 0 < K) {R R' C F τ : ℝ → ℝ} (R_pos : ∀ t, 0 ≤ t → 0 < R t)
    (F_nonneg : ∀ t, 0 ≤ t → 0 ≤ F t) (τ_pos : ∀ t, 0 ≤ t → 0 < τ t)
    (grows : ∀ t, 0 ≤ t → HasDerivAt R (R' t) t) (R'_nonneg : ∀ t, 0 ≤ t → 0 ≤ R' t)
    (law : ∀ t, 0 ≤ t → HasDerivAt C (yieldRate (R t - C t) (C t) (F t) K (τ t)) t)
    (start : C 0 < R 0) {t : ℝ} (t_nonneg : 0 ≤ t) : C t < R t := by
  have length (s : ℝ) (s_nonneg : 0 ≤ s) := (grows s s_nonneg).sub (law s s_nonneg)
  -- a cell without a length would lengthen
  have lengthens (s : ℝ) (s_nonneg : 0 ≤ s) (gone : R s - C s ≤ 0) :
      0 < R' s - yieldRate (R s - C s) (C s) (F s) K (τ s) := by
    have pressed : (R s - C s) * F s / K ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg gone (F_nonneg s s_nonneg)) K_pos.le
    have rest := R_pos s s_nonneg
    have falls : yieldRate (R s - C s) (C s) (F s) K (τ s) < 0 :=
      div_neg_of_neg_of_pos (by linarith) (τ_pos s s_nonneg)
    have := R'_nonneg s s_nonneg
    linarith
  have nonneg {s : ℝ} (s_nonneg : 0 ≤ s) : 0 ≤ R s - C s :=
    nonneg_of_rises (x := fun s => R s - C s) length
      (fun s s_nonneg negative => (lengthens s s_nonneg negative.le).le) (by linarith) s_nonneg
  rcases (nonneg t_nonneg).eq_or_lt with gone | has
  · exfalso
    have t_pos : 0 < t := t_nonneg.lt_of_ne fun zero => by
      rw [← zero] at gone
      linarith
    have least : IsLocalMin (fun s => R s - C s) t := by
      filter_upwards [Ioi_mem_nhds t_pos] with s s_pos
      rw [← gone]
      exact nonneg (Set.mem_Ioi.mp s_pos).le
    exact (lengthens t t_nonneg gone.ge).ne' (least.hasDerivAt_eq_zero (length t t_nonneg))
  · linarith

/-- **A compression rests where its load holds it**: at the length under a steady load. -/
theorem yieldRate_eq_zero_iff {R C F τ : ℝ} (F_nonneg : 0 ≤ F) (K_pos : 0 < K) (τ_pos : 0 < τ) :
    yieldRate (R - C) C F K τ = 0 ↔ R - C = lengthUnderLoad R F K := by
  have : 0 < K + F := by positivity
  have ratio : 1 + F / K ≠ 0 := by positivity
  unfold yieldRate lengthUnderLoad
  rw [div_eq_zero_iff, or_iff_left τ_pos.ne', eq_div_iff ratio]
  constructor <;> intro h <;> linear_combination h

end Delay

/-- **What a cell yields by from the load that it holds** is the recovery of its compression. -/
theorem yieldPerLoad_mul_heldLoad {L C K Δt τ : ℝ} (L_ne : L ≠ 0) (K_ne : K ≠ 0) :
    yieldPerLoad L K Δt τ * heldLoad L C K = recoveryRate C Δt τ := by
  unfold yieldPerLoad heldLoad recoveryRate
  rw [div_mul_div_comm, show L * (K * C) = C * (K * L) by ring,
    show K * (Δt + τ) * L = (Δt + τ) * (K * L) by ring,
    mul_div_mul_right _ _ (mul_ne_zero K_ne L_ne)]

/-- **A cell without a length recovers whatever its load**: the recovery is an implicit step of the
law of its compression. -/
theorem recoveryRate_sub {C K Δt τ : ℝ} (F : ℝ) (τ_pos : 0 < τ) (Δt_pos : 0 < Δt) :
    -(Δt * recoveryRate C Δt τ) = Δt * yieldRate 0 (C - Δt * recoveryRate C Δt τ) F K τ := by
  have τ_ne := τ_pos.ne'
  have : Δt + τ ≠ 0 := (add_pos Δt_pos τ_pos).ne'
  unfold recoveryRate yieldRate
  rw [zero_mul, zero_div]
  field_simp
  ring

/-- **A cell that grows under load**, over a step of length `Δt`. -/
structure LoadedGrowth where
  /-- `L`, the length as the step begins -/
  L : ℝ
  /-- `C`, the compression as the step begins -/
  C : ℝ
  /-- `K`, the axial stiffness -/
  K : ℝ
  /-- `τ`, the delay with which the length follows the load -/
  τ : ℝ
  /-- `ρ`, the nominal elongation rate -/
  ρ : ℝ
  /-- `f`, the response of growth to load -/
  f : LoadResponse
  /-- `Δt`, the length of the step -/
  Δt : ℝ
  /-- the cell has a length -/
  L_pos : 0 < L
  /-- the cell is stiff -/
  K_pos : 0 < K
  /-- the cell takes time to shorten -/
  τ_pos : 0 < τ
  /-- the cell elongates -/
  ρ_nonneg : 0 ≤ ρ
  /-- the step has a length -/
  Δt_pos : 0 < Δt

namespace LoadedGrowth

variable (cell : LoadedGrowth) {F : ℝ}

/-- `R`, the length at rest as the step begins -/
noncomputable def R : ℝ := cell.L + cell.C

/-- **The length at rest after the step**, `R + Δt ρ f(F)`: only growth changes it. -/
noncomputable def R' (F : ℝ) : ℝ :=
  cell.R + cell.Δt * (cell.ρ * cell.f F)

/-- **The compression after the step**, between that before and what the load would press out of the
length that the step began with. -/
noncomputable def C' (F : ℝ) : ℝ :=
  (cell.τ * cell.C + cell.Δt * (cell.L * F / cell.K)) / (cell.Δt + cell.τ)

/-- **The length after the step**: the new length at rest less the new compression. -/
noncomputable def L' (F : ℝ) : ℝ :=
  cell.R' F - cell.C' F

/-- **How fast the length yields** per unit of load, `L / (K (Δt + τ))`. -/
noncomputable def elastic : ℝ :=
  yieldPerLoad cell.L cell.K cell.Δt cell.τ

/-- **The load the compression holds** as the step begins, `K C / L`. -/
noncomputable def held : ℝ :=
  heldLoad cell.L cell.C cell.K

/-- **The held load is the one under which the cell has its length.** -/
theorem lengthUnderLoad_held (C_nonneg : 0 ≤ cell.C) :
    lengthUnderLoad cell.R cell.held cell.K = cell.L := by
  have L_pos := cell.L_pos
  have K_pos := cell.K_pos
  have : cell.L + cell.C ≠ 0 := by positivity
  unfold lengthUnderLoad R held heldLoad
  field_simp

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

/-- **The compression follows its law**, in an implicit step: it changes at the rate that the law
gives for the compression after the step. -/
theorem C'_sub (F : ℝ) :
    cell.C' F - cell.C = cell.Δt * yieldRate cell.L (cell.C' F) F cell.K cell.τ := by
  have K_ne := cell.K_pos.ne'
  have τ_ne := cell.τ_pos.ne'
  have : cell.Δt + cell.τ ≠ 0 := (add_pos cell.Δt_pos cell.τ_pos).ne'
  unfold C' yieldRate
  field_simp
  ring

/-- **A stalled cell that bears the load it holds stays as it is.** -/
theorem L'_of_stalled (stalled : cell.f cell.held = 0) : cell.L' cell.held = cell.L := by
  have L_ne := cell.L_pos.ne'
  have K_ne := cell.K_pos.ne'
  have : cell.Δt + cell.τ ≠ 0 := (add_pos cell.Δt_pos cell.τ_pos).ne'
  rw [L', cell.R'_of_stalled stalled, R, C', held, heldLoad]
  field_simp
  ring

/-- **A cell freed of its load recovers**: a step leaves the share `τ / (Δt + τ)` of its
compression. -/
theorem C'_zero : cell.C' 0 = cell.τ / (cell.Δt + cell.τ) * cell.C := by
  unfold C'
  rw [mul_zero, zero_div, mul_zero, add_zero, mul_div_right_comm]

/-- **The length changes at the rate `ρ f(F) - e (F - held)`**, for the rate of yield `e` and the
held load of the cell: the rate that the contact problem gives a cell under the load `F`. -/
theorem L'_sub (F : ℝ) :
    cell.L' F - cell.L = cell.Δt * (cell.ρ * cell.f F - cell.elastic * (F - cell.held)) := by
  have L_ne := cell.L_pos.ne'
  have K_ne := cell.K_pos.ne'
  have : cell.Δt + cell.τ ≠ 0 := (add_pos cell.Δt_pos cell.τ_pos).ne'
  unfold L' R' C' R elastic held yieldPerLoad heldLoad
  field_simp
  ring

/-- **What a step leaves of the compression** is the compression of its law. -/
theorem remainingCompression_eq (C_nonneg : 0 ≤ cell.C) (F_nonneg : 0 ≤ F) :
    remainingCompression (cell.R' F) (cell.L' F) = cell.C' F := by
  have L_pos := cell.L_pos
  have K_pos := cell.K_pos
  have τ_pos := cell.τ_pos
  have Δt_pos := cell.Δt_pos
  have compressed : 0 ≤ cell.C' F := by
    unfold C'
    positivity
  unfold remainingCompression L'
  rw [sub_sub_cancel, max_eq_left compressed]

end LoadedGrowth

end MicroSimulator
