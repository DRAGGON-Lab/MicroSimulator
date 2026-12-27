module

public import MicroSimulator.Transport.Scheme.Laid /- IsLaid -/
public import MicroSimulator.Transport.Scheme.Limited /- limitedRate -/

/-!
# The limited scheme is the upwind scheme with less diffusion

The upwind scheme spreads a solute more than the flow does, because each face carries what is in the
site behind it. The limited scheme takes back some of this. Its face value lies between the
concentrations `c_i` upwind and `c_j` downwind, so it is `c_i + θ (c_j - c_i)` for a share `θ`
between zero and one. What it carries beyond the upwind scheme is therefore `θ w (c_j - c_i)`, and
this has the form of a diffusive flux that runs uphill.

So whatever concentrations a step of the limited scheme ends with, they are those of a step of the
upwind scheme in which a face with the velocity `w` and the spacing `h` has the diffusivity
`D - θ |w| h` in place of `D`, `IsLaid.exists_limited`. The share depends on the concentrations, but
the diffusivity is off by at most `|w| h` for all of them. This goes to zero with the spacing. A
theorem about the upwind scheme that allows a small error in the diffusivities therefore holds of
the limited scheme too, whose equations are not linear.
-/

@[expose] public section

open MicroSimulator.Lattice (Direction)

namespace MicroSimulator

/-- A number between two others is a share of the way from one to the other. -/
private theorem exists_share {a b x : ℝ} (between : x ∈ Set.uIcc a b) :
    ∃ θ ∈ Set.Icc (0 : ℝ) 1, x = a + θ * (b - a) := by
  rw [← segment_eq_uIcc, segment_eq_image'] at between
  obtain ⟨θ, θ_mem, eq⟩ := between
  exact ⟨θ, θ_mem, eq.symm⟩

variable {ι σ : Type*} [Fintype ι] {grid : TransportGrid ι}
  {behind : ι → Direction → Behind ι σ} {D : ι → Direction → ℝ} {h : Fin 3 → ℝ}
  {w : ι → Direction → ℝ} {lam : ι → ℝ}

/-- **A step of the limited scheme is one of the upwind scheme** on the same grid with diffusivities
that are lower by at most `|w| h`, for the concentrations `c` that it ends with. The face value of
the flow from one site to the next lies between their concentrations. -/
theorem IsLaid.exists_limited (laid : IsLaid grid behind D h w lam) {c : ι → ℝ} {φ : ι → ι → ℝ}
    (between : ∀ i j, φ i j ∈ Set.uIcc (c i) (c j))
    (slow : ∀ i d, |w i d| * h d.1 ≤ D i d) :
    ∃ grid' : TransportGrid ι, ∃ D' : ι → Direction → ℝ, IsLaid grid' behind D' h w lam ∧
      (∀ i d, D' i d ∈ Set.Icc (D i d - |w i d| * h d.1) (D i d)) ∧
      (∀ i d p, behind i d = .port p → D' i d = D i d) ∧
      ∀ s i, grid'.rate c s i = grid.limitedRate φ c s i := by
  classical
  choose θ θ_mem φ_eq using fun i j => exists_share (between i j)
  -- what a face takes back from the diffusivity
  let back (i : ι) (d : Direction) : ℝ :=
    match behind i d with
    | .site j => (θ i j * max (w i d) 0 + θ j i * max (-w i d) 0) * h d.1
    | _ => 0
  have back_mem (i) (d) : back i d ∈ Set.Icc 0 (|w i d| * h d.1) := by
    have h_pos := laid.h_pos d.1
    rcases here : behind i d with j | p | _ <;> simp only [back, here]
    · have out := θ_mem i j
      have into := θ_mem j i
      have := le_max_right (w i d) 0
      have := le_max_right (-w i d) 0
      refine ⟨mul_nonneg (add_nonneg (mul_nonneg out.1 ‹_›) (mul_nonneg into.1 ‹_›)) h_pos.le,
        mul_le_mul_of_nonneg_right ?_ h_pos.le⟩
      rw [← max_zero_add_max_neg_zero_eq_abs_self]
      exact add_le_add (mul_le_of_le_one_left ‹_› out.2) (mul_le_of_le_one_left ‹_› into.2)
    · exact ⟨le_rfl, by positivity⟩
    · exact ⟨le_rfl, by positivity⟩
  let D' (i : ι) (d : Direction) : ℝ := D i d - back i d
  have D'_nonneg (i) (d) : 0 ≤ D' i d := sub_nonneg.mpr ((back_mem i d).2.trans (slow i d))
  let k' (i j : ι) : ℝ :=
    grid.k i j - (θ i j * max (grid.u i j) 0 + θ j i * max (grid.u j i) 0)
  have k'_eq (i j) : k' i j = ∑ d, if behind i d = .site j then D' i d / h d.1 ^ 2 else 0 := by
    simp only [k']
    rw [grid.u_antisymm j i, laid.k_eq, laid.u_eq]
    by_cases shared : ∃ d, behind i d = .site j
    · obtain ⟨d, there⟩ := shared
      have only (f : Direction → ℝ) : (∑ e, if behind i e = .site j then f e else 0) = f d := by
        rw [Finset.sum_eq_single d (fun e _ other => ite_eq_right fun here =>
          other (laid.once i j e d here there)) (by simp), ite_eq_left there]
      rw [only, only, only]
      have h_pos := laid.h_pos d.1
      have out : max (w i d / h d.1) 0 = max (w i d) 0 / h d.1 := by
        rw [← max_div_div_right h_pos.le, zero_div]
      have into : max (-(w i d / h d.1)) 0 = max (-w i d) 0 / h d.1 := by
        rw [← max_div_div_right h_pos.le, zero_div, neg_div]
      simp only [D', back, there, out, into]
      field_simp
    · push Not at shared
      simp [shared]
  refine ⟨{ k := k', u := grid.u, lam := grid.lam, u_antisymm := grid.u_antisymm
            lam_nonneg := grid.lam_nonneg
            k_symm := fun i j => by
              simp only [k']
              rw [grid.k_symm i j]
              ring
            k_nonneg := fun i j => by
              rw [k'_eq]
              exact Finset.sum_nonneg fun d _ => by
                split_ifs
                · exact div_nonneg (D'_nonneg i d) (sq_nonneg _)
                · exact le_rfl }, D', ?_, fun i d => ⟨?_, ?_⟩, fun i d p here => ?_,
    fun s i => ?_⟩
  · exact {
      D_nonneg := D'_nonneg, h_pos := laid.h_pos, once := laid.once, back := laid.back
      k_eq := k'_eq, u_eq := laid.u_eq, still := laid.still
      lam_eq := fun i => by
        refine (laid.lam_eq i).trans (congrArg _ (Finset.sum_congr rfl fun d _ => ?_))
        unfold sideLoss
        rcases here : behind i d with j | p | _ <;> simp [D', back, here] }
  · exact sub_le_sub_left (back_mem i d).2 _
  · exact sub_le_self _ (back_mem i d).1
  · simp [D', back, here]
  · unfold TransportGrid.rate TransportGrid.limitedRate
    refine congrArg (· - grid.lam i * c i + s i) (Finset.sum_congr rfl fun j _ => ?_)
    unfold TransportGrid.limitedFlux TransportGrid.upwindFlux
    simp only [k']
    rw [φ_eq i j, φ_eq j i]
    ring

end MicroSimulator
