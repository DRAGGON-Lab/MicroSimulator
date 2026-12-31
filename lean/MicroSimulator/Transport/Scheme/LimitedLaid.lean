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
`D - θ |w| h` in place of `D`. The share depends on the concentrations, but the diffusivity is off
by at most `|w| h` for all of them. Where the flow is slow on the scale of the grid this is small,
and a theorem about the upwind scheme that allows a small error in the diffusivities holds of the
limited scheme too, whose equations are not linear.

Where the flow is fast, less diffusion could mean none. There the diffusivity stays as it is, and
what the limited scheme carries beyond the upwind scheme is a flux of its own between the two sites.
`IsLaid.exists_limited` splits the faces in this way, at the speed whose square is one over the
spacing. On a fine grid only few faces are fast, since the squares of the velocities have a sum.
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
that are lower by at most `|w| h` at the slow sides, and with a flux `F` between the sites at the
fast ones. This is for the concentrations `c` that the step ends with. If they differ by at most
`M`, the flux is no more than what the flow carries of a concentration `M`. The face value of the
flow from one site to the next lies between their concentrations. -/
theorem IsLaid.exists_limited (laid : IsLaid grid behind D h w lam) {c : ι → ℝ} {φ : ι → ι → ℝ}
    (between : ∀ i j, φ i j ∈ Set.uIcc (c i) (c j))
    (slow : ∀ i d, w i d ^ 2 * h d.1 < 1 → |w i d| * h d.1 ≤ D i d) :
    ∃ grid' : TransportGrid ι, ∃ D' F : ι → Direction → ℝ, IsLaid grid' behind D' h w lam ∧
      (∀ i d, D' i d = D i d ∨
        w i d ^ 2 * h d.1 < 1 ∧ D' i d ∈ Set.Icc (D i d - |w i d| * h d.1) (D i d)) ∧
      (∀ i d p, behind i d = .port p → D' i d = D i d) ∧
      IsBetween behind F ∧ (∀ M, (∀ i j, |c j - c i| ≤ M) → ∀ i d,
        F i d = 0 ∨ 1 ≤ w i d ^ 2 * h d.1 ∧ |F i d| ≤ M * |w i d|) ∧
      ∀ s i, grid.limitedRate φ c s i = grid'.rate c s i + ∑ d, F i d / h d.1 := by
  classical
  choose θ θ_mem φ_eq using fun i j => exists_share (between i j)
  -- what a face carries beyond the upwind scheme, for each unit of the difference
  let more (i : ι) (d : Direction) : ℝ :=
    match behind i d with
    | .site j => θ i j * max (w i d) 0 + θ j i * max (-w i d) 0
    | _ => 0
  have more_mem (i) (d) : more i d ∈ Set.Icc 0 |w i d| := by
    rcases here : behind i d with j | p | _ <;> simp only [more, here]
    · have out := θ_mem i j
      have into := θ_mem j i
      have := le_max_right (w i d) 0
      have := le_max_right (-w i d) 0
      refine ⟨add_nonneg (mul_nonneg out.1 ‹_›) (mul_nonneg into.1 ‹_›), ?_⟩
      rw [← max_zero_add_max_neg_zero_eq_abs_self]
      exact add_le_add (mul_le_of_le_one_left ‹_› out.2) (mul_le_of_le_one_left ‹_› into.2)
    · exact ⟨le_rfl, abs_nonneg _⟩
    · exact ⟨le_rfl, abs_nonneg _⟩
  let back (i : ι) (d : Direction) : ℝ := if w i d ^ 2 * h d.1 < 1 then more i d * h d.1 else 0
  let F (i : ι) (d : Direction) : ℝ :=
    match behind i d with
    | .site j => if w i d ^ 2 * h d.1 < 1 then 0 else -(more i d * (c j - c i))
    | _ => 0
  let D' (i : ι) (d : Direction) : ℝ := D i d - back i d
  have D'_mem (i) (d) : D' i d = D i d ∨
      w i d ^ 2 * h d.1 < 1 ∧ D' i d ∈ Set.Icc (D i d - |w i d| * h d.1) (D i d) := by
    have h_pos := laid.h_pos d.1
    by_cases calm : w i d ^ 2 * h d.1 < 1
    · refine .inr ⟨calm, ?_⟩
      simp only [D', back, ite_eq_left calm]
      exact ⟨sub_le_sub_left (mul_le_mul_of_nonneg_right (more_mem i d).2 h_pos.le) _,
        sub_le_self _ (mul_nonneg (more_mem i d).1 h_pos.le)⟩
    · exact .inl (by simp [D', back, calm])
  have D'_nonneg (i) (d) : 0 ≤ D' i d := by
    rcases D'_mem i d with same | ⟨calm, mem⟩
    · exact same ▸ laid.D_nonneg i d
    · exact (sub_nonneg.mpr (slow i d calm)).trans mem.1
  -- the sides that two sites share, seen from both
  have only {i j : ι} {d : Direction} (there : behind i d = .site j) (f : Direction → ℝ) :
      (∑ e, if behind i e = .site j then f e else 0) = f d := by
    rw [Finset.sum_eq_single d (fun e _ other => ite_eq_right fun here =>
      other (laid.once i j e d here there)) (by simp), ite_eq_left there]
  have w_back {i j : ι} {d : Direction} (there : behind i d = .site j) :
      w j (d.1, !d.2) = -w i d := by
    have one := laid.u_eq i j
    have two := laid.u_eq j i
    rw [only there] at one
    rw [only (laid.back i j d there), grid.u_antisymm j i, one, ← neg_div] at two
    exact ((div_left_inj' (laid.h_pos d.1).ne').mp two).symm
  have more_back {i j : ι} {d : Direction} (there : behind i d = .site j) :
      more j (d.1, !d.2) = more i d := by
    simp only [more, there, laid.back i j d there, w_back there, neg_neg]
    ring
  let k' (i j : ι) : ℝ := ∑ d, if behind i d = .site j then D' i d / h d.1 ^ 2 else 0
  have k'_symm (i j) : k' i j = k' j i := by
    by_cases shared : ∃ d, behind i d = .site j
    · obtain ⟨d, there⟩ := shared
      have D_back : D i d / h d.1 ^ 2 = D j (d.1, !d.2) / h d.1 ^ 2 := by
        have := grid.k_symm i j
        rwa [laid.k_eq, laid.k_eq, only there, only (laid.back i j d there)] at this
      simp only [k']
      rw [only there, only (laid.back i j d there)]
      simp only [D', back, more_back there, w_back there, neg_sq, sub_div, D_back]
    · have none : ¬∃ d, behind j d = .site i := fun ⟨d, there⟩ =>
        shared ⟨_, laid.back j i d there⟩
      push Not at shared none
      simp [k', shared, none]
  refine ⟨{ k := k', u := grid.u, lam := grid.lam, u_antisymm := grid.u_antisymm
            lam_nonneg := grid.lam_nonneg, k_symm := k'_symm
            k_nonneg := fun i j => Finset.sum_nonneg fun d _ => by
              split_ifs
              · exact div_nonneg (D'_nonneg i d) (sq_nonneg _)
              · exact le_rfl }, D', F, ?_, D'_mem, fun i d p here => ?_, ⟨fun i j d there => ?_,
      fun i d none => ?_⟩, fun M c_near i d => ?_, fun s i => ?_⟩
  · exact {
      D_nonneg := D'_nonneg, h_pos := laid.h_pos, once := laid.once, back := laid.back
      k_eq := fun _ _ => rfl, u_eq := laid.u_eq, still := laid.still
      lam_eq := fun i => by
        refine (laid.lam_eq i).trans (congrArg _ (Finset.sum_congr rfl fun d _ => ?_))
        unfold sideLoss
        rcases here : behind i d with j | p | _ <;> simp [D', back, more, here] }
  · simp [D', back, more, here]
  · simp only [F, there, laid.back i j d there, more_back there, w_back there, neg_sq]
    split_ifs <;> ring
  · rcases here : behind i d with j | p | _
    · exact absurd here (none j)
    · simp only [F, here]
    · simp only [F, here]
  · rcases here : behind i d with j | p | _ <;> simp only [F, here, true_or]
    split_ifs with calm
    · exact .inl rfl
    · refine .inr ⟨not_lt.mp calm, ?_⟩
      rw [abs_neg, abs_mul, abs_of_nonneg (more_mem i d).1, mul_comm M]
      exact mul_le_mul (more_mem i d).2 (c_near i j) (abs_nonneg _) (abs_nonneg _)
  · have sides : ∑ d, F i d / h d.1 =
        ∑ j, ∑ d, if behind i d = .site j then F i d / h d.1 else 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun d _ => ?_
      rcases here : behind i d with j | p | _ <;> simp [F, here]
    have pair (j : ι) : grid.k i j * (c j - c i) - grid.limitedFlux φ i j =
        k' i j * (c j - c i) - grid.upwindFlux c i j +
          ∑ d, if behind i d = .site j then F i d / h d.1 else 0 := by
      unfold TransportGrid.limitedFlux TransportGrid.upwindFlux
      simp only [k']
      rw [φ_eq i j, φ_eq j i, grid.u_antisymm j i, laid.k_eq, laid.u_eq]
      by_cases shared : ∃ d, behind i d = .site j
      · obtain ⟨d, there⟩ := shared
        rw [only there, only there, only there, only there]
        have h_pos := laid.h_pos d.1
        have out : max (w i d / h d.1) 0 = max (w i d) 0 / h d.1 := by
          rw [← max_div_div_right h_pos.le, zero_div]
        have into : max (-(w i d / h d.1)) 0 = max (-w i d) 0 / h d.1 := by
          rw [← max_div_div_right h_pos.le, zero_div, neg_div]
        simp only [D', back, F, more, there, out, into]
        split_ifs <;> field_simp <;> ring
      · push Not at shared
        simp [shared]
    unfold TransportGrid.rate TransportGrid.limitedRate
    rw [sides, Finset.sum_congr rfl fun j _ => pair j, Finset.sum_add_distrib]
    have order (a b l r : ℝ) : a + b - l + r = a - l + r + b := by ring
    exact order _ _ _ _

end MicroSimulator
