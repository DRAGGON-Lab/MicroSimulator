module

public import MicroSimulator.Foundations.Calculus /- ℝ³ -/
public import MicroSimulator.Transport.Scheme.Consistency /- sign -/
public import MicroSimulator.Transport.Scheme.Stability /- outflow -/

/-!
# A grid laid over a region

A transport grid knows its sites only by what passes between them. This module says what it is for
such a grid to be *laid* over a region of space. Each site has a place and six sides, and behind
each side lies another site, a port, or a wall. The conductance of a side is `D / h²` for the
diffusivity `D` there, which cells may lower, and the spacing `h` of its axis. What the flow carries
through it is `w / h` for its outward velocity `w`. A wall carries nothing.

The rate of change at a site is then a sum over its sides, `IsLaid.rate_eq`, in which a port counts
as a site that is held at its level:

  `Σ_d (D (b_d - c) / h_d² - (max(w_d, 0) c - max(-w_d, 0) b_d) / h_d) - λ c + s`,

where `b_d` is the concentration behind the side `d`.
-/

@[expose] public section

open MicroSimulator.Lattice (Direction)

namespace MicroSimulator

/-- **What lies behind a side** of a site, among the sites `ι` and the ports `σ`. -/
inductive Behind (ι σ : Type*) where
  /-- another site -/
  | site (j : ι)
  /-- a port -/
  | port (p : σ)
  /-- a wall -/
  | wall

namespace Behind

variable {ι σ : Type*}

/-- **The concentration behind a side**, for the concentrations `c` of the sites and the levels of
the ports. A wall is given the concentration `own` in front of it, so that nothing diffuses. -/
def value (c : ι → ℝ) (level : σ → ℝ) (own : ℝ) : Behind ι σ → ℝ
  | site j => c j
  | port p => level p
  | wall => own

end Behind

variable {ι σ : Type*} [Fintype ι]

/-- **What enters through a side** per unit of time and volume, with the outward velocity `w`, the
concentration `a` in front of it, and `b` behind it. -/
noncomputable def sideRate (D h w a b : ℝ) : ℝ :=
  D * (b - a) / h ^ 2 - (max w 0 * a - max (-w) 0 * b) / h

/-- **What a port feeds a site** through a side, by its level. -/
noncomputable def sideFeed (D : Direction → ℝ) (h : Fin 3 → ℝ) (w : Direction → ℝ) (level : σ → ℝ)
    (behind : Direction → Behind ι σ) (d : Direction) : ℝ :=
  match behind d with
  | .port p => (D d / h d.1 ^ 2 + max (-w d) 0 / h d.1) * level p
  | _ => 0

/-- **What a site loses to a port** through a side, per unit of its concentration. -/
noncomputable def sideLoss (D : Direction → ℝ) (h : Fin 3 → ℝ) (w : Direction → ℝ)
    (behind : Direction → Behind ι σ) (d : Direction) : ℝ :=
  match behind d with
  | .port _ => D d / h d.1 ^ 2 + max (w d) 0 / h d.1
  | _ => 0

open Classical in
/-- **A grid laid over a region**, with the diffusivity `D` and the outward velocity `w` of each
side, the spacings `h`, and the loss rate `lam` of each site. -/
structure IsLaid (grid : TransportGrid ι) (behind : ι → Direction → Behind ι σ)
    (D : ι → Direction → ℝ) (h : Fin 3 → ℝ) (w : ι → Direction → ℝ) (lam : ι → ℝ) : Prop where
  /-- nothing gathers -/
  D_nonneg : ∀ i d, 0 ≤ D i d
  /-- the spacings are lengths -/
  h_pos : ∀ axis, 0 < h axis
  /-- two sites share one side -/
  once : ∀ i j d d', behind i d = .site j → behind i d' = .site j → d = d'
  /-- it is seen from both, from the one side and from the other -/
  back : ∀ i j d, behind i d = .site j → behind j (d.1, !d.2) = .site i
  /-- the conductance of a side between two sites -/
  k_eq : ∀ i j, grid.k i j = ∑ d, if behind i d = .site j then D i d / h d.1 ^ 2 else 0
  /-- what the flow carries through it -/
  u_eq : ∀ i j, grid.u i j = ∑ d, if behind i d = .site j then w i d / h d.1 else 0
  /-- a port takes from a site in proportion to what it holds -/
  lam_eq : ∀ i, grid.lam i = lam i + ∑ d, sideLoss (D i) h (w i) (behind i) d
  /-- nothing flows through a wall -/
  still : ∀ i d, behind i d = .wall → w i d = 0

/-- **A flux between the sites**: what enters a site through a side it shares with another leaves
the other, and nothing passes at a port or a wall. -/
structure IsBetween {ι σ : Type*} (behind : ι → Direction → Behind ι σ)
    (F : ι → Direction → ℝ) : Prop where
  /-- what enters one site leaves the other -/
  back : ∀ i j d, behind i d = .site j → F j (d.1, !d.2) = -F i d
  /-- nothing passes but between sites -/
  only : ∀ i d, (∀ j, behind i d ≠ .site j) → F i d = 0

namespace IsLaid

variable {grid : TransportGrid ι} {behind : ι → Direction → Behind ι σ}
  {D : ι → Direction → ℝ} {h : Fin 3 → ℝ}
  {w : ι → Direction → ℝ} {lam : ι → ℝ}

open Classical in
/-- What two sites exchange is what passes through the side they share, if they share one. -/
theorem pair_eq (laid : IsLaid grid behind D h w lam) (c : ι → ℝ) (i j : ι) :
    grid.k i j * (c j - c i) - grid.upwindFlux c i j =
      ∑ d, if behind i d = .site j then sideRate (D i d) (h d.1) (w i d) (c i) (c j) else 0 := by
  unfold TransportGrid.upwindFlux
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
    have back : max (-(w i d / h d.1)) 0 = max (-w i d) 0 / h d.1 := by
      rw [← max_div_div_right h_pos.le, zero_div, neg_div]
    rw [out, back, sideRate]
    ring
  · push Not at shared
    simp [shared]

/-- **The rate of change at a site is a sum over its sides.** -/
theorem rate_eq (laid : IsLaid grid behind D h w lam) (c s : ι → ℝ) (level : σ → ℝ) (i : ι) :
    grid.rate c (fun i => s i + ∑ d, sideFeed (D i) h (w i) level (behind i) d) i =
      ∑ d, sideRate (D i d) (h d.1) (w i d) (c i) ((behind i d).value c level (c i)) -
        lam i * c i + s i := by
  classical
  have sides : ∑ j, (grid.k i j * (c j - c i) - grid.upwindFlux c i j) =
      ∑ d, ∑ j,
        if behind i d = .site j then sideRate (D i d) (h d.1) (w i d) (c i) (c j) else 0 := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => laid.pair_eq c i j
  have side (d : Direction) :
      sideRate (D i d) (h d.1) (w i d) (c i) ((behind i d).value c level (c i)) =
        (∑ j, if behind i d = .site j then sideRate (D i d) (h d.1) (w i d) (c i) (c j) else 0) +
          sideFeed (D i) h (w i) level (behind i) d -
            sideLoss (D i) h (w i) (behind i) d * c i := by
    rcases here : behind i d with j | p | _
    · simp [Behind.value, sideFeed, sideLoss, here]
    · simp only [Behind.value, sideFeed, sideLoss, here, reduceCtorEq, ↓reduceIte,
        Finset.sum_const_zero, sideRate]
      ring
    · simp [Behind.value, sideFeed, sideLoss, here, sideRate, laid.still i d here]
  unfold TransportGrid.rate
  rw [sides, laid.lam_eq, Finset.sum_congr rfl fun d _ => side d, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, add_mul, Finset.sum_mul]
  ring

/-- **A site takes in no more on balance than its sides do.** -/
theorem sum_le_outflow (laid : IsLaid grid behind D h w lam) (lam_nonneg : ∀ i, 0 ≤ lam i)
    (i : ι) : ∑ d, w i d / h d.1 ≤ grid.outflow i + grid.lam i := by
  -- the rate of change of a uniform concentration, with nothing in the ports
  have uniform := laid.rate_eq (fun _ => 1) 0 (fun _ => 0) i
  have unfed (i : ι) : ∑ d, sideFeed (D i) h (w i) (fun _ => 0) (behind i) d = 0 :=
    Finset.sum_eq_zero fun d _ => by
      unfold sideFeed
      split <;> simp
  simp only [unfed, Pi.zero_apply, add_zero, mul_one] at uniform
  have balance := grid.loss_sub_sum_gain i
  have total : grid.rate (fun _ => 1) (fun _ => 0) i = -(grid.outflow i + grid.lam i) := by
    rw [grid.rate_eq, ← balance]
    simp
  rw [total] at uniform
  have side (d : Direction) : w i d / h d.1 ≤
      -sideRate (D i d) (h d.1) (w i d) 1 ((behind i d).value (fun _ => 1) (fun _ => 0) 1) := by
    have h_pos := laid.h_pos d.1
    have parts : max (w i d) 0 - max (-w i d) 0 = w i d := by
      rcases le_total (w i d) 0 with negative | positive
      · rw [max_eq_right negative, max_eq_left (neg_nonneg.mpr negative)]
        ring
      · rw [max_eq_left positive, max_eq_right (neg_nonpos.mpr positive)]
        ring
    have open_side : -sideRate (D i d) (h d.1) (w i d) 1 1 = w i d / h d.1 := by
      conv_rhs => rw [← parts]
      unfold sideRate
      ring
    rcases here : behind i d with j | p | _
    · exact open_side.ge
    · have : -sideRate (D i d) (h d.1) (w i d) 1 0 = D i d / h d.1 ^ 2 + max (w i d) 0 / h d.1 := by
        unfold sideRate
        ring
      rw [Behind.value, this]
      have conducted := div_nonneg (laid.D_nonneg i d) (sq_nonneg (h d.1))
      have := div_le_div_of_nonneg_right (le_max_left (w i d) 0) h_pos.le
      linarith
    · exact open_side.ge
  have summed := Finset.sum_le_sum fun d (_ : d ∈ Finset.univ) => side d
  rw [Finset.sum_neg_distrib] at summed
  linarith [lam_nonneg i]

end IsLaid

end MicroSimulator
