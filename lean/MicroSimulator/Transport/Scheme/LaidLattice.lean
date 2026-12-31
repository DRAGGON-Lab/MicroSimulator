module

public import MicroSimulator.Transport.Scheme.Laid /- IsLaid -/
public import MicroSimulator.Transport.Scheme.Lattice /- latticeTransportGrid -/

/-!
# The lattice is laid over its region

The transport grid of a lattice, `latticeTransportGrid`, says which pairs of sites exchange a
solute. Seen from one site, the same grid has six sides. A step along an axis leads to a neighbor,
to a solid site, which is a wall, or off the lattice, where there is a port or a wall.

The fluid sites of a lattice, with what its ports take from them, are therefore a laid grid,
`isLaid_fluidGrid`, whatever sites are solid. What is proved of laid grids is proved of the scheme
on the lattice. The outward velocities of the two sides of a face are opposite, which is all that is
asked of the flow. Each site may keep a share of the diffusivity, as it does among cells.
-/

@[expose] public section

open MicroSimulator.Lattice (Direction)

namespace MicroSimulator

namespace Lattice

variable {nx ny nz : ℕ} {a b : Lattice nx ny nz}

/-! ### Steps and neighbors -/

/-- A step along the first axis. -/
private theorem shift_first {up : Bool} : shift a 0 up = some b ↔
    (if up then b.1.val = a.1.val + 1 else b.1.val + 1 = a.1.val) ∧ a.2 = b.2 := by
  obtain ⟨a0, a1, a2⟩ := a
  obtain ⟨b0, b1, b2⟩ := b
  simp only [shift, Option.map_eq_some_iff, finShift_eq_some, Prod.mk.injEq]
  constructor
  · rintro ⟨k, moved, rfl, rfl, rfl⟩
    exact ⟨moved, rfl, rfl⟩
  · rintro ⟨moved, rfl, rfl⟩
    exact ⟨_, moved, rfl, rfl, rfl⟩

/-- A step along the second axis. -/
private theorem shift_second {up : Bool} : shift a 1 up = some b ↔
    (if up then b.2.1.val = a.2.1.val + 1 else b.2.1.val + 1 = a.2.1.val) ∧
      a.1 = b.1 ∧ a.2.2 = b.2.2 := by
  obtain ⟨a0, a1, a2⟩ := a
  obtain ⟨b0, b1, b2⟩ := b
  simp only [shift, Option.map_eq_some_iff, finShift_eq_some, Prod.mk.injEq]
  constructor
  · rintro ⟨k, moved, rfl, rfl, rfl⟩
    exact ⟨moved, rfl, rfl⟩
  · rintro ⟨moved, rfl, rfl⟩
    exact ⟨_, moved, rfl, rfl, rfl⟩

/-- A step along the third axis. -/
private theorem shift_third {up : Bool} : shift a 2 up = some b ↔
    (if up then b.2.2.val = a.2.2.val + 1 else b.2.2.val + 1 = a.2.2.val) ∧
      a.1 = b.1 ∧ a.2.1 = b.2.1 := by
  obtain ⟨a0, a1, a2⟩ := a
  obtain ⟨b0, b1, b2⟩ := b
  simp only [shift, Option.map_eq_some_iff, finShift_eq_some, Prod.mk.injEq]
  constructor
  · rintro ⟨k, moved, rfl, rfl, rfl⟩
    exact ⟨moved, rfl, rfl⟩
  · rintro ⟨moved, rfl, rfl⟩
    exact ⟨_, moved, rfl, rfl, rfl⟩

/-- **One step leads from a site to another**, at most. -/
theorem eq_of_shift {d d' : Direction} (one : shift a d.1 d.2 = some b)
    (other : shift a d'.1 d'.2 = some b) : d = d' := by
  obtain ⟨axis, up⟩ := d
  obtain ⟨axis', up'⟩ := d'
  fin_cases axis <;> fin_cases axis' <;> cases up <;> cases up' <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, shift_first, shift_second, shift_third,
      Prod.ext_iff, Fin.ext_iff] at one other <;> simp at one other ⊢ <;> omega

/-- **A step leads to a neighbor**, which is the spacing of its axis away. -/
theorem isNeighbor_of_shift {d : Direction} (step : shift a d.1 d.2 = some b) (h : Fin 3 → ℝ) :
    IsNeighbor a b ∧ spacing h a b = h d.1 := by
  obtain ⟨axis, up⟩ := d
  unfold IsNeighbor spacing Nat.dist
  fin_cases axis <;> cases up <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, shift_first, shift_second, shift_third,
      Prod.ext_iff, Fin.ext_iff] at step ⊢ <;> simp at step <;> refine ⟨by omega, ?_⟩ <;>
    split_ifs <;> first | rfl | omega

/-- **A step leads to every neighbor.** -/
theorem exists_shift_of_isNeighbor (neighbor : IsNeighbor a b) :
    ∃ d : Direction, shift a d.1 d.2 = some b := by
  unfold IsNeighbor Nat.dist at neighbor
  have first : a.1.val + 1 = b.1.val ∨ b.1.val + 1 = a.1.val ∨ a.1.val = b.1.val := by omega
  rcases first with up | down | same
  · exact ⟨(0, true), shift_first.mpr
      ⟨up.symm, Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))⟩⟩
  · exact ⟨(0, false), shift_first.mpr
      ⟨down, Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))⟩⟩
  have second : a.2.1.val + 1 = b.2.1.val ∨ b.2.1.val + 1 = a.2.1.val ∨
    a.2.1.val = b.2.1.val := by omega
  rcases second with up | down | same'
  · exact ⟨(1, true), shift_second.mpr ⟨up.symm, Fin.ext (by omega), Fin.ext (by omega)⟩⟩
  · exact ⟨(1, false), shift_second.mpr ⟨down, Fin.ext (by omega), Fin.ext (by omega)⟩⟩
  have third : a.2.2.val + 1 = b.2.2.val ∨ b.2.2.val + 1 = a.2.2.val := by omega
  rcases third with up | down
  · exact ⟨(2, true), shift_third.mpr ⟨up.symm, Fin.ext (by omega), Fin.ext (by omega)⟩⟩
  · exact ⟨(2, false), shift_third.mpr ⟨down, Fin.ext (by omega), Fin.ext (by omega)⟩⟩

/-! ### The fluid sites -/

variable {σ : Type*} (fluid : Lattice nx ny nz → Prop)

/-- **The flow between two sites**, from the outward velocity of each side of each site. -/
noncomputable def flowBetween (h : Fin 3 → ℝ) (w : Lattice nx ny nz → Direction → ℝ)
    (a b : Lattice nx ny nz) : ℝ :=
  ∑ d : Direction, if shift a d.1 d.2 = some b then w a d / h d.1 else 0

/-- The flow through a step. -/
theorem flowBetween_of_shift {h : Fin 3 → ℝ} {w : Lattice nx ny nz → Direction → ℝ}
    {d : Direction} (step : shift a d.1 d.2 = some b) : flowBetween h w a b = w a d / h d.1 := by
  unfold flowBetween
  rw [Finset.sum_eq_single d (fun e _ other => ite_eq_right fun here =>
    other (eq_of_shift here step)) (by simp), ite_eq_left step]

/-- Where the velocities of the two sides of each face are opposite, what flows out of one site
flows into the other. -/
theorem flowBetween_antisymm {h : Fin 3 → ℝ} {w : Lattice nx ny nz → Direction → ℝ}
    (opposite : ∀ a b (d : Direction), shift a d.1 d.2 = some b → w b (d.1, !d.2) = -w a d)
    (a b : Lattice nx ny nz) : flowBetween h w a b = -flowBetween h w b a := by
  by_cases near : ∃ d : Direction, shift a d.1 d.2 = some b
  · obtain ⟨d, step⟩ := near
    have back : shift b (d.1, !d.2).1 (d.1, !d.2).2 = some a := shift_symm.mp step
    rw [flowBetween_of_shift step, flowBetween_of_shift back, opposite a b d step]
    ring
  · have far : ¬∃ d : Direction, shift b d.1 d.2 = some a := fun ⟨d, step⟩ =>
      near ⟨(d.1, !d.2), shift_symm.mp step⟩
    push Not at near far
    simp [flowBetween, near, far]

open Classical in
/-- **What lies behind a side** of a fluid site: a fluid neighbor, or a wall where the neighbor is
solid, or beyond the edge of the lattice the port there, if there is one. -/
noncomputable def behind (port : Lattice nx ny nz → Direction → Option σ) (a : {a // fluid a})
    (d : Direction) : Behind {a // fluid a} σ :=
  match shift a.1 d.1 d.2 with
  | some b => if wet : fluid b then .site ⟨b, wet⟩ else .wall
  | none => match port a.1 d with
    | some p => .port p
    | none => .wall

variable {fluid} {port : Lattice nx ny nz → Direction → Option σ}

/-- A fluid site lies behind a side exactly where a step leads to it. -/
theorem behind_eq_site {a b : {a // fluid a}} {d : Direction} :
    behind fluid port a d = .site b ↔ shift a.1 d.1 d.2 = some b.1 := by
  unfold behind
  split
  · next c step =>
    split_ifs with wet
    · simp [step, Subtype.ext_iff]
    · simp only [step, Option.some.injEq, false_iff]
      exact fun same => wet (same ▸ b.2)
  · next step =>
    split <;> simp [step]

variable [DecidablePred fluid]

/-- **The diffusivity at a side** of a site, for the share of `D` that each site keeps: that of the
face between two sites, and that of the site itself at a port. -/
noncomputable def sideDiffusivity (D : ℝ) (share : Lattice nx ny nz → ℝ) (a : Lattice nx ny nz)
    (d : Direction) : ℝ :=
  D * match shift a d.1 d.2 with
  | some b => faceShare (share a) (share b)
  | none => share a

/-- It is not negative. -/
theorem sideDiffusivity_nonneg {D : ℝ} (D_nonneg : 0 ≤ D) {share : Lattice nx ny nz → ℝ}
    (share_nonneg : ∀ a, 0 ≤ share a) (a : Lattice nx ny nz) (d : Direction) :
    0 ≤ sideDiffusivity D share a d := by
  unfold sideDiffusivity
  split
  · exact mul_nonneg D_nonneg (faceShare_nonneg (share_nonneg a) (share_nonneg _))
  · exact mul_nonneg D_nonneg (share_nonneg a)

/-- **The transport grid of the fluid sites** of a lattice, each of which keeps a share of the
diffusivity `D`. A site at a port loses to it what the port takes. -/
noncomputable def fluidGrid (D : ℝ) (h : Fin 3 → ℝ) (D_nonneg : 0 ≤ D) (h_pos : ∀ axis, 0 < h axis)
    (share : Lattice nx ny nz → ℝ) (share_nonneg : ∀ a, 0 ≤ share a)
    (port : Lattice nx ny nz → Direction → Option σ) (w : Lattice nx ny nz → Direction → ℝ)
    (opposite : ∀ a b (d : Direction), shift a d.1 d.2 = some b → w b (d.1, !d.2) = -w a d)
    (lam : Lattice nx ny nz → ℝ) (lam_nonneg : ∀ a, 0 ≤ lam a) :
    TransportGrid {a // fluid a} :=
  let whole := latticeTransportGrid D h D_nonneg share share_nonneg fluid
    (flowBetween h w) (flowBetween_antisymm opposite) lam lam_nonneg
  { k := fun a b => whole.k a.1 b.1
    u := fun a b => whole.u a.1 b.1
    lam := fun a => whole.lam a.1 + ∑ d,
      sideLoss (sideDiffusivity D share a.1) h (w a.1) (behind fluid port a) d
    k_symm := fun a b => whole.k_symm a.1 b.1
    k_nonneg := fun a b => whole.k_nonneg a.1 b.1
    u_antisymm := fun a b => whole.u_antisymm a.1 b.1
    lam_nonneg := fun a => add_nonneg (whole.lam_nonneg a.1) (Finset.sum_nonneg fun d _ => by
      have spacing := h_pos d.1
      have := sideDiffusivity_nonneg D_nonneg share_nonneg a.1 d
      unfold sideLoss
      split
      · exact add_nonneg (by positivity) (div_nonneg (le_max_right _ _) spacing.le)
      · exact le_rfl) }

/-- **The fluid sites of a lattice are a laid grid.** -/
theorem isLaid_fluidGrid {D : ℝ} {h : Fin 3 → ℝ} (D_nonneg : 0 ≤ D) (h_pos : ∀ axis, 0 < h axis)
    {share : Lattice nx ny nz → ℝ} (share_nonneg : ∀ a, 0 ≤ share a)
    {w : Lattice nx ny nz → Direction → ℝ}
    (opposite : ∀ a b (d : Direction), shift a d.1 d.2 = some b → w b (d.1, !d.2) = -w a d)
    (still : ∀ (a : {a // fluid a}) d, behind fluid port a d = .wall → w a.1 d = 0)
    {lam : Lattice nx ny nz → ℝ} (lam_nonneg : ∀ a, 0 ≤ lam a) :
    IsLaid (fluidGrid (fluid := fluid) D h D_nonneg h_pos share share_nonneg port w opposite lam
      lam_nonneg) (behind fluid port) (fun a => sideDiffusivity D share a.1) h
        (fun a => w a.1) fun a => lam a.1 := by
  classical
  -- what two sites exchange is a sum over the steps between them
  have pair (a b : {a // fluid a}) (f : Direction → ℝ) (g : ℝ)
      (same : ∀ d : Direction, shift a.1 d.1 d.2 = some b.1 → g = f d) :
      (if IsOpen fluid a.1 b.1 then g else 0) =
        ∑ d, if behind fluid port a d = .site b then f d else 0 := by
    simp only [behind_eq_site]
    by_cases near : ∃ d : Direction, shift a.1 d.1 d.2 = some b.1
    · obtain ⟨d, step⟩ := near
      rw [ite_eq_left ⟨(isNeighbor_of_shift step h).1, a.2, b.2⟩, Finset.sum_eq_single d
        (fun e _ other => ite_eq_right fun here => other (eq_of_shift here step)) (by simp),
        ite_eq_left step]
      exact same d step
    · have closed : ¬IsOpen fluid a.1 b.1 := fun opened =>
        near (exists_shift_of_isNeighbor opened.1)
      push Not at near
      simp [closed, near]
  exact {
    D_nonneg := fun a => sideDiffusivity_nonneg D_nonneg share_nonneg a.1
    h_pos := h_pos
    once := fun a b d d' one other => eq_of_shift (behind_eq_site.mp one) (behind_eq_site.mp other)
    back := fun a b d there => behind_eq_site.mpr (shift_symm.mp (behind_eq_site.mp there))
    k_eq := fun a b => pair a b _ _ fun d step => by
      rw [(isNeighbor_of_shift step h).2, sideDiffusivity, step]
    u_eq := fun a b => pair a b _ _ fun d step => flowBetween_of_shift step
    lam_eq := fun a => rfl
    still := still }

end Lattice

end MicroSimulator
