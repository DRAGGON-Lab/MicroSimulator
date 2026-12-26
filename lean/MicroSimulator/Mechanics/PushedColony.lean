module

public import MicroSimulator.Growth.LoadResponse /- LoadResponse -/
public import MicroSimulator.Mechanics.Contact.Force.Bodies /- heldInBall -/
public import MicroSimulator.Mechanics.Contact.Force.ColonyForce /- Contacts.isSteady_on -/
public import MicroSimulator.Mechanics.PushedCell /- drift, turn, press -/

/-!
# How a colony that pushes moves

`Contacts` gives what is done to each cell of a colony, and `PushedCell` how a cell moves by it.
Together they make the motion of every cell a function of the places of all, which may also decide
how crowded each cell is. That function has no jump where the crowding has none, so the places
decide one motion.

Two bounds go with it. The speed of a cell is at most a multiple of `1 + R + N`, for `N` cells that
lie within `R` (`Contacts.exists_norm_drift_le`), so a colony spreads no faster than exponentially.
And a turn keeps an axis of length one at that length (`Contacts.exists_inner_turn_le`): the square
of the length changes at a rate that is zero with its distance from one.
-/

@[expose] public section

open scoped RealInnerProductSpace

namespace MicroSimulator.Contacts

/-! ### Along the pull of the links -/

section AtPull

variable {ι V F : Type} [NormedAddCommGroup V] [NormedAddCommGroup F] {R : ℝ}
  {X : Set (ι → RodPlace ℝ³)}

/-- What is steady for the places and the pull is steady beside one more quantity. -/
theorem _root_.MicroSimulator.IsSteady.beside [Fintype ι] {f : (ι → RodPlace ℝ³) × Pull → F}
    (steady : IsSteady (X ×ˢ {a : Pull | ‖a‖ ≤ R}) f) :
    IsSteady (X ×ˢ {v : V × Pull | ‖v‖ ≤ R}) fun s => f (s.1, s.2.2) := by
  refine steady.along (g := fun s : (ι → RodPlace ℝ³) × V × Pull => (s.1, s.2.2))
    (fun s within => ⟨within.1, (norm_snd_le s.2).trans within.2⟩) fun s s' => ?_
  exact max_le (le_max_left _ _) ((le_max_right _ _).trans (le_max_right _ _))

/-- And so is that quantity. -/
theorem isSteady_quantity [Fintype ι] :
    IsSteady (X ×ˢ {v : V × Pull | ‖v‖ ≤ R}) fun s => s.2.1 := by
  refine .of_coordinate (fun s within => (norm_fst_le s.2).trans within.2) fun s s' => ?_
  exact (le_max_left _ _).trans (le_max_right _ _)

end AtPull

variable {S : Type} {contacts : Contacts S} {ι : Type} [Fintype ι] [LinearOrder ι]
  {thin thick μ κ K : ℝ}
  (μ_pos : 0 < μ) (κ_nonneg : 0 ≤ κ) (thin_pos : 0 < thin) (regular : contacts.IsRegular thin thick)
include thin_pos regular

/-- **What a load leaves of growth has no jump**, for a response that has none. -/
theorem isSteady_response (f : LoadResponse)
    (steady : ∃ K, 0 ≤ K ∧ ∀ F F' : ℝ, 0 ≤ F → 0 ≤ F' → |f F - f F'| ≤ K * |F - F'|) (R : ℝ)
    (who : ι → S × Tips) (i : ι) :
    IsSteady (coloniesWithin ι thin thick R ×ˢ {a : Pull | ‖a‖ ≤ R})
      fun s => f (contacts.on who s.1 i s.2).load := by
  obtain ⟨K, K_nonneg, near⟩ := steady
  have load_nonneg (s : (ι → RodPlace ℝ³) × Pull) : 0 ≤ (contacts.on who s.1 i s.2).load :=
    load_on_nonneg who s.1 i s.2
  refine .of_le ⟨1, fun x _ => ?_⟩
    (contacts.isSteady_on thin_pos regular R who i).2.2.1 K_nonneg
    fun x _ y _ => near _ _ (load_nonneg x) (load_nonneg y)
  rw [Real.norm_of_nonneg (f.nonneg _ (load_nonneg x))]
  exact f.le_one _ (load_nonneg x)

variable {c : (ι → RodPlace ℝ³) → ℝ} (crowd : ∀ x, 0 ≤ c x)
  (steady_c : ∀ R, IsSteady (coloniesWithin ι thin thick R) c)
include μ_pos crowd steady_c

/-- **The rate at which its load presses a cell shorter has no jump**, for the places of the colony,
the compression of the cell, and the pull of its links. -/
theorem isSteady_press (K_pos : 0 < K) (R : ℝ) (who : ι → S × Tips) (i : ι) :
    IsSteady (coloniesWithin ι thin thick R ×ˢ {v : ℝ × Pull | ‖v‖ ≤ R}) fun s =>
      MicroSimulator.press μ K (c s.1) (s.1 i) s.2.1 (contacts.on who s.1 i s.2.2) := by
  have place {f : (ι → RodPlace ℝ³) → ℝ}
      (steady : IsSteady (coloniesWithin ι thin thick R) f) :
      IsSteady (coloniesWithin ι thin thick R ×ˢ {v : ℝ × Pull | ‖v‖ ≤ R}) fun s => f s.1 :=
    steady.along (fun _ within => within.1) fun _ _ => le_max_left _ _
  exact MicroSimulator.isSteady_press (x := fun s : (ι → RodPlace ℝ³) × ℝ × Pull => s.1 i)
    (g := fun s => contacts.on who s.1 i s.2.2) μ_pos thin_pos (fun s within => within.1 i)
    (fun s _ => crowd s.1)
    (place (steady_c R)) (place (isSteady_length.ofCell i))
    (place ((isSteady_radius thin_pos).ofCell i)) K_pos
    isSteady_quantity
    (contacts.isSteady_on thin_pos regular R who i).2.2.1.beside

include κ_nonneg

/-- **The velocity of each cell of a colony has no jump**, for the places of the colony, the
velocity of the fluid, and the pull of the links of the cell. -/
theorem isSteady_drift (R : ℝ) (who : ι → S × Tips) (i : ι) :
    IsSteady (coloniesWithin ι thin thick R ×ˢ {v : ℝ³ × Pull | ‖v‖ ≤ R})
      fun s => drift μ κ (c s.1) (s.1 i) s.2.1 (contacts.on who s.1 i s.2.2) := by
  obtain ⟨steady_F, _, _, steady_pressing⟩ := contacts.isSteady_on thin_pos regular R who i
  have place {F : Type} [NormedAddCommGroup F] {f : (ι → RodPlace ℝ³) → F}
      (steady : IsSteady (coloniesWithin ι thin thick R) f) :
      IsSteady (coloniesWithin ι thin thick R ×ˢ {v : ℝ³ × Pull | ‖v‖ ≤ R}) fun s => f s.1 :=
    steady.along (fun _ within => within.1) fun _ _ => le_max_left _ _
  exact MicroSimulator.isSteady_drift (x := fun s : (ι → RodPlace ℝ³) × ℝ³ × Pull => s.1 i)
    (g := fun s => contacts.on who s.1 i s.2.2) μ_pos κ_nonneg thin_pos (fun _ within => within.1 i)
    (fun s _ => crowd s.1) (place (steady_c R))
    (place (isSteady_axis.ofCell i)) (place (isSteady_length.ofCell i))
    (place ((isSteady_radius thin_pos).ofCell i))
    isSteady_quantity
    steady_F.beside steady_pressing.beside

/-- **The turn of each cell of a colony has no jump**, for the places of the colony, the gradient of
the velocity of the fluid, and the pull of the links of the cell. -/
theorem isSteady_turn (R : ℝ) (who : ι → S × Tips) (i : ι) :
    IsSteady (coloniesWithin ι thin thick R ×ˢ {v : (ℝ³ →L[ℝ] ℝ³) × Pull | ‖v‖ ≤ R})
      fun s => turn μ κ (c s.1) (s.1 i) s.2.1 (contacts.on who s.1 i s.2.2) := by
  obtain ⟨_, steady_Q, _, steady_pressing⟩ := contacts.isSteady_on thin_pos regular R who i
  have place {F : Type} [NormedAddCommGroup F] {f : (ι → RodPlace ℝ³) → F}
      (steady : IsSteady (coloniesWithin ι thin thick R) f) :
      IsSteady (coloniesWithin ι thin thick R ×ˢ {v : (ℝ³ →L[ℝ] ℝ³) × Pull | ‖v‖ ≤ R})
        fun s => f s.1 :=
    steady.along (fun _ within => within.1) fun _ _ => le_max_left _ _
  exact MicroSimulator.isSteady_turn
    (x := fun s : (ι → RodPlace ℝ³) × (ℝ³ →L[ℝ] ℝ³) × Pull => s.1 i)
    (g := fun s => contacts.on who s.1 i s.2.2) μ_pos κ_nonneg thin_pos (fun _ within => within.1 i)
    (fun s _ => crowd s.1) (place (steady_c R))
    (place (isSteady_axis.ofCell i)) (place (isSteady_length.ofCell i))
    (place ((isSteady_radius thin_pos).ofCell i))
    isSteady_quantity
    steady_Q.beside steady_pressing.beside

omit [Fintype ι] [LinearOrder ι] crowd steady_c in
/-- **No cell in fluid at rest moves faster than a multiple of the size of its colony**, of how far
out it lies and how many cells there are, and of how hard its links pull. -/
theorem exists_norm_drift_le [Finite S] : ∃ A, 0 ≤ A ∧
    ∀ {ι : Type} [Fintype ι] [LinearOrder ι] (who : ι → S × Tips) (R : ℝ),
    ∀ x ∈ coloniesWithin ι thin thick R, ∀ i c pull, 0 ≤ c →
      ‖drift μ κ c (x i) 0 (contacts.on who x i pull)‖ ≤
        A * (1 + R + Fintype.card ι + ‖pull.1‖) := by
  obtain ⟨A, A_nonneg, drift_le⟩ := MicroSimulator.exists_norm_drift_le μ_pos κ_nonneg thin_pos
  obtain ⟨B, B_nonneg, F_le⟩ := contacts.exists_norm_F_le thin_pos regular
  refine ⟨A * (B + 1), by positivity, fun {ι} _ _ who R x within i c pull crowd => ?_⟩
  have R_nonneg : 0 ≤ R := (norm_nonneg _).trans (within i).1
  have size_nonneg : 0 ≤ 1 + R + Fintype.card ι := by positivity
  rw [mul_assoc]
  refine (drift_le thick R _ (within i) c crowd _).trans
    (mul_le_mul_of_nonneg_left ((F_le who R x within i pull).trans ?_) A_nonneg)
  nlinarith [mul_nonneg B_nonneg (norm_nonneg pull.1)]

omit thin_pos regular μ_pos κ_nonneg crowd steady_c [Fintype ι] [LinearOrder ι] in
/-- **The fluid keeps the length of a unit axis** `p`, which is held to the unit ball where it
acts. -/
theorem abs_inner_jefferyRate_le (a : ℝ) (G : ℝ³ →L[ℝ] ℝ³) (p : ℝ³) :
    |⟪p, jefferyRate a G (heldInBall 1 p)⟫| ≤ ‖G‖ * |1 - ‖p‖ ^ 2| := by
  rcases le_or_gt ‖p‖ 1 with inside | outside
  · rw [heldInBall_eq inside, inner_jefferyRate, real_inner_self_eq_norm_sq, abs_mul, abs_mul]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    calc |shapeFactor a| * |⟪p, strainRate G p⟫| ≤ 1 * (‖p‖ * (‖G‖ * ‖p‖)) := by
          refine mul_le_mul (abs_shapeFactor_le a) ((abs_real_inner_le_norm _ _).trans ?_)
            (abs_nonneg _) zero_le_one
          gcongr
          exact (ContinuousLinearMap.le_opNorm _ _).trans (by gcongr; exact norm_strainRate_le G)
      _ ≤ 1 * (1 * (‖G‖ * 1)) := by gcongr
      _ = ‖G‖ := by ring
  · have pos : 0 < ‖p‖ := one_pos.trans outside
    have held : heldInBall 1 p = ‖p‖⁻¹ • p := by
      rw [heldInBall, one_mul, min_eq_right (inv_le_one_of_one_le₀ outside.le)]
    have unit : ‖heldInBall 1 p‖ = 1 := by
      rw [held, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ pos.ne']
    have back : p = ‖p‖ • heldInBall 1 p := by rw [held, smul_inv_smul₀ pos.ne']
    have none : ⟪p, jefferyRate a G (heldInBall 1 p)⟫ = 0 := by
      nth_rw 1 [back]
      rw [real_inner_smul_left, inner_jefferyRate_self unit, mul_zero]
    rw [none, abs_zero]
    positivity

omit crowd steady_c in
/-- **A turn keeps the length of a unit axis.** For the axis `p`, held to the unit ball where it
acts, `d‖p‖²/dt = 2 ⟪p, dp/dt⟫` is at most a multiple of `|1 - ‖p‖²|`. -/
theorem exists_inner_turn_le (R : ℝ) (who : ι → S × Tips) (i : ι) : ∃ A, 0 ≤ A ∧
    ∀ x ∈ coloniesWithin ι thin thick R, ∀ pull : Pull, ‖pull‖ ≤ R →
      ∀ c, 0 ≤ c → ∀ G : ℝ³ →L[ℝ] ℝ³, ‖G‖ ≤ R → ∀ p, (x i).2.1 = heldInBall 1 p →
        |⟪p, turn μ κ c (x i) G (contacts.on who x i pull)⟫| ≤ A * |1 - ‖p‖ ^ 2| := by
  obtain ⟨⟨B, B_le⟩, _⟩ := (contacts.isSteady_on thin_pos regular R who i).2.1
  refine ⟨|R| + (Real.pi * μ * thin ^ 3 / 8)⁻¹ * |B|, by positivity,
    fun x within pull pull_le c crowd G G_le p axis => ?_⟩
  have slow := one_div_tumbling_le μ_pos κ_nonneg thin_pos (within i) crowd
    (contacts.on who x i pull)
  have share := one_div_tumbling_mul_le μ_pos κ_nonneg thin_pos (within i) crowd
    (contacts.on who x i pull)
  unfold turn
  set ζ := tumbleIn μ (x i).2.2.1 (x i).2.2.2 c
  set b := 1 / (rubbing κ (x i) (contacts.on who x i pull) * _ / 12 + ζ)
  have Q_le := (B_le (x, pull) ⟨within, pull_le⟩).trans (le_abs_self B)
  set Q := (contacts.on who x i pull).Q
  rw [axis, smul_add, inner_add_right, add_mul]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [inner_smul_right, inner_smul_right, ← mul_assoc, abs_mul, abs_of_nonneg share.1]
    calc b * ζ * _ ≤ 1 * (‖G‖ * |1 - ‖p‖ ^ 2|) :=
          mul_le_mul share.2 (abs_inner_jefferyRate_le _ G p) (abs_nonneg _) zero_le_one
      _ ≤ |R| * |1 - ‖p‖ ^ 2| := by
          rw [one_mul]
          exact mul_le_mul_of_nonneg_right (G_le.trans (le_abs_self R)) (abs_nonneg _)
  rcases le_or_gt ‖p‖ 1 with inside | outside
  · have value : ⟪p, b • (Q - ⟪p, Q⟫ • p)⟫ = b * ⟪p, Q⟫ * (1 - ‖p‖ ^ 2) := by
      rw [inner_smul_right, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq]
      ring
    rw [heldInBall_eq inside, value, abs_mul, abs_mul, abs_of_nonneg slow.1]
    refine mul_le_mul_of_nonneg_right (mul_le_mul slow.2 ?_ (abs_nonneg _) (by positivity))
      (abs_nonneg _)
    calc |⟪p, Q⟫| ≤ ‖p‖ * ‖Q‖ := abs_real_inner_le_norm _ _
      _ ≤ 1 * |B| := by gcongr
      _ = |B| := one_mul _
  · have pos : 0 < ‖p‖ := one_pos.trans outside
    have held : heldInBall 1 p = ‖p‖⁻¹ • p := by
      rw [heldInBall, one_mul, min_eq_right (inv_le_one_of_one_le₀ outside.le)]
    have value : ⟪p, b • (Q - ⟪heldInBall 1 p, Q⟫ • heldInBall 1 p)⟫ = 0 := by
      rw [held, inner_smul_right, inner_sub_right, inner_smul_right, inner_smul_right,
        real_inner_smul_left, real_inner_self_eq_norm_sq]
      field_simp
      ring
    rw [value, abs_zero]
    positivity

end MicroSimulator.Contacts
