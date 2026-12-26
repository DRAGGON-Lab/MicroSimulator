module

public import MicroSimulator.WellPosedness.Boundedness.Balance /- quantitiesAt, B_mono, gains -/
public import MicroSimulator.WellPosedness.Boundedness.Switches /- levelsOf -/

/-!
# How fast the levels of a cell change

Between events a cell keeps its properties, and its species change as it makes and loses them and as
it grows, which dilutes them. It moves as it is pushed and carried, and it gets longer as it grows
and shorter as its load presses on it, `Model.exists_shortening_le`. In a colony whose quantities
are bounded all of this happens at bounded rates. So the levels that a cell has by itself change at
bounded speeds, `Model.exists_speed_le`, whichever way they go.
-/

@[expose] public section

open MeasureTheory Set

namespace MicroSimulator.Model

open Document Monomial

variable {model : Model}

/-- **A cell moves at a bounded speed** while the quantities of its colony are at most `K`. -/
theorem exists_move_le (limits : model.Limits) (sound : model.isSound) (K : ℝ) :
    ∃ V : ℝ, 0 ≤ V ∧ ∀ (T reach : ℝ) (start : model.State) (motion : MotionFrom start),
      model.coupled.IsSolution T start motion → InRange limits reach start →
      (∀ t ∈ Icc 0 T, ∀ v, quantitiesAt limits reach motion t v ≤ K) →
      ∀ t ∈ Icc 0 T, ∀ i, ‖(motion.cell t i).rest.x - (start.cell i).rest.x‖ ≤ V * t := by
  obtain ⟨C, C_nonneg, drift⟩ := exists_drifting_le limits sound K
  obtain ⟨S, S_nonneg, small⟩ := exists_total_le_of_le (model.production .colony) K
  refine ⟨C * S, by positivity, fun T reach start motion solves inRange le t t_mem i => ?_⟩
  have law := (drifts solves i).eq t t_mem
  rw [← solves.cell_start, law, add_sub_cancel_left]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const_ae ?_).trans_eq
    (by rw [sub_zero, abs_of_nonneg t_mem.1])
  filter_upwards [solves.flow] with s flowing s_mem
  rw [uIoc_of_le t_mem.1] at s_mem
  have s_mem' : s ∈ Icc 0 T := ⟨s_mem.1.le, s_mem.2.trans t_mem.2⟩
  have range := inRange_postureAt solves sound inRange s_mem'
  exact (norm_le_pi_norm (fun i => drifting (motion.u s) (postureAt motion s) i) i).trans
    ((drift _ _ (motion.instant start.t s) range (bears solves s_mem') (flowing s_mem')
      fun _ _ v _ => le s s_mem' v).trans (mul_le_mul_of_nonneg_left
        (small _ range.quantities_nonneg fun _ _ v _ => le s s_mem' v) C_nonneg))

/-- **A cell grows and its species change at bounded speeds** while the quantities of its colony are
at most `K`. -/
private theorem exists_making_speed_le (limits : model.Limits) (sound : model.isSound) (K : ℝ) :
    ∃ V : ℝ, 0 ≤ V ∧ ∀ (T reach : ℝ) (start : model.State) (motion : MotionFrom start),
      model.coupled.IsSolution T start motion → InRange limits reach start →
      (∀ t ∈ Icc 0 T, ∀ v, quantitiesAt limits reach motion t v ≤ K) →
      ∀ t ∈ Icc 0 T, ∀ i, |(motion.cell t i).rest.B - (start.cell i).rest.B| ≤ V * t ∧
        ∀ s, |(motion.cell t i).q s - (start.cell i).q s| ≤ V * t := by
  obtain ⟨Λ, Λ_nonneg, making⟩ := exists_making_le limits sound K
  refine ⟨|K| * Λ + Λ, by positivity, fun T reach start motion solves inRange le t t_mem i => ?_⟩
  have T_nonneg := t_mem.1.trans t_mem.2
  have zero_mem : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, T_nonneg⟩
  have B_pos := (motion.cell t i).rest.B_pos
  have bounds u (u_mem : u ∈ Icc 0 T) := making _ _ (inRange_postureAt solves sound inRange u_mem)
    (bears solves u_mem) (le u u_mem) i
  have inside {u : ℝ} (u_mem : u ∈ Icc 0 t) : u ∈ Icc 0 T := ⟨u_mem.1, u_mem.2.trans t_mem.2⟩
  -- the biomass, by which growth dilutes
  have grown := (gains solves T_nonneg i).eq t t_mem
  have mono := B_mono solves sound inRange zero_mem t_mem t_mem.1 i
  have grown_le : ∫ u in 0..t, rateAt motion i u * (motion.cell u i).rest.B ≤
      Λ * (motion.cell t i).rest.B * t := by
    have := intervalIntegral.integral_mono_on t_mem.1
      ((gains solves T_nonneg i).integrable_of_mem t_mem)
      (intervalIntegrable_const (c := Λ * (motion.cell t i).rest.B)) fun u u_mem =>
        mul_le_mul (bounds u (inside u_mem)).1
          (B_mono solves sound inRange (inside u_mem) t_mem u_mem.2 i)
          (motion.cell u i).rest.B_pos.le Λ_nonneg
    rwa [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm t] at this
  have B_le : (motion.cell t i).rest.B ≤ |K| :=
    (B_le_biomass (state := (postureAt motion t).toState) i).trans
      ((le t t_mem .biomass).trans (le_abs_self K))
  rw [← solves.cell_start]
  refine ⟨?_, fun s => ?_⟩
  · rw [abs_of_nonneg (sub_nonneg.mpr mono)]
    have more : Λ * (motion.cell t i).rest.B * t ≤ (|K| * Λ + Λ) * t :=
      mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left B_le Λ_nonneg).trans
        (by linarith)) t_mem.1
    linarith
  -- what the cell makes and loses
  have law := solves.expresses i s
  have made := law.eq t t_mem
  set make : ℝ := ∫ u in 0..t, model.coupled.rules.expression
    (model.coupled.reading (motion.instant start.t u) i)
      (model.coupled.gain (motion.instant start.t u) i) s * (motion.cell u i).rest.B
  have make_le : |make| ≤ Λ * (motion.cell t i).rest.B * t := by
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := t)
      (C := Λ * (motion.cell t i).rest.B)
      (f := fun u => model.coupled.rules.expression
        (model.coupled.reading (motion.instant start.t u) i)
          (model.coupled.gain (motion.instant start.t u) i) s * (motion.cell u i).rest.B)
      fun u u_mem => by
        rw [uIoc_of_le t_mem.1] at u_mem
        have u_mem' : u ∈ Icc 0 t := ⟨u_mem.1.le, u_mem.2⟩
        rw [gain_eq, Real.norm_eq_abs, abs_mul, abs_of_pos (motion.cell u i).rest.B_pos]
        exact mul_le_mul ((bounds u (inside u_mem')).2 s)
          (B_mono solves sound inRange (inside u_mem') t_mem u_mem.2 i)
          (motion.cell u i).rest.B_pos.le Λ_nonneg
    simpa [abs_of_nonneg t_mem.1] using this
  -- the level at the start
  have q_nonneg := solves.species_nonneg 0 zero_mem i s
  have q_le : (motion.cell 0 i).q s ≤ |K| :=
    ((le_abs_self _).trans (norm_le_pi_norm (fun i => (motion.cell 0 i).q s) i)).trans
      ((le 0 zero_mem (.species s)).trans (le_abs_self K))
  refine le_of_mul_le_mul_right ?_ B_pos
  rw [← abs_of_pos B_pos, ← abs_mul, abs_of_pos B_pos]
  have split : ((motion.cell t i).q s - (motion.cell 0 i).q s) * (motion.cell t i).rest.B =
      make - (motion.cell 0 i).q s *
        ((motion.cell t i).rest.B - (motion.cell 0 i).rest.B) := by
    linear_combination made
  rw [split]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_of_nonneg q_nonneg, abs_of_nonneg (sub_nonneg.mpr mono)]
  have diluted : (motion.cell 0 i).q s *
      ((motion.cell t i).rest.B - (motion.cell 0 i).rest.B) ≤
        |K| * (Λ * (motion.cell t i).rest.B * t) :=
    mul_le_mul q_le (by linarith) (sub_nonneg.mpr mono) (abs_nonneg K)
  linarith

/-- **The load on a cell presses it shorter at a bounded speed** in a colony whose quantities are at
most `K`. -/
theorem exists_shortening_le (limits : model.Limits) (sound : model.isSound) (K : ℝ) :
    ∃ V : ℝ, 0 ≤ V ∧ ∀ (reach : ℝ) (now : model.Posture) (_ : InRange limits reach now.toState)
      (_ : model.Bears now), (∀ v, quantities now.toState reach v ≤ K) →
        ∀ i, |shortening now i| ≤ V := by
  have thin := limits.thinnest_pos
  obtain ⟨A, A_nonneg, load_le⟩ :=
    Contacts.exists_load_le thin (isRegular_of_isSound sound limits) K
  obtain ⟨B, B_nonneg, press_le⟩ := exists_abs_press_le (viscosity_pos model)
    (Rat.cast_pos.mpr model.mechanics.axialStiffness.2) thin K
  set P := (model.environment.adhesion.sites : ℝ) * model.linkLaw.strength
  have P_nonneg : 0 ≤ P := mul_nonneg (Nat.cast_nonneg _) model.linkLaw.strength_nonneg
  refine ⟨B * (A * (1 + |K| / (2 * limits.thinnest)) + P + |K|), by positivity,
    fun reach now range bears le i => ?_⟩
  have reach_le : reach ≤ K := le .colony
  have places := range.places_mem bears
  have within : (fun i => (now.rod i).place) ∈
      coloniesWithin now.alive limits.thinnest limits.thickest K := fun i =>
    have ⟨near, short, ⟨l_nonneg, l_le⟩, radius⟩ := places i
    ⟨near.trans reach_le, short, ⟨l_nonneg, l_le.trans reach_le⟩, radius⟩
  have cells : (now.alive.card : ℝ) ≤ |K| / (2 * limits.thinnest) := range.card_le.trans
    (div_le_div_of_nonneg_right (reach_le.trans (le_abs_self K)) (by positivity))
  have load : (now.g i).load ≤ A * (1 + |K| / (2 * limits.thinnest)) + P := by
    rw [bears.forces_eq i]
    refine (load_le (fun j => (now.cell j).mark.who) _ within i _).trans (add_le_add ?_
      (LinkLaw.abs_pull_load_le (range.links_le i) _ (within i).2.1))
    rw [Fintype.card_coe]
    gcongr
  have pressed := range.orderly.pressed i
  have short : |(now.cell i).C| ≤ |K| := by
    rw [abs_of_nonneg pressed.1]
    have r_pos := (now.cell i).rest.r_pos
    have L_le : (now.cell i).rest.L ≤ K :=
      ((le_abs_self _).trans (norm_le_pi_norm (fun i => (now.cell i).rest.L) i)).trans (le .length)
    unfold Rod.L at L_le
    linarith [pressed.2, le_abs_self K]
  refine (press_le _ _ (within i) _ (crowdedBy_nonneg now i) _ _ (bears.load_nonneg i)).trans ?_
  exact mul_le_mul_of_nonneg_left (add_le_add load short) B_nonneg

/-- **A cell gets longer and shorter at a bounded speed** under its load, while the quantities of
its colony are at most `K`. -/
private theorem exists_lengthening_le (limits : model.Limits) (sound : model.isSound) (K : ℝ) :
    ∃ V : ℝ, 0 ≤ V ∧ ∀ (T reach : ℝ) (start : model.State) (motion : MotionFrom start),
      model.coupled.IsSolution T start motion → InRange limits reach start →
      (∀ t ∈ Icc 0 T, ∀ v, quantitiesAt limits reach motion t v ≤ K) →
      ∀ t ∈ Icc 0 T, ∀ i, |(motion.cell t i).pressed.l - (start.cell i).pressed.l| ≤ V * t := by
  obtain ⟨Λ, Λ_nonneg, making⟩ := exists_making_le limits sound K
  obtain ⟨V, V_nonneg, shorten⟩ := exists_shortening_le limits sound K
  refine ⟨Λ * |K| + V, by positivity, fun T reach start motion solves inRange le t t_mem i => ?_⟩
  have zero_mem : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, t_mem.1.trans t_mem.2⟩
  have small {f : ℝ → ℝ} {M : ℝ} (f_le : ∀ u ∈ Icc 0 T, |f u| ≤ M) :
      |∫ u in 0..t, f u| ≤ M * t := by
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := t) (C := M) (f := f)
      fun u u_mem => by
        rw [uIoc_of_le t_mem.1] at u_mem
        exact f_le u ⟨u_mem.1.le, u_mem.2.trans t_mem.2⟩
    rwa [sub_zero, abs_of_nonneg t_mem.1] at this
  have range {u : ℝ} (u_mem : u ∈ Icc 0 T) := inRange_postureAt solves sound inRange u_mem
  have grown := (lengthens solves i).eq t t_mem
  have yielded := (solves.yields i).eq t t_mem
  have grown_le := small (f := fun u => model.growing (postureAt motion u) i *
      (motion.cell u i).rest.L) (M := Λ * |K|) fun u u_mem => by
    have L_pos := (motion.cell u i).rest.L_pos
    have growing := (range u_mem).growing_nonneg sound (bears solves u_mem) i
    rw [abs_mul, abs_of_nonneg growing, abs_of_pos L_pos]
    refine mul_le_mul (making _ _ (range u_mem) (bears solves u_mem) (le u u_mem) i).1 ?_ L_pos.le
      Λ_nonneg
    exact ((le_abs_self _).trans (norm_le_pi_norm (fun i => (motion.cell u i).rest.L) i)).trans
      ((le u u_mem .length).trans (le_abs_self K))
  have yielded_le := small (f := fun u => shortening (postureAt motion u) i) fun u u_mem =>
    shorten _ _ (range u_mem) (bears solves u_mem) (le u u_mem) i
  rw [← solves.cell_start, (solves.isPressed t_mem i).l_eq, (solves.isPressed zero_mem i).l_eq]
  have split : (motion.cell t i).rest.l - (motion.cell t i).C -
      ((motion.cell 0 i).rest.l - (motion.cell 0 i).C) =
        (∫ u in 0..t, model.growing (postureAt motion u) i * (motion.cell u i).rest.L) -
          ∫ u in 0..t, shortening (postureAt motion u) i := by
    change _ = _ - ∫ u in 0..t, model.coupled.yielding (motion.instant start.t u) i
    linear_combination grown - yielded
  rw [split]
  exact (abs_sub _ _).trans (by linarith)

/-- **The levels that a cell has by itself change at a bounded speed** while the quantities of its
colony are at most `K`. -/
theorem exists_speed_le (limits : model.Limits) (sound : model.isSound) (K : ℝ) :
    ∃ V : ℝ, 0 ≤ V ∧ ∀ (T reach : ℝ) (start : model.State) (motion : MotionFrom start),
      model.coupled.IsSolution T start motion → InRange limits reach start →
      (∀ t ∈ Icc 0 T, ∀ v, quantitiesAt limits reach motion t v ≤ K) →
      ∀ t ∈ Icc 0 T, ∀ i v,
        |(motion.cell t i).levels v - (start.cell i).levels v| ≤ V * t := by
  obtain ⟨V, V_nonneg, makes⟩ := exists_making_speed_le limits sound K
  obtain ⟨V', V'_nonneg, moves⟩ := exists_move_le limits sound K
  obtain ⟨W, W_nonneg, lengthens⟩ := exists_lengthening_le limits sound K
  refine ⟨V + V' + W, by positivity, fun T reach start motion solves inRange le t t_mem i v => ?_⟩
  obtain ⟨grows, changes⟩ := makes T reach start motion solves inRange le t t_mem i
  have first : V * t ≤ (V + V' + W) * t := mul_le_mul_of_nonneg_right (by linarith) t_mem.1
  have second : V' * t ≤ (V + V' + W) * t := mul_le_mul_of_nonneg_right (by linarith) t_mem.1
  have third : W * t ≤ (V + V' + W) * t := mul_le_mul_of_nonneg_right (by linarith) t_mem.1
  cases v with
  | species s => exact (changes s).trans first
  | property p =>
    have same : (motion.cell t i).levels (.property p) = (start.cell i).levels (.property p) :=
      congrArg (fun mark : Mark model.names => mark.property p) (solves.mark t t_mem i)
    rw [same, sub_self, abs_zero]
    exact mul_nonneg (by positivity) t_mem.1
  | center j =>
    exact ((Real.norm_eq_abs _).symm.trans_le (PiLp.norm_apply_le
      ((motion.cell t i).rest.x - (start.cell i).rest.x) j)).trans
        ((moves T reach start motion solves inRange le t t_mem i).trans second)
  | biomass => exact grows.trans first
  | length => exact (lengthens T reach start motion solves inRange le t t_mem i).trans third
  | radius =>
    change |(motion.cell t i).rest.r - (start.cell i).rest.r| ≤ _
    rw [solves.radius t t_mem i, sub_self, abs_zero]
    exact mul_nonneg (by positivity) t_mem.1

end MicroSimulator.Model
