module

public import MicroSimulator.WellPosedness.Boundedness.Balance /- quantitiesAt, B_mono, gains -/
public import MicroSimulator.WellPosedness.Boundedness.Switches /- levelsOf -/

/-!
# How fast the levels of a cell change

Between events a cell keeps its properties, and its species change as it makes and loses them and as
it grows, which dilutes them. It moves as it is pushed and carried. In a colony whose quantities are
bounded all of this happens at bounded rates. So the levels that a cell has by itself change at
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
  refine ⟨V + V', by positivity, fun T reach start motion solves inRange le t t_mem i v => ?_⟩
  obtain ⟨grows, changes⟩ := makes T reach start motion solves inRange le t t_mem i
  have first : V * t ≤ (V + V') * t := mul_le_mul_of_nonneg_right (by linarith) t_mem.1
  have second : V' * t ≤ (V + V') * t := mul_le_mul_of_nonneg_right (by linarith) t_mem.1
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

end MicroSimulator.Model
