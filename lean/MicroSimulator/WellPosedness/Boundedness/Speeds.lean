module

public import MicroSimulator.WellPosedness.Boundedness.Balance /- quantitiesAt, B_mono, gains -/
public import MicroSimulator.WellPosedness.Boundedness.Switches /- levelsOf -/

/-!
# How fast the levels of a cell change

Between events a cell keeps its properties, and its species change as it makes and loses them and as
it grows, which dilutes them. In a colony whose quantities are bounded both happen at bounded rates.
So the levels that conditions compare change at bounded speeds, `Model.exists_speed_le`, whichever
way they go.
-/

@[expose] public section

open MeasureTheory Set

namespace MicroSimulator.Model

open Document

variable {model : Model}

/-- **The species and properties of a cell change at a bounded speed** while the quantities of its
colony are at most `K`. -/
theorem exists_speed_le (limits : model.Limits) (sound : model.isSound) (K : ℝ) :
    ∃ V : ℝ, 0 ≤ V ∧ ∀ (T reach : ℝ) (start : model.State) (motion : MotionFrom start),
      model.coupled.IsSolution T start motion → InRange limits reach start →
      (∀ t ∈ Icc 0 T, ∀ v, quantitiesAt limits reach motion t v ≤ K) →
      ∀ t ∈ Icc 0 T, ∀ i v,
        |(motion.cell t i).levels v - (start.cell i).levels v| ≤ V * t := by
  obtain ⟨Λ, Λ_nonneg, making⟩ := exists_making_le limits sound K
  refine ⟨|K| * Λ + Λ, by positivity,
    fun T reach start motion solves inRange le t t_mem i v => ?_⟩
  have T_nonneg := t_mem.1.trans t_mem.2
  have zero_mem : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, T_nonneg⟩
  cases v with
  | inr p =>
    have same : (motion.cell t i).levels (.inr p) = (start.cell i).levels (.inr p) :=
      congrArg (fun mark : Mark model.names => mark.property p) (solves.mark t t_mem i)
    rw [same, sub_self, abs_zero]
    exact mul_nonneg (by positivity) t_mem.1
  | inl s =>
    change |(motion.cell t i).q s - (start.cell i).q s| ≤ _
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
    rw [← solves.cell_start]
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

end MicroSimulator.Model
