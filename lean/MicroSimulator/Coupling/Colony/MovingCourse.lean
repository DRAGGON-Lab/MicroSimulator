module

public import MicroSimulator.Coupling.Colony.MovingColony /- MovingColony -/
public import MicroSimulator.Transport.Evolution.Cutoff /- exists_isMild_of_bound -/
public import MicroSimulator.Transport.Signals.Made /- Carries.exists_reacting -/
public import Mathlib.MeasureTheory.SpecificCodomains.Pi /- MemLp of coordinates -/

/-!
# The course of a colony whose cells share signals

A *course* of a `MovingColony` is what its signals and numbers do over a time: each number is the
integral of its rate, and each signal solves the weak equation of its transport, with what the cells
make and take. `MovingColony.IsCourse` states this, and it is what the coupled model demands of such
a colony.

A course is the same as a solution for the contents of the colony, whose signals are fields with a
finite amount. `IsCourse.isMild` is one direction. The other, `exists_isCourse_of_isMild`, has to
find the gradient that a course must have. A solution for the amounts tells what the cells sense at
each time, and with that known the equation of each signal is linear and has a solution that is
bounded and has a gradient. The two agree, since the linear equation has one solution among
fields with a finite amount.

Two theorems follow. A colony has one course from each start, `IsCourse.unique`. And it has one for
as long as its contents stay bounded, `exists_isCourse`.
-/

@[expose] public section

open MeasureTheory Set

namespace MicroSimulator

/-! ### The law of the contents -/

section Law

variable {μ : Measure ℝ³} {κ J : Type*} [Fintype κ] [Fintype J] {v T₀ : ℝ}

/-- **Numbers that fall** at the rate `v`, with what is added to them. -/
def decay (J : Type*) [Fintype J] (v : ℝ) : SpreadingLaw (J → ℝ) := fun T g z =>
  MemLp g 2 (volume.restrict (Icc 0 T)) ∧
    ∀ j, Integrates T (fun t => z t j) fun t => -(v * z t j) + g t j

/-- It is a law of spreading. -/
theorem isSpreading_decay (v_nonneg : 0 ≤ v) : IsSpreading (decay J v) T₀ 1 := by
  have part {T : ℝ} {g : ℝ → J → ℝ} (T_nonneg : 0 ≤ T)
      (square : MemLp g 2 (volume.restrict (Icc 0 T))) (j : J) :
      IntervalIntegrable (fun t => g t j) volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le T_nonneg).mpr
      ((square.eval j).integrable one_le_two)
  refine ⟨le_rfl, ?_, fun law => law.1, ?_, ?_, ?_, ?_⟩
  · rintro T g z ⟨-, law⟩
    rcases lt_or_ge T 0 with negative | T_nonneg
    · rw [Icc_eq_empty (not_le.mpr negative)]
      exact continuousOn_empty _
    · exact continuousOn_pi.mpr fun j => (law j).continuousOn T_nonneg
  · intro T g T_mem square z₀
    let z (t : ℝ) (j : J) : ℝ :=
      Real.exp (-(v * t)) * z₀ j + ∫ s in 0..t, Real.exp (-(v * (t - s))) * g s j
    have start : z 0 = z₀ := funext fun j => by simp [z]
    refine ⟨z, ⟨square, fun j => (integrates_decay_iff T_mem.1 (part T_mem.1 square j)).mpr
      fun t _ => ?_⟩, start⟩
    rw [start]
  · rintro T g g' z z' T_mem ⟨square, law⟩ ⟨square', law'⟩ t t_mem
    have added_nonneg : 0 ≤ ∫ s in 0..t, ‖g s - g' s‖ :=
      intervalIntegral.integral_nonneg t_mem.1 fun _ _ => norm_nonneg _
    rw [one_mul]
    refine (pi_norm_le_iff_of_nonneg (add_nonneg (norm_nonneg _) added_nonneg)).mpr fun j => ?_
    have eq := (integrates_decay_iff T_mem.1 (part T_mem.1 square j)).mp (law j) t t_mem
    have eq' := (integrates_decay_iff T_mem.1 (part T_mem.1 square' j)).mp (law' j) t t_mem
    have inside : uIcc 0 t ⊆ uIcc 0 T := uIcc_subset_uIcc_left (by rwa [uIcc_of_le T_mem.1])
    have left {h : ℝ → J → ℝ} (h_square : MemLp h 2 (volume.restrict (Icc 0 T))) :
        IntervalIntegrable (fun s => Real.exp (-(v * (t - s))) * h s j) volume 0 t :=
      ((part T_mem.1 h_square j).mono_set inside).continuousOn_mul
        (Continuous.continuousOn (by fun_prop))
    have small (s : ℝ) (s_nonneg : 0 ≤ s) : |Real.exp (-(v * s))| ≤ 1 := by
      rw [Real.abs_exp]
      exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg v_nonneg s_nonneg))
    have split : (z t - z' t) j = Real.exp (-(v * t)) * (z 0 - z' 0) j +
        ∫ s in 0..t, Real.exp (-(v * (t - s))) * (g s - g' s) j := by
      have each (s : ℝ) : Real.exp (-(v * (t - s))) * (g s - g' s) j =
          Real.exp (-(v * (t - s))) * g s j - Real.exp (-(v * (t - s))) * g' s j := mul_sub _ _ _
      simp only [each]
      rw [intervalIntegral.integral_sub (left square) (left square'), Pi.sub_apply, Pi.sub_apply,
        eq, eq']
      ring
    rw [split]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (small t t_mem.1)).trans
        (norm_le_pi_norm (z 0 - z' 0) j)
    · refine intervalIntegral.norm_integral_le_of_norm_le t_mem.1 (.of_forall fun s s_mem => ?_)
        (intervalIntegrable_norm_sub square square' t_mem)
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (small _ (sub_nonneg.mpr s_mem.2))).trans
        (norm_le_pi_norm (g s - g' s) j)
  · rintro T T' g z ⟨square, law⟩ T'_mem
    exact ⟨square.mono_measure (Measure.restrict_mono (Icc_subset_Icc_right T'_mem.2) le_rfl),
      fun j => ⟨(law j).integrable_of_mem T'_mem,
        fun t t_mem => (law j).eq t ⟨t_mem.1, t_mem.2.trans T'_mem.2⟩⟩⟩
  · rintro T g g' z z' T_nonneg ⟨square, law⟩ same_g same_z
    refine ⟨square.ae_eq ((ae_restrict_iff' measurableSet_Icc).mpr (.of_forall same_g)),
      fun j => (law j).congr_ae T_nonneg (fun t t_mem => by rw [same_z t t_mem])
        (.of_forall fun t t_mem => ?_)⟩
    rw [same_z t t_mem, same_g t t_mem]

/-- **By the clock**: what falls does so at all times alike. -/
theorem isClocked_decay (v_nonneg : 0 ≤ v) : IsClocked (fun _ => decay J v) T₀ 1 where
  spreading _ := isSpreading_decay v_nonneg
  later := by
    rintro a T r g z ⟨square, law⟩ r_mem
    refine ⟨memLp_later r_mem.1 (by rwa [add_sub_cancel]), fun j => ?_⟩
    have rest := (law j).restart r_mem
    simp only [add_comm r] at rest
    exact rest
  settles b x ε ε_pos := by
    have continuous : Continuous fun r : ℝ => (1 - Real.exp (-(v * r))) * ‖x‖ := by fun_prop
    obtain ⟨η, η_pos, small⟩ := Metric.eventually_nhds_iff.mp
      (continuous.continuousAt.eventually_lt continuousAt_const
        (by simpa using ε_pos : (1 - Real.exp (-(v * 0))) * ‖x‖ < ε))
    refine ⟨η / 2, by positivity, ?_⟩
    rintro a a_mem z ⟨-, law⟩ start t t_mem
    have r_nonneg : 0 ≤ b - a := sub_nonneg.mpr a_mem.2
    have near := small (y := t) (by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg t_mem.1]
      linarith [t_mem.2, a_mem.1])
    refine le_trans ((pi_norm_le_iff_of_nonneg ?_).mpr fun j => ?_) near.le
    · exact mul_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr
        (neg_nonpos.mpr (mul_nonneg v_nonneg t_mem.1)))) (norm_nonneg _)
    have eq := (integrates_decay_iff (g := fun _ => 0) r_nonneg intervalIntegrable_const).mp
      (law j) t t_mem
    simp only [mul_zero, intervalIntegral.integral_zero, add_zero] at eq
    rw [Pi.sub_apply, eq, start, show Real.exp (-(v * t)) * x j - x j =
      -((1 - Real.exp (-(v * t))) * x j) by ring, norm_neg, norm_mul, Real.norm_of_nonneg
        (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg v_nonneg t_mem.1))))]
    exact mul_le_mul_of_nonneg_left (norm_le_pi_norm x j) (sub_nonneg.mpr (Real.exp_le_one_iff.mpr
      (neg_nonpos.mpr (mul_nonneg v_nonneg t_mem.1))))

/-- **Numbers that start proper and gain what is proper** are proper. -/
theorem nonneg_of_decay {T : ℝ} {g z : ℝ → J → ℝ} (T_nonneg : 0 ≤ T) (law : decay J v T g z) {j : J}
    (start : 0 ≤ z 0 j) (gains : ∀ t ∈ Icc 0 T, 0 ≤ g t j) : ∀ t ∈ Icc 0 T, 0 ≤ z t j := by
  intro t t_mem
  have integrable : IntervalIntegrable (fun t => g t j) volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le T_nonneg).mpr
      ((law.1.eval j).integrable one_le_two)
  rw [(integrates_decay_iff T_nonneg integrable).mp (law.2 j) t t_mem]
  exact add_nonneg (mul_nonneg (Real.exp_pos _).le start)
    (intervalIntegral.integral_nonneg t_mem.1 fun s s_mem =>
      mul_nonneg (Real.exp_pos _).le (gains s ⟨s_mem.1, s_mem.2.trans t_mem.2⟩))

/-- **The law of the contents with no cell at work**: each signal spreads by its own law, and each
number falls at the rate `v`, which the reaction gives back. -/
def contentsLaw (S : κ → SpreadingLaw (AmountField μ)) (v : ℝ) :
    SpreadingLaw (Contents μ κ J) := fun T g y =>
  (∀ k, S k T (fun t => (g t).1 k) fun t => (y t).1 k) ∧
    decay J v T (fun t => (g t).2) fun t => (y t).2

/-- It is a law of spreading. -/
theorem isSpreading_contentsLaw {S : κ → SpreadingLaw (AmountField μ)}
    (spreading : ∀ k, IsSpreading (S k) T₀ 1) (v_nonneg : 0 ≤ v) :
    IsSpreading (contentsLaw (J := J) S v) T₀ 1 := by
  have numbers := isSpreading_decay (J := J) (T₀ := T₀) v_nonneg
  have square {T : ℝ} {g y : ℝ → Contents μ κ J} (law : contentsLaw S v T g y) :
      MemLp g 2 (volume.restrict (Icc 0 T)) := by
    have signals : MemLp (fun t => (g t).1) 2 (volume.restrict (Icc 0 T)) :=
      .of_eval fun k => (spreading k).square (law.1 k)
    refine (signals.norm.add law.2.1.norm).of_le_mul (c := 1)
      (signals.aestronglyMeasurable.prodMk law.2.1.aestronglyMeasurable) (.of_forall fun t => ?_)
    rw [one_mul, Pi.add_apply, Real.norm_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
    exact max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _))
  refine ⟨le_rfl, fun law => ?_, square, ?_, ?_, ?_, ?_⟩
  · exact (continuousOn_pi.mpr fun k => (spreading k).continuousOn (law.1 k)).prodMk
      (numbers.continuousOn law.2)
  · intro T g T_mem g_square x
    have signal (k : κ) : MemLp (fun t => (g t).1 k) 2 (volume.restrict (Icc 0 T)) :=
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : κ => AmountField μ) k).comp
        (ContinuousLinearMap.fst ℝ (κ → AmountField μ) (J → ℝ))).comp_memLp' g_square
    choose c c_law c_start using fun k => (spreading k).exists_of T_mem (signal k) (x.1 k)
    obtain ⟨z, z_law, z_start⟩ := numbers.exists_of T_mem
      ((ContinuousLinearMap.snd ℝ (κ → AmountField μ) (J → ℝ)).comp_memLp' g_square) x.2
    exact ⟨fun t => (fun k => c k t, z t), ⟨c_law, z_law⟩, Prod.ext (funext c_start) z_start⟩
  · intro T g g' y y' T_mem law law' t t_mem
    have total := intervalIntegrable_norm_sub (square law) (square law') t_mem
    have less {a : ℝ → ℝ} (integrable : IntervalIntegrable a volume 0 t)
        (le : ∀ s, a s ≤ ‖g s - g' s‖) : ∫ s in 0..t, a s ≤ ∫ s in 0..t, ‖g s - g' s‖ :=
      intervalIntegral.integral_mono_on t_mem.1 integrable total fun s _ => le s
    have added_nonneg : 0 ≤ ∫ s in 0..t, ‖g s - g' s‖ :=
      intervalIntegral.integral_nonneg t_mem.1 fun _ _ => norm_nonneg _
    rw [one_mul]
    refine max_le ((pi_norm_le_iff_of_nonneg (add_nonneg (norm_nonneg _) added_nonneg)).mpr
      fun k => ?_) ?_
    · refine ((spreading k).near T_mem (law.1 k) (law'.1 k) t t_mem).trans ?_
      rw [one_mul]
      exact add_le_add (MovingColony.norm_signal_le (y 0 - y' 0) k)
        (less (intervalIntegrable_norm_sub ((spreading k).square (law.1 k))
          ((spreading k).square (law'.1 k)) t_mem)
          fun s => MovingColony.norm_signal_le (g s - g' s) k)
    · refine (numbers.near T_mem law.2 law'.2 t t_mem).trans ?_
      rw [one_mul]
      exact add_le_add (norm_snd_le (y 0 - y' 0)) (less (intervalIntegrable_norm_sub law.2.1
        law'.2.1 t_mem) fun s => norm_snd_le (g s - g' s))
  · exact fun law T'_mem => ⟨fun k => (spreading k).mono (law.1 k) T'_mem,
      numbers.mono law.2 T'_mem⟩
  · intro T g g' y y' T_nonneg law same_g same_y
    exact ⟨fun k => (spreading k).congr T_nonneg (law.1 k) (fun t t_mem => by rw [same_g t t_mem])
      fun t t_mem => by rw [same_y t t_mem], numbers.congr T_nonneg law.2
        (fun t t_mem => by rw [same_g t t_mem]) fun t t_mem => by rw [same_y t t_mem]⟩

/-- **By the clock** it depends on it as the laws of the signals do. -/
theorem isClocked_contentsLaw {S : ℝ → κ → SpreadingLaw (AmountField μ)}
    (clocked : ∀ k, IsClocked (fun a => S a k) T₀ 1) (v_nonneg : 0 ≤ v) :
    IsClocked (fun a => contentsLaw (J := J) (S a) v) T₀ 1 where
  spreading a := isSpreading_contentsLaw (fun k => (clocked k).spreading a) v_nonneg
  later {a _ _ _ _} law r_mem := ⟨fun k => (clocked k).later (law.1 k) r_mem,
    (isClocked_decay (T₀ := T₀) v_nonneg).later (a := a) law.2 r_mem⟩
  settles b x ε ε_pos := by
    choose η η_pos signals using fun k => (clocked k).settles b (x.1 k) ε ε_pos
    obtain ⟨η', η'_pos, numbers⟩ :=
      (isClocked_decay (J := J) (T₀ := T₀) v_nonneg).settles b x.2 ε ε_pos
    obtain ⟨least, least_pos, least_le⟩ : ∃ least > 0, ∀ k, least ≤ η k := by
      rcases isEmpty_or_nonempty κ with none | some
      · exact ⟨1, one_pos, isEmptyElim⟩
      · obtain ⟨k, least⟩ := Finite.exists_min η
        exact ⟨η k, η_pos k, least⟩
    refine ⟨min least η', lt_min least_pos η'_pos, fun a a_mem y law start t t_mem => ?_⟩
    refine max_le ((pi_norm_le_iff_of_nonneg ε_pos.le).mpr fun k => ?_) ?_
    · exact signals k a ⟨by linarith [a_mem.1, min_le_left least η', least_le k], a_mem.2⟩ _
        (law.1 k) (congrFun (congrArg Prod.fst start) k) t t_mem
    · exact numbers a ⟨by linarith [a_mem.1, min_le_right least η'], a_mem.2⟩ _ law.2
        (congrArg Prod.snd start) t t_mem

end Law

section Part

variable {μ : Measure ℝ³} {κ J : Type*} [Fintype κ] [Fintype J] (signed : J → Prop)

open Classical in
/-- **The proper part** of contents: without what is negative and may not be. -/
noncomputable def properPart (y : Contents μ κ J) : Contents μ κ J :=
  (y.1⁺, fun j => if signed j then y.2 j else (y.2 j)⁺)

omit [Fintype κ] [Fintype J] in
/-- It is proper. -/
theorem isProper_properPart (y : Contents μ κ J) : IsProper signed (properPart signed y) where
  signals k := posPart_nonneg (y.1 k)
  numbers j unsigned := by
    simp only [properPart, unsigned, ite_false]
    exact posPart_nonneg _

variable {signed}

omit [Fintype κ] [Fintype J] in
/-- What is proper is its own proper part. -/
theorem IsProper.properPart_eq {y : Contents μ κ J} (proper : IsProper signed y) :
    properPart signed y = y := by
  refine Prod.ext (funext fun k => posPart_eq_self.mpr (proper.signals k)) (funext fun j => ?_)
  by_cases may : signed j
  · simp [properPart, may]
  · simpa [properPart, may] using proper.numbers j may

variable (signed)

/-- Leaving out what is negative brings no contents farther apart. -/
theorem norm_properPart_sub_le (x y : Contents μ κ J) :
    ‖properPart signed x - properPart signed y‖ ≤ ‖x - y‖ := by
  refine max_le ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun k => ?_)
    ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun j => ?_)
  · have near := lipschitzWith_posPart.norm_sub_le (x.1 k) (y.1 k)
    rw [NNReal.coe_one, one_mul] at near
    exact near.trans (MovingColony.norm_signal_le (x - y) k)
  · refine le_trans ?_ ((norm_le_pi_norm (x - y).2 j).trans (norm_snd_le (x - y)))
    by_cases may : signed j
    · simp [properPart, may]
    · have near := lipschitzWith_posPart.norm_sub_le (x.2 j) (y.2 j)
      rw [NNReal.coe_one, one_mul] at near
      simpa [properPart, may] using near

end Part

/-- What is Lipschitz on a ball varies continuously along what does and stays in the ball. -/
theorem IsLipschitzWithin.continuousOn_comp {E F X : Type*} [NormedAddCommGroup E]
    [NormedAddCommGroup F] [TopologicalSpace X] {R : ℝ} {f : E → F} (hf : IsLipschitzWithin R f)
    {y : X → E} {s : Set X} (continuous : ContinuousOn y s) (within : ∀ t ∈ s, ‖y t‖ ≤ R) :
    ContinuousOn (fun t => f (y t)) s := by
  obtain ⟨K, K_nonneg, le⟩ := hf
  have lipschitz : LipschitzOnWith K.toNNReal f {x | ‖x‖ ≤ R} :=
    LipschitzOnWith.of_dist_le_mul fun x x_mem y y_mem => by
      rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ K_nonneg]
      exact le x y x_mem y_mem
  exact lipschitz.continuousOn.comp continuous within

/-! ### Courses -/

namespace MovingColony

variable {σ κ ι J : Type*} [Fintype κ] [Fintype ι] [Fintype J] {device : Device σ}
  [IsFiniteMeasure device.volume]

/-- The contents of a colony with the signals `c` and the numbers `z`. -/
noncomputable def contents (c : κ → Lp ℝ 2 device.volume) (z : J → ℝ) :
    Contents device.volume κ J :=
  (fun k => toAmount _ (c k), z)

variable (colony : MovingColony device.volume κ ι J)

/-- **Courses** of a colony in the flow `u` over the times from zero to `T`: the signals `p`, with
their gradients, that start from `c₀`, and the numbers `z` that start from `z₀`. -/
structure IsCourse (level : κ → ℝ → σ → ℝ) (D : κ → ℝ → Lp ℝ ⊤ device.volume)
    (u : ℝ → device.Flow) (T : ℝ) (c₀ : κ → Lp ℝ 2 device.volume) (z₀ : J → ℝ)
    (p : ℝ → κ → device.SoluteField)
    (z : ℝ → J → ℝ) : Prop where
  /-- the signals start as stated -/
  c_start : ∀ k, (p 0 k).fst = c₀ k
  /-- the numbers start as stated -/
  z_start : z 0 = z₀
  /-- no signal is negative -/
  c_nonneg : ∀ t ∈ Icc 0 T, ∀ k, 0 ≤ (p t k).fst
  /-- no number is negative that may not be -/
  z_nonneg : ∀ t ∈ Icc 0 T, ∀ j, ¬colony.signed j → 0 ≤ z t j
  /-- the numbers change at their rates -/
  numbers : ∀ j, Integrates T (fun t => z t j) fun t =>
    colony.change t (colony.senses (contents (fun k => (p t k).fst) (z t))) j
  /-- the signals are carried and diffuse, and the cells change them -/
  signals : ∀ k, device.IsCarried (level k) (D k) 0 u T (fun t => p t k) fun t =>
    colony.signalRate 2 (colony.senses (contents (fun k => (p t k).fst) (z t))) k (p t k).fst

/-! ### Where the cells sense what is known -/

omit [IsFiniteMeasure device.volume] in
/-- **Where the contents are bounded** so is what each cell releases, the share that it takes up of
what is there, and the share that its biomass breaks down. -/
theorem exists_rates_le (R : ℝ) : ∃ G L B : ℝ, 0 ≤ G ∧ 0 ≤ L ∧ 0 ≤ B ∧
    ∀ y : Contents device.volume κ J, ‖y‖ ≤ R → ∀ i k,
      |colony.releases (colony.senses y) i k| ≤ G ∧
      |colony.takes (colony.senses y) i k / (colony.senses y).1 i k| ≤ L ∧
      |colony.breaks (colony.senses y) i k| ≤ B := by
  obtain ⟨L, L_nonneg, takes_le⟩ := colony.exists_takes_le R
  obtain ⟨B, B_nonneg, breaks_le⟩ :=
    (colony.isLipschitzWithin_comp_senses colony.breaks_lipschitz R).exists_le
  obtain ⟨G, G_nonneg, gives_le⟩ :=
    (colony.isLipschitzWithin_comp_senses colony.gives_lipschitz R).exists_le
  refine ⟨G, L, B, G_nonneg, L_nonneg, B_nonneg, fun y y_le i k => ⟨?_, ?_, ?_⟩⟩
  · have one := ((norm_le_pi_norm (colony.gives (colony.senses y) i) k).trans
        (norm_le_pi_norm (colony.gives (colony.senses y)) i)).trans (gives_le y y_le)
    unfold releases
    rw [abs_of_nonneg (le_max_right _ _)]
    exact max_le ((le_abs_self _).trans one) G_nonneg
  · have read_nonneg : 0 ≤ (colony.senses y).1 i k := norm_nonneg _
    have taken_nonneg : 0 ≤ colony.takes (colony.senses y) i k := le_max_right _ _
    rw [abs_of_nonneg (div_nonneg taken_nonneg read_nonneg)]
    exact div_le_of_le_mul₀ read_nonneg L_nonneg (takes_le y y_le i k)
  · exact ((norm_le_pi_norm (colony.breaks (colony.senses y) i) k).trans
      (norm_le_pi_norm (colony.breaks (colony.senses y)) i)).trans (breaks_le y y_le)

/-- **The signal rate where the contents are bounded** is Lipschitz in the signal, with one constant
for all contents, and bounded where there is no signal. -/
theorem exists_signalRate_le (p : ENNReal) [Fact (1 ≤ p)] (R : ℝ) (k : κ) :
    ∃ K C : ℝ, 0 ≤ K ∧ ∀ y : Contents device.volume κ J, ‖y‖ ≤ R →
      (∀ f g : Lp ℝ p device.volume, ‖colony.signalRate p (colony.senses y) k f -
        colony.signalRate p (colony.senses y) k g‖ ≤ K * ‖f - g‖) ∧
      ‖colony.signalRate p (colony.senses y) k 0‖ ≤ C := by
  obtain ⟨G, L, B, G_nonneg, L_nonneg, B_nonneg, rates_le⟩ := colony.exists_rates_le R
  choose N N_nonneg near_le using fun i => (colony.near_varies i).most_le R
  choose A A_nonneg around_le using fun i => (colony.around_varies i).most_le R
  choose Φ Φ_nonneg field_le using fun i =>
    ((colony.near_varies i).isLipschitzWithin_field (μ := device.volume) p R).exists_le
  refine ⟨∑ i, (L * N i + B * A i), ∑ i, G * Φ i + ‖(colony.feed k).field (μ := device.volume) p‖,
    Finset.sum_nonneg fun i _ => add_nonneg
      (mul_nonneg L_nonneg (N_nonneg i)) (mul_nonneg B_nonneg (A_nonneg i)),
    fun y y_le => ⟨fun f g => ?_, ?_⟩⟩
  · unfold signalRate
    rw [add_sub_add_right_eq_sub, ← Finset.sum_sub_distrib, Finset.sum_mul]
    refine norm_sum_le_of_le _ fun i _ => ?_
    have numbers_le : ‖y.2‖ ≤ R := (norm_snd_le y).trans y_le
    obtain ⟨-, share_le, broken_le⟩ := rates_le y y_le i k
    have split (weight weight' : Weight device.volume) (a b' c : ℝ) :
        a • weight.field p - b' • weight.weigh p f - c • weight'.weigh p f -
          (a • weight.field p - b' • weight.weigh p g - c • weight'.weigh p g) =
        -(b' • weight.weigh p (f - g) + c • weight'.weigh p (f - g)) := by
      rw [map_sub, map_sub]
      module
    rw [split, norm_neg, add_mul]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul, mul_assoc]
      exact mul_le_mul share_le (((colony.near (colony.senses y).2 i).norm_weigh_le p _).trans
        (mul_le_mul_of_nonneg_right (near_le i _ numbers_le) (norm_nonneg _))) (norm_nonneg _)
        L_nonneg
    · rw [norm_smul, mul_assoc]
      exact mul_le_mul broken_le (((colony.around (colony.senses y).2 i).norm_weigh_le p _).trans
        (mul_le_mul_of_nonneg_right (around_le i _ numbers_le) (norm_nonneg _))) (norm_nonneg _)
        B_nonneg
  · unfold signalRate
    refine (norm_add_le _ _).trans (add_le_add_left (norm_sum_le_of_le _ fun i _ => ?_) _)
    rw [map_zero, map_zero, smul_zero, smul_zero, sub_zero, sub_zero, norm_smul]
    exact mul_le_mul (rates_le y y_le i k).1 (field_le i _ ((norm_snd_le y).trans y_le))
      (norm_nonneg _) G_nonneg

/-- **What is made of a signal at a place.** -/
theorem coeFn_signalRate (s : Senses κ ι J) (k : κ) (f : Lp ℝ 2 device.volume) :
    colony.signalRate 2 s k f =ᵐ[device.volume] fun x =>
      ∑ i, (colony.releases s i k * (colony.near s.2 i).w x -
        colony.takes s i k / s.1 i k * ((colony.near s.2 i).w x * f x) -
          colony.breaks s i k * ((colony.around s.2 i).w x * f x)) + (colony.feed k).w x := by
  let near (i : ι) := colony.near s.2 i
  let around (i : ι) := colony.around s.2 i
  let a (i : ι) := colony.releases s i k
  let b (i : ι) := colony.takes s i k / s.1 i k
  let c (i : ι) := colony.breaks s i k
  have each (i : ι) : (a i • (near i).field 2 - b i • (near i).weigh 2 f -
      c i • (around i).weigh 2 f : Lp ℝ 2 device.volume) =ᵐ[device.volume] fun x =>
        a i * (near i).w x - b i * ((near i).w x * f x) - c i * ((around i).w x * f x) := by
    filter_upwards [Lp.coeFn_sub (a i • (near i).field 2 - b i • (near i).weigh 2 f)
      (c i • (around i).weigh 2 f), Lp.coeFn_sub (a i • (near i).field 2)
      (b i • (near i).weigh 2 f), Lp.coeFn_smul (a i) ((near i).field 2),
      Lp.coeFn_smul (b i) ((near i).weigh 2 f), Lp.coeFn_smul (c i) ((around i).weigh 2 f),
      (near i).coeFn_field (p := 2), (near i).coeFn_weigh 2 f, (around i).coeFn_weigh 2 f]
      with x h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈
    rw [h₁, Pi.sub_apply, h₂, Pi.sub_apply, h₃, h₄, h₅, Pi.smul_apply, Pi.smul_apply,
      Pi.smul_apply, h₆, h₇, h₈, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  unfold signalRate
  filter_upwards [ae_all_iff.mpr each, Lp.coeFn_finsetSum Finset.univ fun i =>
    a i • (near i).field 2 - b i • (near i).weigh 2 f - c i • (around i).weigh 2 f,
    Lp.coeFn_add (∑ i, (a i • (near i).field 2 - b i • (near i).weigh 2 f -
      c i • (around i).weigh 2 f)) ((colony.feed k).field (μ := device.volume) 2),
    (colony.feed k).coeFn_field (p := 2)] with x each sum both fed
  refine both.trans ?_
  rw [Pi.add_apply, sum, fed, Finset.sum_apply]
  exact congrArg (· + _) (Finset.sum_congr rfl fun i _ => each i)

/-- **What is made of a signal at a place** is bounded by what stands there, where the contents are
bounded. -/
theorem exists_abs_signalRate_le (R : ℝ) (k : κ) :
    ∃ G L : ℝ, 0 ≤ G ∧ 0 ≤ L ∧ ∀ y : Contents device.volume κ J, ‖y‖ ≤ R →
      ∀ (f : Lp ℝ 2 device.volume) (m : ℝ), 0 ≤ m → (∀ᵐ x ∂device.volume, |f x| ≤ m) →
        ∀ᵐ x ∂device.volume, |colony.signalRate 2 (colony.senses y) k f x| ≤ G + L * m := by
  obtain ⟨G, L, B, G_nonneg, L_nonneg, B_nonneg, rates_le⟩ := colony.exists_rates_le R
  choose N N_nonneg near_le using fun i => (colony.near_varies i).most_le R
  choose A A_nonneg around_le using fun i => (colony.around_varies i).most_le R
  refine ⟨∑ i, G * N i + (colony.feed k).most, ∑ i, (L * N i + B * A i),
    add_nonneg (Finset.sum_nonneg fun i _ => mul_nonneg G_nonneg (N_nonneg i))
      (colony.feed k).most_nonneg,
    Finset.sum_nonneg fun i _ => add_nonneg (mul_nonneg L_nonneg (N_nonneg i))
      (mul_nonneg B_nonneg (A_nonneg i)), fun y y_le f m m_nonneg f_le => ?_⟩
  have numbers_le : ‖y.2‖ ≤ R := (norm_snd_le y).trans y_le
  filter_upwards [f_le, colony.coeFn_signalRate (colony.senses y) k f] with x f_le both
  let near (i : ι) := colony.near (colony.senses y).2 i
  let around (i : ι) := colony.around (colony.senses y).2 i
  refine (congrArg abs both).trans_le ?_
  rw [add_right_comm]
  refine (abs_add_le _ _).trans (add_le_add ?_
    ((abs_of_nonneg ((colony.feed k).nonneg x)).trans_le ((colony.feed k).le_most x)))
  rw [Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.abs_sum_le_sum_abs _ _ |>.trans (Finset.sum_le_sum fun i _ => ?_)
  obtain ⟨a_le, b_le, c_le⟩ := rates_le y y_le i k
  have near_abs : |(near i).w x| ≤ N i :=
    (abs_of_nonneg ((near i).nonneg x)).trans_le
      (((near i).le_most x).trans (near_le i _ numbers_le))
  have around_abs : |(around i).w x| ≤ A i := (abs_of_nonneg ((around i).nonneg x)).trans_le
    (((around i).le_most x).trans (around_le i _ numbers_le))
  refine (abs_sub _ _).trans ((add_le_add_left (abs_sub _ _) _).trans ?_)
  rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_mul]
  have first := mul_le_mul a_le near_abs (abs_nonneg _) G_nonneg
  have second := mul_le_mul b_le (mul_le_mul near_abs f_le (abs_nonneg _) (N_nonneg i))
    (by positivity) L_nonneg
  have third := mul_le_mul c_le (mul_le_mul around_abs f_le (abs_nonneg _) (A_nonneg i))
    (by positivity) B_nonneg
  linarith

/-- The signal rate along what the cells sense can be measured in time. -/
theorem aestronglyMeasurable_signalRate (p : ENNReal) [Fact (1 ≤ p)] (k : κ) {ν : Measure ℝ}
    {s : ℝ → Senses κ ι J} (s_measurable : AEMeasurable s ν) {f : ℝ → Lp ℝ p device.volume}
    (f_measurable : AEStronglyMeasurable f ν) :
    AEStronglyMeasurable (fun t => colony.signalRate p (s t) k (f t)) ν := by
  have entry {g : Senses κ ι J → ι → κ → ℝ} (continuous : Continuous g) (i : ι) :
      AEMeasurable (fun t => g (s t) i k) ν :=
    ((continuous_apply k).comp ((continuous_apply i).comp continuous)).measurable.comp_aemeasurable
      s_measurable
  have gives (i : ι) := entry colony.gives_lipschitz.continuous i
  have numbers : AEMeasurable (fun t => (s t).2) ν := s_measurable.snd
  unfold signalRate
  refine (Finset.aestronglyMeasurable_fun_sum _ fun i _ => .sub (.sub ?_ ?_) ?_).add
    aestronglyMeasurable_const
  · exact ((gives i).max aemeasurable_const).aestronglyMeasurable.smul
      ((colony.near_varies i).continuous_field p |>.comp_aestronglyMeasurable
        numbers.aestronglyMeasurable)
  · exact (((gives i).neg.max aemeasurable_const).div
      (entry continuous_fst i)).aestronglyMeasurable.smul
        (((colony.near_varies i).continuous_weigh p).comp_aestronglyMeasurable
          (numbers.aestronglyMeasurable.prodMk f_measurable))
  · exact (entry colony.breaks_lipschitz.continuous i).aestronglyMeasurable.smul
      (((colony.around_varies i).continuous_weigh p).comp_aestronglyMeasurable
        (numbers.aestronglyMeasurable.prodMk f_measurable))

/-- **The signal rate is a reaction** where the cells sense contents that are known, vary
continuously, and are bounded. -/
theorem exists_isReaction (p : ENNReal) [Fact (1 ≤ p)] {R v : ℝ} (v_nonneg : 0 ≤ v) (k : κ)
    {y : ℝ → Contents device.volume κ J} (continuous : Continuous y) (y_le : ∀ t, ‖y t‖ ≤ R) :
    ∃ K C : ℝ, 0 ≤ K ∧ IsReaction (fun t (f : Lp ℝ p device.volume) =>
      v • f + colony.signalRate p (colony.senses (y t)) k f) K C := by
  obtain ⟨K, C, K_nonneg, bound⟩ := colony.exists_signalRate_le p R k
  refine ⟨v + K, C, by positivity, fun t f g => ?_, fun f f_continuous => ?_, fun t => ?_⟩
  · rw [add_sub_add_comm, ← smul_sub, add_mul]
    refine (norm_add_le _ _).trans (add_le_add ?_ ((bound _ (y_le t)).1 f g))
    rw [norm_smul, Real.norm_of_nonneg v_nonneg]
  · exact (f_continuous.const_smul v).aestronglyMeasurable.add
      (colony.aestronglyMeasurable_signalRate p k
        (colony.continuous_senses.comp continuous).measurable.aemeasurable
        f_continuous.aestronglyMeasurable)
  · rw [smul_zero, zero_add]
    exact (bound _ (y_le t)).2

/-! ### A course is a solution for the contents, and the other way around -/

variable {colony} {level : κ → ℝ → σ → ℝ} {D : κ → ℝ → Lp ℝ ⊤ device.volume}
  {u : ℝ → device.Flow} {v T α β : ℝ}
  {c₀ : κ → Lp ℝ 2 device.volume} {z₀ : J → ℝ}

variable (J level D v u) in
/-- **The law of the contents** of a colony in a device: each signal is carried and diffuses. -/
abbrev carriedContents : SpreadingLaw (Contents device.volume κ J) :=
  contentsLaw (fun k => device.transportAmounts (level k) (D k) v u) v

/-- It is a law of spreading. -/
theorem isSpreading_carriedContents (carries : ∀ k, device.Carries (level k) (D k) α β u)
    (v_nonneg : 0 ≤ v) : IsSpreading (carriedContents J level D u v) T 1 :=
  isSpreading_contentsLaw (fun k => (carries k).isSpreading_amounts v_nonneg) v_nonneg

/-- **By the clock** it depends on it as a law of spreading may. -/
theorem isClocked_carriedContents (carries : ∀ k, device.Carries (level k) (D k) α β u)
    (v_nonneg : 0 ≤ v) (T_pos : 0 < T) : IsClocked (fun a =>
      carriedContents J (fun k t => level k (a + t)) (fun k t => D k (a + t))
        (fun t => u (a + t)) v) T 1 :=
  isClocked_contentsLaw (fun k => (carries k).isClocked_amounts v_nonneg T_pos) v_nonneg

/-- **What solves the equation for the contents is a course.** -/
theorem exists_isCourse_of_isMild (carries : ∀ k, device.Carries (level k) (D k) α β u)
    (v_nonneg : 0 ≤ v) (T_nonneg : 0 ≤ T) {y : ℝ → Contents device.volume κ J}
    (mild : IsMild (carriedContents J level D u v) (fun t y => v • y + colony.reaction t y) T
      (contents c₀ z₀) y)
    (proper : ∀ t ∈ Icc 0 T, IsProper colony.signed (y t))
    (c₀_bounded : ∀ k, ∃ M, ∀ᵐ x ∂device.volume, |c₀ k x| ≤ M) :
    ∃ p z, colony.IsCourse level D u T c₀ z₀ p z ∧
      ∀ t ∈ Icc 0 T, contents (fun k => (p t k).fst) (z t) = y t := by
  have zero_mem : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, T_nonneg⟩
  have T_mem : T ∈ Icc 0 T := ⟨T_nonneg, le_rfl⟩
  have continuous := (isSpreading_carriedContents (T := T) carries v_nonneg).continuousOn mild.law
  obtain ⟨R, y_le⟩ := isCompact_Icc.exists_bound_of_continuousOn continuous
  -- the contents, known at all times
  let known : ℝ → Contents device.volume κ J := IccExtend T_nonneg ((Icc 0 T).domRestrict y)
  have known_continuous : Continuous known :=
    (continuousOn_iff_continuous_domRestrict.mp continuous).Icc_extend'
  have known_eq : ∀ s ∈ Icc 0 T, known s = y s := fun s s_mem => IccExtend_of_mem _ _ s_mem
  have known_le (t : ℝ) : ‖known t‖ ≤ R := y_le _ (projIcc 0 T T_nonneg t).2
  -- each signal, as a bounded field with a gradient
  have signal (k : κ) : ∃ p : ℝ → device.SoluteField, (p 0).fst = c₀ k ∧
      (∀ t ∈ Icc 0 T, toAmount _ (p t).fst = (y t).1 k) ∧
      device.IsCarried (level k) (D k) 0 u T p fun t =>
        colony.signalRate 2 (colony.senses (y t)) k (p t).fst := by
    obtain ⟨K, C, K_nonneg, reaction⟩ :=
      colony.exists_isReaction 2 v_nonneg k known_continuous known_le
    obtain ⟨K', C', K'_nonneg, reaction'⟩ :=
      colony.exists_isReaction 1 v_nonneg k known_continuous known_le
    have spreading' := (carries k).isSpreading_amounts (T₀ := T) v_nonneg
    obtain ⟨G, L, G_nonneg, L_nonneg, made_le⟩ := colony.exists_abs_signalRate_le R k
    obtain ⟨M, start_le⟩ := c₀_bounded k
    obtain ⟨p, p_signal, p_start⟩ := (carries k).exists_reacting v_nonneg T_nonneg reaction K_nonneg
      G_nonneg (add_nonneg v_nonneg L_nonneg) (fun t f m m_nonneg f_le => by
        filter_upwards [f_le, made_le _ (known_le t) f m m_nonneg f_le, Lp.coeFn_smul v f,
          Lp.coeFn_add (v • f) (colony.signalRate 2 (colony.senses (known t)) k f)]
          with x f_le made_le scaled sum
        rw [sum, Pi.add_apply, scaled, Pi.smul_apply, smul_eq_mul]
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_of_nonneg v_nonneg]
        linarith [mul_le_mul_of_nonneg_left f_le v_nonneg]) start_le
    have first : IsMild (device.transportAmounts (level k) (D k) v u)
        (fun t f => v • f + colony.signalRate 1 (colony.senses (known t)) k f) T
        (toAmount _ (c₀ k)) fun t => toAmount _ (p t).fst := by
      refine ⟨?_, congrArg _ p_start⟩
      have law := (carries k).law_amount v_nonneg p_signal
        (reaction.memLp T_nonneg p_signal.continuousOn)
      simpa only [map_add, map_smul, toAmount_signalRate] using law
    have second : IsMild (device.transportAmounts (level k) (D k) v u)
        (fun t f => v • f + colony.signalRate 1 (colony.senses (known t)) k f) T
        (toAmount _ (c₀ k)) fun t => (y t).1 k := by
      refine ⟨spreading'.congr T_nonneg (mild.law.1 k) (fun t t_mem => ?_) fun _ _ => rfl,
        congrFun (congrArg Prod.fst mild.start) k⟩
      rw [known_eq t t_mem]
      rfl
    have same (t) (t_mem : t ∈ Icc 0 T) : toAmount _ (p t).fst = (y t).1 k := by
      have := first.norm_sub_le second spreading' T_mem reaction' K'_nonneg t t_mem
      rw [sub_self, norm_zero, mul_zero, zero_mul] at this
      exact sub_eq_zero.mp (norm_le_zero_iff.mp this)
    refine ⟨p, p_start, same, ?_⟩
    have unshifted := p_signal.shift T_nonneg (-v)
    rw [add_neg_cancel] at unshifted
    refine unshifted.congr T_nonneg (fun _ _ => rfl) (.of_forall fun _ _ => rfl)
      (.of_forall fun _ _ => rfl) (.of_forall fun t t_mem => ?_)
    rw [known_eq t t_mem, neg_smul, neg_add_cancel_left]
  choose p p_start p_eq p_signal using signal
  have agrees (t) (t_mem : t ∈ Icc 0 T) :
      contents (fun k => (p k t).fst) (y t).2 = y t :=
    Prod.ext (funext fun k => p_eq k t t_mem) rfl
  refine ⟨fun t k => p k t, fun t => (y t).2, ⟨p_start, congrArg Prod.snd mild.start,
    fun t t_mem k => ?_, fun t t_mem => (proper t t_mem).numbers, fun j => ?_, fun k => ?_⟩, agrees⟩
  · refine toAmount_nonneg.mp ?_
    rw [p_eq k t t_mem]
    exact (proper t t_mem).signals k
  · refine (mild.law.2.2 j).congr T_nonneg fun t t_mem => ?_
    rw [agrees t t_mem]
    exact neg_add_cancel_left _ _
  · refine (p_signal k).congr T_nonneg (fun _ _ => rfl) (.of_forall fun _ _ => rfl)
      (.of_forall fun _ _ => rfl) (.of_forall fun t t_mem => ?_)
    rw [agrees t t_mem]

namespace IsCourse

variable {p : ℝ → κ → device.SoluteField} {z : ℝ → J → ℝ}

variable (colony v p z) in
/-- **What is made of signal `k`** along a course, with the loss `v` made good. -/
noncomputable def made (k : κ) (t : ℝ) : Lp ℝ 2 device.volume :=
  v • (p t k).fst +
    colony.signalRate 2 (colony.senses (contents (fun k => (p t k).fst) (z t))) k (p t k).fst

/-- What counts of a flow is what it is at the times of the course. -/
theorem congr_flow (course : colony.IsCourse level D u T c₀ z₀ p z) (T_nonneg : 0 ≤ T)
    {u' : ℝ → device.Flow} (same : ∀ t ∈ Icc 0 T, u t = u' t) :
    colony.IsCourse level D u' T c₀ z₀ p z :=
  { course with
    signals := fun k => (course.signals k).congr_flow T_nonneg same }

/-- Only the levels and the diffusivities at the times of the course count. -/
theorem congr_media (course : colony.IsCourse level D u T c₀ z₀ p z) (T_nonneg : 0 ≤ T)
    {level' : κ → ℝ → σ → ℝ} {D' : κ → ℝ → Lp ℝ ⊤ device.volume}
    (same : ∀ t ∈ Icc 0 T, ∀ k, level k t = level' k t)
    (same_D : ∀ t ∈ Icc 0 T, ∀ k, D k t = D' k t) :
    colony.IsCourse level' D' u T c₀ z₀ p z :=
  { course with
    signals := fun k => ((course.signals k).congr T_nonneg (fun _ _ => rfl)
      (.of_forall fun _ _ => rfl) (.of_forall fun t t_mem => same t t_mem k)
      (.of_forall fun _ _ => rfl)).congr_diffusivity T_nonneg fun t t_mem => same_D t t_mem k }

/-- A course is one for a shorter time. -/
theorem mono (course : colony.IsCourse level D u T c₀ z₀ p z) {T' : ℝ} (T'_mem : T' ∈ Icc 0 T) :
    colony.IsCourse level D u T' c₀ z₀ p z where
  c_start := course.c_start
  z_start := course.z_start
  c_nonneg t t_mem := course.c_nonneg t ⟨t_mem.1, t_mem.2.trans T'_mem.2⟩
  z_nonneg t t_mem := course.z_nonneg t ⟨t_mem.1, t_mem.2.trans T'_mem.2⟩
  numbers j := ⟨(course.numbers j).integrable_of_mem T'_mem,
    fun t t_mem => (course.numbers j).eq t ⟨t_mem.1, t_mem.2.trans T'_mem.2⟩⟩
  signals k := (course.signals k).mono T'_mem

/-- The contents vary continuously along a course. -/
theorem continuousOn_contents (course : colony.IsCourse level D u T c₀ z₀ p z) (T_nonneg : 0 ≤ T) :
    ContinuousOn (fun t => contents (fun k => (p t k).fst) (z t)) (Icc 0 T) :=
  (continuousOn_pi.mpr fun k => (toAmount _).continuous.comp_continuousOn
    (course.signals k).continuousOn).prodMk
      (continuousOn_pi.mpr fun j => (course.numbers j).continuousOn T_nonneg)

/-- **The contents stay bounded** along a course. -/
theorem exists_le (course : colony.IsCourse level D u T c₀ z₀ p z) (T_nonneg : 0 ≤ T) :
    ∃ R, ∀ t ∈ Icc 0 T, ‖contents (fun k => (p t k).fst) (z t)‖ ≤ R :=
  isCompact_Icc.exists_bound_of_continuousOn (course.continuousOn_contents T_nonneg)

/-- **What is made along a course** is square-integrable in time. -/
theorem memLp_made (course : colony.IsCourse level D u T c₀ z₀ p z) (T_nonneg : 0 ≤ T)
    (v_nonneg : 0 ≤ v) (k : κ) :
    MemLp (made colony v p z k) 2 (volume.restrict (Icc 0 T)) := by
  have continuous := course.continuousOn_contents T_nonneg
  obtain ⟨R, y_le⟩ := course.exists_le T_nonneg
  let y (t : ℝ) := contents (device := device) (fun k => (p t k).fst) (z t)
  let known : ℝ → Contents device.volume κ J := IccExtend T_nonneg ((Icc 0 T).domRestrict y)
  have known_continuous : Continuous known :=
    (continuousOn_iff_continuous_domRestrict.mp continuous).Icc_extend'
  obtain ⟨K, C, K_nonneg, reaction⟩ := colony.exists_isReaction 2 v_nonneg k known_continuous
    fun t => y_le _ (projIcc 0 T T_nonneg t).2
  have square := reaction.memLp T_nonneg (course.signals k).continuousOn
  refine square.ae_eq ((ae_restrict_iff' measurableSet_Icc).mpr (.of_forall fun t t_mem => ?_))
  have same : known t = y t := IccExtend_of_mem _ _ t_mem
  simp only [same]
  rfl

/-- **Each signal of a course** is one that is lost at the rate `v` and made at that rate more. -/
theorem isCarried_made (course : colony.IsCourse level D u T c₀ z₀ p z) (T_nonneg : 0 ≤ T) (v : ℝ)
    (k : κ) : device.IsCarried (level k) (D k) v u T (fun t => p t k) (made colony v p z k) := by
  have shifted := (course.signals k).shift T_nonneg v
  rwa [zero_add] at shifted

/-- **How fast the contents change along a course** is square-integrable in time. -/
theorem memLp_reaction (course : colony.IsCourse level D u T c₀ z₀ p z) (T_nonneg : 0 ≤ T) (v : ℝ) :
    MemLp (fun t => v • contents (fun k => (p t k).fst) (z t) +
      colony.reaction t (contents (fun k => (p t k).fst) (z t))) 2
        (volume.restrict (Icc 0 T)) := by
  obtain ⟨R, within⟩ := course.exists_le T_nonneg
  obtain ⟨K, C, K_nonneg, reaction⟩ := colony.exists_isReactionWithin R v
  have R_nonneg : 0 ≤ R := (norm_nonneg _).trans (within 0 ⟨le_rfl, T_nonneg⟩)
  refine ((isReaction_retract K_nonneg R_nonneg reaction).memLp T_nonneg
    (course.continuousOn_contents T_nonneg)).ae_eq ((ae_restrict_iff' measurableSet_Icc).mpr
      (.of_forall fun t t_mem => ?_))
  simp only [retract_of_le (within t t_mem)]

/-- **A course solves the equation for the contents.** -/
theorem isMild (course : colony.IsCourse level D u T c₀ z₀ p z)
    (carries : ∀ k, device.Carries (level k) (D k) α β u) (v_nonneg : 0 ≤ v) (T_nonneg : 0 ≤ T) :
    IsMild (carriedContents J level D u v) (fun t y => v • y + colony.reaction t y) T
      (contents c₀ z₀) fun t => contents (fun k => (p t k).fst) (z t) := by
  refine ⟨⟨fun k => ?_, ?_, fun j => ?_⟩,
    Prod.ext (funext fun k => congrArg (toAmount _) (course.c_start k)) course.z_start⟩
  · have law := (carries k).law_amount v_nonneg (course.isCarried_made T_nonneg v k)
      (course.memLp_made T_nonneg v_nonneg k)
    refine ((carries k).isSpreading_amounts (T₀ := T) v_nonneg).congr T_nonneg law (fun t _ => ?_)
      fun _ _ => rfl
    rw [made, map_add, map_smul, toAmount_signalRate]
    rfl
  · exact (ContinuousLinearMap.snd ℝ (κ → AmountField device.volume) (J → ℝ)).comp_memLp'
      (course.memLp_reaction T_nonneg v)
  · exact (course.numbers j).congr T_nonneg fun t _ => (neg_add_cancel_left _ _).symm

/-- **A colony has one course** from each start. -/
theorem unique (course : colony.IsCourse level D u T c₀ z₀ p z)
    {p' : ℝ → κ → device.SoluteField} {z' : ℝ → J → ℝ}
    (course' : colony.IsCourse level D u T c₀ z₀ p' z')
    (carries : ∀ k, device.Carries (level k) (D k) α β u) (T_nonneg : 0 ≤ T) :
    ∀ t ∈ Icc 0 T, (∀ k, (p t k).fst = (p' t k).fst) ∧ z t = z' t := by
  obtain ⟨R, within⟩ := course.exists_le T_nonneg
  obtain ⟨R', within'⟩ := course'.exists_le T_nonneg
  have spreading := isSpreading_carriedContents (J := J) (T := T) carries le_rfl
  have R_nonneg : 0 ≤ max R R' :=
    (norm_nonneg _).trans ((within 0 ⟨le_rfl, T_nonneg⟩).trans (le_max_left _ _))
  obtain ⟨K, C, K_nonneg, within_ball⟩ := colony.exists_isReactionWithin (max R R') 0
  have reaction := isReaction_retract K_nonneg R_nonneg within_ball
  intro t t_mem
  have near := ((course.isMild carries le_rfl T_nonneg).retract spreading T_nonneg
    fun t t_mem => (within t t_mem).trans (le_max_left R R')).norm_sub_le
      ((course'.isMild carries le_rfl T_nonneg).retract spreading T_nonneg
        fun t t_mem => (within' t t_mem).trans (le_max_right R R'))
      spreading ⟨T_nonneg, le_rfl⟩ reaction (by positivity) t t_mem
  rw [sub_self, norm_zero, mul_zero, zero_mul] at near
  have same := sub_eq_zero.mp (norm_le_zero_iff.mp near)
  exact ⟨fun k => toAmount_injective (congrFun (congrArg Prod.fst same) k),
    congrArg Prod.snd same⟩

end IsCourse

/-- **A colony has a course for as long as its contents stay bounded**: for the time `T`, where one
number is above the contents at the end of every shorter course. -/
theorem exists_isCourse (carries : ∀ k, device.Carries (level k) (D k) α β u) (T_nonneg : 0 ≤ T)
    (c₀_nonneg : ∀ k, 0 ≤ c₀ k) (c₀_bounded : ∀ k, ∃ M, ∀ᵐ x ∂device.volume, |c₀ k x| ≤ M)
    (z₀_nonneg : ∀ j, ¬colony.signed j → 0 ≤ z₀ j) {B : ℝ}
    (bound : ∀ t ∈ Icc 0 T, ∀ p z, colony.IsCourse level D u t c₀ z₀ p z →
      ‖contents (fun k => (p t k).fst) (z t)‖ ≤ B) :
    ∃ p z, colony.IsCourse level D u T c₀ z₀ p z := by
  let R : ℝ := max B ‖contents c₀ z₀‖ + 1
  obtain ⟨v, v_nonneg, gains⟩ := colony.exists_shift R
  have spreading := isSpreading_carriedContents (J := J) (T := T) carries v_nonneg
  have start_proper : IsProper colony.signed (contents c₀ z₀) :=
    ⟨fun k => toAmount_nonneg.mpr (c₀_nonneg k), z₀_nonneg⟩
  -- the rate, of the proper part of the contents
  let part (y : Contents device.volume κ J) := properPart colony.signed y
  let F (t : ℝ) (y : Contents device.volume κ J) := v • part y + colony.reaction t (part y)
  have part_zero : part 0 = 0 :=
    IsProper.properPart_eq ⟨fun _ => le_rfl, fun _ _ => le_rfl⟩
  have part_le {y : Contents device.volume κ J} (y_le : ‖y‖ ≤ R) : ‖part y‖ ≤ R := by
    have := norm_properPart_sub_le colony.signed y 0
    change ‖part y - part 0‖ ≤ _ at this
    rw [part_zero, sub_zero, sub_zero] at this
    exact this.trans y_le
  have part_continuous : Continuous part :=
    (LipschitzWith.of_dist_le_mul (K := 1) fun x y => by
      rw [dist_eq_norm, dist_eq_norm, NNReal.coe_one, one_mul]
      exact norm_properPart_sub_le colony.signed x y).continuous
  obtain ⟨K, C, K_nonneg, reaction⟩ := colony.exists_isReactionWithin R v
  have F_reaction : IsReactionWithin R F K C := by
    refine ⟨fun t x y x_le y_le => ?_, fun y continuous =>
      reaction.measurable _ (part_continuous.comp continuous), fun t => ?_⟩
    · exact (reaction.lipschitz t _ _ (part_le x_le) (part_le y_le)).trans
        (mul_le_mul_of_nonneg_left (norm_properPart_sub_le _ x y) K_nonneg)
    · simp only [F, part_zero]
      exact reaction.zero_le t
  -- what solves the equation with it is not negative, so it solves the true one
  have true_of {t : ℝ} (t_mem : t ∈ Icc 0 T) {y : ℝ → Contents device.volume κ J}
      (mild : IsMild (carriedContents J level D u v) F t (contents c₀ z₀) y)
      (within : ∀ s ∈ Icc 0 t, ‖y s‖ ≤ R) : (∀ s ∈ Icc 0 t, IsProper colony.signed (y s)) ∧
        IsMild (carriedContents J level D u v) (fun t y => v • y + colony.reaction t y) t
          (contents c₀ z₀) y := by
    have gained (s) (s_mem : s ∈ Icc 0 t) : IsProper colony.signed (F s (y s)) :=
      gains s _ (part_le (within s s_mem)) (isProper_properPart _ _)
    have proper : ∀ s ∈ Icc 0 t, IsProper colony.signed (y s) := fun s s_mem => by
      refine ⟨fun k => (carries k).nonneg v_nonneg t_mem.1 (mild.law.1 k) ?_
        (fun r r_mem => (gained r r_mem).signals k) s s_mem, fun j unsigned =>
          nonneg_of_decay t_mem.1 mild.law.2 ?_
            (fun r r_mem => (gained r r_mem).numbers j unsigned) s s_mem⟩
      · rw [mild.start]
        exact start_proper.signals k
      · rw [mild.start]
        exact start_proper.numbers j unsigned
    refine ⟨proper, mild.congr spreading t_mem.1 fun s s_mem => ?_⟩
    simp only [F, part, (proper s s_mem).properPart_eq]
  obtain ⟨y, mild, within⟩ := exists_isMild_of_bound spreading ⟨T_nonneg, le_rfl⟩ K_nonneg
    F_reaction
    ((le_max_right _ _).trans (le_add_of_nonneg_right zero_le_one)) fun t t_mem y mild within => by
      obtain ⟨proper, solves⟩ := true_of t_mem mild within
      obtain ⟨p, z, course, same⟩ := exists_isCourse_of_isMild
        carries v_nonneg t_mem.1 solves proper c₀_bounded
      rw [← same t ⟨t_mem.1, le_rfl⟩]
      exact ((bound t t_mem p z course).trans (le_max_left _ _)).trans_lt (lt_add_one _)
  obtain ⟨proper, solves⟩ := true_of ⟨T_nonneg, le_rfl⟩ mild within
  obtain ⟨p, z, course, _⟩ := exists_isCourse_of_isMild carries v_nonneg T_nonneg solves proper
    c₀_bounded
  exact ⟨p, z, course⟩

end MovingColony

end MicroSimulator
