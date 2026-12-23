module

public import MicroSimulator.Transport.Positive /- Weight, smul_weigh_le -/
public import MicroSimulator.Transport.Reacting /- IsSpreading -/

/-!
# Cells that stay and share signals

Between two events, cells that do not push stay where they are. Each still grows and runs its
chemistry, and all of them read, release, take up, and break down the same signals. That is all
their coupling, and `StillColony` holds what it takes to state it:

* the weights by which each cell reads the signals and exchanges them, and those by which its
  biomass covers the space around it. They do not change, since no cell moves;
* the *numbers* of the cells, such as their lengths and the amounts of their species, and the rates
  at which these change;
* how much of each signal each cell gives, negative for what it takes, and breaks down.

Every rate is a function of what a cell *senses*, the signals it reads and the numbers. So the
fields enter the rates through finitely many numbers.

The *contents* of a colony are its signals, each measured by its amount, and its numbers. At this
measure `StillColony.reaction`, the rate at which cells change the contents, is Lipschitz wherever
the contents are bounded, `exists_lipschitz`. Uptake needs the care that `Uptake` describes, and all
else is a sum of products.
-/

@[expose] public section

open MeasureTheory Set

namespace MicroSimulator

/-! ### Lipschitz on a ball -/

/-- **Lipschitz on the ball** of radius `R`, with some constant. -/
def IsLipschitzWithin {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F] (R : ℝ)
    (f : E → F) : Prop :=
  ∃ K : ℝ, 0 ≤ K ∧ ∀ x y, ‖x‖ ≤ R → ‖y‖ ≤ R → ‖f x - f y‖ ≤ K * ‖x - y‖

namespace IsLipschitzWithin

variable {E F G : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedAddCommGroup G]
  {R : ℝ} {f g : E → F}

/-- A constant. -/
theorem const (a : F) : IsLipschitzWithin R fun _ : E => a :=
  ⟨0, le_rfl, by simp⟩

/-- A sum of two. -/
theorem add (hf : IsLipschitzWithin R f) (hg : IsLipschitzWithin R g) :
    IsLipschitzWithin R fun x => f x + g x := by
  obtain ⟨K, K_nonneg, f_le⟩ := hf
  obtain ⟨L, L_nonneg, g_le⟩ := hg
  refine ⟨K + L, add_nonneg K_nonneg L_nonneg, fun x y x_le y_le => ?_⟩
  rw [add_sub_add_comm, add_mul]
  exact (norm_add_le _ _).trans (add_le_add (f_le x y x_le y_le) (g_le x y x_le y_le))

/-- The opposite. -/
theorem neg (hf : IsLipschitzWithin R f) : IsLipschitzWithin R fun x => -f x := by
  obtain ⟨K, K_nonneg, f_le⟩ := hf
  refine ⟨K, K_nonneg, fun x y x_le y_le => ?_⟩
  rw [neg_sub_neg, norm_sub_rev]
  exact f_le x y x_le y_le

/-- A difference. -/
theorem sub (hf : IsLipschitzWithin R f) (hg : IsLipschitzWithin R g) :
    IsLipschitzWithin R fun x => f x - g x := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

/-- A finite sum. -/
theorem sum {ι : Type*} [Fintype ι] {f : ι → E → F} (hf : ∀ i, IsLipschitzWithin R (f i)) :
    IsLipschitzWithin R fun x => ∑ i, f i x := by
  choose K K_nonneg f_le using hf
  refine ⟨∑ i, K i, Finset.sum_nonneg fun i _ => K_nonneg i, fun x y x_le y_le => ?_⟩
  rw [← Finset.sum_sub_distrib, Finset.sum_mul]
  exact norm_sum_le_of_le _ fun i _ => f_le i x y x_le y_le

/-- Several at once. -/
theorem pi {ι : Type*} [Fintype ι] {F : ι → Type*} [∀ i, NormedAddCommGroup (F i)]
    {f : ∀ i, E → F i} (hf : ∀ i, IsLipschitzWithin R (f i)) :
    IsLipschitzWithin R fun x i => f i x := by
  choose K K_nonneg f_le using hf
  have sum_nonneg : 0 ≤ ∑ i, K i := Finset.sum_nonneg fun i _ => K_nonneg i
  refine ⟨∑ i, K i, sum_nonneg, fun x y x_le y_le => ?_⟩
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => (f_le i x y x_le y_le).trans ?_
  exact mul_le_mul_of_nonneg_right (Finset.single_le_sum (fun i _ => K_nonneg i)
    (Finset.mem_univ i)) (norm_nonneg _)

/-- Two at once. -/
theorem prodMk {g : E → G} (hf : IsLipschitzWithin R f) (hg : IsLipschitzWithin R g) :
    IsLipschitzWithin R fun x => (f x, g x) := by
  obtain ⟨K, K_nonneg, f_le⟩ := hf
  obtain ⟨L, L_nonneg, g_le⟩ := hg
  refine ⟨max K L, K_nonneg.trans (le_max_left _ _), fun x y x_le y_le => ?_⟩
  exact max_le ((f_le x y x_le y_le).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
    (norm_nonneg _))) ((g_le x y x_le y_le).trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
    (norm_nonneg _)))

/-- What is Lipschitz on a ball is bounded there. -/
theorem exists_le (hf : IsLipschitzWithin R f) : ∃ M : ℝ, 0 ≤ M ∧ ∀ x, ‖x‖ ≤ R → ‖f x‖ ≤ M := by
  obtain ⟨K, K_nonneg, f_le⟩ := hf
  refine ⟨K * |R| + ‖f 0‖, by positivity, fun x x_le => ?_⟩
  have R_nonneg := (norm_nonneg x).trans x_le
  have near := f_le x 0 x_le (by simpa using R_nonneg)
  rw [sub_zero] at near
  have moved := norm_sub_norm_le (f x) (f 0)
  rw [abs_of_nonneg R_nonneg]
  nlinarith [mul_le_mul_of_nonneg_left x_le K_nonneg]

/-- A multiple, where the factor varies as well. -/
theorem smul [NormedSpace ℝ F] {a : E → ℝ} (ha : IsLipschitzWithin R a)
    (hf : IsLipschitzWithin R f) : IsLipschitzWithin R fun x => a x • f x := by
  obtain ⟨A, A_nonneg, a_le⟩ := ha.exists_le
  obtain ⟨M, M_nonneg, f_le⟩ := hf.exists_le
  obtain ⟨K, K_nonneg, a_near⟩ := ha
  obtain ⟨L, L_nonneg, f_near⟩ := hf
  refine ⟨A * L + K * M, by positivity, fun x y x_le y_le => ?_⟩
  have split : a x • f x - a y • f y = a x • (f x - f y) + (a x - a y) • f y := by module
  rw [split]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, add_mul]
  refine add_le_add ?_ ?_
  · rw [mul_assoc]
    exact mul_le_mul (a_le x x_le) (f_near x y x_le y_le) (norm_nonneg _) A_nonneg
  · rw [mul_right_comm]
    exact mul_le_mul (a_near x y x_le y_le) (f_le y y_le) (norm_nonneg _) (by positivity)

/-- What is Lipschitz with one constant everywhere. -/
theorem of_le {K : ℝ} (K_nonneg : 0 ≤ K) (le : ∀ x y, ‖f x - f y‖ ≤ K * ‖x - y‖) :
    IsLipschitzWithin R f :=
  ⟨K, K_nonneg, fun x y _ _ => le x y⟩

/-- What is locally Lipschitz on a space of finitely many numbers. -/
theorem of_locallyLipschitz [ProperSpace E] (hf : LocallyLipschitz f) : IsLipschitzWithin R f := by
  obtain ⟨K, near⟩ := (hf.locallyLipschitzOn
    (s := Metric.closedBall 0 R)).exists_lipschitzOnWith_of_compact (isCompact_closedBall _ _)
  refine ⟨K, K.2, fun x y x_le y_le => ?_⟩
  simpa only [dist_eq_norm] using near.dist_le_mul x (by simpa using x_le) y (by simpa using y_le)

/-- One after another. -/
theorem comp {S : ℝ} {g : F → G} (hg : IsLipschitzWithin S g) (hf : IsLipschitzWithin R f)
    (within : ∀ x, ‖x‖ ≤ R → ‖f x‖ ≤ S) : IsLipschitzWithin R fun x => g (f x) := by
  obtain ⟨K, K_nonneg, g_le⟩ := hg
  obtain ⟨L, L_nonneg, f_le⟩ := hf
  refine ⟨K * L, mul_nonneg K_nonneg L_nonneg, fun x y x_le y_le => ?_⟩
  refine (g_le _ _ (within x x_le) (within y y_le)).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (f_le x y x_le y_le) K_nonneg

end IsLipschitzWithin

/-! ### The colony -/

/-- **What the cells sense**: each signal as each cell reads it, and the numbers of the cells. -/
abbrev Senses (κ ι J : Type*) := (ι → κ → ℝ) × (J → ℝ)

/-- **The contents** of a colony: each signal, measured by its amount, and the numbers of the
cells. -/
abbrev Contents (μ : Measure ℝ³) (κ J : Type*) := (κ → AmountField μ) × (J → ℝ)

/-- **A colony whose cells stay** where they are, with signals indexed by `κ`, cells by `ι`, and the
numbers of the cells by `J`. -/
structure StillColony (μ : Measure ℝ³) (κ ι J : Type*) [Fintype κ] [Fintype ι] [Fintype J] where
  /-- the weights by which a cell reads and exchanges signals -/
  near : ι → Weight μ
  /-- the weights by which the biomass of a cell covers the space around it -/
  around : ι → Weight μ
  /-- how fast each number changes -/
  change : Senses κ ι J → J → ℝ
  /-- what each cell gives of each signal, negative for what it takes -/
  gives : Senses κ ι J → ι → κ → ℝ
  /-- how fast each cell breaks each signal down -/
  breaks : Senses κ ι J → ι → κ → ℝ
  /-- the numbers change at rates that vary smoothly -/
  change_lipschitz : LocallyLipschitz change
  /-- so do the gifts -/
  gives_lipschitz : LocallyLipschitz gives
  /-- so does the loss -/
  breaks_lipschitz : LocallyLipschitz breaks
  /-- a number that is zero does not fall -/
  change_nonneg : ∀ s j, s.2 j = 0 → 0 ≤ change s j
  /-- a cell takes nothing of a signal of which it reads nothing -/
  gives_nonneg : ∀ s i k, s.1 i k = 0 → 0 ≤ gives s i k
  /-- a cell makes nothing by breaking down -/
  breaks_nonneg : ∀ s i k, 0 ≤ breaks s i k

namespace StillColony

variable {μ : Measure ℝ³} {κ ι J : Type*} [Fintype κ] [Fintype ι] [Fintype J]
  (colony : StillColony μ κ ι J)

/-- What the cells sense of the contents. -/
noncomputable def senses (y : Contents μ κ J) : Senses κ ι J :=
  (fun i k => ‖(colony.near i).weigh 1 (y.1 k)‖, y.2)

/-- What cell `i` releases of signal `k`. -/
noncomputable def releases (s : Senses κ ι J) (i : ι) (k : κ) : ℝ :=
  max (colony.gives s i k) 0

/-- What cell `i` takes up of signal `k`. -/
noncomputable def takes (s : Senses κ ι J) (i : ι) (k : κ) : ℝ :=
  max (-colony.gives s i k) 0

variable [IsFiniteMeasure μ]

/-- **How fast the cells change signal `k`**, where they sense `s` and the signal is `f`: what each
releases, spread by its weights, less what it takes up, in proportion to what is there as well, and
less what its biomass breaks down. -/
noncomputable def signalRate (p : ENNReal) [Fact (1 ≤ p)] (s : Senses κ ι J) (k : κ)
    (f : Lp ℝ p μ) : Lp ℝ p μ :=
  ∑ i, (colony.releases s i k • (colony.near i).field p -
    (colony.takes s i k / s.1 i k) • (colony.near i).weigh p f -
    colony.breaks s i k • (colony.around i).weigh p f)

/-- **How fast the cells change the contents.** -/
noncomputable def reaction (y : Contents μ κ J) : Contents μ κ J :=
  (fun k => colony.signalRate 1 (colony.senses y) k (y.1 k), colony.change (colony.senses y))

/-- The rate is the same for a signal measured by its amount. -/
theorem toAmount_signalRate (s : Senses κ ι J) (k : κ) (f : Lp ℝ 2 μ) :
    toAmount μ (colony.signalRate 2 s k f) = colony.signalRate 1 s k (toAmount μ f) := by
  simp only [signalRate, map_sum, map_sub, map_smul, Weight.toAmount_field, Weight.weigh_toAmount]

/-- **The signal rate against a field `φ`**: each cell in turn, as it reads `φ` and the product of
the signal with `φ`. -/
theorem integral_signalRate_mul (s : Senses κ ι J) (k : κ) (f : Lp ℝ 2 μ) {φ : ℝ³ → ℝ}
    (integrable : ∀ g : Lp ℝ 2 μ, Integrable (fun x => g x * φ x) μ) :
    ∫ x, colony.signalRate 2 s k f x * φ x ∂μ =
      ∑ i, (colony.releases s i k * ∫ x, (colony.near i).w x * φ x ∂μ -
        colony.takes s i k / s.1 i k * ∫ x, (colony.near i).w x * (f x * φ x) ∂μ -
        colony.breaks s i k * ∫ x, (colony.around i).w x * (f x * φ x) ∂μ) := by
  let against : Lp ℝ 2 μ →ₗ[ℝ] ℝ :=
    { toFun := fun g => ∫ x, g x * φ x ∂μ
      map_add' := fun g h => by
        rw [← integral_add (integrable g) (integrable h)]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_add g h] with x same
        rw [same, Pi.add_apply, add_mul]
      map_smul' := fun a g => by
        rw [RingHom.id_apply, smul_eq_mul, ← integral_const_mul]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_smul a g] with x same
        rw [same, Pi.smul_apply, smul_eq_mul, mul_assoc] }
  have weighed (weight : Weight μ) :
      against (weight.weigh 2 f) = ∫ x, weight.w x * (f x * φ x) ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards [weight.coeFn_weigh 2 f] with x same
    rw [same, mul_assoc]
  have weights (weight : Weight μ) : against (weight.field 2) = ∫ x, weight.w x * φ x ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards [weight.coeFn_field (p := 2)] with x same
    rw [same]
  change against (colony.signalRate 2 s k f) = _
  simp only [signalRate, map_sum, map_sub, map_smul, smul_eq_mul, weighed, weights]

/-! ### It is Lipschitz -/

omit [IsFiniteMeasure μ] in
/-- A signal is at most the contents. -/
theorem norm_signal_le (y : Contents μ κ J) (k : κ) : ‖y.1 k‖ ≤ ‖y‖ :=
  (norm_le_pi_norm y.1 k).trans (norm_fst_le y)

omit [IsFiniteMeasure μ] in
/-- What the cells sense varies with the contents. -/
theorem isLipschitzWithin_senses (R : ℝ) : IsLipschitzWithin R colony.senses := by
  refine .prodMk (.pi fun i => .pi fun k => .of_le (colony.near i).most_nonneg fun x y => ?_)
    (.of_le zero_le_one fun x y => ?_)
  · refine (abs_norm_sub_norm_le _ _).trans ?_
    rw [← map_sub]
    exact ((colony.near i).norm_weigh_le 1 _).trans
      (mul_le_mul_of_nonneg_left (norm_signal_le (x - y) k) (colony.near i).most_nonneg)
  · rw [one_mul]
    exact norm_snd_le (x - y)

omit [IsFiniteMeasure μ] in
/-- So does anything that varies with what they sense. -/
theorem isLipschitzWithin_comp_senses {F : Type*} [NormedAddCommGroup F] {f : Senses κ ι J → F}
    (hf : LocallyLipschitz f) (R : ℝ) : IsLipschitzWithin R fun y => f (colony.senses y) := by
  obtain ⟨M, _, within⟩ := (colony.isLipschitzWithin_senses R).exists_le
  exact (IsLipschitzWithin.of_locallyLipschitz hf).comp (colony.isLipschitzWithin_senses R) within

/-- One component of what is Lipschitz. -/
theorem _root_.MicroSimulator.IsLipschitzWithin.apply {E A : Type*} [NormedAddCommGroup E]
    [Fintype A] {F : A → Type*} [∀ a, NormedAddCommGroup (F a)] {R : ℝ} {f : E → ∀ a, F a}
    (hf : IsLipschitzWithin R f) (a : A) : IsLipschitzWithin R fun x => f x a := by
  obtain ⟨K, K_nonneg, le⟩ := hf
  exact ⟨K, K_nonneg, fun x y x_le y_le => (norm_le_pi_norm (f x - f y) a).trans
    (le x y x_le y_le)⟩

/-- What is not negative of a rate. -/
theorem _root_.MicroSimulator.IsLipschitzWithin.max_zero {E : Type*} [NormedAddCommGroup E] {R : ℝ}
    {f : E → ℝ} (hf : IsLipschitzWithin R f) : IsLipschitzWithin R fun x => max (f x) 0 := by
  obtain ⟨K, K_nonneg, le⟩ := hf
  exact ⟨K, K_nonneg, fun x y x_le y_le => (abs_max_sub_max_le_abs _ _ _).trans
    (le x y x_le y_le)⟩

omit [IsFiniteMeasure μ] in
/-- **What a cell takes up is at most a multiple of what it reads.** -/
theorem exists_takes_le (R : ℝ) : ∃ L : ℝ, 0 ≤ L ∧ ∀ y : Contents μ κ J, ‖y‖ ≤ R → ∀ i k,
    colony.takes (colony.senses y) i k ≤ L * ‖(colony.near i).weigh 1 (y.1 k)‖ := by
  classical
  obtain ⟨M, _, within⟩ := (colony.isLipschitzWithin_senses R).exists_le
  obtain ⟨L, L_nonneg, near⟩ :=
    IsLipschitzWithin.of_locallyLipschitz (R := M) colony.gives_lipschitz
  refine ⟨L, L_nonneg, fun y y_le i k => ?_⟩
  set s := colony.senses y
  -- the same with nothing read of this signal
  let none : Senses κ ι J := (Function.update s.1 i (Function.update (s.1 i) k 0), s.2)
  have entry (i' k') : none.1 i' k' = if i' = i ∧ k' = k then 0 else s.1 i' k' := by
    by_cases first : i' = i
    · subst first
      by_cases second : k' = k
      · subst second
        simp [none]
      · simp [none, second]
    · simp [none, first]
  have none_le : ‖none‖ ≤ M := by
    have M_nonneg := (norm_nonneg _).trans (within y y_le)
    refine max_le ((pi_norm_le_iff_of_nonneg M_nonneg).mpr fun i' =>
      (pi_norm_le_iff_of_nonneg M_nonneg).mpr fun k' => ?_) ((norm_snd_le s).trans (within y y_le))
    rw [entry]
    split_ifs
    · simpa using M_nonneg
    · exact ((norm_le_pi_norm (s.1 i') k').trans (norm_le_pi_norm s.1 i')).trans
        ((norm_fst_le s).trans (within y y_le))
  have distance : ‖none - s‖ ≤ ‖(colony.near i).weigh 1 (y.1 k)‖ := by
    refine max_le ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i' =>
      (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun k' => ?_) (by simp [none])
    change ‖none.1 i' k' - s.1 i' k'‖ ≤ _
    rw [entry]
    split_ifs with same
    · obtain ⟨rfl, rfl⟩ := same
      simp [s, senses]
    · simp
  have least := colony.gives_nonneg none i k (by simp [entry])
  have change := (norm_le_pi_norm (colony.gives none i - colony.gives s i) k).trans
    ((norm_le_pi_norm (colony.gives none - colony.gives s) i).trans
      (near none s none_le (within y y_le)))
  have rises := (le_abs_self _).trans change
  simp only [Pi.sub_apply] at rises
  refine max_le ?_ (by positivity)
  linarith [mul_le_mul_of_nonneg_left distance L_nonneg]

/-- **The reaction is Lipschitz** wherever the contents are bounded. -/
theorem isLipschitzWithin_reaction (R : ℝ) : IsLipschitzWithin R colony.reaction := by
  refine .prodMk (.pi fun k => .sum fun i => .sub (.sub ?_ ?_) ?_)
    (colony.isLipschitzWithin_comp_senses colony.change_lipschitz R)
  · exact (((colony.isLipschitzWithin_comp_senses colony.gives_lipschitz R).apply i).apply
      k).max_zero.smul (.const _)
  · obtain ⟨L, L_nonneg, takes_le⟩ := colony.exists_takes_le R
    obtain ⟨K, K_nonneg, near⟩ := (((colony.isLipschitzWithin_comp_senses colony.gives_lipschitz
      R).apply i).apply k).neg.max_zero
    refine ⟨2 * L * (colony.near i).most + K, by have := (colony.near i).most_nonneg; positivity,
      fun x y x_le y_le => ?_⟩
    refine (norm_share_sub_le (le_max_right _ _) (takes_le x x_le i k) (takes_le y y_le i k)
      (le_max_right _ _)).trans ?_
    rw [add_mul]
    refine add_le_add ?_ (near x y x_le y_le)
    rw [← map_sub, mul_assoc (2 * L)]
    exact mul_le_mul_of_nonneg_left (((colony.near i).norm_weigh_le 1 _).trans
      (mul_le_mul_of_nonneg_left (norm_signal_le (x - y) k) (colony.near i).most_nonneg))
      (by positivity)
  · refine .smul (((colony.isLipschitzWithin_comp_senses colony.breaks_lipschitz R).apply i).apply
      k) (.of_le (colony.around i).most_nonneg fun x y => ?_)
    rw [← map_sub]
    exact ((colony.around i).norm_weigh_le 1 _).trans
      (mul_le_mul_of_nonneg_left (norm_signal_le (x - y) k) (colony.around i).most_nonneg)

/-! ### It makes nothing negative -/

/-- **The reaction takes at most a multiple of what is there**, wherever the contents are bounded.
So the contents that it would make negative are none. -/
theorem exists_shift (R : ℝ) : ∃ v : ℝ, 0 ≤ v ∧ ∀ y : Contents μ κ J, ‖y‖ ≤ R → 0 ≤ y →
    0 ≤ v • y + colony.reaction y := by
  classical
  obtain ⟨L, L_nonneg, takes_le⟩ := colony.exists_takes_le R
  obtain ⟨B, B_nonneg, breaks_le⟩ :=
    (colony.isLipschitzWithin_comp_senses colony.breaks_lipschitz R).exists_le
  obtain ⟨M, _, within⟩ := (colony.isLipschitzWithin_senses R).exists_le
  obtain ⟨K, K_nonneg, near⟩ :=
    IsLipschitzWithin.of_locallyLipschitz (R := M) colony.change_lipschitz
  let lost : ℝ := ∑ i, (L * (colony.near i).most + B * (colony.around i).most)
  have lost_nonneg : 0 ≤ lost := Finset.sum_nonneg fun i _ => add_nonneg
    (mul_nonneg L_nonneg (colony.near i).most_nonneg)
    (mul_nonneg B_nonneg (colony.around i).most_nonneg)
  refine ⟨lost + K, by positivity, fun y y_le y_nonneg => ⟨fun k => ?_, fun j => ?_⟩⟩
  · -- a signal
    have c_nonneg : 0 ≤ y.1 k := y_nonneg.1 k
    have part (i : ι) : -((L * (colony.near i).most + B * (colony.around i).most) • y.1 k) ≤
        colony.releases (colony.senses y) i k • (colony.near i).field 1 -
          (colony.takes (colony.senses y) i k / (colony.senses y).1 i k) •
            (colony.near i).weigh 1 (y.1 k) -
          colony.breaks (colony.senses y) i k • (colony.around i).weigh 1 (y.1 k) := by
      have read_nonneg : 0 ≤ (colony.senses y).1 i k := norm_nonneg _
      have share_le : colony.takes (colony.senses y) i k / (colony.senses y).1 i k ≤ L :=
        div_le_of_le_mul₀ read_nonneg L_nonneg (takes_le y y_le i k)
      have broken_le : colony.breaks (colony.senses y) i k ≤ B := (le_abs_self _).trans
        (((norm_le_pi_norm (colony.breaks (colony.senses y) i) k).trans
          (norm_le_pi_norm (colony.breaks (colony.senses y)) i)).trans (breaks_le y y_le))
      have first := (colony.near i).smul_weigh_le (p := 1)
        (div_nonneg (le_max_right _ _) read_nonneg) share_le c_nonneg
      have second := (colony.around i).smul_weigh_le (p := 1)
        (colony.breaks_nonneg (colony.senses y) i k) broken_le c_nonneg
      have third : 0 ≤ colony.releases (colony.senses y) i k • (colony.near i).field 1 :=
        smul_field_nonneg (le_max_right _ _) (colony.near i).field_nonneg
      rw [add_smul, neg_add, sub_sub, sub_eq_add_neg, neg_add]
      exact le_add_of_nonneg_of_le third (add_le_add (neg_le_neg first) (neg_le_neg second))
    have all := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => part i
    rw [Finset.sum_neg_distrib, ← Finset.sum_smul] at all
    have rest : 0 ≤ K • y.1 k := smul_field_nonneg K_nonneg c_nonneg
    change 0 ≤ (lost + K) • y.1 k + colony.signalRate 1 (colony.senses y) k (y.1 k)
    rw [add_smul]
    refine (add_nonneg rest (neg_le_iff_add_nonneg'.mp all)).trans_eq ?_
    unfold signalRate
    abel
  · -- a number
    have z_nonneg : 0 ≤ y.2 j := y_nonneg.2 j
    set s := colony.senses y
    let gone : Senses κ ι J := (s.1, Function.update s.2 j 0)
    have gone_le : ‖gone‖ ≤ M := by
      have M_nonneg := (norm_nonneg _).trans (within y y_le)
      refine max_le ((norm_fst_le s).trans (within y y_le))
        ((pi_norm_le_iff_of_nonneg M_nonneg).mpr fun j' => ?_)
      by_cases same : j' = j
      · subst same
        simpa [gone] using M_nonneg
      · simpa [gone, same] using
          (norm_le_pi_norm s.2 j').trans ((norm_snd_le s).trans (within y y_le))
    have distance : ‖gone - s‖ ≤ y.2 j := by
      refine max_le (by simpa [gone] using z_nonneg)
        ((pi_norm_le_iff_of_nonneg z_nonneg).mpr fun j' => ?_)
      by_cases same : j' = j
      · subst same
        simp [gone, s, senses, abs_of_nonneg z_nonneg]
      · simpa [gone, same] using z_nonneg
    have least := colony.change_nonneg gone j (by simp [gone])
    have rises := (le_abs_self _).trans
      ((norm_le_pi_norm (colony.change gone - colony.change s) j).trans
        (near gone s gone_le (within y y_le)))
    simp only [Pi.sub_apply] at rises
    change 0 ≤ (lost + K) * y.2 j + colony.change s j
    nlinarith [mul_le_mul_of_nonneg_left distance K_nonneg, mul_nonneg lost_nonneg z_nonneg]

end StillColony

end MicroSimulator
