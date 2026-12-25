module

public import MicroSimulator.Coupling.Colony.NearColony /- IsNear, exists_reaction_near -/
public import MicroSimulator.Coupling.Colony.MovingCourse /- IsCourse -/
public import MicroSimulator.Transport.Evolution.Nearby /- IsMild.exists_near -/

/-!
# Near colonies have near courses

`MovingColony.IsCourse.exists_near` is the continuous dependence of a course on everything that
decides it: on the signals and the numbers at the start, and on the colony itself, its weights and
its rules. A course that lasts a time `T` has others near it for all that time. The start may come a
moment earlier or later as well, though the flow, the ports, and the rates of the colony follow a
clock and may jump.

The proof takes two steps. The amounts of the signals and the numbers of the cells solve one
equation, whose rate is Lipschitz, so they are near by Grönwall's inequality. But states are
compared by the square of the difference of their concentrations, and a small amount can have a
large square. With what the cells sense known to be near, the equation of each signal is linear, and
the same holds for it in the square-integrable fields.

Uptake is again what needs care in the second step. A cell that takes up a signal divides by what it
reads, and where it reads almost nothing the quotient may be far off. But there it finds almost
nothing to take, and this is so at all times at once, since a course goes over a compact time.
-/

@[expose] public section

open MeasureTheory Set Filter Topology

namespace MicroSimulator.MovingColony

/-! ### The rate of a signal along a course -/

section Rate

variable {μ : Measure ℝ³} [IsFiniteMeasure μ] {κ ι J : Type*} [Fintype κ] [Fintype ι] [Fintype J]
  (colony : MovingColony μ κ ι J)

/-- **A cell that reads little finds little**, at all times at once, by weights that follow numbers
that vary continuously. -/
theorem _root_.MicroSimulator.Weight.Varies.exists_read_lt {weight : (J → ℝ) → Weight μ}
    (varies : Weight.Varies weight) {T : ℝ} {z : ℝ → J → ℝ}
    (z_continuous : ContinuousOn z (Icc 0 T))
    {f : ℝ → Lp ℝ 2 μ} (continuous : ContinuousOn f (Icc 0 T)) {η : ℝ} (η_pos : 0 < η) :
    ∃ a > 0, ∀ t ∈ Icc 0 T, ‖(weight (z t)).weigh 1 (toAmount μ (f t))‖ < a →
      ‖(weight (z t)).weigh 2 (f t)‖ < η := by
  let much : Set ℝ := {t ∈ Icc 0 T | η ≤ ‖(weight (z t)).weigh 2 (f t)‖}
  have compact : IsCompact much := isCompact_Icc.of_isClosed_subset
    (((varies.continuous_weigh 2).comp_continuousOn
      (z_continuous.prodMk continuous)).norm.preimage_isClosed_of_isClosed
        isClosed_Icc isClosed_Ici) (sep_subset _ _)
  have reads : ContinuousOn (fun t => ‖(weight (z t)).weigh 1 (toAmount μ (f t))‖) (Icc 0 T) :=
    ((varies.continuous_weigh 1).comp_continuousOn
      (z_continuous.prodMk ((toAmount μ).continuous.comp_continuousOn continuous))).norm
  rcases much.eq_empty_or_nonempty with empty | nonempty
  · refine ⟨1, one_pos, fun t t_mem _ => ?_⟩
    by_contra not
    exact Set.eq_empty_iff_forall_notMem.mp empty t ⟨t_mem, not_lt.mp not⟩
  · obtain ⟨t₀, t₀_mem, least⟩ := compact.exists_isMinOn nonempty (reads.mono (sep_subset _ _))
    refine ⟨‖(weight (z t₀)).weigh 1 (toAmount μ (f t₀))‖, ?_, fun t t_mem below => ?_⟩
    · -- where nothing is read there is nothing
      refine norm_pos_iff.mpr fun none => ?_
      rw [Weight.weigh_toAmount] at none
      have := toAmount_injective (none.trans (map_zero _).symm)
      have := t₀_mem.2
      simp_all only [norm_zero]
      exact absurd this (not_le.mpr η_pos)
    · by_contra not
      exact not_le.mpr below (least ⟨t_mem, not_lt.mp not⟩)

/-- **Quotients of near uptakes are near** where what is read is not small. -/
theorem abs_div_sub_div_le {u u' a a' L a₀ δ : ℝ} (a₀_pos : 0 < a₀) (a_le : a₀ ≤ a)
    (u'_nonneg : 0 ≤ u') (a'_nonneg : 0 ≤ a') (u'_le : u' ≤ L * a') (L_nonneg : 0 ≤ L)
    (u_near : |u' - u| ≤ δ) (a_near : |a' - a| ≤ δ) : |u' / a' - u / a| ≤ (1 + L) * δ / a₀ := by
  have a_pos := a₀_pos.trans_le a_le
  have share_le : u' / a' ≤ L := div_le_of_le_mul₀ a'_nonneg L_nonneg u'_le
  have share_nonneg : 0 ≤ u' / a' := div_nonneg u'_nonneg a'_nonneg
  have δ_nonneg : 0 ≤ δ := (abs_nonneg _).trans u_near
  have whole : u' / a' * a' = u' := by
    rcases a'_nonneg.eq_or_lt with none | a'_pos
    · rw [← none, mul_zero] at u'_le ⊢
      exact le_antisymm u'_nonneg u'_le
    · exact div_mul_cancel₀ _ a'_pos.ne'
  have split : u' / a' - u / a = (u' / a' * (a - a') + (u' - u)) / a := by
    rw [eq_div_iff a_pos.ne', sub_mul, div_mul_cancel₀ _ a_pos.ne', mul_sub, whole]
    ring
  rw [split, abs_div, abs_of_pos a_pos]
  refine div_le_div₀ (by positivity) ?_ a₀_pos a_le
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_of_nonneg share_nonneg, abs_sub_comm a a']
  nlinarith [mul_le_mul share_le a_near (abs_nonneg _) L_nonneg]

/-- Products of near factors are near, where the change of the first factor is known on the
second. -/
theorem norm_smul_sub_smul_le_add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {a a' : ℝ}
    {f f' : E} {A c φ : ℝ} (a'_le : |a'| ≤ A) (known : |a' - a| * ‖f‖ ≤ c)
    (f_near : ‖f' - f‖ ≤ φ) : ‖a' • f' - a • f‖ ≤ c + A * φ := by
  have split : a' • f' - a • f = (a' - a) • f + a' • (f' - f) := by module
  rw [split]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul]
  exact add_le_add known (mul_le_mul a'_le f_near (norm_nonneg _) ((abs_nonneg _).trans a'_le))

omit [IsFiniteMeasure μ] in
/-- Near weights weigh near fields alike. -/
theorem _root_.MicroSimulator.Weight.norm_weigh_sub_weigh_le {weight weight' : Weight μ} {δ : ℝ}
    (δ_le : δ ≤ 1) (near : ∀ x, |weight'.w x - weight.w x| ≤ δ) (f f' : Lp ℝ 2 μ) :
    ‖weight'.weigh 2 f' - weight.weigh 2 f‖ ≤ δ * ‖f‖ + (weight.most + 1) * ‖f' - f‖ := by
  have split : weight'.weigh 2 f' - weight.weigh 2 f =
      (weight'.weigh 2 f - weight.weigh 2 f) +
        ((weight'.weigh 2 (f' - f) - weight.weigh 2 (f' - f)) + weight.weigh 2 (f' - f)) := by
    simp only [map_sub]
    abel
  have second := (Weight.norm_weigh_sub_le near 2 (f' - f)).trans
    (mul_le_mul_of_nonneg_right δ_le (norm_nonneg _))
  rw [split]
  refine (norm_add_le _ _).trans ((add_le_add_right (norm_add_le _ _) _).trans ?_)
  linarith [weight.norm_weigh_le 2 (f' - f), Weight.norm_weigh_sub_le near 2 f]

/-- **How fast one cell changes signal `k`**, where the cells sense `s` and the signal is `f`. -/
noncomputable def cellRate (s : Senses κ ι J) (k : κ) (i : ι) (f : Lp ℝ 2 μ) : Lp ℝ 2 μ :=
  colony.releases s i k • (colony.near s.2 i).field 2 -
    (colony.takes s i k / s.1 i k) • (colony.near s.2 i).weigh 2 f -
    colony.breaks s i k • (colony.around s.2 i).weigh 2 f

/-- **Near cells change a signal at near rates.** Their weights, which are at most `N`, differ by at
most `δ`, and what each does by at most `β`. What a cell reads of the signal is `a`, and where that
is below `a₀` it finds less than `η`. -/
theorem norm_cellRate_sub_le {colony' : MovingColony μ κ ι J} {s s' : Senses κ ι J} {k : κ} {i : ι}
    {N Φ δ β G B F L a₀ η : ℝ}
    (nearby : ∀ x, |(colony'.near s'.2 i).w x - (colony.near s.2 i).w x| ≤ δ)
    (nearby' : ∀ x, |(colony'.around s'.2 i).w x - (colony.around s.2 i).w x| ≤ δ)
    (near_le : (colony.near s.2 i).most ≤ N) (around_le : (colony.around s.2 i).most ≤ N)
    (field_le : ‖(colony.near s.2 i).field (μ := μ) 2‖ ≤ Φ) (δ_nonneg : 0 ≤ δ) (δ_le : δ ≤ 1)
    (L_nonneg : 0 ≤ L) (a₀_pos : 0 < a₀)
    (gives : |colony'.gives s' i k - colony.gives s i k| ≤ β)
    (breaks : |colony'.breaks s' i k - colony.breaks s i k| ≤ β)
    (reads : |s'.1 i k - s.1 i k| ≤ β) (G_nonneg : 0 ≤ G) (gives_le : |colony.gives s i k| ≤ G)
    (breaks_le : |colony.breaks s i k| ≤ B) (read_nonneg : 0 ≤ s.1 i k)
    (read'_nonneg : 0 ≤ s'.1 i k) (takes_le : colony.takes s i k ≤ L * s.1 i k)
    (takes'_le : colony'.takes s' i k ≤ L * s'.1 i k) {f : Lp ℝ 2 μ} (f_le : ‖f‖ ≤ F)
    (little : s.1 i k < a₀ → ‖(colony.near s.2 i).weigh 2 f‖ ≤ η) (η_nonneg : 0 ≤ η)
    (f' : Lp ℝ 2 μ) :
    ‖colony'.cellRate s' k i f' - colony.cellRate s k i f‖ ≤
      (β * (Φ + δ * normOne 2 μ) + G * (δ * normOne 2 μ)) +
      (L * η + (1 + L) * β / a₀ * (N * F) +
        L * (δ * F + (N + 1) * ‖f' - f‖)) +
      (β * (N * F) +
        (B + β) * (δ * F + (N + 1) * ‖f' - f‖)) := by
  have β_nonneg : 0 ≤ β := (abs_nonneg _).trans gives
  have weighed {weight weight' : Weight μ} (most_le : weight.most ≤ N)
      (le : ∀ x, |weight'.w x - weight.w x| ≤ δ) :
      ‖weight'.weigh 2 f' - weight.weigh 2 f‖ ≤ δ * F + (N + 1) * ‖f' - f‖ :=
    (Weight.norm_weigh_sub_weigh_le δ_le le f f').trans
      (add_le_add (mul_le_mul_of_nonneg_left f_le δ_nonneg)
        (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)))
  have there {weight : Weight μ} (most_le : weight.most ≤ N) : ‖weight.weigh 2 f‖ ≤ N * F :=
    (weight.norm_weigh_le 2 _).trans (mul_le_mul most_le f_le (norm_nonneg _)
      (weight.most_nonneg.trans most_le))
  have releases_le : |colony.releases s i k| ≤ G := by
    unfold releases
    rw [abs_of_nonneg (le_max_right _ _)]
    exact max_le ((le_abs_self _).trans gives_le) G_nonneg
  have released := norm_smul_sub_smul_le releases_le field_le
    ((abs_max_sub_max_le_abs _ _ _).trans gives :
      |colony'.releases s' i k - colony.releases s i k| ≤ β)
    (Weight.norm_field_sub_le δ_nonneg nearby 2)
  have takes_near : |colony'.takes s' i k - colony.takes s i k| ≤ β := by
    refine (abs_max_sub_max_le_abs _ _ _).trans ?_
    rw [neg_sub_neg, abs_sub_comm]
    exact gives
  have share_mem {u a : ℝ} (u_nonneg : 0 ≤ u) (a_nonneg : 0 ≤ a) (le : u ≤ L * a) :
      0 ≤ u / a ∧ u / a ≤ L :=
    ⟨div_nonneg u_nonneg a_nonneg, div_le_of_le_mul₀ a_nonneg L_nonneg le⟩
  have takes_nonneg : 0 ≤ colony.takes s i k := le_max_right _ _
  have takes'_nonneg : 0 ≤ colony'.takes s' i k := le_max_right _ _
  have share := share_mem takes_nonneg read_nonneg takes_le
  have share' := share_mem takes'_nonneg read'_nonneg takes'_le
  have much_nonneg : 0 ≤ (1 + L) * β / a₀ := by positivity
  have quotient : |colony'.takes s' i k / s'.1 i k - colony.takes s i k / s.1 i k| *
      ‖(colony.near s.2 i).weigh 2 f‖ ≤
        L * η + (1 + L) * β / a₀ * (N * F) := by
    rcases lt_or_ge (s.1 i k) a₀ with below | above
    · have apart : |colony'.takes s' i k / s'.1 i k - colony.takes s i k / s.1 i k| ≤ L :=
        abs_le.mpr ⟨by linarith, by linarith⟩
      exact (mul_le_mul apart (little below) (norm_nonneg _) L_nonneg).trans
        (le_add_of_nonneg_right (mul_nonneg much_nonneg ((norm_nonneg _).trans (there near_le))))
    · have apart := abs_div_sub_div_le (u' := colony'.takes s' i k) a₀_pos above
        (le_max_right _ _) read'_nonneg takes'_le L_nonneg takes_near reads
      exact (mul_le_mul apart (there near_le) (norm_nonneg _) much_nonneg).trans
        (le_add_of_nonneg_left (mul_nonneg L_nonneg η_nonneg))
  have taken := norm_smul_sub_smul_le_add ((abs_of_nonneg share'.1).trans_le share'.2) quotient
    (weighed near_le nearby)
  have breaks'_le : |colony'.breaks s' i k| ≤ B + β := by
    have := abs_sub_abs_le_abs_sub (colony'.breaks s' i k) (colony.breaks s i k)
    linarith
  have broken := norm_smul_sub_smul_le_add breaks'_le
    (mul_le_mul breaks (there around_le) (norm_nonneg _) β_nonneg)
    (weighed around_le nearby')
  have split (a b c a' b' c' : Lp ℝ 2 μ) :
      a' - b' - c' - (a - b - c) = (a' - a) - (b' - b) - (c' - c) := by abel
  unfold cellRate
  rw [split]
  exact (norm_sub_le _ _).trans
    (add_le_add ((norm_sub_le _ _).trans (add_le_add released taken)) broken)

/-- **Near colonies change a signal at near rates along a course**, where near things are sensed:
for square-integrable fields, as `exists_reaction_near` says for amounts. -/
theorem exists_signalRate_near (k : κ) {T m L : ℝ} (L_nonneg : 0 ≤ L) {f : ℝ → Lp ℝ 2 μ}
    {s : ℝ → Senses κ ι J} (continuous : ContinuousOn f (Icc 0 T))
    (numbers_continuous : ContinuousOn (fun t => (s t).2) (Icc 0 T))
    (s_le : ∀ t ∈ Icc 0 T, ‖s t‖ ≤ m)
    (reads : ∀ t ∈ Icc 0 T, ∀ i, (s t).1 i k =
      ‖(colony.near (s t).2 i).weigh 1 (toAmount μ (f t))‖)
    (takes_le : ∀ t ∈ Icc 0 T, ∀ i, colony.takes (s t) i k ≤ L * (s t).1 i k) :
    ∃ K, 0 ≤ K ∧ ∀ ε > 0, ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ colony' : MovingColony μ κ ι J,
      colony.IsNear colony' (m + 1) δ → ∀ t ∈ Icc 0 T, ∀ s' : Senses κ ι J, ‖s' - s t‖ ≤ δ →
        (∀ i, 0 ≤ s'.1 i k ∧ colony'.takes s' i k ≤ L * s'.1 i k) → ∀ f' : Lp ℝ 2 μ,
          ‖colony'.signalRate 2 s' k f' - colony.signalRate 2 (s t) k (f t)‖ ≤
            ε + K * ‖f' - f t‖ := by
  -- numbers that bound what is there
  obtain ⟨F, F_le⟩ := isCompact_Icc.exists_bound_of_continuousOn continuous
  have gives_lipschitz := IsLipschitzWithin.of_locallyLipschitz (R := m + 1) colony.gives_lipschitz
  have breaks_lipschitz :=
    IsLipschitzWithin.of_locallyLipschitz (R := m + 1) colony.breaks_lipschitz
  obtain ⟨G, G_nonneg, gives_le⟩ := gives_lipschitz.exists_le
  obtain ⟨B, B_nonneg, breaks_le⟩ := breaks_lipschitz.exists_le
  obtain ⟨K₂, K₂_nonneg, gives_near⟩ := gives_lipschitz
  obtain ⟨K₃, K₃_nonneg, breaks_near⟩ := breaks_lipschitz
  choose N₁ N₁_nonneg near_le using fun i => (colony.near_varies i).most_le m
  choose N₂ N₂_nonneg around_le using fun i => (colony.around_varies i).most_le m
  choose Φ Φ_nonneg field_le using fun i =>
    ((colony.near_varies i).isLipschitzWithin_field (μ := μ) 2 m).exists_le
  choose W₁ W₁_nonneg near_moved using fun i => (colony.near_varies i).near (m + 1)
  choose W₂ W₂_nonneg around_moved using fun i => (colony.around_varies i).near (m + 1)
  let N (i : ι) : ℝ := N₁ i + N₂ i
  have N_nonneg (i : ι) : 0 ≤ N i := add_nonneg (N₁_nonneg i) (N₂_nonneg i)
  let k₀ := 1 + K₂ + K₃
  have k₀_nonneg : 0 ≤ k₀ := by positivity
  -- how much faster than the numbers the weights change
  let w (i : ι) : ℝ := 1 + W₁ i + W₂ i
  have w_nonneg (i : ι) : 0 ≤ w i := by
    have := W₁_nonneg i
    have := W₂_nonneg i
    positivity
  let K (i : ι) : ℝ :=
    L * (N i + 1) + (B + k₀) * (N i + 1)
  have K_nonneg (i : ι) : 0 ≤ K i := by
    have := N_nonneg i
    positivity
  refine ⟨∑ i, K i, Finset.sum_nonneg fun i _ => K_nonneg i, fun ε ε_pos => ?_⟩
  let share := ε / (Fintype.card ι + 1)
  have share_pos : 0 < share := by positivity
  let η := share / (2 * (L + 1))
  have η_pos : 0 < η := by positivity
  have η_small : L * η ≤ share / 2 := by
    simp only [η]
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  choose a₀ a₀_pos little using fun i => (colony.near_varies i).exists_read_lt numbers_continuous
    continuous η_pos
  -- what does not depend on the distance of the signals, which vanishes with `δ`
  let rest (i : ι) (δ : ℝ) : ℝ :=
    (k₀ * δ * (Φ i + w i * δ * normOne 2 μ) + G * (w i * δ * normOne 2 μ)) +
    ((1 + L) * (k₀ * δ) / a₀ i * (N i * F) + L * (w i * δ * F)) +
    (k₀ * δ * (N i * F) + (B + k₀ * δ) * (w i * δ * F))
  have vanishes (i : ι) : ∀ᶠ δ in 𝓝[>] (0 : ℝ), rest i δ < share / 2 := by
    have continuous : Continuous (rest i) := by fun_prop
    have zero : rest i 0 = 0 := by simp [rest]
    exact nhdsWithin_le_nhds (continuous.continuousAt.eventually_lt continuousAt_const
      (by rw [zero]; exact half_pos share_pos))
  have weights_small (i : ι) : ∀ᶠ δ in 𝓝[>] (0 : ℝ), w i * δ ≤ 1 := by
    have continuous : Continuous fun δ : ℝ => w i * δ := by fun_prop
    exact nhdsWithin_le_nhds ((continuous.continuousAt.eventually_lt continuousAt_const
      (by simp)).mono fun _ => le_of_lt)
  filter_upwards [eventually_all.mpr vanishes, self_mem_nhdsWithin,
    nhdsWithin_le_nhds (Iic_mem_nhds one_pos), eventually_all.mpr weights_small]
      with δ small δ_pos δ_le weights_le
  intro colony' near t t_mem s' s'_near takes f'
  replace δ_pos : 0 < δ := δ_pos
  replace δ_le : δ ≤ 1 := δ_le
  have s_le' : ‖s t‖ ≤ m + 1 := (s_le t t_mem).trans (by linarith)
  have s'_le : ‖s'‖ ≤ m + 1 := by
    have := norm_sub_norm_le s' (s t)
    have := s_le t t_mem
    linarith
  have entry {g : ι → κ → ℝ} {c : ℝ} (g_le : ‖g‖ ≤ c) (i : ι) : |g i k| ≤ c :=
    ((norm_le_pi_norm (g i) k).trans (norm_le_pi_norm g i)).trans g_le
  have fold {k : ℝ} (k_le : 1 + k ≤ k₀) : δ + k * δ ≤ k₀ * δ := by
    have := mul_le_mul_of_nonneg_right k_le δ_pos.le
    linarith
  have gives := (norm_answer_sub_le K₂_nonneg s_le' s'_le s'_near near.gives_le
    gives_near).trans (fold (by simp only [k₀]; linarith))
  have breaks := (norm_answer_sub_le K₃_nonneg s_le' s'_le s'_near near.breaks_le
    breaks_near).trans (fold (by simp only [k₀]; linarith))
  have sensed : ‖s'.1 - (s t).1‖ ≤ k₀ * δ :=
    ((norm_fst_le (s' - s t)).trans s'_near).trans
      (le_mul_of_one_le_left δ_pos.le (by simp only [k₀]; linarith))
  have numbers_le : ‖(s t).2‖ ≤ m := (norm_snd_le _).trans (s_le t t_mem)
  have numbers'_le : ‖s'.2‖ ≤ m + 1 := (norm_snd_le _).trans s'_le
  have numbers_near : ‖s'.2 - (s t).2‖ ≤ δ := (norm_snd_le (s' - s t)).trans s'_near
  -- the weights of near colonies at near numbers
  have moved {weight weight' : (J → ℝ) → Weight μ} {W c : ℝ} (W_nonneg : 0 ≤ W) (le : 1 + W ≤ c)
      (alike : ∀ x, |(weight' s'.2).w x - (weight s'.2).w x| ≤ δ)
      (follows : ∀ z z', ‖z‖ ≤ m + 1 → ‖z'‖ ≤ m + 1 →
        ∀ x, |(weight z).w x - (weight z').w x| ≤ W * ‖z - z'‖) (x : ℝ³) :
      |(weight' s'.2).w x - (weight (s t).2).w x| ≤ c * δ := by
    have second := (follows _ _ numbers'_le (numbers_le.trans (by linarith)) x).trans
      (mul_le_mul_of_nonneg_left numbers_near W_nonneg)
    have := abs_sub_le ((weight' s'.2).w x) ((weight s'.2).w x) ((weight (s t).2).w x)
    have := mul_le_mul_of_nonneg_right le δ_pos.le
    linarith [alike x]
  have each (i : ι) : ‖colony'.cellRate s' k i f' - colony.cellRate (s t) k i (f t)‖ ≤
      share + K i * ‖f' - f t‖ := by
    have W₁_nonneg := W₁_nonneg i
    have W₂_nonneg := W₂_nonneg i
    refine (colony.norm_cellRate_sub_le
      (moved (weight := fun z => colony.near z i) (weight' := fun z => colony'.near z i) W₁_nonneg
        (by simp only [w]; linarith) (near.near_le _ numbers'_le i) (near_moved i))
      (moved (weight := fun z => colony.around z i) (weight' := fun z => colony'.around z i)
        W₂_nonneg (by simp only [w]; linarith) (near.around_le _ numbers'_le i) (around_moved i))
      ((near_le i _ numbers_le).trans (le_add_of_nonneg_right (N₂_nonneg i)))
      ((around_le i _ numbers_le).trans (le_add_of_nonneg_left (N₁_nonneg i)))
      (field_le i _ numbers_le) (mul_nonneg (w_nonneg i) δ_pos.le) (weights_le i) L_nonneg
      (a₀_pos i) (entry gives i)
      (entry breaks i) (entry sensed i) G_nonneg (entry (gives_le _ s_le') i)
      (entry (breaks_le _ s_le') i) ((norm_nonneg _).trans_eq (reads t t_mem i).symm) (takes i).1
      (takes_le t t_mem i) (takes i).2 (F_le t t_mem)
      (fun below => (little i t t_mem ((reads t t_mem i) ▸ below)).le) η_pos.le f').trans ?_
    have now := small i
    have most_nonneg := N_nonneg i
    have less : (B + k₀ * δ) * ((N i + 1) * ‖f' - f t‖) ≤
        (B + k₀) * ((N i + 1) * ‖f' - f t‖) :=
      mul_le_mul_of_nonneg_right (add_le_add_right (mul_le_of_le_one_right k₀_nonneg δ_le) _)
        (by positivity)
    simp only [rest] at now
    simp only [K]
    linarith
  unfold signalRate
  rw [← Finset.sum_sub_distrib]
  refine (norm_sum_le_of_le _ fun i _ => each i).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Finset.sum_mul]
  refine add_le_add_left ?_ _
  simp only [share]
  rw [mul_div_assoc', div_le_iff₀ (by positivity)]
  nlinarith

end Rate

/-! ### Courses -/

variable {σ κ ι J : Type*} [Fintype κ] [Fintype ι] [Fintype J] {device : Device σ}
  [IsFiniteMeasure device.volume] {colony : MovingColony device.volume κ ι J}
  {level : κ → ℝ → σ → ℝ} {D : κ → ℝ} {u : ℝ → device.Flow} {T : ℝ}
  {c₀ : κ → Lp ℝ 2 device.volume} {z₀ : J → ℝ} {p : ℝ → κ → device.SoluteField} {z : ℝ → J → ℝ}

/-- A multiple of what is small is small. -/
private theorem eventually_mul_le {a b : ℝ} (b_pos : 0 < b) : ∀ᶠ δ in 𝓝[>] (0 : ℝ), a * δ ≤ b := by
  have continuous : Continuous fun δ : ℝ => a * δ := by fun_prop
  refine nhdsWithin_le_nhds ((continuous.continuousAt.eventually_lt continuousAt_const
    ?_).mono fun _ => le_of_lt)
  simpa using b_pos

variable (colony level D u) in
/-- **Courses that start at the time `a`**, by a clock that the flow, the ports, and the rates of
the colony follow. -/
abbrev IsCourseFrom (a T : ℝ) (c₀ : κ → Lp ℝ 2 device.volume) (z₀ : J → ℝ)
    (p : ℝ → κ → device.SoluteField) (z : ℝ → J → ℝ) : Prop :=
  (colony.later a).IsCourse (fun k t => level k (a + t)) D (fun t => u (a + t)) T c₀ z₀ p z

/-- **What a course demands that starts at the time `a`**, of the colony itself: its rates are those
at the time `a + t` of the clock. -/
theorem isCourseFrom_iff {a : ℝ} : colony.IsCourseFrom level D u a T c₀ z₀ p z ↔
    (∀ k, (p 0 k).fst = c₀ k) ∧ z 0 = z₀ ∧ (∀ t ∈ Icc 0 T, ∀ k, 0 ≤ (p t k).fst) ∧
      (∀ t ∈ Icc 0 T, ∀ j, ¬colony.signed j → 0 ≤ z t j) ∧
      (∀ j, Integrates T (fun t => z t j) fun t =>
        colony.change (a + t) (colony.senses (contents (fun k => (p t k).fst) (z t))) j) ∧
      ∀ k, device.IsCarried (fun t => level k (a + t)) (D k) 0 (fun t => u (a + t)) T
        (fun t => p t k) fun t =>
          colony.signalRate 2 (colony.senses (contents (fun k => (p t k).fst) (z t))) k
            (p t k).fst :=
  ⟨fun course => ⟨course.c_start, course.z_start, course.c_nonneg, course.z_nonneg, course.numbers,
    course.signals⟩, fun ⟨c_start, z_start, c_nonneg, z_nonneg, numbers, signals⟩ =>
      ⟨c_start, z_start, c_nonneg, z_nonneg, numbers, signals⟩⟩

/-- From the time zero on, a course is one by the clock. -/
theorem isCourseFrom_zero :
    colony.IsCourseFrom level D u 0 T c₀ z₀ p z ↔ colony.IsCourse level D u T c₀ z₀ p z := by
  have same : colony.later 0 = colony := by
    obtain ⟨near, around, signed, change, gives, breaks, _, _, _, _, _, _, _, _⟩ := colony
    simp only [later, zero_add]
  unfold IsCourseFrom
  simp only [same, zero_add]

variable {b : ℝ}

/-- **Near colonies with near starts have near contents**, at the same time of the clock. -/
theorem IsCourse.exists_contents_near (course : colony.IsCourseFrom level D u b T c₀ z₀ p z)
    (carries : ∀ k, device.Carries (level k) (D k) u) (T_nonneg : 0 ≤ T) :
    ∃ M : ℝ, ∀ ε > 0, ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ colony' : MovingColony device.volume κ ι J,
      colony.IsNear colony' M δ → ∀ a c₀' z₀' p' z' T', |a - b| ≤ δ → 0 ≤ T' → a + T' ≤ b + T →
        (∀ k, ‖c₀' k - c₀ k‖ ≤ δ) → ‖z₀' - z₀‖ ≤ δ →
          colony'.IsCourseFrom level D u a T' c₀' z₀' p' z' → ∀ t ∈ Icc 0 T',
            ‖contents (fun k => (p' t k).fst) (z' t) -
              contents (fun k => (p (since b a t) k).fst) (z (since b a t))‖ < ε := by
  obtain ⟨R, within⟩ := course.exists_le T_nonneg
  have clocked := isClocked_carriedContents (J := J) (T := T + 1) carries le_rfl (by linarith)
  have mild := course.isMild (fun k => (carries k).later b) le_rfl T_nonneg
  obtain ⟨K, C, K_nonneg, reaction⟩ := colony.exists_isReactionWithin (R + 1) 0
  obtain ⟨M, reacts⟩ := colony.exists_reaction_near (R + 1)
  refine ⟨M, fun ε ε_pos => ?_⟩
  obtain ⟨δ₁, δ₁_pos, near_amounts⟩ := IsMild.exists_near
    (F := fun t y => (0 : ℝ) • y + colony.reaction t y) mild clocked T_nonneg le_rfl within K_nonneg
      reaction.lipschitz reaction.zero_le ε_pos
  obtain ⟨δ₂, δ₂_pos, near_reaction⟩ := reacts δ₁ δ₁_pos
  filter_upwards [eventually_mul_le (a := 1) δ₂_pos, eventually_mul_le (a := 1) δ₁_pos,
    eventually_mul_le (a := ‖toAmount device.volume‖) δ₁_pos] with δ le₂ le₁ amount_le
  rw [one_mul] at le₂ le₁
  intro colony' near a c₀' z₀' p' z' T' a_near T'_nonneg ends c₀_near z₀_near course'
  refine near_amounts (fun t y => (0 : ℝ) • y + colony'.reaction t y) a _ _ T' (a_near.trans le₁)
    T'_nonneg ends (course'.isMild (fun k => (carries k).later a) le_rfl T'_nonneg) ?_
      fun t x x_le => ?_
  · refine max_le ((pi_norm_le_iff_of_nonneg δ₁_pos.le).mpr fun k => ?_) (z₀_near.trans le₁)
    change ‖toAmount _ (c₀' k) - toAmount _ (c₀ k)‖ ≤ δ₁
    rw [← map_sub]
    exact ((toAmount device.volume).le_opNorm _).trans
      ((mul_le_mul_of_nonneg_left (c₀_near k) (norm_nonneg _)).trans amount_le)
  · rw [add_sub_add_left_eq_sub]
    exact near_reaction colony' (near.mono le_rfl le₂) t x x_le

/-- **Near colonies with near starts have near courses**, at the same time of the clock. The cells
of the other colony may take no more of what they read than `L` times as much, for one `L` that is
given beforehand. -/
theorem IsCourse.exists_near_since (course : colony.IsCourseFrom level D u b T c₀ z₀ p z)
    (carries : ∀ k, device.Carries (level k) (D k) u) (T_nonneg : 0 ≤ T) :
    ∃ M : ℝ, ∀ L : ℝ, ∀ ε > 0, ∃ δ > 0, ∀ colony' : MovingColony device.volume κ ι J,
      colony.IsNear colony' M δ →
      (∀ s, ‖s‖ ≤ M → ∀ i k, 0 ≤ s.1 i k → colony'.takes s i k ≤ L * s.1 i k) →
      ∀ a c₀' z₀' p' z' T', |a - b| ≤ δ → 0 ≤ T' → a + T' ≤ b + T →
        (∀ k, ‖c₀' k - c₀ k‖ ≤ δ) → ‖z₀' - z₀‖ ≤ δ →
          colony'.IsCourseFrom level D u a T' c₀' z₀' p' z' → ∀ t ∈ Icc 0 T',
            (∀ k, ‖(p' t k).fst - (p (since b a t) k).fst‖ < ε) ∧
              ‖z' t - z (since b a t)‖ < ε := by
  obtain ⟨M₁, near_contents⟩ := course.exists_contents_near carries T_nonneg
  obtain ⟨R, within⟩ := course.exists_le T_nonneg
  -- how far apart two signals get
  have T_pos : 0 < T + 1 := by linarith
  have clocked (k : κ) := (carries k).isClocked le_rfl T_pos
  have R_nonneg : 0 ≤ R := (norm_nonneg _).trans (within 0 ⟨le_rfl, T_nonneg⟩)
  obtain ⟨m, m_nonneg, senses_le⟩ := (colony.isLipschitzWithin_senses R).exists_le
  obtain ⟨K', K'_nonneg, senses_near⟩ := colony.isLipschitzWithin_senses (R + 1)
  obtain ⟨L₀, L₀_nonneg, takes_le⟩ := colony.exists_takes_le R
  have signal_continuous (k : κ) : ContinuousOn (fun t => (p t k).fst) (Icc 0 T) :=
    (course.signals k).continuousOn
  have z_continuous : ContinuousOn z (Icc 0 T) :=
    continuousOn_pi.mpr fun j => (course.numbers j).continuousOn T_nonneg
  refine ⟨max M₁ (max (m + 1) (R + 1)), fun L ε ε_pos => ?_⟩
  -- the rate of each signal, once what is sensed is near
  choose K₂ K₂_nonneg rates using fun k => colony.exists_signalRate_near k
    (L := max L L₀) (L₀_nonneg.trans (le_max_right _ _))
    (s := fun t => colony.senses (contents (fun k => (p t k).fst) (z t))) (signal_continuous k)
    z_continuous (fun t t_mem => senses_le _ (within t t_mem)) (fun _ _ _ => rfl)
    (fun t t_mem i => (takes_le _ (within t t_mem) i k).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)))
  choose slack slack_pos signals_near using fun k => (clocked k).exists_near T_nonneg le_rfl
    (((carries k).later b).law_signal le_rfl (course.isCarried_made T_nonneg 0 k)
      (course.memLp_made T_nonneg le_rfl k)) (K₂_nonneg k) le_rfl ε_pos
  obtain ⟨δ₂, ⟨near_rates, δ₂_le⟩, δ₂_pos⟩ := (((eventually_all.mpr fun k =>
    rates k (slack k) (slack_pos k)).and (eventually_mul_le (a := 1) one_pos)).and
      self_mem_nhdsWithin).exists
  rw [one_mul] at δ₂_le
  replace δ₂_pos : 0 < δ₂ := δ₂_pos
  let ε₁ := min (min ε 1) (δ₂ / (2 * (K' + 1)))
  have ε₁_pos : 0 < ε₁ := lt_min (lt_min ε_pos one_pos) (by positivity)
  have ε₁_le : K' * ε₁ ≤ δ₂ / 2 := by
    have := (le_div_iff₀ (by positivity : 0 < 2 * (K' + 1))).mp
      (min_le_right (min ε 1) (δ₂ / (2 * (K' + 1))))
    change ε₁ * _ ≤ _ at this
    linarith
  obtain ⟨δ, ⟨⟨⟨near_all, le₂⟩, sensed_le⟩, slack_le⟩, δ_pos⟩ :=
    (((((near_contents ε₁ ε₁_pos).and (eventually_mul_le (a := 1) δ₂_pos)).and
      (eventually_mul_le (a := R + 1) (half_pos δ₂_pos))).and
      (eventually_all.mpr fun k => eventually_mul_le (a := 1) (slack_pos k))).and
        self_mem_nhdsWithin).exists
  simp only [one_mul] at le₂ slack_le
  replace δ_pos : 0 < δ := δ_pos
  refine ⟨δ, δ_pos, ?_⟩
  intro colony' near takes'_le a c₀' z₀' p' z' T' a_near T'_nonneg ends c₀_near z₀_near course'
  have amounts := near_all colony' (near.mono (le_max_left _ _) le_rfl) a c₀' z₀' p' z' T'
    a_near T'_nonneg ends c₀_near z₀_near course'
  have s_mem {t : ℝ} (t_mem : t ∈ Icc 0 T') : since b a t ∈ Icc 0 T :=
    since_mem T_nonneg ends t_mem
  -- what the cells sense
  have sensed : ∀ t ∈ Icc 0 T', ‖colony'.senses (contents (fun k => (p' t k).fst) (z' t)) -
      colony.senses (contents (fun k => (p (since b a t) k).fst) (z (since b a t)))‖ ≤ δ₂ := by
    intro t t_mem
    have apart := (amounts t t_mem).le
    have y_le := within _ (s_mem t_mem)
    generalize contents (fun k => (p' t k).fst) (z' t) = y' at *
    generalize contents (fun k => (p (since b a t) k).fst) (z (since b a t)) = y at *
    have y'_le : ‖y'‖ ≤ R + 1 := by
      have := norm_sub_norm_le y' y
      have : ε₁ ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
      linarith
    have first := (colony.norm_senses_sub_le near δ_pos.le
      (y'_le.trans ((le_max_right _ _).trans (le_max_right _ _)))).trans
      (mul_le_mul_of_nonneg_left y'_le δ_pos.le)
    have second := (senses_near _ _ y'_le (y_le.trans (by linarith))).trans
      (mul_le_mul_of_nonneg_left apart K'_nonneg)
    have := norm_sub_le_norm_sub_add_norm_sub (colony'.senses y') (colony.senses y')
      (colony.senses y)
    linarith
  refine fun t t_mem => ⟨fun k => ?_, (norm_snd_le _).trans_lt
    ((amounts t t_mem).trans_le ((min_le_left _ _).trans (min_le_left _ _)))⟩
  refine signals_near k a T' _ _ (a_near.trans (slack_le k)) T'_nonneg ends
    (((carries k).later a).law_signal le_rfl (course'.isCarried_made T'_nonneg 0 k)
      (course'.memLp_made T'_nonneg le_rfl k)) ?_ (fun t t_mem => ?_) t t_mem
  · rw [course.c_start, course'.c_start]
    exact (c₀_near k).trans (slack_le k)
  have now := sensed t t_mem
  have s'_le : ‖colony'.senses (contents (fun k => (p' t k).fst) (z' t))‖ ≤
      max M₁ (max (m + 1) (R + 1)) := by
    refine le_trans ?_ ((le_max_left _ _).trans (le_max_right _ _))
    linarith [norm_sub_norm_le (colony'.senses (contents (fun k => (p' t k).fst) (z' t)))
      (colony.senses (contents (fun k => (p (since b a t) k).fst) (z (since b a t)))),
      senses_le _ (within _ (s_mem t_mem))]
  simp only [made, zero_smul, zero_add, indicator_zero, add_zero]
  exact near_rates k colony' (near.mono ((le_max_left _ _).trans (le_max_right _ _)) le₂) _
    (s_mem t_mem)
    _ now (fun i => ⟨norm_nonneg _, (takes'_le _ s'_le i k (norm_nonneg _)).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))⟩) _

/-- **Near colonies with near starts have near courses**, as long after their starts. -/
theorem IsCourse.exists_near (course : colony.IsCourseFrom level D u b T c₀ z₀ p z)
    (carries : ∀ k, device.Carries (level k) (D k) u) (T_nonneg : 0 ≤ T) :
    ∃ M : ℝ, ∀ L : ℝ, ∀ ε > 0, ∃ δ > 0, ∀ colony' : MovingColony device.volume κ ι J,
      colony.IsNear colony' M δ →
      (∀ s, ‖s‖ ≤ M → ∀ i k, 0 ≤ s.1 i k → colony'.takes s i k ≤ L * s.1 i k) →
      ∀ a c₀' z₀' p' z', ∀ T' ∈ Icc 0 T, |a - b| ≤ δ → a + T' ≤ b + T →
        (∀ k, ‖c₀' k - c₀ k‖ ≤ δ) → ‖z₀' - z₀‖ ≤ δ →
          colony'.IsCourseFrom level D u a T' c₀' z₀' p' z' →
            ∀ t ∈ Icc 0 T', (∀ k, ‖(p' t k).fst - (p t k).fst‖ < ε) ∧ ‖z' t - z t‖ < ε := by
  obtain ⟨M, near_since⟩ := course.exists_near_since carries T_nonneg
  refine ⟨M, fun L ε ε_pos => ?_⟩
  obtain ⟨δ, δ_pos, near⟩ := near_since L (ε / 2) (half_pos ε_pos)
  -- the first course hardly moves in the moment between the starts
  have signals_continuous : ContinuousOn (fun t k => (p t k).fst) (Icc 0 T) :=
    continuousOn_pi.mpr fun k => (course.signals k).continuousOn
  have numbers_continuous : ContinuousOn z (Icc 0 T) :=
    continuousOn_pi.mpr fun j => (course.numbers j).continuousOn T_nonneg
  obtain ⟨δ', δ'_pos, moment⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous (signals_continuous.prodMk
      numbers_continuous)) (ε / 2) (half_pos ε_pos)
  refine ⟨min δ (δ' / 2), by positivity, ?_⟩
  intro colony' alike takes_le a c₀' z₀' p' z' T' T'_mem a_near ends c₀_near z₀_near course' t t_mem
  have le : min δ (δ' / 2) ≤ δ := min_le_left _ _
  have close := near colony' (alike.mono le_rfl le) takes_le a c₀' z₀' p' z' T' (a_near.trans le)
    T'_mem.1 ends (fun k => (c₀_near k).trans le) (z₀_near.trans le) course' t t_mem
  have moved := moment _ (since_mem T_nonneg ends t_mem) t ⟨t_mem.1, t_mem.2.trans T'_mem.2⟩ (by
    rw [Real.dist_eq]
    exact ((abs_since_sub_le t_mem.1).trans (a_near.trans (min_le_right _ _))).trans_lt
      (half_lt_self δ'_pos))
  refine ⟨fun k => ?_, ?_⟩
  · have part : dist (p (since b a t) k).fst (p t k).fst < ε / 2 :=
      ((dist_le_pi_dist _ _ k).trans (le_max_left _ _)).trans_lt moved
    have near_signal := close.1 k
    rw [← dist_eq_norm] at near_signal ⊢
    linarith [dist_triangle (p' t k).fst (p (since b a t) k).fst (p t k).fst]
  · have part : dist (z (since b a t)) (z t) < ε / 2 := (le_max_right _ _).trans_lt moved
    have near_numbers := close.2
    rw [← dist_eq_norm] at near_numbers ⊢
    linarith [dist_triangle (z' t) (z (since b a t)) (z t)]

end MicroSimulator.MovingColony
