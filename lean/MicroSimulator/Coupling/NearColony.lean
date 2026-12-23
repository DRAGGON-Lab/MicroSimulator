module

public import MicroSimulator.Coupling.StillColony /- StillColony, reaction -/

/-!
# Colonies that are near react at near rates

Two colonies are near if their cells weigh the space around them alike and answer what they sense
alike. `StillColony.exists_reaction_near` says that such colonies then change the same contents at
nearly the same rate, for all contents below a bound at once.

A cell that moves a little is the case in mind. It reads the signals with other weights, and all
that it does follows what it reads. The term to take care of is uptake, which a cell shares out in
proportion to what is there. `norm_share_sub_le` bounds the difference of two such shares by how far
the uptake of one of them can go, however little there is of the signal.
-/

@[expose] public section

open MeasureTheory

namespace MicroSimulator

/-- **Products of near factors are near.** -/
theorem norm_smul_sub_smul_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {a a' : ℝ}
    {f f' : E} {A F α φ : ℝ} (a_le : |a| ≤ A) (f_le : ‖f‖ ≤ F) (a_near : |a' - a| ≤ α)
    (f_near : ‖f' - f‖ ≤ φ) : ‖a' • f' - a • f‖ ≤ α * (F + φ) + A * φ := by
  have split : a' • f' - a • f = (a' - a) • f' + a • (f' - f) := by module
  have f'_le : ‖f'‖ ≤ F + φ := by linarith [norm_sub_norm_le f' f]
  rw [split]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul]
  exact add_le_add
    (mul_le_mul a_near f'_le (norm_nonneg _) ((abs_nonneg _).trans a_near))
    (mul_le_mul a_le f_near (norm_nonneg _) ((abs_nonneg _).trans a_le))

/-- **Near functions of near arguments are near.** -/
theorem norm_answer_sub_le {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    {f f' : E → F} {s s' : E} {k M δ d : ℝ} (k_nonneg : 0 ≤ k) (s_le : ‖s‖ ≤ M) (s'_le : ‖s'‖ ≤ M)
    (s_near : ‖s' - s‖ ≤ d) (f_near : ∀ s, ‖s‖ ≤ M → ‖f' s - f s‖ ≤ δ)
    (f_lipschitz : ∀ s t, ‖s‖ ≤ M → ‖t‖ ≤ M → ‖f s - f t‖ ≤ k * ‖s - t‖) :
    ‖f' s' - f s‖ ≤ δ + k * d := by
  have split := norm_sub_le_norm_sub_add_norm_sub (f' s') (f s') (f s)
  have second := (f_lipschitz s' s s'_le s_le).trans (mul_le_mul_of_nonneg_left s_near k_nonneg)
  linarith [f_near s' s'_le]

/-! ### Near weights -/

namespace Weight

variable {μ : Measure ℝ³} {weight weight' : Weight μ} {δ : ℝ}

/-- Near weights weigh a field alike. -/
theorem norm_weigh_sub_le (near : ∀ x, |weight'.w x - weight.w x| ≤ δ)
    (p : ENNReal) [Fact (1 ≤ p)] (f : Lp ℝ p μ) :
    ‖weight'.weigh p f - weight.weigh p f‖ ≤ δ * ‖f‖ := by
  refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
  filter_upwards [Lp.coeFn_sub (weight'.weigh p f) (weight.weigh p f), weight'.coeFn_weigh p f,
    weight.coeFn_weigh p f] with x first second third
  rw [first, Pi.sub_apply, second, third, ← sub_mul, norm_mul]
  exact mul_le_mul_of_nonneg_right (near x) (norm_nonneg _)

/-- **The norm of the field that is one**, `|Ω|` to the power `1 / p`. -/
noncomputable def _root_.MicroSimulator.normOne (p : ENNReal) (μ : Measure ℝ³) : ℝ :=
  (measureUnivNNReal μ : ℝ) ^ p.toReal⁻¹

/-- Near weights are near as fields. -/
theorem norm_field_sub_le [IsFiniteMeasure μ] (δ_nonneg : 0 ≤ δ)
    (near : ∀ x, |weight'.w x - weight.w x| ≤ δ) (p : ENNReal) :
    ‖weight'.field (μ := μ) p - weight.field p‖ ≤ δ * normOne p μ := by
  rw [mul_comm]
  refine Lp.norm_le_of_ae_bound δ_nonneg ?_
  filter_upwards [Lp.coeFn_sub (weight'.field (μ := μ) p) (weight.field p),
    weight'.coeFn_field (p := p), weight.coeFn_field (p := p)] with x first second third
  rw [first, Pi.sub_apply, second, third]
  exact near x

end Weight

/-! ### Near colonies -/

namespace StillColony

variable {μ : Measure ℝ³} {κ ι J : Type*} [Fintype κ] [Fintype ι] [Fintype J]
  (colony : StillColony μ κ ι J)

/-- **Colonies that are near**: their weights differ by at most `δ`, and so do their answers to what
their cells can sense below the bound `M`. -/
structure IsNear (colony' : StillColony μ κ ι J) (M δ : ℝ) : Prop where
  /-- the cells read alike -/
  near_le : ∀ i x, |(colony'.near i).w x - (colony.near i).w x| ≤ δ
  /-- the biomass is spread alike -/
  around_le : ∀ i x, |(colony'.around i).w x - (colony.around i).w x| ≤ δ
  /-- the numbers change alike -/
  change_le : ∀ s, ‖s‖ ≤ M → ‖colony'.change s - colony.change s‖ ≤ δ
  /-- the cells give alike -/
  gives_le : ∀ s, ‖s‖ ≤ M → ‖colony'.gives s - colony.gives s‖ ≤ δ
  /-- they break down alike -/
  breaks_le : ∀ s, ‖s‖ ≤ M → ‖colony'.breaks s - colony.breaks s‖ ≤ δ

/-- Colonies that are near by some measure are near by a looser one. -/
theorem IsNear.mono {colony : StillColony μ κ ι J} {colony' : StillColony μ κ ι J} {M M' δ δ' : ℝ}
    (near : colony.IsNear colony' M δ) (less : M' ≤ M) (le : δ ≤ δ') :
    colony.IsNear colony' M' δ' where
  near_le i x := (near.near_le i x).trans le
  around_le i x := (near.around_le i x).trans le
  change_le s s_le := (near.change_le s (s_le.trans less)).trans le
  gives_le s s_le := (near.gives_le s (s_le.trans less)).trans le
  breaks_le s s_le := (near.breaks_le s (s_le.trans less)).trans le

/-- The cells of near colonies sense the same contents alike. -/
theorem norm_senses_sub_le {colony' : StillColony μ κ ι J} {M δ : ℝ}
    (near : colony.IsNear colony' M δ) (δ_nonneg : 0 ≤ δ) (y : Contents μ κ J) :
    ‖colony'.senses y - colony.senses y‖ ≤ δ * ‖y‖ := by
  have nonneg : 0 ≤ δ * ‖y‖ := by positivity
  refine max_le ((pi_norm_le_iff_of_nonneg nonneg).mpr fun i =>
    (pi_norm_le_iff_of_nonneg nonneg).mpr fun k => ?_) ?_
  · refine (abs_norm_sub_norm_le _ _).trans
      ((Weight.norm_weigh_sub_le (near.near_le i) 1 _).trans ?_)
    exact mul_le_mul_of_nonneg_left (norm_signal_le y k) δ_nonneg
  · simpa [senses] using nonneg

variable [IsFiniteMeasure μ]

/-- **Near colonies react at near rates**, to all contents below a bound. -/
theorem exists_reaction_near (R : ℝ) : ∃ M : ℝ, ∀ ε > 0, ∃ δ > 0,
    ∀ colony' : StillColony μ κ ι J, colony.IsNear colony' M δ →
      ∀ y : Contents μ κ J, ‖y‖ ≤ R → ‖colony'.reaction y - colony.reaction y‖ ≤ ε := by
  rcases lt_or_ge R 0 with none | R_nonneg
  · exact ⟨0, fun ε _ => ⟨1, one_pos, fun _ _ y y_le =>
      absurd ((norm_nonneg y).trans y_le) (not_le.mpr none)⟩⟩
  obtain ⟨m, m_nonneg, senses_le⟩ := (colony.isLipschitzWithin_senses R).exists_le
  let M := m + R
  obtain ⟨K₁, K₁_nonneg, change_near⟩ :=
    IsLipschitzWithin.of_locallyLipschitz (R := M) colony.change_lipschitz
  have gives_lipschitz := IsLipschitzWithin.of_locallyLipschitz (R := M) colony.gives_lipschitz
  have breaks_lipschitz := IsLipschitzWithin.of_locallyLipschitz (R := M) colony.breaks_lipschitz
  obtain ⟨G, G_nonneg, gives_le⟩ := gives_lipschitz.exists_le
  obtain ⟨B, B_nonneg, breaks_le⟩ := breaks_lipschitz.exists_le
  obtain ⟨K₂, K₂_nonneg, gives_near⟩ := gives_lipschitz
  obtain ⟨K₃, K₃_nonneg, breaks_near⟩ := breaks_lipschitz
  obtain ⟨L, L_nonneg, takes_le⟩ := colony.exists_takes_le R
  -- what multiplies `δ` in the bound of each term
  let K := 1 + (K₁ + K₂ + K₃) * R
  let m₀ := normOne 1 μ
  have m₀_nonneg : 0 ≤ m₀ := Real.rpow_nonneg (NNReal.coe_nonneg _) _
  let each (i : ι) : ℝ := (K * (‖(colony.near i).field (μ := μ) 1‖ + m₀) + G * m₀) +
    (2 * L * R + K) + (K * ((colony.around i).most * R + R) + B * R)
  have K_nonneg : 0 ≤ K := by positivity
  have each_nonneg (i : ι) : 0 ≤ each i := by
    have := (colony.around i).most_nonneg
    positivity
  let C := ∑ i, each i + K
  have C_nonneg : 0 ≤ C := add_nonneg (Finset.sum_nonneg fun i _ => each_nonneg i) K_nonneg
  refine ⟨M, fun ε ε_pos => ⟨min 1 (ε / (C + 1)), lt_min one_pos (by positivity), ?_⟩⟩
  intro colony' near y y_le
  set δ := min 1 (ε / (C + 1))
  have δ_nonneg : 0 ≤ δ := le_min zero_le_one (by positivity)
  have δ_le : δ ≤ 1 := min_le_left _ _
  have small : C * δ ≤ ε := by
    have := (le_div_iff₀ (by positivity : 0 < C + 1)).mp (min_le_right 1 (ε / (C + 1)))
    change δ * (C + 1) ≤ ε at this
    linarith
  -- what the cells sense
  set s := colony.senses y
  set s' := colony'.senses y
  have s_near : ‖s' - s‖ ≤ δ * R := (colony.norm_senses_sub_le near δ_nonneg y).trans
    (mul_le_mul_of_nonneg_left y_le δ_nonneg)
  have s_le : ‖s‖ ≤ M := (senses_le y y_le).trans (le_add_of_nonneg_right R_nonneg)
  have s'_le : ‖s'‖ ≤ M := by
    have := norm_sub_norm_le s' s
    have := senses_le y y_le
    have := mul_le_of_le_one_left R_nonneg δ_le
    simp only [M]
    linarith
  have fold {k : ℝ} (k_le : k ≤ K₁ + K₂ + K₃) : δ + k * (δ * R) ≤ K * δ := by
    have := mul_le_mul_of_nonneg_right k_le (mul_nonneg δ_nonneg R_nonneg)
    simp only [K]
    linarith
  have change := (norm_answer_sub_le K₁_nonneg s_le s'_le s_near near.change_le
    change_near).trans (fold (by linarith))
  have gives := (norm_answer_sub_le K₂_nonneg s_le s'_le s_near near.gives_le
    gives_near).trans (fold (by linarith))
  have breaks := (norm_answer_sub_le K₃_nonneg s_le s'_le s_near near.breaks_le
    breaks_near).trans (fold (by linarith))
  have entry {f : ι → κ → ℝ} {c : ℝ} (f_le : ‖f‖ ≤ c) (i : ι) (k : κ) : |f i k| ≤ c :=
    ((norm_le_pi_norm (f i) k).trans (norm_le_pi_norm f i)).trans f_le
  have releases_near (i : ι) (k : κ) :
      |colony'.releases s' i k - colony.releases s i k| ≤ K * δ :=
    (abs_max_sub_max_le_abs _ _ _).trans (entry gives i k)
  have takes_near (i : ι) (k : κ) : |colony.takes s i k - colony'.takes s' i k| ≤ K * δ := by
    refine (abs_max_sub_max_le_abs _ _ _).trans ?_
    rw [neg_sub_neg]
    exact entry gives i k
  have releases_le (i : ι) (k : κ) : |colony.releases s i k| ≤ G := by
    have := entry (gives_le s s_le) i k
    unfold releases
    rw [abs_of_nonneg (le_max_right _ _)]
    exact max_le ((le_abs_self _).trans this) G_nonneg
  -- one signal
  have signal (k : κ) : ‖colony'.signalRate 1 s' k (y.1 k) - colony.signalRate 1 s k (y.1 k)‖ ≤
      (∑ i, each i) * δ := by
    have f_le : ‖y.1 k‖ ≤ R := (norm_signal_le y k).trans y_le
    unfold signalRate
    rw [← Finset.sum_sub_distrib, Finset.sum_mul]
    refine norm_sum_le_of_le _ fun i _ => ?_
    have weigh_near {weight weight' : Weight μ}
        (le : ∀ x, |weight'.w x - weight.w x| ≤ δ) :
        ‖weight'.weigh 1 (y.1 k) - weight.weigh 1 (y.1 k)‖ ≤ δ * R :=
      (Weight.norm_weigh_sub_le le 1 _).trans (mul_le_mul_of_nonneg_left f_le δ_nonneg)
    have released := norm_smul_sub_smul_le (releases_le i k) le_rfl (releases_near i k)
      (Weight.norm_field_sub_le δ_nonneg (near.near_le i) 1)
    have taken : ‖(colony'.takes s' i k / s'.1 i k) • (colony'.near i).weigh 1 (y.1 k) -
        (colony.takes s i k / s.1 i k) • (colony.near i).weigh 1 (y.1 k)‖ ≤
        2 * L * (δ * R) + K * δ := by
      rw [norm_sub_rev]
      refine (norm_share_sub_le L_nonneg (le_max_right _ _) (takes_le y y_le i k)).trans ?_
      refine add_le_add (mul_le_mul_of_nonneg_left ?_ (by positivity)) (takes_near i k)
      rw [norm_sub_rev]
      exact weigh_near (near.near_le i)
    have broken := norm_smul_sub_smul_le (entry (breaks_le s s_le) i k)
      (((colony.around i).norm_weigh_le 1 (y.1 k)).trans
        (mul_le_mul_of_nonneg_left f_le (colony.around i).most_nonneg)) (entry breaks i k)
      (weigh_near (near.around_le i))
    have split (a b c a' b' c' : AmountField μ) :
        a' - b' - c' - (a - b - c) = (a' - a) - (b' - b) - (c' - c) := by abel
    rw [split]
    refine (norm_sub_le _ _).trans ((add_le_add_left (norm_sub_le _ _) _).trans ?_)
    have square : K * δ * (δ * m₀) ≤ K * δ * m₀ := by
      refine mul_le_mul_of_nonneg_left (mul_le_of_le_one_left m₀_nonneg δ_le) (by positivity)
    have square' : K * δ * (δ * R) ≤ K * δ * R := by
      refine mul_le_mul_of_nonneg_left (mul_le_of_le_one_left R_nonneg δ_le) (by positivity)
    simp only [each]
    linarith
  refine le_trans (max_le ((pi_norm_le_iff_of_nonneg (by positivity)).mpr fun k => ?_) ?_) small
  · exact (signal k).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right K_nonneg) δ_nonneg)
  · exact change.trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left (Finset.sum_nonneg fun i _ => each_nonneg i)) δ_nonneg)

end StillColony

end MicroSimulator
