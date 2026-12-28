module

public import MicroSimulator.Coupling.Colony.StirredFlow /- Stirring -/
public import MicroSimulator.Coupling.Corners.SignalError /- IsDrivenSignal -/
public import MicroSimulator.Coupling.Exchange.MadeBy /- madeBy, integral_abs_made_sub_le -/

/-!
# Signals beside a colony that stirs its flow

The cells of a colony make signals, take them up, and break them down, and the flow that they stir
carries them. What a cell hears of a signal is the amount of it around the cell, by the weight of
the cell. `Hearing` is a colony with its signals. All that the cells do to a signal follows their
state and what they hear.

What is made of a signal in all follows the state, what is heard, and the amount of the signal,
`Hearing.exists_made_sub_le`. So does what is heard, `Hearing.abs_heard_sub_le`. Both are bounded
by the amount of a difference and not by its mean square, as uptake asks. In time, what is made of a
signal has no jump, `Hearing.exists_drive_steady`.
-/

@[expose] public section

open MeasureTheory Set

namespace MicroSimulator

variable {J E C κ σ : Type*} [Fintype J] [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype C]
  [Fintype κ] [DecidableEq σ] {device : Device σ} {kernel : J → Kernel device} {T : ℝ}

/-- **Signals beside cells that stir the flow.** The cells `C` hear the signals `κ`, each by its
weight `near`. By the state and what they hear they release, take up, and break down each signal,
and the diffusivity follows the state. Within the distance `r` of the course all of these do so at
most at the rate `L`. A reservoir is fed each signal at a concentration of its own. -/
structure Hearing (cells : Stirring J E (C → κ → ℝ) device kernel T) where
  /-- the signals, with their slopes -/
  p : κ → ℝ → device.SoluteField
  /-- what drives each -/
  drive : κ → ℝ → device.SoluteField
  /-- their levels in the ports -/
  level : κ → ℝ → σ → ℝ
  /-- how fast each diffuses, at a place among the cells -/
  spreads : κ → E → ℝ³ → ℝ
  /-- the weight of a cell at a place -/
  near : C → E → ℝ³ → ℝ
  /-- what is released of a signal at a place -/
  releases : κ → E → (C → κ → ℝ) → ℝ³ → ℝ
  /-- what a cell takes up of a signal -/
  takes : κ → E → (C → κ → ℝ) → C → ℝ
  /-- the concentration of a signal in the feed of each reservoir -/
  feed : κ → ℕ → ℝ
  /-- how fast a signal is broken down at a place -/
  loses : κ → E → (C → κ → ℝ) → ℝ³ → ℝ
  /-- how fast all of this follows the state and what is heard, and how large it is -/
  rate : ℝ
  /-- the greatest concentration -/
  most : ℝ
  /-- a rate is not negative -/
  rate_nonneg : 0 ≤ rate
  /-- nor is a concentration -/
  most_nonneg : 0 ≤ most
  /-- the flow carries each signal -/
  driven : ∀ k, device.IsDrivenSignal T most (level k) cells.u (fun t => spreads k (cells.z t))
    (p k) (drive k)
  /-- no signal is negative -/
  p_nonneg : ∀ k, ∀ t ∈ Icc 0 T, ∀ᵐ x ∂device.volume, 0 ≤ (p k t).fst x
  /-- a cell hears the amount of a signal around it -/
  heard_eq : ∀ t ∈ Icc 0 T, ∀ c k,
    cells.heard t c k = ∫ x in device.Ω, near c (cells.z t) x * (p k t).fst x
  /-- a signal is made, taken up in proportion to what is there, and broken down -/
  made : ∀ k, ∀ t ∈ Icc 0 T, (drive k t).fst =ᵐ[volume.restrict device.Ω]
    madeBy (releases k (cells.z t) (cells.heard t))
      (fun c => takes k (cells.z t) (cells.heard t) c / cells.heard t c k)
      (fun c => near c (cells.z t)) (p k t).fst (loses k (cells.z t) (cells.heard t)) (p k t).fst
  /-- a reservoir is fed and runs over -/
  fed : ∀ k, ∀ t ∈ Icc 0 T, ∀ j ∈ device.reservoirs.held,
    (drive k t).fst (device.reservoirs.mouth j) = device.reservoirs.renewal j * feed k j -
      Device.overflowFrom (cells.u t).fst j * (p k t).fst (device.reservoirs.mouth j)
  /-- none runs dry -/
  overflow_nonneg : ∀ t ∈ Icc 0 T, ∀ j ∈ device.reservoirs.held,
    0 ≤ Device.overflowFrom (cells.u t).fst j
  /-- a weight can be measured -/
  near_measurable : ∀ c, ∀ t ∈ Icc 0 T,
    AEStronglyMeasurable (near c (cells.z t)) (volume.restrict device.Ω)
  /-- weights are not negative and have a bound -/
  near_mem : ∀ t ∈ Icc 0 T, ∀ y, ‖y - cells.z t‖ ≤ cells.r → ∀ c, ∀ x ∈ device.Ω,
    near c y x ∈ Icc 0 rate
  /-- they follow the state -/
  near_follows : ∀ t ∈ Icc 0 T, ∀ y, ‖y - cells.z t‖ ≤ cells.r → ∀ c, ∀ x ∈ device.Ω,
    |near c y x - near c (cells.z t) x| ≤ rate * ‖y - cells.z t‖
  /-- the release follows the state and what is heard -/
  releases_follow : ∀ k, ∀ t ∈ Icc 0 T, ∀ y, ‖y - cells.z t‖ ≤ cells.r → ∀ h, 0 ≤ h →
    ‖h - cells.heard t‖ ≤ cells.r → ∀ x ∈ device.Ω,
      |releases k y h x - releases k (cells.z t) (cells.heard t) x| ≤
        rate * (‖y - cells.z t‖ + ‖h - cells.heard t‖)
  /-- nothing is given by an uptake, and none is taken of what is not there -/
  takes_mem : ∀ k, ∀ t ∈ Icc 0 T, ∀ y, ‖y - cells.z t‖ ≤ cells.r → ∀ h, 0 ≤ h →
    ‖h - cells.heard t‖ ≤ cells.r → ∀ c, takes k y h c ∈ Icc 0 (rate * h c k)
  /-- an uptake follows the state and what is heard -/
  takes_follow : ∀ k, ∀ t ∈ Icc 0 T, ∀ y, ‖y - cells.z t‖ ≤ cells.r → ∀ h, 0 ≤ h →
    ‖h - cells.heard t‖ ≤ cells.r → ∀ c,
      |takes k y h c - takes k (cells.z t) (cells.heard t) c| ≤
        rate * (‖y - cells.z t‖ + ‖h - cells.heard t‖)
  /-- a breakdown makes nothing and has a bound -/
  loses_mem : ∀ k, ∀ t ∈ Icc 0 T, ∀ y, ‖y - cells.z t‖ ≤ cells.r → ∀ h, 0 ≤ h →
    ‖h - cells.heard t‖ ≤ cells.r → ∀ x ∈ device.Ω, loses k y h x ∈ Icc 0 rate
  /-- it follows the state and what is heard -/
  loses_follow : ∀ k, ∀ t ∈ Icc 0 T, ∀ y, ‖y - cells.z t‖ ≤ cells.r → ∀ h, 0 ≤ h →
    ‖h - cells.heard t‖ ≤ cells.r → ∀ x ∈ device.Ω,
      |loses k y h x - loses k (cells.z t) (cells.heard t) x| ≤
        rate * (‖y - cells.z t‖ + ‖h - cells.heard t‖)
  /-- the diffusivity follows the state -/
  spreads_follow : ∀ k, ∀ t ∈ Icc 0 T, ∀ y, ‖y - cells.z t‖ ≤ cells.r → ∀ x ∈ closure device.Ω,
    |spreads k y x - spreads k (cells.z t) x| ≤ rate * ‖y - cells.z t‖

namespace Hearing

variable {cells : Stirring J E (C → κ → ℝ) device kernel T} (hearing : Hearing cells)
  {G : Set ℝ³} {t d : ℝ} {k : κ}

/-- The state is within every distance of itself. -/
private theorem self_near (t : ℝ) : ‖cells.z t - cells.z t‖ ≤ cells.r := by
  rw [sub_self, norm_zero]
  exact cells.r_pos.le

/-- The signals at a time are bounded in the fluid. -/
theorem p_mem (t_mem : t ∈ Icc 0 T) (k : κ) :
    ∀ᵐ x ∂volume.restrict device.Ω, (hearing.p k t).fst x ∈ Icc 0 hearing.most := by
  filter_upwards [ae_mono device.restrict_le_volume (hearing.p_nonneg k t t_mem),
    ae_mono device.restrict_le_volume ((hearing.driven k).le t t_mem)] with x nonneg le
  exact ⟨nonneg, (le_abs_self _).trans le⟩

/-- So they are in the reservoirs. -/
theorem p_mouth_mem (t_mem : t ∈ Icc 0 T) (k : κ) {j : ℕ} (j_mem : j ∈ device.reservoirs.held) :
    (hearing.p k t).fst (device.reservoirs.mouth j) ∈ Icc 0 hearing.most := by
  refine device.reservoirs.of_ae_measure (P := fun x => (hearing.p k t).fst x ∈ Icc 0 _) ?_ j_mem
  filter_upwards [ae_mono (Measure.le_add_left le_rfl) (hearing.p_nonneg k t t_mem),
    ae_mono (Measure.le_add_left le_rfl) ((hearing.driven k).le t t_mem)] with x nonneg le
  exact ⟨nonneg, (le_abs_self _).trans le⟩

/-- They have a finite amount. -/
theorem integrable_p (bounded : Bornology.IsBounded device.Ω) (t : ℝ) (k : κ) :
    IntegrableOn (hearing.p k t).fst device.Ω := by
  have := device.isFiniteMeasure_volume bounded
  have whole : Integrable (hearing.p k t).fst device.volume :=
    memLp_one_iff_integrable.mp (memLp_one _)
  exact whole.mono_measure device.restrict_le_volume

/-- So has what a cell hears of them. -/
theorem integrable_near_mul (bounded : Bornology.IsBounded device.Ω) (t_mem : t ∈ Icc 0 T)
    (c : C) (k : κ) :
    IntegrableOn (fun x => hearing.near c (cells.z t) x * (hearing.p k t).fst x) device.Ω := by
  refine (hearing.integrable_p bounded t k).bdd_mul (c := hearing.rate)
    (hearing.near_measurable c t t_mem) ?_
  filter_upwards [ae_restrict_mem device.open_Ω.measurableSet] with x x_mem
  have := hearing.near_mem t t_mem _ (self_near t) c x x_mem
  rw [Real.norm_of_nonneg this.1]
  exact this.2

include hearing in
/-- Nothing negative is heard. -/
theorem heard_nonneg (t_mem : t ∈ Icc 0 T) :
    0 ≤ cells.heard t := fun c k => by
  rw [Pi.zero_apply, Pi.zero_apply]
  rw [hearing.heard_eq t t_mem]
  refine integral_nonneg_of_ae ?_
  filter_upwards [hearing.p_mem t_mem k, ae_restrict_mem device.open_Ω.measurableSet]
    with x p_mem x_mem
  exact mul_nonneg (hearing.near_mem t t_mem _ (self_near t) c x x_mem).1 p_mem.1

/-- **What cells hear follows their state and the amount of a signal**, where they hear by weights
that are theirs up to `d`, and all but a small part of the device. -/
theorem abs_heard_sub_le (bounded : Bornology.IsBounded device.Ω) (t_mem : t ∈ Icc 0 T)
    (measurable : MeasurableSet G) (inside : G ⊆ device.Ω) (d_nonneg : 0 ≤ d) (d_le : d ≤ 1)
    {y : E} (y_near : ‖y - cells.z t‖ ≤ cells.r) {w c : ℝ³ → ℝ} {i : C}
    (weighs : ∀ x ∈ G, |w x - hearing.near i y x| ≤ d) (c_int : IntegrableOn c G)
    (w_int : IntegrableOn (fun x => w x * c x) G) :
    |(∫ x in G, w x * c x) - cells.heard t i k| ≤
      (hearing.rate + 1) * (∫ x in G, |c x - (hearing.p k t).fst x|) +
        (hearing.rate * ‖y - cells.z t‖ + d) * hearing.most * volume.real device.Ω +
          hearing.rate * hearing.most * volume.real (device.Ω \ G) := by
  have L_nonneg := hearing.rate_nonneg
  have M_nonneg := hearing.most_nonneg
  have finite : volume device.Ω ≠ ⊤ := bounded.measure_lt_top.ne
  have self : ‖cells.z t - cells.z t‖ ≤ cells.r := by simpa using cells.r_pos.le
  have product := hearing.integrable_near_mul bounded t_mem i k
  have p_int := (hearing.integrable_p bounded t k).mono_set inside
  have restrict : volume.restrict G ≤ volume.restrict device.Ω :=
    Measure.restrict_mono inside le_rfl
  have on : ∀ᵐ x ∂volume.restrict device.Ω, x ∈ device.Ω ∧
      (hearing.p k t).fst x ∈ Icc 0 hearing.most := by
    filter_upwards [ae_restrict_mem device.open_Ω.measurableSet, hearing.p_mem t_mem k]
      with x x_mem p_mem using ⟨x_mem, p_mem⟩
  have parts : ∫ x in device.Ω, hearing.near i (cells.z t) x * (hearing.p k t).fst x =
      (∫ x in G, hearing.near i (cells.z t) x * (hearing.p k t).fst x) +
        ∫ x in device.Ω \ G, hearing.near i (cells.z t) x * (hearing.p k t).fst x := by
    rw [← setIntegral_union disjoint_sdiff_right (device.open_Ω.measurableSet.diff measurable)
      (product.mono_set inside) (product.mono_set sdiff_subset), union_sdiff_cancel inside]
  have rest : |∫ x in device.Ω \ G, hearing.near i (cells.z t) x * (hearing.p k t).fst x| ≤
      hearing.rate * hearing.most * volume.real (device.Ω \ G) := by
    rw [← Real.norm_eq_abs]
    refine norm_setIntegral_le_of_norm_le_const_ae (measure_lt_top_of_subset sdiff_subset finite)
      ?_
    filter_upwards [ae_mono (Measure.restrict_mono (sdiff_subset : device.Ω \ G ⊆ _) le_rfl) on]
      with x ⟨x_mem, p_mem⟩
    have near := hearing.near_mem t t_mem _ self i x x_mem
    rw [Real.norm_of_nonneg (mul_nonneg near.1 p_mem.1)]
    exact mul_le_mul near.2 p_mem.2 p_mem.1 L_nonneg
  have difference : IntegrableOn (fun x => |c x - (hearing.p k t).fst x|) G :=
    (c_int.sub p_int).abs
  have here : |(∫ x in G, w x * c x) -
      ∫ x in G, hearing.near i (cells.z t) x * (hearing.p k t).fst x| ≤
        (hearing.rate + 1) * (∫ x in G, |c x - (hearing.p k t).fst x|) +
          (hearing.rate * ‖y - cells.z t‖ + d) * hearing.most * volume.real G := by
    rw [← integral_sub w_int (product.mono_set inside)]
    refine (abs_integral_le_integral_abs).trans ?_
    have constant : IntegrableOn (fun _ : ℝ³ =>
        (hearing.rate * ‖y - cells.z t‖ + d) * hearing.most) G :=
      integrableOn_const (measure_lt_top_of_subset inside finite).ne
    refine (integral_mono_of_nonneg (.of_forall fun _ => abs_nonneg _)
      ((difference.const_mul (hearing.rate + 1)).add constant) ?_).trans_eq ?_
    · filter_upwards [ae_mono restrict on, ae_restrict_mem measurable] with x ⟨x_mem, p_mem⟩ x_in
      have first := weighs x x_in
      have second := hearing.near_follows t t_mem y y_near i x x_mem
      have size := hearing.near_mem t t_mem y y_near i x x_mem
      have w_le : |w x| ≤ hearing.rate + 1 := by
        rw [abs_le] at first ⊢
        exact ⟨by linarith [first.1, size.1], by linarith [first.2, size.2]⟩
      have split : w x * c x - hearing.near i (cells.z t) x * (hearing.p k t).fst x =
          w x * (c x - (hearing.p k t).fst x) +
            (w x - hearing.near i (cells.z t) x) * (hearing.p k t).fst x := by ring
      simp only [Pi.add_apply]
      rw [split]
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul]
        exact mul_le_mul_of_nonneg_right w_le (abs_nonneg _)
      · rw [abs_mul, abs_of_nonneg p_mem.1]
        refine mul_le_mul ((abs_sub_le _ (hearing.near i y x) _).trans ?_) p_mem.2 p_mem.1
          (by positivity)
        linarith
    · simp only [Pi.add_apply]
      rw [integral_add (difference.const_mul _) constant, integral_const_mul, setIntegral_const,
        smul_eq_mul, mul_comm (volume.real G)]
  have smaller : volume.real G ≤ volume.real device.Ω := measureReal_mono inside finite
  have grown := mul_le_mul_of_nonneg_left smaller
    (by positivity : 0 ≤ (hearing.rate * ‖y - cells.z t‖ + d) * hearing.most)
  rw [hearing.heard_eq t t_mem, parts, ← sub_sub]
  refine (abs_sub _ _).trans ((add_le_add here rest).trans ?_)
  linarith

/-- **What is made of a signal follows** the state, what is heard, and the amount of the signal,
where the cells release, weigh, and break down as they do up to `d`, which has a bound. -/
theorem exists_made_sub_le (bounded : Bornology.IsBounded device.Ω) {D₀ : ℝ} (D₀_nonneg : 0 ≤ D₀) :
    ∃ K ≥ 0, ∀ {k : κ} {t : ℝ}, t ∈ Icc 0 T →
      ∀ {G : Set ℝ³}, MeasurableSet G → G ⊆ device.Ω → ∀ {d : ℝ}, 0 ≤ d → d ≤ D₀ →
        ∀ {y : E} {h : C → κ → ℝ}, ‖y - cells.z t‖ ≤ cells.r → 0 ≤ h →
          ‖h - cells.heard t‖ ≤ cells.r → ∀ {m ℓ c φ : ℝ³ → ℝ} {w : C → ℝ³ → ℝ},
            IntegrableOn c G → IntegrableOn φ G →
            (∀ x ∈ G, |m x - hearing.releases k y h x| ≤ d ∧
              |ℓ x - hearing.loses k y h x| ≤ d ∧ 0 ≤ ℓ x ∧
                ∀ i, |w i x - hearing.near i y x| ≤ d ∧ 0 ≤ w i x) →
            ∫ x in G, |madeBy m (fun i => hearing.takes k y h i / h i k) w c ℓ φ x -
              (hearing.drive k t).fst x| ≤ K * (‖y - cells.z t‖ + ‖h - cells.heard t‖ + d +
                (∫ x in G, |c x - (hearing.p k t).fst x|) +
                  ∫ x in G, |φ x - (hearing.p k t).fst x|) := by
  have L_nonneg := hearing.rate_nonneg
  have M_nonneg := hearing.most_nonneg
  have finite : volume device.Ω ≠ ⊤ := bounded.measure_lt_top.ne
  set L := hearing.rate + 1 + D₀
  set M := hearing.most
  set V := volume.real device.Ω
  have L_ge : 1 ≤ L := by simp only [L]; linarith
  let n : ℝ := Fintype.card C
  refine ⟨n * (L ^ 2 + L * L * M * V + 2 * L) + L + L * (1 + M) * V, by positivity,
    fun {k t} t_mem {G} measurable inside {d} d_nonneg d_le {y h} y_near h_nonneg h_near
      {m ℓ c φ w} c_int φ_int close => ?_⟩
  have self : ‖cells.z t - cells.z t‖ ≤ cells.r := by simpa using cells.r_pos.le
  have self' : ‖cells.heard t - cells.heard t‖ ≤ cells.r := by simpa using cells.r_pos.le
  have heard_nonneg := hearing.heard_nonneg t_mem
  have restrict : volume.restrict G ≤ volume.restrict device.Ω :=
    Measure.restrict_mono inside le_rfl
  have : IsFiniteMeasure (volume.restrict G) :=
    ⟨by simpa using measure_lt_top_of_subset inside finite⟩
  have p_int := (hearing.integrable_p bounded t k).mono_set inside
  set a := ‖y - cells.z t‖
  set b := ‖h - cells.heard t‖
  have a_nonneg : 0 ≤ a := norm_nonneg _
  have b_nonneg : 0 ≤ b := norm_nonneg _
  let δ : ℝ := L * (a + b + d)
  have δ_nonneg : 0 ≤ δ := by positivity
  have rate_le : hearing.rate ≤ L := by simp only [L]; linarith
  have δ_ge : hearing.rate * (a + b) + d ≤ δ := by
    simp only [δ, L]
    linarith [mul_nonneg (add_nonneg L_nonneg D₀_nonneg) d_nonneg,
      mul_nonneg D₀_nonneg (add_nonneg a_nonneg b_nonneg)]
  have reads (i : C) : |h i k - cells.heard t i k| ≤ b :=
    (norm_le_pi_norm ((h - cells.heard t) i) k).trans (norm_le_pi_norm (h - cells.heard t) i)
  have same : ∫ x in G, |madeBy m (fun i => hearing.takes k y h i / h i k) w c ℓ φ x -
      (hearing.drive k t).fst x| =
      ∫ x in G, |madeBy m (fun i => hearing.takes k y h i / h i k) w c ℓ φ x -
        madeBy (hearing.releases k (cells.z t) (cells.heard t))
          (fun i => hearing.takes k (cells.z t) (cells.heard t) i / cells.heard t i k)
          (fun i => hearing.near i (cells.z t)) (hearing.p k t).fst
          (hearing.loses k (cells.z t) (cells.heard t)) (hearing.p k t).fst x| := by
    refine integral_congr_ae ?_
    filter_upwards [ae_mono restrict (hearing.made k t t_mem)] with x same
    rw [same]
  rw [same]
  refine (integral_abs_made_sub_le (L := L) (δ := δ) (M := M) (ρ := 2 * L * (a + b))
    (by positivity) δ_nonneg (fun i => ?_) ?_ (c_int.sub p_int).abs (φ_int.sub p_int).abs
    (fun i => (hearing.integrable_near_mul bounded t_mem i k).mono_set inside)
    fun i => ?_).trans ?_
  · have taken := hearing.takes_mem k t t_mem y y_near h h_nonneg h_near i
    exact ⟨div_nonneg taken.1 (h_nonneg i k), (div_le_of_le_mul₀ (h_nonneg i k) L_nonneg
      taken.2).trans rate_le⟩
  · filter_upwards [ae_restrict_mem measurable, ae_mono restrict (hearing.p_mem t_mem k)]
      with x x_mem p_mem
    obtain ⟨m_near, ℓ_near, ℓ_nonneg, weights⟩ := close x x_mem
    have x_in := inside x_mem
    have m_moved := hearing.releases_follow k t t_mem y y_near h h_nonneg h_near x x_in
    have ℓ_moved := hearing.loses_follow k t t_mem y y_near h h_nonneg h_near x x_in
    have ℓ_mem := hearing.loses_mem k t t_mem y y_near h h_nonneg h_near x x_in
    refine ⟨(abs_sub_le _ _ _).trans (by linarith), (abs_sub_le _ _ _).trans (by linarith),
      ⟨ℓ_nonneg, ?_⟩, p_mem, fun i => ?_⟩
    · simp only [L]
      linarith [(abs_le.mp ℓ_near).2, ℓ_mem.2]
    · obtain ⟨w_near, w_nonneg⟩ := weights i
      have w_moved := hearing.near_follows t t_mem y y_near i x x_in
      have w_mem := hearing.near_mem t t_mem y y_near i x x_in
      refine ⟨⟨w_nonneg, ?_⟩, (abs_sub_le _ (hearing.near i y x) _).trans ?_,
        (hearing.near_mem t t_mem _ self i x x_in).1⟩
      · simp only [L]
        linarith [(abs_le.mp w_near).2, w_mem.2]
      · linarith [mul_nonneg L_nonneg b_nonneg]
  · have taken := hearing.takes_mem k t t_mem y y_near h h_nonneg h_near i
    have taken₀ := hearing.takes_mem k t t_mem _ self _ heard_nonneg self' i
    have ratio := abs_ratio_sub_mul_le (δ := a + b) taken.1 taken.2 taken₀.1 taken₀.2
      (h_nonneg i k) (heard_nonneg i k) L_nonneg
      (hearing.takes_follow k t t_mem y y_near h h_nonneg h_near i) ((reads i).trans (by linarith))
    have part : ∫ x in G, hearing.near i (cells.z t) x * (hearing.p k t).fst x ≤
        cells.heard t i k := by
      rw [hearing.heard_eq t t_mem]
      refine setIntegral_mono_set (hearing.integrable_near_mul bounded t_mem i k) ?_
        (.of_forall inside)
      filter_upwards [ae_restrict_mem device.open_Ω.measurableSet, hearing.p_mem t_mem k]
        with x x_mem p_mem
      exact mul_nonneg (hearing.near_mem t t_mem _ self i x x_mem).1 p_mem.1
    refine (mul_le_mul_of_nonneg_left part (abs_nonneg _)).trans (ratio.trans ?_)
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  · have size : (volume.restrict G).real univ ≤ V := by
      rw [measureReal_restrict_apply_univ]
      exact measureReal_mono inside finite
    set X := ∫ x in G, |c x - (hearing.p k t).fst x|
    set Y := ∫ x in G, |φ x - (hearing.p k t).fst x|
    have X_nonneg : 0 ≤ X := integral_nonneg fun _ => abs_nonneg _
    have Y_nonneg : 0 ≤ Y := integral_nonneg fun _ => abs_nonneg _
    have n_nonneg : 0 ≤ n := Nat.cast_nonneg _
    have V_nonneg : 0 ≤ V := measureReal_nonneg
    have s_nonneg : 0 ≤ a + b + d := by positivity
    have one := mul_le_mul_of_nonneg_left size (by positivity : 0 ≤ n * (L * δ * M))
    have two := mul_le_mul_of_nonneg_left size (by positivity : 0 ≤ δ * (1 + M))
    have h₁ : 0 ≤ (n * (L * L * M * V + 2 * L) + L + L * (1 + M) * V) * X := by positivity
    have h₂ : 0 ≤ (n * (L ^ 2 + L * L * M * V + 2 * L) + L * (1 + M) * V) * Y := by positivity
    have h₃ : 0 ≤ (n * L ^ 2 + L) * (a + b + d) := by positivity
    have h₄ : 0 ≤ n * (2 * L) * d := by positivity
    simp only [δ] at one two ⊢
    change n * _ + _ + _ ≤ _
    linarith

include hearing in
/-- What runs over from the reservoirs has a bound. -/
theorem exists_overflow_le : ∃ O ≥ 0, ∀ t ∈ Icc 0 T, ∀ j ∈ device.reservoirs.held,
    Device.overflowFrom (cells.u t).fst j ∈ Icc 0 O := by
  obtain ⟨P, P_nonneg, follows⟩ := Device.exists_overflowFrom_sub_le (device := device)
  obtain ⟨A, A_le⟩ := isCompact_Icc.exists_bound_of_continuousOn cells.continuous_u
  let O₀ : ℝ := ∑ j ∈ device.reservoirs.held, |Device.overflowFrom (device := device) 0 j|
  refine ⟨P * |A| + O₀, by positivity, fun t t_mem j j_mem =>
    ⟨hearing.overflow_nonneg t t_mem j j_mem, ?_⟩⟩
  have near := follows (cells.u t).fst 0 j j_mem
  rw [sub_zero] at near
  have still : |Device.overflowFrom (device := device) 0 j| ≤ O₀ :=
    Finset.single_le_sum (f := fun j => |Device.overflowFrom (device := device) 0 j|)
      (fun _ _ => abs_nonneg _) j_mem
  have size := mul_le_mul_of_nonneg_left (((WithLp.norm_fst_le _ (cells.u t)).trans
    (A_le t t_mem)).trans (le_abs_self A)) P_nonneg
  linarith [le_abs_self (Device.overflowFrom (cells.u t).fst j -
    Device.overflowFrom (device := device) 0 j), le_abs_self
      (Device.overflowFrom (device := device) 0 j)]

/-- **What is heard and what is made of the signals has no jump** in time, in the fluid and in the
reservoirs. -/
theorem exists_drive_steady (bounded : Bornology.IsBounded device.Ω) (T_nonneg : 0 ≤ T) {ω : ℝ}
    (ω_pos : 0 < ω) : ∃ δ > 0, ∀ t ∈ Icc 0 T, ∀ t' ∈ Icc 0 T, |t' - t| ≤ δ →
      ‖cells.u t' - cells.u t‖ ≤ ω ∧ ∀ k,
        (∫ x, |(hearing.p k t').fst x - (hearing.p k t).fst x| ∂device.volume) ≤ ω ∧
          ∫ x, |(hearing.drive k t').fst x - (hearing.drive k t).fst x| ∂device.volume ≤ ω := by
  have L_nonneg := hearing.rate_nonneg
  have M_nonneg := hearing.most_nonneg
  have r_pos := cells.r_pos
  have := device.isFiniteMeasure_volume bounded
  obtain ⟨K, K_nonneg, made⟩ := hearing.exists_made_sub_le bounded zero_le_one
  obtain ⟨O, O_nonneg, over⟩ := hearing.exists_overflow_le
  obtain ⟨P, P_nonneg, follows⟩ := Device.exists_overflowFrom_sub_le (device := device)
  set V := volume.real device.Ω
  let S : ℝ := ∑ j ∈ device.reservoirs.held, (device.reservoirs.size j : ℝ)
  have S_nonneg : 0 ≤ S := by positivity
  let H : ℝ := hearing.rate + 1 + hearing.rate * hearing.most * V
  have H_nonneg : 0 ≤ H := by positivity
  let G : ℝ := K * (H + 3) + O + S * (P * hearing.most)
  have G_nonneg : 0 ≤ G := by positivity
  let ν : ℝ := min (min ω cells.r) (min (cells.r / (H + 1)) (ω / (G + 1)))
  have ν_pos : 0 < ν := by positivity
  have ν_le_ω : ν ≤ ω := (min_le_left _ _).trans (min_le_left _ _)
  have ν_le_r : ν ≤ cells.r := (min_le_left _ _).trans (min_le_right _ _)
  have ν_heard : H * ν ≤ cells.r := by
    have := mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (min_le_left _ _) :
      ν ≤ cells.r / (H + 1)) (by positivity : 0 ≤ H + 1)
    rw [mul_div_cancel₀ _ (by positivity)] at this
    linarith
  have ν_made : G * ν ≤ ω := by
    have := mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (min_le_right _ _) :
      ν ≤ ω / (G + 1)) (by positivity : 0 ≤ G + 1)
    rw [mul_div_cancel₀ _ (by positivity)] at this
    linarith
  have together : ContinuousOn (fun t => ((cells.z t, cells.u t),
      fun k => toAmount device.volume (hearing.p k t).fst)) (Icc 0 T) :=
    ((cells.law.continuousOn T_nonneg).prodMk cells.continuous_u).prodMk
      (continuousOn_pi.mpr fun k => (toAmount device.volume).continuous.comp_continuousOn
        (hearing.driven k).law.continuousOn)
  obtain ⟨δ, δ_pos, near⟩ := Metric.uniformContinuousOn_iff_le.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous together) ν ν_pos
  refine ⟨δ, δ_pos, fun t t_mem t' t'_mem close => ?_⟩
  have all := near t' t'_mem t t_mem close
  rw [Prod.dist_eq, max_le_iff, Prod.dist_eq, max_le_iff, dist_eq_norm, dist_eq_norm] at all
  obtain ⟨⟨moved, streams⟩, signals⟩ := all
  dsimp only at moved streams
  have amounts (k : κ) :
      ∫ x, |(hearing.p k t').fst x - (hearing.p k t).fst x| ∂device.volume ≤ ν := by
    have here := (dist_le_pi_dist _ _ k).trans signals
    rw [dist_eq_norm, ← map_sub] at here
    refine le_trans (le_of_eq ?_) here
    change _ = ‖(memLp_one _).toLp _‖
    rw [norm_toLp_one]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (hearing.p k t').fst (hearing.p k t).fst] with x same
    rw [same, Pi.sub_apply]
  have parts (k : κ) := device.parts_le_of_volume
    ((hearing.integrable_p bounded t' k).sub (hearing.integrable_p bounded t k)) (amounts k)
  simp only [Pi.sub_apply] at parts
  have hears : ‖cells.heard t' - cells.heard t‖ ≤ H * ν := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i =>
      (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun k => ?_
    have := hearing.abs_heard_sub_le (k := k) bounded t_mem device.open_Ω.measurableSet
      subset_rfl le_rfl zero_le_one (moved.trans ν_le_r) (w := hearing.near i (cells.z t'))
      (c := (hearing.p k t').fst) (i := i) (fun x _ => by simp)
      (hearing.integrable_p bounded t' k)
      (hearing.integrable_near_mul bounded t'_mem i k)
    rw [← hearing.heard_eq t' t'_mem, Set.sdiff_self, measureReal_empty] at this
    refine this.trans ?_
    have one := mul_le_mul_of_nonneg_left (parts k).1 (by positivity : 0 ≤ hearing.rate + 1)
    have two := mul_le_mul_of_nonneg_left moved
      (by positivity : 0 ≤ hearing.rate * hearing.most * V)
    simp only [H]
    linarith
  refine ⟨streams.trans ν_le_ω, fun k => ⟨(amounts k).trans ν_le_ω, ?_⟩⟩
  have both' := made (k := k) t_mem device.open_Ω.measurableSet subset_rfl le_rfl zero_le_one
    (moved.trans ν_le_r) (hearing.heard_nonneg t'_mem) (hears.trans ν_heard)
    (m := hearing.releases k (cells.z t') (cells.heard t'))
    (ℓ := hearing.loses k (cells.z t') (cells.heard t'))
    (w := fun i => hearing.near i (cells.z t'))
    (hearing.integrable_p bounded t' k) (hearing.integrable_p bounded t' k)
    fun x x_mem => ⟨by simp, by simp, (hearing.loses_mem k t' t'_mem _ (self_near t') _
      (hearing.heard_nonneg t'_mem) (by simpa using r_pos.le) x x_mem).1, fun i => ⟨by simp,
        (hearing.near_mem t' t'_mem _ (self_near t') i x x_mem).1⟩⟩
  have fluid : ∫ x in device.Ω, |(hearing.drive k t').fst x - (hearing.drive k t).fst x| ≤
      K * (H + 3) * ν := by
    refine le_trans (le_of_eq (integral_congr_ae ?_)) (both'.trans ?_)
    · filter_upwards [hearing.made k t' t'_mem] with x same
      rw [same]
    · have := mul_le_mul_of_nonneg_left (add_le_add (add_le_add (add_le_add_left (add_le_add moved
        hears) 0) (parts k).1) (parts k).1) K_nonneg
      refine this.trans (le_of_eq ?_)
      ring
  have tanks : ∑ j ∈ device.reservoirs.held, device.reservoirs.size j * |(hearing.drive k t').fst
      (device.reservoirs.mouth j) - (hearing.drive k t).fst (device.reservoirs.mouth j)| ≤
        (O + S * (P * hearing.most)) * ν := by
    refine (Finset.sum_le_sum (g := fun j => O * (device.reservoirs.size j *
      |(hearing.p k t').fst (device.reservoirs.mouth j) - (hearing.p k t).fst
        (device.reservoirs.mouth j)|) + device.reservoirs.size j * (P * hearing.most * ν))
          fun j j_mem => ?_).trans ?_
    · have split : (hearing.drive k t').fst (device.reservoirs.mouth j) -
          (hearing.drive k t).fst (device.reservoirs.mouth j) =
          -(Device.overflowFrom (cells.u t').fst j * ((hearing.p k t').fst
            (device.reservoirs.mouth j) - (hearing.p k t).fst (device.reservoirs.mouth j))) -
          (Device.overflowFrom (cells.u t').fst j - Device.overflowFrom (cells.u t).fst j) *
            (hearing.p k t).fst (device.reservoirs.mouth j) := by
        rw [hearing.fed k t' t'_mem j j_mem, hearing.fed k t t_mem j j_mem]
        ring
      have runs := over t' t'_mem j j_mem
      have p_mem := hearing.p_mouth_mem t_mem k j_mem
      have change := (follows (cells.u t').fst (cells.u t).fst j j_mem).trans
        (mul_le_mul_of_nonneg_left ((WithLp.norm_fst_le _ (cells.u t' - cells.u t)).trans streams)
          P_nonneg)
      have bound : |(hearing.drive k t').fst (device.reservoirs.mouth j) -
          (hearing.drive k t).fst (device.reservoirs.mouth j)| ≤
          O * |(hearing.p k t').fst (device.reservoirs.mouth j) - (hearing.p k t).fst
            (device.reservoirs.mouth j)| + P * ν * hearing.most := by
        rw [split]
        refine (abs_sub _ _).trans (add_le_add ?_ ?_)
        · rw [abs_neg, abs_mul, abs_of_nonneg runs.1]
          exact mul_le_mul_of_nonneg_right runs.2 (abs_nonneg _)
        · rw [abs_mul, abs_of_nonneg p_mem.1]
          exact mul_le_mul change p_mem.2 p_mem.1 (by positivity)
      have := mul_le_mul_of_nonneg_left bound (NNReal.coe_nonneg (device.reservoirs.size j))
      linarith
    · rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
      have := mul_le_mul_of_nonneg_left (parts k).2 O_nonneg
      change _ + S * _ ≤ _
      linarith
  have drives : IntegrableOn
      (fun x => |(hearing.drive k t').fst x - (hearing.drive k t).fst x|) device.Ω := by
    have field (F : device.SoluteField) : IntegrableOn F.fst device.Ω :=
      (memLp_one_iff_integrable.mp (memLp_one F.fst)).mono_measure device.restrict_le_volume
    exact ((field _).sub (field _)).abs
  rw [device.integral_volume_eq_add drives]
  refine (add_le_add fluid tanks).trans (le_trans (le_of_eq ?_) ν_made)
  simp only [G]
  ring

end Hearing

end MicroSimulator
