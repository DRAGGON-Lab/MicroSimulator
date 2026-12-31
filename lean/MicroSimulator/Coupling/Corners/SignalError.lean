module

public import MicroSimulator.Coupling.Corners.FineCourse /- exists_isFineFor -/
public import MicroSimulator.Coupling.Corners.StepError /- sum_sq_error_le -/

/-!
# The error of a signal at corners over a run

The slope of a signal at a corner has no bound, and only its square over all places and times has.
What a step of a run adds to the error of the signal therefore has no small bound of its own.
`IsDrivenSignal.exists_error_le` states what holds instead. The squares of the errors after a step
are those before it, times `1 + C Δt`, and what is off in the sources, the velocities, and the
diffusivity, and an amount `w` besides. All the amounts of a run together are small. An error of the
diffusivity acts on the slope, and so it counts with a weight `ω`. The weights of a run have a sum
that is bounded, however short the steps are.
-/

@[expose] public section

open MeasureTheory Set
open MicroSimulator.Lattice (Direction)
open scoped Gradient NNReal

namespace MicroSimulator

/-- **The steps of a run** take up no more than its time. -/
theorem sum_steps_le {f : ℝ → ℝ} (nonneg : ∀ t, 0 ≤ f t) {T Δt : ℝ} {N : ℕ}
    (integrable : IntegrableOn f (Icc 0 T)) (Δt_pos : 0 < Δt) (ends : N * Δt ≤ T) :
    ∑ n ∈ Finset.range N, ∫ t in (n * Δt)..((n + 1 : ℕ) * Δt), f t ≤ ∫ t in 0..T, f t := by
  have N_nonneg : 0 ≤ N * Δt := by positivity
  have on {a b : ℝ} (a_nonneg : 0 ≤ a) (le : a ≤ b) (b_le : b ≤ T) :
      IntervalIntegrable f volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le le]
    exact integrable.mono_set (Icc_subset_Icc a_nonneg b_le)
  have total := intervalIntegral.sum_integral_adjacent_intervals (f := f) (μ := volume)
    (a := fun n : ℕ => n * Δt) (n := N) fun n n_lt => on (by positivity)
      (mul_le_mul_of_nonneg_right (by simp) Δt_pos.le)
        ((mul_le_mul_of_nonneg_right (by exact_mod_cast n_lt) Δt_pos.le).trans ends)
  rw [total, Nat.cast_zero, zero_mul]
  exact intervalIntegral.integral_mono_interval le_rfl N_nonneg ends (.of_forall nonneg)
    (on le_rfl (N_nonneg.trans ends) le_rfl)

namespace Device

variable {σ : Type*}

/-- **A signal that a flow drives** over the times from zero to `T`, where diffusion may slow with
the place and the time. What drives the signal `p` is the field `E`: its value is what is made and
lost, and in place of a gradient it has the flux. The signal is at most `M`. -/
structure IsDrivenSignal (device : Device σ) (T M : ℝ) (level : ℝ → σ → ℝ)
    (u : ℝ → device.VelocityField) (𝒟 : ℝ → ℝ³ → ℝ) (p E : ℝ → device.SoluteField) : Prop where
  /-- the levels of the ports change at a bounded rate -/
  lipschitz : ∃ C : ℝ≥0, ∀ i, LipschitzWith C fun t => level t i
  /-- only finitely many ports have a level -/
  unused : ∃ numbers : Finset σ, ∀ i ∉ numbers, ∀ t, level t i = 0
  /-- the signal and its slope are square-integrable -/
  square : MemLp p 2 (MeasureTheory.volume.restrict (Icc 0 T))
  /-- so is what drives it -/
  drive_square : MemLp E 2 (MeasureTheory.volume.restrict (Icc 0 T))
  /-- it stands at the levels in the ports -/
  mem : ∀ᵐ t, t ∈ Icc 0 T → p t ∈ device.solutes (level t)
  /-- it is bounded -/
  le : ∀ t ∈ Icc 0 T, ∀ᵐ x ∂device.volume, |(p t).fst x| ≤ M
  /-- it changes as it is driven -/
  law : IsWeakLaw device.value T (fun t => (p t).fst) fun t => device.push (E t)
  /-- the flow carries it, and diffusion spreads it -/
  carries : ∀ᵐ t, t ∈ Icc 0 T → (E t).snd =ᵐ[MeasureTheory.volume.restrict device.Ω] fun x =>
    (p t).fst x • (u t).fst x - 𝒟 t x • (p t).snd x
  /-- there is no flux within a reservoir -/
  levels : ∀ᵐ t, t ∈ Icc 0 T → E t ∈ device.levelFields
  /-- the flow has no jump -/
  continuous_u : ContinuousOn u (Icc 0 T)
  /-- nor has the diffusivity -/
  continuous_𝒟 : ContinuousOn (fun z : ℝ × ℝ³ => 𝒟 z.1 z.2) (Icc 0 T ×ˢ closure device.Ω)

/-- **A step carries a signal** on the grid, with the velocities `U`, the diffusivities `D` at the
sides, which lie between `α` and `D₁`, and the loss `lam`. -/
structure _root_.MicroSimulator.FluidGrid.IsCarried (g : FluidGrid ℝ)
    (behind : g.FluidSite → Direction → Behind g.FluidSite σ) (α D₁ : ℝ)
    (grid : TransportGrid g.FluidSite) (D : g.FluidSite → Direction → ℝ)
    (U : g.shape.Face → ℝ) (lam : g.FluidSite → ℝ) : Prop where
  /-- the grid of the transport is laid over that of the flow -/
  laid : IsLaid grid behind D g.h (g.sideVelocity U) lam
  /-- the signal diffuses -/
  least : ∀ i d, α ≤ D i d
  /-- it does so at a bounded rate -/
  most : ∀ i d, D i d ≤ D₁
  /-- a loss removes -/
  lam_nonneg : ∀ i, 0 ≤ lam i
  /-- no site takes in more than its volume in a unit of time -/
  conserves : ∀ i, -1 ≤ ∑ d, g.sideVelocity U i d / g.h d.1
  /-- nothing flows through a wall -/
  still : ∀ i d, behind i d = .wall → g.sideVelocity U i d = 0

/-- **A step carries a signal of the model** on the grid laid over the device: its diffusivities are
within `γ` of `𝒟` at the middles of the sides. -/
structure _root_.MicroSimulator.FluidGrid.IsCarrying (g : FluidGrid ℝ) (o : ℝ³)
    (behind : g.FluidSite → Direction → Behind g.FluidSite σ) (𝒟 : ℝ³ → ℝ) (α D₁ γ : ℝ)
    (grid : TransportGrid g.FluidSite) (D : g.FluidSite → Direction → ℝ)
    (U : g.shape.Face → ℝ) (lam : g.FluidSite → ℝ) : Prop
    extends g.IsCarried behind α D₁ grid D U lam where
  /-- the diffusivity at a side is near that of the model -/
  near : ∀ i d, behind i d ≠ .wall →
    |D i d - 𝒟 (g.onFace o (g.sideFace i d) FluidGrid.middle)| ≤ γ

/-- One step, where the grid loses little. -/
private theorem step_le {S S' s δ R c : ℝ} (S_nonneg : 0 ≤ S) (S'_nonneg : 0 ≤ S') (s_pos : 0 < s)
    (s_le : s ≤ 1 / 2) (δ_le : δ ≤ 1) (R_nonneg : 0 ≤ R) (c_nonneg : 0 ≤ c)
    (le : (1 - s * δ) * S' ≤ (1 + c * s) * S + R) : S' ≤ (1 + (2 * c + 2) * s) * S + 2 * R := by
  have one : S' ≤ (1 + 2 * s) * ((1 - s * δ) * S') := by
    have := mul_le_mul_of_nonneg_left δ_le s_pos.le
    have : 1 ≤ (1 + 2 * s) * (1 - s * δ) := by nlinarith
    rw [← mul_assoc]
    exact le_mul_of_one_le_left S'_nonneg this
  have two := mul_le_mul_of_nonneg_left le (by positivity : 0 ≤ 1 + 2 * s)
  have three := mul_nonneg (mul_nonneg (mul_nonneg c_nonneg s_pos.le)
    (by linarith : 0 ≤ 1 - 2 * s)) S_nonneg
  have four := mul_nonneg (by linarith : 0 ≤ 1 - 2 * s) R_nonneg
  linarith

/-- The integral of a combination of three functions and a constant. -/
private theorem integrable_and_integral_combination {K R P : ℝ → ℝ} {T : ℝ} (T_nonneg : 0 ≤ T)
    (K_on : IntegrableOn K (Icc 0 T)) (R_on : IntegrableOn R (Icc 0 T))
    (P_on : IntegrableOn P (Icc 0 T)) (a b c d : ℝ) :
    IntegrableOn (fun t => a * K t + b * R t + c * P t + d) (Icc 0 T) ∧
      ∫ t in 0..T, (a * K t + b * R t + c * P t + d) = a * (∫ t in 0..T, K t) +
        b * (∫ t in 0..T, R t) + c * (∫ t in 0..T, P t) + T * d := by
  have whole {f : ℝ → ℝ} (on : IntegrableOn f (Icc 0 T)) :
      IntervalIntegrable f MeasureTheory.volume 0 T := by
    rwa [intervalIntegrable_iff_integrableOn_Icc_of_le T_nonneg]
  have constant : IntegrableOn (fun _ : ℝ => d) (Icc 0 T) := integrableOn_const (by simp)
  have one := K_on.const_mul a
  have two := R_on.const_mul b
  have three := P_on.const_mul c
  refine ⟨((one.add two).add three).add constant, ?_⟩
  rw [intervalIntegral.integral_add (((whole one).add (whole two)).add (whole three))
      (whole constant), intervalIntegral.integral_add ((whole one).add (whole two)) (whole three),
    intervalIntegral.integral_add (whole one) (whole two), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const, smul_eq_mul, sub_zero]

/-- What is asked of all small amounts of a run together. -/
private theorem sum_small_le {ι : Type*} (I : Finset ι) {K G : ι → ℝ} {a Q s T P M e small F Δt N η
    v z c : ℝ} (c_nonneg : 0 ≤ c) (s_nonneg : 0 ≤ s) (a_nonneg : 0 ≤ a) (sum_K : ∑ n ∈ I, K n ≤ s)
    (sum_G : ∑ n ∈ I, G n ≤ 2 * s + 8 * (Q * (2 * T + 2) * s + P * s + 4 * M ^ 2 * T * e ^ 2))
    (count : (I.card : ℝ) = N) (ends : N * Δt ≤ T) (small_nonneg : 0 ≤ small)
    (T_nonneg : 0 ≤ T) (v_nonneg : 0 ≤ v) (s_sq : s ^ 2 ≤ s)
    (small_eq : small = 48 * s * v + 24 * (z * s) ^ 2 * v)
    (F_eq : F = 12 + 2 * c * T + a * 2 * (48 * (2 + 8 * (Q * (2 * T + 2) + P)) +
      T * (48 * v + 24 * z ^ 2 * v)))
    (s_small : F * s ≤ η / 2) (e_small : 3072 * a * M ^ 2 * T * e ^ 2 ≤ η / 2) :
    ∑ n ∈ I, 2 * (6 * K n + c * s * Δt + a * (48 * G n + Δt * small)) ≤ η := by
  have sum_small : ∑ _n ∈ I, Δt * small ≤ T * small := by
    rw [Finset.sum_const, nsmul_eq_mul, count, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right ends small_nonneg
  have small_le : T * small ≤ T * (48 * v + 24 * z ^ 2 * v) * s := by
    have := mul_le_mul_of_nonneg_left s_sq (by positivity : 0 ≤ T * (24 * z ^ 2 * v))
    rw [small_eq]
    linarith
  have inner : ∑ n ∈ I, (48 * G n + Δt * small) ≤
      48 * (2 * s + 8 * (Q * (2 * T + 2) * s + P * s + 4 * M ^ 2 * T * e ^ 2)) +
        T * (48 * v + 24 * z ^ 2 * v) * s := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    linarith
  have scaled := mul_le_mul_of_nonneg_left inner a_nonneg
  have constant : ∑ _n ∈ I, c * s * Δt ≤ c * s * T := by
    rw [Finset.sum_const, nsmul_eq_mul, count]
    have := mul_le_mul_of_nonneg_left ends (by positivity : 0 ≤ c * s)
    linarith
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum (a := 6),
    ← Finset.mul_sum (a := a)]
  rw [F_eq] at s_small
  linarith

/-- What a step adds, by its parts. -/
private theorem parts_le {S X Y Z K G H B a γ s small slope rest z v S' δ c ζ μ : ℝ}
    (S_nonneg : 0 ≤ S) (S'_nonneg : 0 ≤ S') (X_nonneg : 0 ≤ X) (Y_nonneg : 0 ≤ Y)
    (Z_nonneg : 0 ≤ Z)
    (K_nonneg : 0 ≤ K) (G_nonneg : 0 ≤ G) (H_nonneg : 0 ≤ H) (small_nonneg : 0 ≤ small)
    (B_nonneg : 0 ≤ B) (a_nonneg : 0 ≤ a) (s_nonneg : 0 ≤ s) (c_nonneg : 0 ≤ c) {Δt : ℝ}
    (Δt_pos : 0 < Δt) (short : Δt ≤ 1 / 2) (δ_le : δ ≤ 1)
    (small_eq : small = 48 * s * v + 24 * (z * s) ^ 2 * v)
    (rest_le : Δt * rest ≤ G) (slope_le : Δt * slope ≤ H) (ζ_le : ζ ≤ s) (μ_le : μ ≤ s * Δt)
    (error : (1 - Δt * δ) * S' ≤ (1 + c * Δt) * S + 6 * Δt * X + 6 * K + 6 * Δt * ζ + c * μ +
      a * (48 * (Δt * rest) + Δt * (48 * s * v + 48 * γ ^ 2 * slope +
        (8 * (B + 1) ^ 2 * Y + Z) + 24 * (z * s) ^ 2 * v))) :
    S' ≤ (1 + (2 * c + 12 + 16 * (B + 1) ^ 2 * a + B) * Δt) * S +
      (2 * c + 12 + 16 * (B + 1) ^ 2 * a + B) * Δt * (X + (Y + Z)) + 96 * a * H * γ ^ 2 +
        2 * (6 * K + (6 + c) * s * Δt + a * (48 * G + Δt * small)) := by
  have inner : 48 * (Δt * rest) +
      Δt * (48 * s * v + 48 * γ ^ 2 * slope + (8 * (B + 1) ^ 2 * Y + Z) +
        24 * (z * s) ^ 2 * v) ≤
          48 * G + Δt * small + 48 * γ ^ 2 * H + 8 * (B + 1) ^ 2 * (Δt * (Y + Z)) := by
    have weighed : Δt * Z ≤ 8 * (B + 1) ^ 2 * (Δt * Z) :=
      le_mul_of_one_le_left (by positivity) (by nlinarith)
    have := mul_le_mul_of_nonneg_left slope_le (by positivity : 0 ≤ 48 * γ ^ 2)
    rw [small_eq]
    linarith
  have scaled := mul_le_mul_of_nonneg_left inner a_nonneg
  have passed := mul_le_mul_of_nonneg_left ζ_le (by positivity : 0 ≤ 6 * Δt)
  have changed := mul_le_mul_of_nonneg_left μ_le c_nonneg
  have closing := step_le (R := 6 * Δt * X + 6 * K + (6 + c) * s * Δt + a * (48 * G + Δt * small +
      48 * γ ^ 2 * H + 8 * (B + 1) ^ 2 * (Δt * (Y + Z)))) S_nonneg S'_nonneg Δt_pos
    short δ_le (by positivity) c_nonneg (error.trans (by linarith))
  have h₁ : 0 ≤ 16 * (B + 1) ^ 2 * a := by positivity
  have h₂ : 0 ≤ (10 + 16 * (B + 1) ^ 2 * a + B) * (Δt * S) := by positivity
  have h₃ : 0 ≤ (2 * c + 16 * (B + 1) ^ 2 * a + B) * (Δt * X) := by positivity
  have h₄ : 0 ≤ (2 * c + 12 + B) * (Δt * (Y + Z)) := by positivity
  linarith

/-- **The error of a signal over a run.** The constants `C` and `Θ` are those of the signal. For
every `η` there is an `e`, such that for each family of test velocities there are smooth fields `φ`,
near the signal, and a `d₀`. The weights `ω` of a run have a sum of at most `Θ`, and each is at
most `η`. A run steps the signal from `c` to `c'` on a grid with a spacing of at
most `d₀`, with the velocities `U`, which are off by `Y` from the means of a test velocity `ψ` that
is within `e` of the flow. The reservoirs step from the levels `b` to `b'`, and the flow draws from
them no faster than by `C₀`. What the run makes and loses is off by `X`, and its diffusivity by
`γ`. A flux `F` between the sites may come with the step, whose squares have the sum `Z` by volume.
-/
theorem IsDrivenSignal.exists_error_le {device : Device σ} {axis : σ → Fin 3}
    {T M : ℝ} {level : ℝ → σ → ℝ} {u : ℝ → device.VelocityField} {𝒟 : ℝ → ℝ³ → ℝ}
    {p E : ℝ → device.SoluteField} (signal : device.IsDrivenSignal T M level u 𝒟 p E)
    (tight : device.IsTight) (apart : device.reservoirs.AreApart)
    (allowed : ∀ level, (device.solutes level).Nonempty) (bounded : Bornology.IsBounded device.Ω)
    (few : {i | (device.port i).Nonempty}.Finite) (closed : ∀ i, IsCompact (device.port i))
    (T_pos : 0 < T) {α D₁ C₀ : ℝ} (α_pos : 0 < α) (C₀_nonneg : 0 ≤ C₀) :
    ∃ C ≥ 0, ∃ Θ ≥ 0, ∀ η > 0, ∃ e > 0, ∀ {Φ : Set (ℝ³ → ℝ³)}, device.IsTestFamily Φ →
      ∃ φ : ℝ → ℝ³ → ℝ, (∀ t, Continuous (φ t)) ∧ (∀ t ∈ Icc 0 T, ∀ x, |φ t x| ≤ C) ∧
        (∀ t ∈ Icc 0 T, ∫ x, (φ t x - (p t).fst x) ^ 2 ∂device.volume ≤ η) ∧
        ∃ d₀ > 0, ∀ {g : FluidGrid ℝ} {o : ℝ³} {P : σ → ℝ} {held : g.shape.Face → ℝ}
          {behind : g.FluidSite → Direction → Behind g.FluidSite σ} {Δt : ℝ} {N : ℕ},
          (∀ a, 0 < g.h a) → ∑ a, g.h a ≤ d₀ → g.IsLaidOver o device axis P held →
            MeasureTheory.volume.real (device.Ω \ g.filled o) ≤ d₀ → g.Backs o device behind →
              0 < Δt → Δt ≤ d₀ → N * Δt ≤ T →
              ∃ ω w : ℕ → ℝ, (∀ n, 0 ≤ ω n) ∧ (∀ n, 0 ≤ w n) ∧
                (∀ n < N, ω n ≤ η) ∧
                ∑ n ∈ Finset.range N, ω n ≤ Θ ∧ ∑ n ∈ Finset.range N, w n ≤ η ∧
                ∀ n < N, ∀ ψ ∈ Φ, ∀ test : device.IsTestVelocity ψ,
                  ‖test.toMotion.fst - (u (n * Δt)).fst‖ ≤ e →
                  ∀ {grid : TransportGrid g.FluidSite} {D : g.FluidSite → Direction → ℝ}
                    {U : g.shape.Face → ℝ} {lam c c' m f : g.FluidSite → ℝ}
                    {F : g.FluidSite → Direction → ℝ} {kept made b b' : ℕ → ℝ} {γ X Y Z : ℝ},
                    g.IsCarrying o behind (𝒟 (n * Δt)) α D₁ γ grid D U lam → IsBetween behind F →
                    IsExchanged device.reservoirs.behind behind device.reservoirs.held
                      (fun j => device.reservoirs.size j) (∏ a, g.h a) C₀ D g.h (g.sideVelocity U)
                        Δt kept made c' b b' →
                    (∀ i, (c' i - c i) / Δt = grid.rate c' (fun j => m j + ∑ d, sideFeed (D j) g.h
                      (g.sideVelocity U j) (portLevel device.reservoirs.behind
                        (level ((n + 1 : ℕ) * Δt)) b) (behind j) d) i +
                          (f i + ∑ d, F i d / g.h d.1)) →
                    (∏ a, g.h a) * ∑ i, (m i - lam i * g.siteMean o (φ ((n + 1 : ℕ) * Δt)) i +
                      f i - g.siteMean o (⨍ t in (n * Δt)..((n + 1 : ℕ) * Δt), E t).fst i) ^ 2 +
                      ∑ j ∈ device.reservoirs.held, (device.reservoirs.size j : ℝ) *
                        (kept j * (made j - (⨍ t in (n * Δt)..((n + 1 : ℕ) * Δt), E t).fst
                          (device.reservoirs.mouth j)) - (1 - kept j) / Δt *
                            φ ((n + 1 : ℕ) * Δt) (device.reservoirs.mouth j)) ^ 2 ≤ X →
                    (∏ a, g.h a) * ∑ x, (U x - g.faceMean o (fun a x => ψ x a) x) ^ 2 ≤ Y →
                    (∏ a, g.h a) * ∑ i, ∑ d, F i d ^ 2 ≤ Z →
                    g.sqError o device (φ ((n + 1 : ℕ) * Δt)) c' b' ≤
                      (1 + C * Δt) * g.sqError o device (φ (n * Δt)) c b +
                        C * Δt * (X + (Y + Z)) + ω n * γ ^ 2 + w n := by
  have finite : IsFiniteMeasure device.volume := device.isFiniteMeasure_volume bounded
  obtain ⟨L, lipschitz⟩ := signal.lipschitz
  obtain ⟨numbers, unused⟩ := signal.unused
  obtain ⟨B', courses⟩ := tight.exists_isNear apart allowed lipschitz unused T_pos signal.square
    signal.drive_square signal.mem signal.le signal.levels signal.law
  let B := max B' 0
  have B_nonneg : 0 ≤ B := le_max_right _ _
  have compact : IsCompact (Icc 0 T ×ˢ closure device.Ω) := isCompact_Icc.prod
    bounded.isCompact_closure
  obtain ⟨D₀, D₀_le⟩ := compact.exists_bound_of_continuousOn signal.continuous_𝒟
  set vol := MeasureTheory.volume.real device.Ω
  have vol_nonneg : 0 ≤ vol := measureReal_nonneg
  set P₂ := ∫ t in 0..T, ‖p t‖ ^ 2
  have P₂_nonneg : 0 ≤ P₂ := intervalIntegral.integral_nonneg T_pos.le fun t _ => sq_nonneg _
  let a := 64 * α⁻¹
  have a_nonneg : 0 ≤ a := by positivity
  let C₁ := 10 + 2 * C₀ + 2 * C₀ ^ 2
  have C₁_nonneg : 0 ≤ C₁ := by positivity
  let C := 2 * C₁ + 12 + 16 * (B + 1) ^ 2 * a + B
  let Θ := 96 * a * (4 * T + 4 + 2 * P₂ + T * vol)
  refine ⟨C, by positivity, Θ, by positivity, fun η η_pos => ?_⟩
  let e := min 1 (η / (2 * (3072 * a * M ^ 2 * T + 1)))
  have e_pos : 0 < e := by positivity
  have e_sq : e ^ 2 ≤ e := pow_le_of_le_one e_pos.le (min_le_left _ _) two_ne_zero
  have e_small : 3072 * a * M ^ 2 * T * e ^ 2 ≤ η / 2 := by
    have one : 0 ≤ 3072 * a * M ^ 2 * T := by positivity
    refine (mul_le_mul_of_nonneg_left (e_sq.trans (min_le_right _ _)) one).trans ?_
    refine (mul_le_mul_of_nonneg_right (by linarith : 3072 * a * M ^ 2 * T ≤
      3072 * a * M ^ 2 * T + 1) (by positivity)).trans_eq ?_
    field_simp
  refine ⟨e, e_pos, fun {Φ} family => ?_⟩
  obtain ⟨A, A_nonneg, pace_le⟩ := family.bounded
  let Q := D₀ ^ 2 + A ^ 2
  have Q_nonneg : 0 ≤ Q := by positivity
  let F := 12 + 2 * (6 + C₁) * T + a * 2 * (48 * (2 + 8 * (Q * (2 * T + 2) + P₂)) +
    T * (48 * vol + 24 * (D₁ + A + B + 1) ^ 2 * vol))
  have F_nonneg : 0 ≤ F := by positivity
  let s := min (min 1 e) (min η (η / (2 * (F + 1))))
  have s_pos : 0 < s := by positivity
  have s_le_one : s ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  have s_le_e : s ≤ e := (min_le_left _ _).trans (min_le_right _ _)
  have s_le_η : s ≤ η := (min_le_right _ _).trans (min_le_left _ _)
  have s_sq : s ^ 2 ≤ s := pow_le_of_le_one s_pos.le s_le_one two_ne_zero
  have s_small : F * s ≤ η / 2 := by
    refine (mul_le_mul (by linarith : F ≤ F + 1) ((min_le_right _ _).trans (min_le_right _ _))
      s_pos.le (by positivity)).trans_eq ?_
    field_simp
  obtain ⟨N', course, near⟩ := courses s s_pos
  have value_le (t : ℝ) (t_mem : t ∈ Icc 0 T) (x : ℝ³) : |course.value t x| ≤ B :=
    (near.value_le t t_mem x).trans (le_max_left _ _)
  have near_value (t : ℝ) (t_mem : t ∈ Icc 0 T) :
      ∫ x, (course.value t x - (p t).fst x) ^ 2 ∂device.volume ≤ η := by
    obtain ⟨field, pair⟩ := course.exists_test_value t
    have same : ∫ x, (course.value t x - (p t).fst x) ^ 2 ∂device.volume =
        ‖(course.state t - p t).fst‖ ^ 2 := by
      rw [norm_sq_eq_integral]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (course.state t).fst (p t).fst, field.memLp.coeFn_toLp]
        with x difference value
      have value : (course.state t).fst x = course.value t x := by rw [← pair]; exact value
      refine Eq.trans ?_ (congrArg (‖·‖ ^ 2) difference.symm)
      rw [Pi.sub_apply, value, Real.norm_eq_abs, sq_abs]
    rw [same]
    exact ((pow_le_pow_left₀ (norm_nonneg _) (near.near t t_mem) 2).trans s_sq).trans s_le_η
  refine ⟨course.value, course.continuous_value, fun t t_mem x => (value_le t t_mem x).trans ?_,
    near_value, ?_⟩
  · have : 0 ≤ 16 * (B + 1) ^ 2 * a := by positivity
    simp only [C]
    linarith
  -- what is off at each time
  let K (t : ℝ) : ℝ := ‖course.rate t + course.current t - E t‖ ^ 2
  let R (t : ℝ) : ℝ := ‖course.state t - p t‖ ^ 2
  let G (t : ℝ) : ℝ := 2 * K t + 16 * Q * R t + 8 * s ^ 2 * ‖p t‖ ^ 2 +
    (16 * Q * s ^ 2 + 32 * M ^ 2 * e ^ 2)
  let H (t : ℝ) : ℝ := 0 * K t + 4 * R t + 2 * ‖p t‖ ^ 2 + (4 + vol)
  let small : ℝ := 48 * s * vol + 24 * ((D₁ + A + B + 1) * s) ^ 2 * vol
  have small_nonneg : 0 ≤ small := by positivity
  have time_finite : IsFiniteMeasure (MeasureTheory.volume.restrict (Icc 0 T)) := inferInstance
  have state_square : MemLp course.state 2 (MeasureTheory.volume.restrict (Icc 0 T)) := by
    obtain ⟨L, L_le⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc 0 T)
      course.continuous_state.continuousOn
    exact .of_bound course.continuous_state.aestronglyMeasurable L
      ((ae_restrict_mem measurableSet_Icc).mono L_le)
  have K_on : IntegrableOn K (Icc 0 T) :=
    ((course.memLp_drive T).sub signal.drive_square).integrable_norm_pow two_ne_zero
  have R_on : IntegrableOn R (Icc 0 T) :=
    (state_square.sub signal.square).integrable_norm_pow two_ne_zero
  have p_on : IntegrableOn (fun t => ‖p t‖ ^ 2) (Icc 0 T) :=
    signal.square.integrable_norm_pow two_ne_zero
  have const_on (c : ℝ) : IntegrableOn (fun _ : ℝ => c) (Icc 0 T) := integrable_const c
  obtain ⟨G_on, G_eq⟩ := integrable_and_integral_combination T_pos.le K_on R_on p_on 2 (16 * Q)
    (8 * s ^ 2) (16 * Q * s ^ 2 + 32 * M ^ 2 * e ^ 2)
  obtain ⟨H_on, H_eq⟩ := integrable_and_integral_combination T_pos.le K_on R_on p_on 0 4 2 (4 + vol)
  have K_total : ∫ t in 0..T, K t ≤ s := near.near_drive
  have R_total : ∫ t in 0..T, R t ≤ s := near.near_slope
  have G_total : ∫ t in 0..T, G t ≤ 2 * s + 8 * (Q * (2 * T + 2) * s + P₂ * s +
      4 * M ^ 2 * T * e ^ 2) := by
    refine G_eq.trans_le ?_
    have h₂ := mul_le_mul_of_nonneg_left R_total Q_nonneg
    have h₃ := mul_le_mul_of_nonneg_left s_sq (mul_nonneg Q_nonneg T_pos.le)
    have h₄ := mul_le_mul_of_nonneg_right s_sq P₂_nonneg
    linarith
  have H_total : ∫ t in 0..T, H t ≤ 4 * T + 4 + 2 * P₂ + T * vol :=
    H_eq.trans_le (by linarith)
  -- no short time has much of the weights
  obtain ⟨δ₇, δ₇_pos, H_steady⟩ := Metric.uniformContinuousOn_iff_le.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous
      (intervalIntegral.continuousOn_primitive_interval (a := 0) (b := T)
        (by rwa [uIcc_of_le T_pos.le] : IntegrableOn H (uIcc 0 T)))) (η / (96 * a + 1))
          (by positivity)
  obtain ⟨δ₁, δ₁_pos, fine⟩ := course.exists_isFineFor apart bounded few closed value_le family
    A_nonneg pace_le signal.continuous_𝒟 s_pos s_pos
  obtain ⟨δ₂, δ₂_pos, u_steady⟩ := Metric.uniformContinuousOn_iff_le.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous signal.continuous_u) e e_pos
  obtain ⟨δ₃, δ₃_pos, 𝒟_steady⟩ := Metric.uniformContinuousOn_iff_le.mp
    (compact.uniformContinuousOn_of_continuous signal.continuous_𝒟) s s_pos
  obtain ⟨δ₄, δ₄_pos, state_steady⟩ := Metric.uniformContinuousOn_iff_le.mp
    ((isCompact_Icc (a := 0) (b := T)).uniformContinuousOn_of_continuous
      course.continuous_state.continuousOn) s s_pos
  obtain ⟨δ₆, δ₆_pos, mouths_steady⟩ := course.exists_steady_mouths apart bounded s_pos
  obtain ⟨δ₈, δ₈_pos, flux_still⟩ := course.exists_isStillBeside_fluxOver
  let δ₅ : ℝ := min (min (1 / 32) (1 / (8 * (C₀ + 1)))) δ₆
  have δ₅_pos : 0 < δ₅ := by positivity
  refine ⟨min (min (min δ₁ δ₅) (min δ₂ (min δ₃ δ₄))) (min δ₇ δ₈), by positivity,
    fun {g o P held behind Δt N} h_pos h_le laid rest_le backs Δt_pos Δt_le ends => ?_⟩
  have Δt_le₇ := Δt_le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have h_le₈ := h_le.trans ((min_le_right _ _).trans (min_le_right _ _))
  replace h_le := h_le.trans (min_le_left _ _)
  replace rest_le := rest_le.trans (min_le_left _ _)
  replace Δt_le := Δt_le.trans (min_le_left _ _)
  have h_le₁ := h_le.trans ((min_le_left _ _).trans (min_le_left _ _))
  have Δt_le₅ : Δt ≤ δ₅ := Δt_le.trans ((min_le_left _ _).trans (min_le_right _ _))
  have h_le₆ := h_le.trans ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have rest_le₆ := rest_le.trans ((min_le_left _ _).trans ((min_le_right _ _).trans
    (min_le_right _ _)))
  have shorter : Δt ≤ 1 / 32 := Δt_le₅.trans ((min_le_left _ _).trans (min_le_left _ _))
  have short : Δt ≤ 1 / 2 := shorter.trans (by norm_num)
  have slow : C₀ * Δt ≤ 1 / 8 := by
    have := Δt_le₅.trans ((min_le_left _ _).trans (min_le_right _ _))
    rw [le_div_iff₀ (by positivity)] at this
    linarith
  have Δt_le₂ : Δt ≤ δ₂ := Δt_le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have Δt_le₃ : Δt ≤ δ₃ :=
    Δt_le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have Δt_le₄ : Δt ≤ δ₄ :=
    Δt_le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  let over (f : ℝ → ℝ) (n : ℕ) : ℝ := ∫ t in (n * Δt)..((n + 1 : ℕ) * Δt), f t
  have ordered (n : ℕ) : (n : ℝ) * Δt ≤ (n + 1 : ℕ) * Δt :=
    mul_le_mul_of_nonneg_right (by simp) Δt_pos.le
  have over_nonneg {f : ℝ → ℝ} (nonneg : ∀ t, 0 ≤ f t) (n : ℕ) : 0 ≤ over f n :=
    intervalIntegral.integral_nonneg (ordered n) fun t _ => nonneg t
  have K_nonneg (t : ℝ) : 0 ≤ K t := sq_nonneg _
  have R_nonneg (t : ℝ) : 0 ≤ R t := sq_nonneg _
  have G_nonneg (t : ℝ) : 0 ≤ G t := by
    have := K_nonneg t
    have := R_nonneg t
    positivity
  have H_nonneg (t : ℝ) : 0 ≤ H t := by
    have := R_nonneg t
    positivity
  refine ⟨fun n => 96 * a * over H n,
    fun n => 2 * (6 * over K n + (6 + C₁) * s * Δt + a * (48 * over G n + Δt * small)),
    fun n => mul_nonneg (by positivity) (over_nonneg H_nonneg n), fun n => ?_, fun n n_lt => ?_,
    ?_, ?_, fun n n_lt ψ ψ_mem test test_near {grid D U lam c c' m f F kept made
      b b' γ X Y Z} carrying between exchanged step source pace extra => ?_⟩
  · have := over_nonneg K_nonneg n
    have := over_nonneg G_nonneg n
    positivity
  · have first : (n : ℝ) * Δt ∈ Icc 0 T := ⟨by positivity, (mul_le_mul_of_nonneg_right
      (by exact_mod_cast n_lt.le) Δt_pos.le).trans ends⟩
    have last : ((n + 1 : ℕ) : ℝ) * Δt ∈ Icc 0 T := ⟨by positivity, (mul_le_mul_of_nonneg_right
      (by exact_mod_cast n_lt) Δt_pos.le).trans ends⟩
    have on (t : ℝ) (t_mem : t ∈ Icc 0 T) : IntervalIntegrable H MeasureTheory.volume 0 t :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le t_mem.1).mpr
        (H_on.mono_set (Icc_subset_Icc_right t_mem.2))
    rw [← uIcc_of_le T_pos.le] at first last
    have near := H_steady _ last _ first (by
      rw [Real.dist_eq, ← sub_mul]
      push_cast
      rw [add_sub_cancel_left, one_mul, abs_of_pos Δt_pos]
      exact Δt_le₇)
    rw [uIcc_of_le T_pos.le] at first last
    rw [Real.dist_eq, intervalIntegral.integral_interval_sub_left (on _ last) (on _ first)] at near
    have small : over H n ≤ η / (96 * a + 1) := (le_abs_self _).trans near
    refine (mul_le_mul (by linarith : 96 * a ≤ 96 * a + 1) small (over_nonneg H_nonneg n)
      (by positivity)).trans_eq (mul_div_cancel₀ _ (by positivity))
  · rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left ((sum_steps_le H_nonneg H_on Δt_pos ends).trans H_total)
      (by positivity)
  · exact sum_small_le (Finset.range N) (by positivity) s_pos.le a_nonneg
      ((sum_steps_le K_nonneg K_on Δt_pos ends).trans K_total)
      ((sum_steps_le G_nonneg G_on Δt_pos ends).trans G_total) (by rw [Finset.card_range]) ends
      small_nonneg T_pos.le vol_nonneg s_sq rfl rfl s_small e_small
  -- one step
  have n_mem : (n : ℝ) * Δt ∈ Icc 0 T :=
    ⟨by positivity, (mul_le_mul_of_nonneg_right (by exact_mod_cast n_lt.le) Δt_pos.le).trans ends⟩
  have next_mem : ((n + 1 : ℕ) : ℝ) * Δt ∈ Icc 0 T :=
    ⟨by positivity, (mul_le_mul_of_nonneg_right (by exact_mod_cast n_lt) Δt_pos.le).trans ends⟩
  have step_eq : ((n + 1 : ℕ) : ℝ) * Δt - n * Δt = Δt := by
    push_cast
    ring
  have later : (n : ℝ) * Δt < (n + 1 : ℕ) * Δt := by linarith
  have during {t : ℝ} (t_mem : t ∈ Icc ((n : ℝ) * Δt) ((n + 1 : ℕ) * Δt)) : t ∈ Icc 0 T :=
    ⟨n_mem.1.trans t_mem.1, t_mem.2.trans next_mem.2⟩
  have since {t : ℝ} (t_mem : t ∈ Icc ((n : ℝ) * Δt) ((n + 1 : ℕ) * Δt)) :
      dist ((n : ℝ) * Δt) t ≤ Δt := by
    rw [dist_comm, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr t_mem.1)]
    linarith [t_mem.2]
  have before {t : ℝ} (t_mem : t ∈ Icc ((n : ℝ) * Δt) ((n + 1 : ℕ) * Δt)) :
      dist (((n + 1 : ℕ) : ℝ) * Δt) t ≤ Δt := by
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr t_mem.2)]
    linarith [t_mem.1]
  have briefly {f : ℝ → device.SoluteField}
      (square : MemLp f 2 (MeasureTheory.volume.restrict (Icc 0 T))) :
      MemLp f 2 (MeasureTheory.volume.restrict (Icc ((n : ℝ) * Δt) ((n + 1 : ℕ) * Δt))) :=
    square.mono_measure (Measure.restrict_mono (fun t t_mem => during t_mem) le_rfl)
  have within {f : ℝ → ℝ} (on : IntegrableOn f (Icc 0 T)) : IntervalIntegrable f
      MeasureTheory.volume ((n : ℝ) * Δt) ((n + 1 : ℕ) * Δt) := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le (ordered n)]
    exact on.mono_set fun t t_mem => during t_mem
  have slowed (x : ℝ³) (x_mem : x ∈ device.Ω) : |𝒟 (n * Δt) x| ≤ D₀ :=
    D₀_le (n * Δt, x) ⟨n_mem, subset_closure x_mem⟩
  have continuous_𝒟 : ContinuousOn (𝒟 (n * Δt)) (closure device.Ω) :=
    signal.continuous_𝒟.comp (f := fun x : ℝ³ => ((n : ℝ) * Δt, x)) (by fun_prop)
      fun x x_mem => ⟨n_mem, x_mem⟩
  have grid_fine := fine h_pos h_le₁ _ n_mem _ next_mem _ _ later ψ ψ_mem
  rw [near.at_level _ next_mem] at grid_fine
  obtain ⟨passed, changed⟩ := mouths_steady laid h_pos h_le₆ backs carrying.laid.back rest_le₆ _ _
    later (step_eq.trans_le (Δt_le₅.trans (min_le_right _ _)))
  have error := course.sqError_le (X := X) apart bounded laid h_pos backs (flux_still g h_le₈ _ _)
    later (by rwa [step_eq]) grid_fine s_le_one continuous_𝒟 test.smooth.continuous
    (briefly signal.drive_square) (briefly (course.memLp_drive T)) carrying.laid α_pos
    carrying.least carrying.most carrying.lam_nonneg zero_le_one carrying.conserves carrying.near
    carrying.still C₀_nonneg (by rwa [step_eq]) between (by rwa [step_eq]) (by rwa [step_eq]) extra
    (by rwa [step_eq]) pace passed changed
  have mismatch := course.integral_mismatch_sq_le later (continuous_𝒟.mono subset_closure)
    slowed (ν := s) (𝒟' := 𝒟) (fun t t_mem x x_mem => by
      have := 𝒟_steady (n * Δt, x) ⟨n_mem, subset_closure x_mem⟩ (t, x)
        ⟨during t_mem, subset_closure x_mem⟩
        (by simpa [Prod.dist_eq, δ₃_pos.le] using (since t_mem).trans Δt_le₃)
      rwa [Real.dist_eq] at this) test (pace_le ψ ψ_mem) (briefly signal.square)
    (briefly signal.drive_square) (briefly (course.memLp_drive T))
    (fun t t_mem => signal.le t (during t_mem))
    (by filter_upwards [signal.carries] with t flux t_mem using flux (during t_mem))
    (by filter_upwards [signal.levels] with t level t_mem using level (during t_mem))
    (e := 2 * e) fun t t_mem => by
      have := u_steady _ n_mem _ (during t_mem) ((since t_mem).trans Δt_le₂)
      rw [dist_eq_norm] at this
      have := (Device.norm_pace_le (u (n * Δt) - u t)).trans this
      change ‖(u (n * Δt)).fst - (u t).fst‖ ≤ e at this
      exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (by linarith)
  have moved {t : ℝ} (t_mem : t ∈ Icc ((n : ℝ) * Δt) ((n + 1 : ℕ) * Δt)) :
      ‖course.state ((n + 1 : ℕ) * Δt) - p t‖ ^ 2 ≤ 2 * s ^ 2 + 2 * R t := by
    have := state_steady _ next_mem _ (during t_mem) ((before t_mem).trans Δt_le₄)
    rw [dist_eq_norm] at this
    have total := (norm_sub_le_norm_sub_add_norm_sub (course.state ((n + 1 : ℕ) * Δt))
      (course.state t) (p t)).trans (add_le_add_left this _)
    have squared := pow_le_pow_left₀ (norm_nonneg _) total 2
    simp only [R]
    linarith [sq_nonneg (s - ‖course.state t - p t‖)]
  have rest_le : Δt * ∫ x in device.Ω, ‖FluidGrid.mismatch (𝒟 (n * Δt))
      (course.value ((n + 1 : ℕ) * Δt)) ψ (course.fluxOver (n * Δt) ((n + 1 : ℕ) * Δt)) x‖ ^ 2 ≤
        over G n := by
    rw [step_eq] at mismatch
    refine mismatch.trans (intervalIntegral.integral_mono_on later.le ?_ (within G_on)
      fun t t_mem => ?_)
    · have moved_on := ((memLp_const (course.state ((n + 1 : ℕ) * Δt))).sub
        signal.square).integrable_norm_pow two_ne_zero
      exact within ((K_on.const_mul 2).add ((((moved_on.const_mul Q).add
        (p_on.const_mul (s ^ 2))).add (const_on (M ^ 2 * (2 * e) ^ 2))).const_mul 8))
    · have := mul_le_mul_of_nonneg_left (moved t_mem) Q_nonneg
      simp only [G, K]
      linarith
  have slope_le : Δt * (∫ x in device.Ω,
      ‖∇ (course.value ((n + 1 : ℕ) * Δt)) x‖ ^ 2 + s) ≤ over H n := by
    obtain ⟨field, pair⟩ := course.exists_test_value ((n + 1 : ℕ) * Δt)
    have whole := field.memLp_gradient.integrable_norm_pow two_ne_zero
    have square : IntegrableOn (fun x => ‖∇ (course.value ((n + 1 : ℕ) * Δt)) x‖ ^ 2) device.Ω :=
      whole.mono_measure device.restrict_le_volume
    have total : ∫ x in device.Ω, (‖∇ (course.value ((n + 1 : ℕ) * Δt)) x‖ ^ 2 + s) ≤
        ‖course.state ((n + 1 : ℕ) * Δt)‖ ^ 2 + vol := by
      rw [integral_add square (integrableOn_const bounded.measure_lt_top.ne), setIntegral_const,
        smul_eq_mul]
      refine add_le_add ?_ (mul_le_of_le_one_right vol_nonneg s_le_one)
      have slope : ∫ x in device.Ω, ‖∇ (course.value ((n + 1 : ℕ) * Δt)) x‖ ^ 2 ≤
          ‖(course.state ((n + 1 : ℕ) * Δt)).snd‖ ^ 2 := by
        rw [← pair]
        exact (integral_mono_measure device.restrict_le_volume (.of_forall fun _ => sq_nonneg _)
          whole).trans_eq (norm_sq_toLp field.memLp_gradient).symm
      refine slope.trans ?_
      exact pow_le_pow_left₀ (norm_nonneg _) (WithLp.norm_snd_le _ _) 2
    have constant : over (fun _ => ‖course.state ((n + 1 : ℕ) * Δt)‖ ^ 2 + vol) n =
        Δt * (‖course.state ((n + 1 : ℕ) * Δt)‖ ^ 2 + vol) := by
      simp only [over]
      rw [intervalIntegral.integral_const, smul_eq_mul, step_eq]
    refine (mul_le_mul_of_nonneg_left total Δt_pos.le).trans (constant.symm.trans_le
      (intervalIntegral.integral_mono_on later.le intervalIntegrable_const (within H_on)
        fun t t_mem => ?_))
    have both := pow_le_pow_left₀ (norm_nonneg _)
      (norm_le_norm_sub_add (course.state ((n + 1 : ℕ) * Δt)) (p t)) 2
    have := moved t_mem
    simp only [H]
    linarith [sq_nonneg (‖course.state ((n + 1 : ℕ) * Δt) - p t‖ - ‖p t‖)]
  rw [step_eq] at error
  have V_pos : 0 < ∏ a, g.h a := Finset.prod_pos fun a _ => h_pos a
  exact parts_le (FluidGrid.sqError_nonneg h_pos _ _ _) (FluidGrid.sqError_nonneg h_pos _ _ _)
    (le_trans (by positivity) source)
    (le_trans (by positivity) pace) (le_trans (by positivity) extra)
    (over_nonneg K_nonneg n) (over_nonneg G_nonneg n)
    (over_nonneg H_nonneg n) small_nonneg B_nonneg a_nonneg s_pos.le C₁_nonneg Δt_pos short le_rfl
    rfl rest_le slope_le le_rfl le_rfl error

end Device

end MicroSimulator
