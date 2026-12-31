module

public import MicroSimulator.Coupling.Corners.SignalError /- IsDrivenSignal, exists_error_le -/
public import MicroSimulator.Transport.Scheme.Jacobi /- existsUnique_isBackwardEuler -/

/-!
# A run that is fed what the signal is

What cells take up of a signal follows the signal in its amount, and not in the mean square, where
little of it is left. The error of a run at a corner is known in the mean square alone. So the two
are compared by way of a third course, the *companion* of the run. It takes the same steps on the
same grid, in the same velocities, but what is made of it in a step is what is made of the signal of
the model, on the mean over the step and over each site. Its error is then only that of the flow, of
the diffusivity, and of the scheme, `Device.IsDrivenSignal.exists_companion`.
-/

@[expose] public section

open MeasureTheory Set
open MicroSimulator.Lattice (Direction)

namespace MicroSimulator.Device

variable {σ : Type*}

/-- **A run has a companion** that is fed what the signal is. For every `η` there is an `e`, such
that for each family of test velocities there are smooth fields `φ` near the signal, and a `d₀`. A
run with a spacing and a step of at most `d₀` has velocities that are off by `Y` from the means of
test velocities within `e` of the flow, and diffusivities that are off by `γ`. Its companion `C`
starts at the means of `φ`. What it adds in a step to the mean square of its error is the share of
the time that belongs to that and to `Y`, a small amount `w`, and an amount in proportion to `γ²`,
by weights `ω` that are small and whose sum has a bound. The levels `B'` of the companion in the
reservoirs step beside its concentrations, as the run steps its own, and keep the same shares. A
flux `F` that the run adds between its sites is given to the companion too, and enters by the sum
`Z` of its squares. -/
theorem IsDrivenSignal.exists_companion {device : Device σ} {axis : σ → Fin 3} {T M : ℝ}
    {level : ℝ → σ → ℝ} {u : ℝ → device.VelocityField} {𝒟 : ℝ → ℝ³ → ℝ}
    {p E : ℝ → device.SoluteField} (signal : device.IsDrivenSignal T M level u 𝒟 p E)
    (tight : device.IsTight) (apart : device.reservoirs.AreApart)
    (allowed : ∀ level, (device.solutes level).Nonempty) (bounded : Bornology.IsBounded device.Ω)
    (few : {i | (device.port i).Nonempty}.Finite) (closed : ∀ i, IsCompact (device.port i))
    (T_pos : 0 < T) {α D₁ C₀ : ℝ} (α_pos : 0 < α) (C₀_nonneg : 0 ≤ C₀) :
    ∃ C ≥ 0, ∃ Θ ≥ 0, ∀ η > 0, ∃ e > 0, ∀ {Φ : Set (ℝ³ → ℝ³)}, device.IsTestFamily Φ →
      ∃ φ : ℝ → ℝ³ → ℝ, (∀ t, Continuous (φ t)) ∧ (∀ t ∈ Icc 0 T, ∀ x, |φ t x| ≤ C) ∧
        (∀ t ∈ Icc 0 T, ∫ x, (φ t x - (p t).fst x) ^ 2 ∂device.volume ≤ η) ∧
        ∃ d₀ > 0, ∀ {g : FluidGrid ℝ} {o : ℝ³} {P : σ → ℝ} {held : g.shape.Face → ℝ}
          {behind : g.FluidSite → Direction → Behind g.FluidSite σ} {Δt : ℝ} {N : ℕ}
          {grid : ℕ → TransportGrid g.FluidSite} {D : ℕ → g.FluidSite → Direction → ℝ}
          {U : ℕ → g.shape.Face → ℝ} {lam : ℕ → g.FluidSite → ℝ} {γ Y Z : ℕ → ℝ}
          {F : ℕ → g.FluidSite → Direction → ℝ} {kept : ℕ → ℕ → ℝ},
          (∀ a, 0 < g.h a) → ∑ a, g.h a ≤ d₀ → g.IsLaidOver o device axis P held →
            MeasureTheory.volume.real (device.Ω \ g.filled o) ≤ d₀ → g.Backs o device behind →
              0 < Δt → Δt ≤ d₀ → N * Δt ≤ T →
              (∀ n < N, g.IsCarrying o behind (𝒟 (n * Δt)) α D₁ (γ n) (grid n) (D n) (U n)
                (lam n)) →
              (∀ n < N, IsSpared device.reservoirs.behind behind device.reservoirs.held
                (fun j => device.reservoirs.size j) (∏ a, g.h a) C₀ (D n) g.h
                  (g.sideVelocity (U n)) Δt (kept n)) →
              (∀ n < N, ∀ j ∈ device.reservoirs.held, 0 < kept n j) →
              (∀ n < N, ∃ ψ ∈ Φ, ∃ test : device.IsTestVelocity ψ,
                ‖test.toMotion.fst - (u (n * Δt)).fst‖ ≤ e ∧
                  (∏ a, g.h a) * ∑ x, (U n x - g.faceMean o (fun a x => ψ x a) x) ^ 2 ≤ Y n) →
              (∀ n < N, IsBetween behind (F n)) →
              (∀ n < N, (∏ a, g.h a) * ∑ i, ∑ d, F n i d ^ 2 ≤ Z n) →
              ∃ (C' : ℕ → g.FluidSite → ℝ) (B' : ℕ → ℕ → ℝ) (ω w : ℕ → ℝ),
                (∀ i, C' 0 i = g.siteMean o (φ 0) i) ∧
                (∀ j, B' 0 j = φ 0 (device.reservoirs.mouth j)) ∧
                (∀ n, 0 ≤ ω n) ∧ (∀ n, 0 ≤ w n) ∧
                (∀ n < N, ω n ≤ η) ∧
                ∑ n ∈ Finset.range N, ω n ≤ Θ ∧ ∑ n ∈ Finset.range N, w n ≤ η ∧
                ∀ n < N, (grid n).IsBackwardEuler Δt (C' n)
                  (fun i => g.siteMean o (⨍ t in (n * Δt)..((n + 1 : ℕ) * Δt), E t).fst i +
                    lam n i * g.siteMean o (φ ((n + 1 : ℕ) * Δt)) i + ∑ d, F n i d / g.h d.1 +
                      ∑ d, sideFeed (D n i) g.h (g.sideVelocity (U n) i)
                        (portLevel device.reservoirs.behind (level ((n + 1 : ℕ) * Δt)) (B' n))
                          (behind i) d) (C' (n + 1)) ∧
                  (∀ j ∈ device.reservoirs.held, B' (n + 1) j = kept n j * (B' n j -
                    Δt * takenFrom device.reservoirs.behind behind
                      (fun j => device.reservoirs.size j) (∏ a, g.h a) (D n) g.h
                        (g.sideVelocity (U n)) (C' (n + 1)) (B' n) j +
                    Δt * (⨍ t in (n * Δt)..((n + 1 : ℕ) * Δt), E t).fst
                      (device.reservoirs.mouth j)) +
                    (1 - kept n j) * φ ((n + 1 : ℕ) * Δt) (device.reservoirs.mouth j)) ∧
                  g.sqError o device (φ ((n + 1 : ℕ) * Δt)) (C' (n + 1)) (B' (n + 1)) ≤
                    (1 + C * Δt) * g.sqError o device (φ (n * Δt)) (C' n) (B' n) +
                      C * Δt * (Y n + Z n) + ω n * γ n ^ 2 + w n := by
  obtain ⟨C, C_nonneg, Θ, Θ_nonneg, errors⟩ := signal.exists_error_le (D₁ := D₁) (axis := axis)
    tight apart allowed bounded few closed T_pos α_pos C₀_nonneg
  refine ⟨C, C_nonneg, Θ, Θ_nonneg, fun η η_pos => ?_⟩
  obtain ⟨e, e_pos, courses⟩ := errors η η_pos
  refine ⟨e, e_pos, fun {Φ} family => ?_⟩
  obtain ⟨φ, continuous, φ_le, near, d₀, d₀_pos, steps⟩ := courses family
  refine ⟨φ, continuous, φ_le, near, d₀, d₀_pos, fun {g o P held behind Δt N grid D U lam γ Y
    Z F kept} h_pos h_le laid rest_le backs Δt_pos Δt_le ends carrying spared kept_pos
    velocities passed extra => ?_⟩
  obtain ⟨ω, w, ω_nonneg, w_nonneg, ω_le, ω_sum, w_sum, step⟩ :=
    steps h_pos h_le laid rest_le backs Δt_pos Δt_le ends
  let mean (n : ℕ) : ℝ³ → ℝ := (⨍ t in (n * Δt)..((n + 1 : ℕ) * Δt), E t).fst
  let made (n : ℕ) (i : g.FluidSite) : ℝ :=
    g.siteMean o (mean n) i + lam n i * g.siteMean o (φ ((n + 1 : ℕ) * Δt)) i
  let fed (n : ℕ) (b : ℕ → ℝ) (i : g.FluidSite) : ℝ := made n i + ∑ d, F n i d / g.h d.1 +
    ∑ d, sideFeed (D n i) g.h
    (g.sideVelocity (U n) i) (portLevel device.reservoirs.behind (level ((n + 1 : ℕ) * Δt)) b)
      (behind i) d
  choose next next_step using fun (n : ℕ) (c : g.FluidSite → ℝ) (b : ℕ → ℝ) =>
    ((grid n).existsUnique_isBackwardEuler Δt_pos.le c (fed n b)).exists
  let taken (n : ℕ) := takenFrom device.reservoirs.behind behind
    (fun j => device.reservoirs.size j) (∏ a, g.h a) (D n) g.h (g.sideVelocity (U n))
  let after (n : ℕ) (now : (g.FluidSite → ℝ) × (ℕ → ℝ)) : (g.FluidSite → ℝ) × (ℕ → ℝ) :=
    (next n now.1 now.2, fun j => kept n j * (now.2 j -
      Δt * taken n (next n now.1 now.2) now.2 j + Δt * mean n (device.reservoirs.mouth j)) +
        (1 - kept n j) * φ ((n + 1 : ℕ) * Δt) (device.reservoirs.mouth j))
  let run (n : ℕ) : (g.FluidSite → ℝ) × (ℕ → ℝ) := n.rec
    (fun i => g.siteMean o (φ 0) i, fun j => φ 0 (device.reservoirs.mouth j)) after
  refine ⟨fun n => (run n).1, fun n => (run n).2, ω, w, fun _ => rfl, fun _ => rfl, ω_nonneg,
    w_nonneg, ω_le, ω_sum, w_sum, fun n n_lt =>
      ⟨next_step n (run n).1 (run n).2, fun j _ => rfl, ?_⟩⟩
  obtain ⟨ψ, ψ_mem, test, test_near, pace⟩ := velocities n n_lt
  -- what the companion is fed makes up for what it does not keep
  let given (j : ℕ) : ℝ := mean n (device.reservoirs.mouth j) +
    (1 - kept n j) / (kept n j * Δt) * φ ((n + 1 : ℕ) * Δt) (device.reservoirs.mouth j)
  have added := step n n_lt ψ ψ_mem test test_near (carrying n n_lt) (c := (run n).1)
    (c' := (run (n + 1)).1) (m := made n) (f := 0) (X := 0) (b := (run n).2) (b' := (run (n + 1)).2)
    (kept := kept n) (made := given) (passed n n_lt) { spared n n_lt with
      step := fun j j_mem => ?_ } (fun i => ?_) ?_ pace (extra n n_lt)
  · simpa using added
  · have kept_ne := (kept_pos n n_lt j j_mem).ne'
    change kept n j * ((run n).2 j - Δt * taken n (run (n + 1)).1 (run n).2 j +
      Δt * mean n (device.reservoirs.mouth j)) + (1 - kept n j) * _ =
        kept n j * ((run n).2 j - Δt * taken n (run (n + 1)).1 (run n).2 j + Δt * given j)
    simp only [given]
    field_simp
    ring
  · have solved := next_step n (run n).1 (run n).2 i
    rw [div_eq_iff Δt_pos.ne']
    change (run (n + 1)).1 i - Δt * (grid n).rate (run (n + 1)).1 0 i =
      (run n).1 i + Δt * fed n (run n).2 i at solved
    have split (f : g.FluidSite → ℝ) : (grid n).rate (run (n + 1)).1 f i =
        (grid n).rate (run (n + 1)).1 0 i + f i := by simp [TransportGrid.rate]
    rw [split, Pi.zero_apply]
    simp only [fed] at solved
    change (run (n + 1)).1 i - (run n).1 i = _
    linarith
  · refine (congrArg₂ (· + ·) (?_ : _ = (0 : ℝ)) (Finset.sum_eq_zero fun j j_mem => ?_)).trans_le
      (add_zero _).le
    · simp [made, mean]
    · have kept_ne := (kept_pos n n_lt j j_mem).ne'
      have none : kept n j * (given j - mean n (device.reservoirs.mouth j)) -
          (1 - kept n j) / Δt * φ ((n + 1 : ℕ) * Δt) (device.reservoirs.mouth j) = 0 := by
        simp only [given]
        field_simp
        ring
      change (device.reservoirs.size j : ℝ) * (_ - _) ^ 2 = 0
      rw [show kept n j * (given j - (⨍ t in (n * Δt)..((n + 1 : ℕ) * Δt), E t).fst
        (device.reservoirs.mouth j)) - (1 - kept n j) / Δt * φ ((n + 1 : ℕ) * Δt)
          (device.reservoirs.mouth j) = 0 from none]
      ring

end MicroSimulator.Device
