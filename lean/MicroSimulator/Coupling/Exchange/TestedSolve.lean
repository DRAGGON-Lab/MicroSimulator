module

public import MicroSimulator.Coupling.Exchange.EitherFlow /- Grip, Balances -/
public import MicroSimulator.Flow.Ports.Pressures /- exists_resolved_pressures_le -/

/-!
# What the tests of a solver ensure

A solver puts a flow together from solves that it tests one by one, before it knows by which
pressures the ports carry the speeds that they state. What these tests ensure of the whole is
therefore in proportion to the pressures: what it leaves of the forces and brings in amiss to
their sum, and what it loses to the square of it, `FluidGrid.IsTested`.

The conditions under which a solve converges ask for errors that are small whatever the pressures
are. In a device that suits its flow the two are the same. The pressures have one bound on every
fine grid, and so all that a tested solve is off by goes to zero with the tolerance of the tests,
`Grip.exists_tested_le`.
-/

@[expose] public section

open MeasureTheory Set Matrix

namespace MicroSimulator

variable {σ : Type*} {device : Device σ} {axis : σ → Fin 3} {T : Finset σ}

/-- **A flow whose solves have passed their tests** with the tolerance `δ`. The ports of `T` hold
the pressures `P` that bring in what is `asked`, and the others what is `stated`. -/
structure FluidGrid.IsTested (g : FluidGrid ℝ) (grip : Grip) (o : ℝ³) (device : Device σ)
    (T : Finset σ) (stated asked : σ → ℝ) (drag : g.shape.Sites → ℝ)
    (push : Fin 3 → g.shape.Sites → ℝ) (held : g.shape.Face → ℝ) (δ : ℝ) (P : σ → ℝ)
    (U : g.shape.Face → ℝ) (Q : g.shape.Sites → ℝ) : Prop where
  /-- the solve finds no flow where the grid carries none -/
  idle : ∀ x, g.carries x = false → U x = 0
  /-- the forces balance but for a share of the pressures -/
  balance : match grip with
    | .clings => ∀ x, g.carries x → |(g.A (g.meanBeside drag) *ᵥ U + g.G *ᵥ Q) x -
        (g.force 0 held 0 x + g.meanBeside (push x.1) x)| ≤ δ * (1 + ∑ i ∈ T, |P i|)
    | .slips gap => ∃ γ : g.shape.Sites → ℝ,
        (∀ t, g.fluid t → ∀ x ∈ g.tile o t, |γ t - gap x| ≤ δ) ∧
          ∀ x, g.carries x → |g.halvesBeside (γ + drag) x * U x + (g.G *ᵥ Q) x -
            (g.force 0 held 0 x + g.halvesBeside (push x.1) x)| ≤ δ * (1 + ∑ i ∈ T, |P i|)
  /-- the other ports hold what they state -/
  holds : ∀ i ∉ T, |P i - stated i| ≤ δ
  /-- these bring in what is asked, but for such a share -/
  brings : ∀ i ∈ T, |g.inflow o device i U - asked i| ≤ δ * (1 + ∑ i ∈ T, |P i|)
  /-- what is lost counts by the pressures twice -/
  leaks : g.leak U Q ≤ δ * (1 + ∑ i ∈ T, |P i|) ^ 2

/-- **What the walls admit, smooth velocities bring in.** If through each port of `T` alone, of
those in `T`, a motion gets in that the walls admit, so does a limit of test velocities. -/
theorem Grip.exists_entering [DecidableEq σ] (grip : Grip) (suits : grip.Suits device axis)
    (through : ∀ i ∈ T, ∃ V ∈ grip.motions device,
      ∀ k ∈ T, device.entering k V.fst = (Pi.single i 1 : σ → ℝ) k) (i : σ) (i_mem : i ∈ T) :
    ∃ v ∈ device.testFlows.topologicalClosure,
      ∀ k ∈ T, device.entering k v = (Pi.single i 1 : σ → ℝ) k := by
  obtain ⟨V, V_mem, enters⟩ := through i i_mem
  cases grip with
  | clings =>
    exact ⟨V.fst, Device.clinging_induction
      (P := fun V => V.fst ∈ device.testFlows.topologicalClosure)
      ((Submodule.isClosed_topologicalClosure _).preimage Device.pace.continuous)
      (fun φ test => Submodule.le_topologicalClosure _ ⟨_, ⟨φ, test, rfl⟩, rfl⟩) V_mem, enters⟩
  | slips gap =>
    exact ⟨device.inFluid V.fst, suits.1 V.fst V_mem, fun k k_mem =>
      (Device.entering_inFluid k V.fst).trans (enters k k_mem)⟩

/-- **The pressures of a tested solve have a bound** that serves for every fine grid and for all
drags, pushes, and statements of a size of at most `B`. Through each port of `T` alone, of those in
`T`, a motion gets in that the walls admit. -/
theorem Grip.exists_tested_pressures_le [DecidableEq σ] {grip : Grip}
    (suits : grip.Suits device axis)
    (few : {i | (device.port i).Nonempty}.Finite) (closed : ∀ i, IsCompact (device.port i))
    (bounded : Bornology.IsBounded device.Ω)
    (apart : ∀ i k, i ≠ k → Disjoint (device.port i) (device.port k))
    (lies : device.LiesAcross axis)
    (through : ∀ i ∈ T, ∃ V ∈ grip.motions device,
      ∀ k ∈ T, device.entering k V.fst = (Pi.single i 1 : σ → ℝ) k) {H B : ℝ} (H_pos : 0 < H)
    (B_nonneg : 0 ≤ B) :
    ∃ L ≥ 1, ∃ δ₀ > 0, ∀ {g : FluidGrid ℝ} {o : ℝ³} {stated asked P : σ → ℝ}
      {held U : g.shape.Face → ℝ} {drag Q : g.shape.Sites → ℝ}
      {push : Fin 3 → g.shape.Sites → ℝ} {δ : ℝ}, 0 ≤ δ → δ ≤ δ₀ → ∑ a, g.h a ≤ δ₀ →
        (∀ a, 0 < g.h a) → g.IsLaidOver o device axis P held →
        (grip = .clings → ∃ a, g.IsSheltered a ∧ (g.shape.dim a + 1) * g.h a ≤ H) →
        (∀ t, g.fluid t → drag t ∈ Icc 0 B) → (∀ a t, g.fluid t → |push a t| ≤ B) →
        (∀ i, |stated i| ≤ B) → (∀ i, |asked i| ≤ B) →
        g.IsTested grip o device T stated asked drag push held δ P U Q →
          1 + ∑ i ∈ T, |P i| ≤ L := by
  have entered := grip.exists_entering suits through
  have others {δ : ℝ} {stated P : σ → ℝ} (δ_le : δ ≤ 1) (stated_le : ∀ i, |stated i| ≤ B)
      (holds : ∀ i ∉ T, |P i - stated i| ≤ δ) (i : σ) (i_notMem : i ∉ T) : |P i| ≤ B + 1 := by
    have := abs_sub_abs_le_abs_sub (P i) (stated i)
    linarith [holds i i_notMem, stated_le i]
  have carried {g : FluidGrid ℝ} {o : ℝ³} {δ S : ℝ} {asked : σ → ℝ} {U : g.shape.Face → ℝ}
      (asked_le : ∀ i, |asked i| ≤ B)
      (brings : ∀ i ∈ T, |g.inflow o device i U - asked i| ≤ δ * S) (i : σ) (i_mem : i ∈ T) :
      |g.inflow o device i U| ≤ B + δ * S := by
    have := abs_sub_abs_le_abs_sub (g.inflow o device i U) (asked i)
    linarith [brings i i_mem, asked_le i]
  have left {a b c B y : ℝ} (small : |a - (b + c)| ≤ y) (c_le : |c| ≤ B) : |a - b| ≤ B + y := by
    have := abs_add_le (a - (b + c)) c
    rw [show a - (b + c) + c = a - b by ring] at this
    linarith
  cases grip with
  | clings =>
    obtain ⟨L, L_ge, δ₀, δ₀_pos, all⟩ := FluidGrid.exists_resolved_pressures_le (T := T) few closed
      bounded apart lies entered H_pos (by linarith : 0 ≤ B + 1)
    refine ⟨L, L_ge, min δ₀ 1, by positivity, fun {g o stated asked P held U drag Q push δ}
      δ_nonneg δ_le h_le h_pos laid sheltered drag_mem push_le stated_le asked_le tested => ?_⟩
    have dragged (x : g.shape.Face) : g.meanBeside drag x ∈ Icc 0 (B + 1) := by
      have mem := g.onFaces_mem le_rfl B_nonneg drag_mem .clings x
      exact ⟨mem.1, mem.2.trans (by linarith)⟩
    refine all δ_nonneg (δ_le.trans (min_le_left _ _)) (h_le.trans (min_le_left _ _)) laid h_pos
      (sheltered rfl) dragged tested.idle (fun x carries => ?_)
        (others (δ_le.trans (min_le_right _ _)) stated_le tested.holds)
          (fun i i_mem => (carried asked_le tested.brings i i_mem).trans (by linarith)) tested.leaks
    have mem := g.onFaces_mem (neg_nonpos.mpr B_nonneg) B_nonneg
      (fun t fluid => abs_le.mp (push_le x.1 t fluid)) .clings x
    exact (left (tested.balance x carries) (abs_le.mpr mem)).trans (by linarith)
  | slips gap =>
    obtain ⟨-, -, least, most, least_pos, gap_mem⟩ := suits
    let Y : ℝ := B + 1 + |most|
    have most_le := le_abs_self most
    obtain ⟨L, L_ge, δ₀, δ₀_pos, all⟩ := FluidGrid.exists_shallow_pressures_le (T := T) few closed
      bounded apart entered (half_pos least_pos) (by positivity : 0 ≤ Y)
    refine ⟨L, L_ge, min δ₀ (min 1 (least / 2)), by positivity,
      fun {g o stated asked P held U drag Q push δ} δ_nonneg δ_le h_le h_pos laid sheltered
        drag_mem push_le stated_le asked_le tested => ?_⟩
    have δ_le_one : δ ≤ 1 := δ_le.trans ((min_le_right _ _).trans (min_le_left _ _))
    have δ_le_half : δ ≤ least / 2 := δ_le.trans ((min_le_right _ _).trans (min_le_right _ _))
    have B_le : B + 1 ≤ Y := le_add_of_nonneg_right (abs_nonneg _)
    obtain ⟨γ, near, law⟩ := tested.balance
    refine all (rough := γ + drag) δ_nonneg (δ_le.trans (min_le_left _ _))
      (h_le.trans (min_le_left _ _)) laid.toFills h_pos (fun a => one_pos.trans (laid.deep a))
        (fun t fluid => ?_) tested.idle (fun x carries => ?_)
          (fun i i_notMem => (others δ_le_one stated_le tested.holds i i_notMem).trans B_le)
            (fun i i_mem => (carried asked_le tested.brings i i_mem).trans (by linarith))
              tested.leaks
    · obtain ⟨x, x_mem⟩ := closure_nonempty_iff.mp
        ⟨_, FluidGrid.placeIn_mem_closure_tile (o := o) h_pos t 0⟩
      have close := abs_le.mp (near t fluid x x_mem)
      have mem := gap_mem x (laid.inside t fluid x_mem)
      have dragged := drag_mem t fluid
      rw [Pi.add_apply]
      exact ⟨by linarith [close.1, mem.1, dragged.1], by
        simp only [Y]
        linarith [close.2, mem.2, dragged.2]⟩
    · have mem := g.onFaces_mem (neg_nonpos.mpr B_nonneg) B_nonneg
        (fun t fluid => abs_le.mp (push_le x.1 t fluid)) (.slips gap) x
      exact (left (law x carries) (abs_le.mpr mem)).trans (by linarith)

/-- **A tested solve is as near to its equations as one likes**, if the tolerance is small and the
grid is fine. What is off is at most a number times the tolerance, and this number serves for every
grid and for all drags, pushes, and statements of a size of at most `B`. Through each port of `T`
alone, of those in `T`, a motion gets in that the walls admit. -/
theorem Grip.exists_tested_le [DecidableEq σ] {grip : Grip} (suits : grip.Suits device axis)
    (few : {i | (device.port i).Nonempty}.Finite) (closed : ∀ i, IsCompact (device.port i))
    (bounded : Bornology.IsBounded device.Ω)
    (apart : ∀ i k, i ≠ k → Disjoint (device.port i) (device.port k))
    (lies : device.LiesAcross axis)
    (through : ∀ i ∈ T, ∃ V ∈ grip.motions device,
      ∀ k ∈ T, device.entering k V.fst = (Pi.single i 1 : σ → ℝ) k) {H B : ℝ} (H_pos : 0 < H)
    (B_nonneg : 0 ≤ B) :
    ∃ L ≥ 1, ∃ δ₀ > 0, ∀ {g : FluidGrid ℝ} {o : ℝ³} {stated asked P : σ → ℝ}
      {held U : g.shape.Face → ℝ} {drag Q : g.shape.Sites → ℝ}
      {push : Fin 3 → g.shape.Sites → ℝ} {δ : ℝ}, 0 ≤ δ → δ ≤ δ₀ → ∑ a, g.h a ≤ δ₀ →
        (∀ a, 0 < g.h a) → g.IsLaidOver o device axis P held →
        (grip = .clings → ∃ a, g.IsSheltered a ∧ (g.shape.dim a + 1) * g.h a ≤ H) →
        (∀ t, g.fluid t → drag t ∈ Icc 0 B) → (∀ a t, g.fluid t → |push a t| ≤ B) →
        (∀ i, |stated i| ≤ B) → (∀ i, |asked i| ≤ B) →
        g.IsTested grip o device T stated asked drag push held δ P U Q →
          g.Balances grip o drag push held (L * δ) U Q ∧
            g.IsDriven o device T stated asked P (L * δ) U ∧ g.leak U Q ≤ L * δ := by
  -- it is enough to bound the pressures
  obtain ⟨L, L_ge, δ₀, δ₀_pos, all⟩ := grip.exists_tested_pressures_le suits few closed
    bounded apart lies through H_pos B_nonneg
  refine ⟨L ^ 2, one_le_pow₀ L_ge, δ₀, δ₀_pos, fun {g o stated asked P held U drag Q push δ}
    δ_nonneg δ_le h_le h_pos laid sheltered drag_mem push_le stated_le asked_le tested => ?_⟩
  have le := all δ_nonneg δ_le h_le h_pos laid sheltered drag_mem push_le stated_le asked_le
    tested
  have S_ge : 1 ≤ 1 + ∑ i ∈ T, |P i| :=
    le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => abs_nonneg _)
  have square : δ * (1 + ∑ i ∈ T, |P i|) ^ 2 ≤ L ^ 2 * δ := by
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by linarith) le 2) δ_nonneg
  have once : δ * (1 + ∑ i ∈ T, |P i|) ≤ L ^ 2 * δ :=
    (mul_le_mul_of_nonneg_left (le_self_pow₀ S_ge two_ne_zero) δ_nonneg).trans square
  have own : δ ≤ L ^ 2 * δ := le_mul_of_one_le_left δ_nonneg (one_le_pow₀ L_ge)
  refine ⟨?_, ⟨fun i i_notMem => (tested.holds i i_notMem).trans own, fun i i_mem => ?_⟩,
    tested.leaks.trans square⟩
  · have balance := tested.balance
    cases grip with
    | clings => exact fun x carries => (balance x carries).trans once
    | slips gap =>
      obtain ⟨γ, near, law⟩ := balance
      exact ⟨γ, fun t fluid x x_mem => (near t fluid x x_mem).trans own,
        fun x carries => (law x carries).trans once⟩
  · refine (mul_le_mul (tested.brings i i_mem) (add_le_add_right (Finset.single_le_sum
      (f := fun i => |P i|) (fun i _ => abs_nonneg _) i_mem) 1) (by positivity)
        (by positivity)).trans ?_
    rwa [mul_assoc, ← sq]

end MicroSimulator
