module

public import MicroSimulator.Foundations.Lipschitz /- IsLipschitzWithin -/
public import MicroSimulator.Transport.Signals.Slowed /- Admits -/
public import MicroSimulator.Transport.Signals.Transported /- Carries -/

/-!
# Levels that answer the cells

Cells that hold the fluid back may turn its flow around in a port that holds a pressure, and then
another medium stands outside it. The level of a signal there is then a function `level t z` of the
time and of the numbers of the cells, which tell where they are. The medium changes gradually as the
flow turns, so the level varies with the numbers as a Lipschitz function does,
`Device.CarriesAnswering.near`.

Cells also stand in the way of what diffuses. The diffusivity of a signal is a field `D z` that
depends on where they are, `Device.DiffusesAmong`. It varies as the levels do, and it lies between
two numbers above zero whatever the cells do, so along every course of numbers that is continuous
the signal diffuses, `Device.DiffusesAmong.along`.

Numbers change at bounded rates. So a course of them that starts within `S` and changes no faster is
one of `gentle S`, and along all of these the levels change in steps alike. In every flow of limited
energy the device therefore carries the signal, whatever the course,
`Device.CarriesAnswering.carries`. Levels that do not follow the cells are the plain case,
`Device.Carries.answering`.
-/

@[expose] public section

open MeasureTheory Set
open scoped NNReal

namespace MicroSimulator

variable {σ J : Type*} [Fintype J] {device : Device σ}
  {D : (J → ℝ) → Lp ℝ ⊤ device.volume} {α β : ℝ}

variable (J) in
/-- **The courses of numbers** that start within `S` and change no faster. -/
def gentle (S : ℝ≥0) : Set (ℝ → J → ℝ) := {z | LipschitzWith S z ∧ ‖z 0‖ ≤ S}

/-- Such a course is one by a clock that started at another time. -/
theorem gentle_later {S : ℝ≥0} {z : ℝ → J → ℝ} (z_mem : z ∈ gentle J S) (a : ℝ) :
    (fun t => z (a + t)) ∈ gentle J (S + S * ‖a‖₊) := by
  refine ⟨.of_dist_le_mul fun t t' => ?_, ?_⟩
  · have moved := (z_mem.1.weaken (le_add_of_nonneg_right bot_le :
      S ≤ S + S * ‖a‖₊)).dist_le_mul (a + t) (a + t')
    rwa [dist_add_left] at moved
  · have moved := z_mem.1.dist_le_mul a 0
    rw [dist_eq_norm, dist_zero_right] at moved
    have size := norm_le_norm_add_norm_sub' (z a) (z 0)
    push_cast
    rw [add_zero]
    linarith [z_mem.2]

/-- **A signal that diffuses among cells**, with a diffusivity that follows their numbers and lies
between `α` and `β` whatever these are. -/
structure Device.DiffusesAmong (device : Device σ) (D : (J → ℝ) → Lp ℝ ⊤ device.volume)
    (α β : ℝ) : Prop where
  /-- the signal diffuses everywhere -/
  pos : 0 < α
  /-- the diffusivity is nowhere less than `α` -/
  ge : ∀ z, ∀ᵐ x ∂device.volume, α ≤ D z x
  /-- it is nowhere more than `β` -/
  le : ∀ z, ‖D z‖ ≤ β
  /-- near numbers have near diffusivities -/
  follows : LocallyLipschitz D

/-- **Along a continuous course of numbers** the signal diffuses. -/
theorem Device.DiffusesAmong.along (diffuses : device.DiffusesAmong D α β) {s : Set ℝ}
    (s_measurable : MeasurableSet s) {z : ℝ → J → ℝ} (continuous : ContinuousOn z s) :
    device.Diffuses s (fun t => D (z t)) α β where
  pos := diffuses.pos
  measurable :=
    (diffuses.follows.continuous.comp_continuousOn continuous).aestronglyMeasurable s_measurable
  ge _ _ := diffuses.ge _
  le _ _ := diffuses.le _

/-- **A device that carries a signal** at all times, where the levels of its ports and the
diffusivity follow the numbers of the cells. -/
structure Device.CarriesAnswering (device : Device σ) (level : ℝ → (J → ℝ) → σ → ℝ)
    (D : (J → ℝ) → Lp ℝ ⊤ device.volume) (α β : ℝ) : Prop where
  /-- the device is bounded -/
  inside : Bornology.IsBounded device.Ω
  /-- the signal diffuses among the cells -/
  diffuses : device.DiffusesAmong D α β
  /-- from any time on, the levels change in steps, alike along all gentle courses -/
  stepped : ∀ (S : ℝ≥0) (a T : ℝ), 0 ≤ T →
    device.IsStepped ((fun z t => level (a + t) (z t)) '' gentle J S) T
  /-- near numbers have near levels -/
  near : ∀ R : ℝ, ∃ N : ℝ, 0 ≤ N ∧ ∀ t (z z' : J → ℝ), ‖z‖ ≤ R → ‖z'‖ ≤ R →
    ∀ i, |level t z i - level t z' i| ≤ N * ‖z - z'‖
  /-- no level is negative -/
  level_nonneg : ∀ t z i, 0 ≤ level t z i
  /-- there is a greatest level -/
  level_bounded : ∃ N, ∀ t z i, level t z i ≤ N

/-- **Levels that do not follow the cells** are such levels. -/
theorem Device.Carries.answering {level : ℝ → σ → ℝ} {u : ℝ → device.Flow}
    {D : Lp ℝ ⊤ device.volume} (carries : device.Carries level (fun _ => D) α β u) :
    device.CarriesAnswering (fun t (_ : J → ℝ) => level t) (fun _ => D) α β where
  inside := carries.inside
  diffuses := ⟨carries.diffuses.pos, fun _ => carries.diffuses.ge 0 trivial,
    fun _ => carries.diffuses.le 0 trivial, LocallyLipschitz.const D⟩
  stepped S a T T_nonneg := (carries.stepped a T T_nonneg).subset (by
    rintro _ ⟨z, -, rfl⟩
    exact mem_singleton _)
  near R := ⟨0, le_rfl, fun t z z' _ _ i => by simp⟩
  level_nonneg t _ := carries.level_nonneg t
  level_bounded := carries.level_bounded.imp fun _ le t _ => le t

namespace Device.CarriesAnswering

variable {level : ℝ → (J → ℝ) → σ → ℝ}

/-- What carries a signal does so from any time on. -/
theorem later (carries : device.CarriesAnswering level D α β) (a : ℝ) :
    device.CarriesAnswering (fun t => level (a + t)) D α β where
  inside := carries.inside
  diffuses := carries.diffuses
  stepped S b T T_nonneg := by
    simp only [← add_assoc]
    exact carries.stepped S (a + b) T T_nonneg
  near R := (carries.near R).imp fun _ near => ⟨near.1, fun t => near.2 _⟩
  level_nonneg _ := carries.level_nonneg _
  level_bounded := carries.level_bounded.imp fun _ le t => le _

/-- **Along a gentle course of numbers** the device carries the signal, in every flow of limited
energy that leaves no reservoir to run dry. -/
theorem carries (carries : device.CarriesAnswering level D α β) {S : ℝ≥0} {z : ℝ → J → ℝ}
    (z_mem : z ∈ gentle J S) {u : ℝ → device.Flow}
    (measurable : AEStronglyMeasurable u MeasureTheory.volume) (bounded : ∃ U, ∀ t, ‖u t‖ ≤ U)
    (supplies : ∀ t, device.Supplies (u t).1) : device.Carries (fun t => level t (z t))
      (fun t => D (z t)) α β u where
  inside := carries.inside
  diffuses := carries.diffuses.along .univ z_mem.1.continuous.continuousOn
  measurable := measurable
  bounded := bounded
  supplies := supplies
  stepped a T T_nonneg := by
    refine (carries.stepped (S + S * ‖a‖₊) a T T_nonneg).subset ?_
    rw [singleton_subset_iff]
    exact ⟨fun t => z (a + t), gentle_later z_mem a, rfl⟩
  level_nonneg t := carries.level_nonneg t _
  level_bounded := carries.level_bounded.imp fun _ le t => le t _

/-- **Along a gentle course of numbers** the device admits the signal in every flow. -/
theorem admits (carries : device.CarriesAnswering level D α β) {S : ℝ≥0} {z : ℝ → J → ℝ}
    (z_mem : z ∈ gentle J S) : device.Admits fun t => level t (z t) where
  inside := carries.inside
  stepped T T_nonneg := (carries.stepped S 0 T T_nonneg).subset (by
    rw [singleton_subset_iff]
    exact ⟨z, z_mem, by simp only [zero_add]⟩)
  level_bounded := carries.level_bounded.imp fun _ le t i =>
    (abs_of_nonneg (carries.level_nonneg t _ i)).trans_le (le t _ i)

end Device.CarriesAnswering

/-- **Near numbers have near levels and near diffusivities**, of all signals alike. -/
theorem Device.exists_media_sub_le {κ : Type*} [Finite κ] {ports : κ → ℝ → (J → ℝ) → σ → ℝ}
    {D : κ → (J → ℝ) → Lp ℝ ⊤ device.volume}
    (carries : ∀ k, device.CarriesAnswering (ports k) (D k) α β) (R : ℝ) :
    ∃ N : ℝ, 0 ≤ N ∧ ∀ z z' : J → ℝ, ‖z‖ ≤ R → ‖z'‖ ≤ R →
      (∀ t k i, |ports k t z i - ports k t z' i| ≤ N * ‖z - z'‖) ∧
        ∀ k, ‖D k z - D k z'‖ ≤ N * ‖z - z'‖ := by
  have := Fintype.ofFinite κ
  choose N N_nonneg near using fun k => (carries k).near R
  choose K K_nonneg slowed using fun k =>
    IsLipschitzWithin.of_locallyLipschitz (R := R) (carries k).diffuses.follows
  refine ⟨∑ k, (N k + K k), Finset.sum_nonneg fun k _ => add_nonneg (N_nonneg k) (K_nonneg k),
    fun z z' z_le z'_le => ?_⟩
  have most (k : κ) : N k + K k ≤ ∑ k, (N k + K k) :=
    Finset.single_le_sum (f := fun k => N k + K k)
      (fun k _ => add_nonneg (N_nonneg k) (K_nonneg k)) (Finset.mem_univ k)
  exact ⟨fun t k i => (near k t z z' z_le z'_le i).trans (mul_le_mul_of_nonneg_right
      ((le_add_of_nonneg_right (K_nonneg k)).trans (most k)) (norm_nonneg _)),
    fun k => (slowed k z z' z_le z'_le).trans (mul_le_mul_of_nonneg_right
      ((le_add_of_nonneg_left (N_nonneg k)).trans (most k)) (norm_nonneg _))⟩

end MicroSimulator
