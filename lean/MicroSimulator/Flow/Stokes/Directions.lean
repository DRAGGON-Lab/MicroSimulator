module

public import Mathlib.Geometry.Manifold.PartitionOfUnity /- a smooth choice from convex sets -/
public import MicroSimulator.Foundations.Calculus /- ℝ³ -/

/-!
# Directions that lead out of a set

A device is compared with a weak flow through a smooth field that moves its walls off the fluid.
This module says at one place of a wall which directions do so, `LeadsOut`: a short step from
outside, in any direction near this one, must not lead into the fluid. For a wall that is flat or
round these are the directions that point into it. At a corner they are those that point into every
wall that meets there.

Two steps after another that lead out make one that does. So the directions at a place form a convex
cone, and what leads out at a place leads out near it. That is all that a partition of unity needs
to join directions into a smooth field, `exists_leadsOut`, whatever the form of the walls. Short
steps along the field then lead out from the whole wall at once, `exists_steps_leadOut`.

A wall that is round is flat to a map that measures the distance from its axis, and what leads out
behind a map leads out before it, `LeadsOut.comap`.
-/

@[expose] public section

open Set Filter Topology
open scoped ContDiff Manifold

namespace MicroSimulator

/-- **A direction that leads out of a set** near `x`: a short step from outside, in any direction
near `v`, does not lead into the set. -/
def LeadsOut (Ω : Set ℝ³) (x v : ℝ³) : Prop :=
  ∀ᶠ p : ℝ³ × ℝ³ × ℝ in 𝓝 (x, v, 0), 0 < p.2.2 → p.1 ∉ Ω → p.1 + p.2.2 • p.2.1 ∉ Ω

namespace LeadsOut

variable {Ω Ω' : Set ℝ³} {x v w : ℝ³}

/-- It does so near `x` as well, and so do near directions. -/
theorem isOpen (Ω : Set ℝ³) : IsOpen {p : ℝ³ × ℝ³ | LeadsOut Ω p.1 p.2} :=
  isOpen_setOfPred_eventually_nhds.preimage (f := fun p : ℝ³ × ℝ³ => (p.1, p.2, (0 : ℝ)))
    (by fun_prop)

/-- Near `x` the direction leads out too. -/
theorem eventually_nhds (out : LeadsOut Ω x v) : ∀ᶠ y in 𝓝 x, LeadsOut Ω y v :=
  (Continuous.prodMk_left v).continuousAt.eventually ((isOpen Ω).mem_nhds out)

/-- Directions near `v` lead out too. -/
theorem eventually_nhds' (out : LeadsOut Ω x v) : ∀ᶠ w in 𝓝 v, LeadsOut Ω x w :=
  (Continuous.prodMk_right x).continuousAt.eventually ((isOpen Ω).mem_nhds out)

/-- **One step after another leads out** too, so these directions form a cone. -/
theorem add (out : LeadsOut Ω x v) (out' : LeadsOut Ω x w) {a b : ℝ} (a_pos : 0 < a)
    (b_pos : 0 < b) : LeadsOut Ω x (a • v + b • w) := by
  have first : Tendsto (fun p : ℝ³ × ℝ³ × ℝ => (p.1, v, p.2.2 * a)) (𝓝 (x, a • v + b • w, 0))
      (𝓝 (x, v, 0)) := by
    refine Continuous.tendsto' (by fun_prop) _ _ ?_
    simp
  have second : Tendsto (fun p : ℝ³ × ℝ³ × ℝ =>
      (p.1 + (p.2.2 * a) • v, b⁻¹ • (p.2.1 - a • v), p.2.2 * b))
        (𝓝 (x, a • v + b • w, 0)) (𝓝 (x, w, 0)) := by
    refine Continuous.tendsto' (by fun_prop) _ _ ?_
    simp [smul_smul, b_pos.ne']
  filter_upwards [first.eventually out, second.eventually out'] with ⟨y, u, t⟩ one two t_pos y_off
  have := two (by positivity) (one (by positivity) y_off)
  simp only [smul_smul] at this
  rwa [mul_assoc, mul_inv_cancel₀ b_pos.ne', mul_one, smul_sub, smul_smul, add_assoc,
    add_sub_cancel] at this

/-- They form a convex set. -/
theorem convex (Ω : Set ℝ³) (x : ℝ³) : Convex ℝ {v | LeadsOut Ω x v} := by
  refine convex_iff_forall_pos.mpr fun v out w out' a b a_pos b_pos _ => ?_
  exact add out out' a_pos b_pos

/-- Only what the set is near `x` matters. -/
theorem congr (out : LeadsOut Ω x v) (same : ∀ᶠ y in 𝓝 x, y ∈ Ω ↔ y ∈ Ω') : LeadsOut Ω' x v := by
  have start : Tendsto (fun p : ℝ³ × ℝ³ × ℝ => p.1) (𝓝 (x, v, 0)) (𝓝 x) := by
    exact Continuous.tendsto' (by fun_prop) _ _ rfl
  have stop : Tendsto (fun p : ℝ³ × ℝ³ × ℝ => p.1 + p.2.2 • p.2.1) (𝓝 (x, v, 0)) (𝓝 x) := by
    exact Continuous.tendsto' (by fun_prop) _ _ (by simp)
  filter_upwards [out, start.eventually same, stop.eventually same] with p leads here there
  rwa [← here, ← there]

/-- **What leads out of two sets** leads out of what they share. -/
theorem inter (out : LeadsOut Ω x v) (out' : LeadsOut Ω' x v) : LeadsOut (Ω ∩ Ω') x v := by
  filter_upwards [out, out'] with p one two t_pos off
  exact fun both => off ⟨by_contra fun h => one t_pos h both.1,
    by_contra fun h => two t_pos h both.2⟩

/-- **What leads out behind a map** leads out before it: if a place is in `Ω` where its image under
`φ` is in `B`, a direction leads out of `Ω` when `φ` takes it to one that leads out of `B`. -/
theorem comap {Ω B : Set ℝ³} {φ : ℝ³ → ℝ³} {φ' : ℝ³ →L[ℝ] ℝ³} {x v : ℝ³}
    (slope : HasStrictFDerivAt φ φ' x) (out : LeadsOut B (φ x) (φ' v))
    (same : ∀ᶠ y in 𝓝 x, y ∈ Ω ↔ φ y ∈ B) : LeadsOut Ω x v := by
  have start : Tendsto (fun p : ℝ³ × ℝ³ × ℝ => p.1) (𝓝 (x, v, 0)) (𝓝 x) :=
    Continuous.tendsto' (by fun_prop) _ _ rfl
  have stop : Tendsto (fun p : ℝ³ × ℝ³ × ℝ => p.1 + p.2.2 • p.2.1) (𝓝 (x, v, 0)) (𝓝 x) :=
    Continuous.tendsto' (by fun_prop) _ _ (by simp)
  have ways : Tendsto (fun p : ℝ³ × ℝ³ × ℝ => p.2.1) (𝓝 (x, v, 0)) (𝓝 v) :=
    Continuous.tendsto' (by fun_prop) _ _ rfl
  -- how the image moves for each unit of a step
  let speed (p : ℝ³ × ℝ³ × ℝ) : ℝ³ := p.2.2⁻¹ • (φ (p.1 + p.2.2 • p.2.1) - φ p.1)
  let l : Filter (ℝ³ × ℝ³ × ℝ) := 𝓝 (x, v, 0) ⊓ 𝓟 {p | 0 < p.2.2}
  have speeds : Tendsto speed l (𝓝 (φ' v)) := by
    have small : (fun p : ℝ³ × ℝ³ × ℝ => speed p - φ' p.2.1) =o[l] fun p => p.2.1 := by
      have rest := (slope.isLittleO.comp_tendsto
        ((stop.prodMk_nhds start).mono_left (inf_le_left : l ≤ _)))
      refine Asymptotics.isLittleO_iff.mpr fun ε ε_pos => ?_
      filter_upwards [Asymptotics.isLittleO_iff.mp rest ε_pos,
        mem_inf_of_right (mem_principal_self _)] with p le (t_pos : 0 < p.2.2)
      simp only [Function.comp, add_sub_cancel_left, map_smul, norm_smul,
        Real.norm_of_nonneg t_pos.le] at le
      have : speed p - φ' p.2.1 =
          p.2.2⁻¹ • (φ (p.1 + p.2.2 • p.2.1) - φ p.1 - p.2.2 • φ' p.2.1) := by
        rw [smul_sub _ _ (p.2.2 • _), smul_smul, inv_mul_cancel₀ t_pos.ne', one_smul]
      rw [this, norm_smul, norm_inv, Real.norm_of_nonneg t_pos.le, inv_mul_le_iff₀ t_pos]
      linarith
    have ways := ways.mono_left (inf_le_left : l ≤ _)
    have gone := small.trans_isBigO (ways.isBigO_one ℝ)
    have moves := (φ'.continuous.tendsto v).comp ways
    simpa using ((Asymptotics.isLittleO_one_iff ℝ).mp gone).add moves
  have times : Tendsto (fun p : ℝ³ × ℝ³ × ℝ => p.2.2) l (𝓝 0) :=
    (Continuous.tendsto' (by fun_prop) _ _ rfl).mono_left inf_le_left
  have images := slope.continuousAt.tendsto.comp (start.mono_left (inf_le_left : l ≤ _))
  have done := (images.prodMk_nhds (speeds.prodMk_nhds times)).eventually out
  filter_upwards [eventually_inf_principal.mp done, start.eventually same, stop.eventually same]
    with p leads here there t_pos off
  have moved := leads t_pos t_pos (here.not.mp off)
  simp only [Function.comp, speed, smul_smul, mul_inv_cancel₀ (ne_of_gt t_pos), one_smul,
    add_sub_cancel] at moved
  exact there.not.mpr moved

/-- **Outside of a convex set** what goes away from a place around which the set is leads out. -/
theorem of_convex {Ω : Set ℝ³} (convex : Convex ℝ Ω) {o : ℝ³} (o_mem : Ω ∈ 𝓝 o) (x : ℝ³) :
    LeadsOut Ω x (x - o) := by
  -- the place is between where the step ends and a place near `o`
  have near : Tendsto (fun p : ℝ³ × ℝ³ × ℝ => p.1 - p.2.1) (𝓝 (x, x - o, 0)) (𝓝 o) :=
    Continuous.tendsto' (by fun_prop) _ _ (by simp)
  filter_upwards [near.eventually o_mem] with ⟨y, w, t⟩ inside t_pos off ends
  simp only at inside t_pos ends off
  refine off ?_
  have := convex ends inside (a := (1 + t)⁻¹) (b := t * (1 + t)⁻¹) (by positivity) (by positivity)
    (by field_simp)
  convert this using 1
  have : (1 + t)⁻¹ + t * (1 + t)⁻¹ = 1 := by field_simp
  calc y = ((1 + t)⁻¹ + t * (1 + t)⁻¹) • y := by rw [this, one_smul]
    _ = _ := by module
end LeadsOut

/-- What holds near a compact set holds within some distance of it, and within all shorter ones. -/
private theorem eventually_cthickening {K U : Set ℝ³} (compact : IsCompact K) (open_U : IsOpen U)
    (sub : K ⊆ U) : ∀ᶠ δ : ℝ in 𝓝[>] 0, Metric.cthickening δ K ⊆ U := by
  obtain ⟨δ, δ_pos, within⟩ := compact.exists_cthickening_subset_open open_U sub
  filter_upwards [Ioo_mem_nhdsGT δ_pos] with ε ε_mem
  exact (Metric.cthickening_mono ε_mem.2.le _).trans within

/-- **Directions that lead out of a set** can be chosen smoothly along a compact set `W` outside of
it. Within a little of some compact sets `K p` that do not touch, they may be asked to be in convex
sets `D p`, if a direction in `D p` leads out at each place of `K p`. -/
theorem exists_leadsOut {ι : Type*} {Ω W : Set ℝ³} (closed : IsClosed W) (busy : Finset ι)
    {K : ι → Set ℝ³} (compact : ∀ p, IsCompact (K p))
    (apart : ∀ p q, p ≠ q → Disjoint (K p) (K q)) {D : ι → Set ℝ³} (convex : ∀ p, Convex ℝ (D p))
    (some : ∀ p, (D p).Nonempty) (out : ∀ x ∈ W, ∃ v, LeadsOut Ω x v)
    (beside : ∀ p ∈ busy, ∀ x ∈ K p, x ∈ W → ∃ v ∈ D p, LeadsOut Ω x v) :
    ∃ g : ℝ³ → ℝ³, ContDiff ℝ ∞ g ∧ (∀ x ∈ W, LeadsOut Ω x (g x)) ∧
      ∃ δ > 0, ∀ p ∈ busy, ∀ x ∈ Metric.cthickening δ (K p), g x ∈ D p := by
  -- places at which one direction will do for a `K p`
  let good (p : ι) : Set ℝ³ := {x | ∃ v ∈ D p, x ∈ W → LeadsOut Ω x v}
  have open_good (p) : IsOpen (good p) := by
    refine isOpen_iff_mem_nhds.mpr fun x ⟨v, v_mem, leads⟩ => ?_
    by_cases x_mem : x ∈ W
    · exact (leads x_mem).eventually_nhds.mono fun y leads => ⟨v, v_mem, fun _ => leads⟩
    · filter_upwards [closed.isOpen_compl.mem_nhds x_mem] with y y_off
      exact ⟨v, v_mem, fun y_mem => absurd y_mem y_off⟩
  have room : ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ p ∈ busy, Metric.cthickening δ (K p) ⊆ good p ∧
      ∀ q ∈ busy, p ≠ q → Disjoint (Metric.cthickening δ (K p)) (Metric.cthickening δ (K q)) := by
    refine (eventually_all_finset _).mpr fun p p_mem => .and
      (eventually_cthickening (compact p) (open_good p) fun x x_mem => ?_)
        ((eventually_all_finset _).mpr fun q _ => ?_)
    · by_cases x_W : x ∈ W
      · obtain ⟨v, v_mem, leads⟩ := beside p p_mem x x_mem x_W
        exact ⟨v, v_mem, fun _ => leads⟩
      · exact ⟨_, (some p).some_mem, fun x_mem => absurd x_mem x_W⟩
    · by_cases same : p = q
      · exact .of_forall fun _ ne => absurd same ne
      obtain ⟨δ, δ_pos, clear⟩ :=
        (apart p q same).exists_cthickenings (compact p) (compact q).isClosed
      filter_upwards [Ioo_mem_nhdsGT δ_pos] with ε ε_mem _
      exact clear.mono (Metric.cthickening_mono ε_mem.2.le _) (Metric.cthickening_mono ε_mem.2.le _)
  obtain ⟨δ, room, δ_pos⟩ := (room.and self_mem_nhdsWithin).exists
  let t (x : ℝ³) : Set ℝ³ :=
    {v | (x ∈ W → LeadsOut Ω x v) ∧ ∀ p ∈ busy, x ∈ Metric.cthickening δ (K p) → v ∈ D p}
  have convex_t (x) : Convex ℝ (t x) := by
    intro v v_mem w w_mem a b a_nonneg b_nonneg sum
    exact ⟨fun x_mem => LeadsOut.convex Ω x (v_mem.1 x_mem) (w_mem.1 x_mem) a_nonneg b_nonneg sum,
      fun p p_mem x_mem =>
        convex p (v_mem.2 p p_mem x_mem) (w_mem.2 p p_mem x_mem) a_nonneg b_nonneg sum⟩
  obtain ⟨g, g_mem⟩ := exists_contMDiffMap_forall_mem_convex_of_local_const 𝓘(ℝ, ℝ³)
      (n := (⊤ : ℕ∞)) convex_t fun x => by
    obtain ⟨v, leads, inside⟩ : ∃ v, v ∈ t x := by
      by_cases near : ∃ p ∈ busy, x ∈ Metric.cthickening δ (K p)
      · obtain ⟨p, p_mem, x_mem⟩ := near
        obtain ⟨v, v_mem, leads⟩ := (room p p_mem).1 x_mem
        refine ⟨v, leads, fun q q_mem x_mem' => ?_⟩
        by_cases same : p = q
        · exact same ▸ v_mem
        · exact absurd x_mem' (disjoint_left.mp ((room p p_mem).2 q q_mem same) x_mem)
      · push Not at near
        by_cases x_mem : x ∈ W
        · obtain ⟨v, leads⟩ := out x x_mem
          exact ⟨v, fun _ => leads, fun p p_mem x_mem => absurd x_mem (near p p_mem)⟩
        · exact ⟨0, fun x_mem' => absurd x_mem' x_mem,
            fun p p_mem x_mem => absurd x_mem (near p p_mem)⟩
    refine ⟨v, .and ?_ ((eventually_all_finset _).mpr fun p p_mem => ?_)⟩
    · by_cases x_mem : x ∈ W
      · exact (leads x_mem).eventually_nhds.mono fun _ leads _ => leads
      · filter_upwards [closed.isOpen_compl.mem_nhds x_mem] with y y_off y_mem
        exact absurd y_mem y_off
    · by_cases x_mem : x ∈ Metric.cthickening δ (K p)
      · exact .of_forall fun _ _ => inside p p_mem x_mem
      · filter_upwards [Metric.isClosed_cthickening.isOpen_compl.mem_nhds x_mem] with y y_off y_mem
        exact absurd y_mem y_off
  exact ⟨g, g.contMDiff.contDiff, fun x x_mem => (g_mem x).1 x_mem, δ, δ_pos,
    fun p p_mem x x_mem => (g_mem x).2 p p_mem x_mem⟩

/-- **Short steps along such a field lead out** from all of `W` at once. The field may be read a
little beside, and the steps may end a little beside. -/
theorem exists_steps_leadOut {Ω W : Set ℝ³} (compact : IsCompact W) (off : ∀ x ∈ W, x ∉ Ω)
    {f : ℝ³ → ℝ³} (continuous : Continuous f) (leads : ∀ x ∈ W, LeadsOut Ω x (f x)) :
    ∃ ε > 0, ∀ t ∈ Ioc 0 ε, ∀ x ∈ W, ∀ y, dist y x ≤ ε → ∀ z,
      dist z (x + t • f y) ≤ ε * t → z ∉ Ω := by
  suffices each : ∀ x₀ ∈ W, ∀ᶠ p : ℝ × ℝ³ in 𝓝 (0, x₀), p.2 ∈ W → ∀ t ∈ Ioc 0 p.1,
      ∀ y, dist y p.2 ≤ p.1 → ∀ z, dist z (p.2 + t • f y) ≤ p.1 * t → z ∉ Ω by
    have all := compact.eventually_forall_of_forall_eventually (x₀ := (0 : ℝ))
      (P := fun ε x => x ∈ W → ∀ t ∈ Ioc 0 ε, ∀ y, dist y x ≤ ε → ∀ z,
        dist z (x + t • f y) ≤ ε * t → z ∉ Ω) each
    obtain ⟨ε, all, ε_pos⟩ := ((all.filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin : Ioi (0 : ℝ) ∈ 𝓝[>] 0)).exists
    exact ⟨ε, ε_pos, fun t t_mem x x_mem => all x x_mem x_mem t t_mem⟩
  intro x₀ x₀_mem
  obtain ⟨r, r_pos, near⟩ := Metric.eventually_nhds_iff.mp (leads x₀ x₀_mem)
  obtain ⟨r', r'_pos, close⟩ :=
    Metric.continuousAt_iff.mp (continuous.continuousAt (x := x₀)) (r / 2) (half_pos r_pos)
  filter_upwards [continuous_fst.continuousAt.eventually
      (gt_mem_nhds (by positivity : (0 : ℝ) < min (r / 2) (r' / 2))),
    continuous_snd.continuousAt.eventually
      (Metric.ball_mem_nhds x₀ (by positivity : 0 < min r (r' / 2)))]
    with ⟨ε, x⟩ ε_lt x_near x_mem t ⟨t_pos, t_le⟩ y y_near z z_near
  simp only [lt_min_iff] at ε_lt x_near x_mem t_le y_near z_near
  have step : z = x + t • (t⁻¹ • (z - x)) := by
    rw [smul_smul, mul_inv_cancel₀ t_pos.ne', one_smul, add_sub_cancel]
  have towards : dist (t⁻¹ • (z - x)) (f y) ≤ ε := by
    have : t⁻¹ • (z - x) - f y = t⁻¹ • (z - (x + t • f y)) := by
      rw [← sub_sub, smul_sub t⁻¹ (z - x), smul_smul, inv_mul_cancel₀ t_pos.ne', one_smul]
    rw [dist_eq_norm, this, norm_smul, norm_inv, Real.norm_of_nonneg t_pos.le, ← dist_eq_norm,
      inv_mul_le_iff₀ t_pos, mul_comm]
    exact z_near
  have y_close := close (show dist y x₀ < r' by linarith [dist_triangle y x x₀])
  rw [step]
  refine near (y := (x, t⁻¹ • (z - x), t)) ?_ t_pos (off x x_mem)
  rw [Prod.dist_eq, Prod.dist_eq, max_lt_iff, max_lt_iff, Real.dist_eq, sub_zero,
    abs_of_pos t_pos]
  exact ⟨x_near.1, by linarith [dist_triangle (t⁻¹ • (z - x)) (f y) (f x₀)], by linarith⟩

end MicroSimulator
