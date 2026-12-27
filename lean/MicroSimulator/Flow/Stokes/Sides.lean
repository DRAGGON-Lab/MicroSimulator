module

public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension /- ContDiffBump -/
public import Mathlib.Geometry.Manifold.PartitionOfUnity /- a smooth function between two sets -/
public import MicroSimulator.Flow.Stokes.Squeeze /- isSnug_of_drawsOff -/

/-!
# Walls that face one way along each axis

A device is snug if a smooth field draws its walls off the fluid. This module finds such a field
from how the fluid lies at the walls, `exists_drawsOff`, for walls of any form that stand along the
axes.

At a place of a wall take one axis. Moving up along it, however little, may lead from a solid into
the fluid, and so may moving down. If only one of them does, the field points the other way there.
If neither does, the fluid looks the same along the axis, and it does not matter where the field
points. The one case that is excluded is that both do, `Keeps`, as at a wall without thickness, or
where two blocks touch in an edge. Then a small step along the field, one axis after another, never
leads into the fluid from outside.

A port is no wall, so the fluid is taken to go on behind it.
-/

@[expose] public section

open Set Filter Topology
open scoped ContDiff Manifold

namespace MicroSimulator

/-- **Moving along an axis does not lead into a set** near `x`, up or down: a place from which the
set is reached is in it. -/
def Keeps (Ω : Set ℝ³) (i : Fin 3) (up : Bool) (x : ℝ³) : Prop :=
  ∀ᶠ p : ℝ³ × ℝ³ in 𝓝 (x, x), (∀ j ≠ i, p.1 j = p.2 j) →
    (if up then p.1 i ≤ p.2 i else p.2 i ≤ p.1 i) → p.2 ∈ Ω → p.1 ∈ Ω

/-- What holds at a place holds near it. -/
theorem isOpen_keeps (Ω : Set ℝ³) (i : Fin 3) (up : Bool) : IsOpen {x | Keeps Ω i up x} :=
  isOpen_setOfPred_eventually_nhds.preimage (f := fun x : ℝ³ => (x, x)) (by fun_prop)

/-- Places whose coordinates are near are near. -/
theorem exists_coordinates_near {x : ℝ³} {U : Set ℝ³} (U_mem : U ∈ 𝓝 x) :
    ∃ ε > 0, ∀ a : ℝ³, (∀ j, |a j - x j| < ε) → a ∈ U := by
  have back : Tendsto (fun f : Fin 3 → ℝ => (WithLp.toLp 2 f : ℝ³)) (𝓝 (WithLp.ofLp x)) (𝓝 x) :=
    (PiLp.continuous_toLp 2 _).tendsto _
  obtain ⟨ε, ε_pos, sub⟩ := Metric.mem_nhds_iff.mp (back U_mem)
  exact ⟨ε, ε_pos, fun a near => sub (Metric.mem_ball.mpr ((dist_pi_lt_iff ε_pos).mpr near))⟩

/-- **A step that keeps out of a set** along every axis does not lead into it. The step from `y` has
the sign `v`, or the axis does not matter. -/
private theorem exists_mem_of_steps {Ω : Set ℝ³} {x v : ℝ³}
    (keeps : ∀ i, v i = 1 ∧ Keeps Ω i true x ∨ v i = -1 ∧ Keeps Ω i false x ∨
      Keeps Ω i true x ∧ Keeps Ω i false x) :
    ∃ ε > 0, ∀ y z : ℝ³, (∀ j, |y j - x j| < ε) → (∀ j, |z j - x j| < ε) →
      (∀ j, 0 ≤ v j * (z j - y j) ∨ v j ≠ 1 ∧ v j ≠ -1) → z ∈ Ω → y ∈ Ω := by
  have near (i : Fin 3) (up : Bool) : ∃ ε > 0, Keeps Ω i up x → ∀ a b : ℝ³,
      (∀ j, |a j - x j| < ε) → (∀ j, |b j - x j| < ε) → (∀ j ≠ i, a j = b j) →
        (if up then a i ≤ b i else b i ≤ a i) → b ∈ Ω → a ∈ Ω := by
    by_cases keep : Keeps Ω i up x
    · obtain ⟨U, U_mem, V, V_mem, sub⟩ := mem_nhds_prod_iff.mp keep
      obtain ⟨ε, ε_pos, a_near⟩ := exists_coordinates_near U_mem
      obtain ⟨ε', ε'_pos, b_near⟩ := exists_coordinates_near V_mem
      exact ⟨min ε ε', lt_min ε_pos ε'_pos, fun _ a b a_mem b_mem => sub (mk_mem_prod
        (a_near a fun j => (a_mem j).trans_le (min_le_left _ _))
        (b_near b fun j => (b_mem j).trans_le (min_le_right _ _)))⟩
    · exact ⟨1, one_pos, fun keep' => absurd keep' keep⟩
  choose ε ε_pos step using near
  obtain ⟨ε₀, ε₀_pos, ε₀_le⟩ : ∃ ε₀ > 0, ∀ i up, ε₀ ≤ ε i up := by
    obtain ⟨m, le⟩ := Finite.exists_min fun p : Fin 3 × Bool => ε p.1 p.2
    exact ⟨_, ε_pos m.1 m.2, fun i up => le (i, up)⟩
  refine ⟨ε₀, ε₀_pos, fun y z y_near z_near signs z_mem => ?_⟩
  -- the places on the way, with the first coordinates of `y` and the last of `z`
  let way (k : ℕ) : ℝ³ := WithLp.toLp 2 fun j => if (j : ℕ) < k then y j else z j
  have way_near (k : ℕ) (j : Fin 3) : |way k j - x j| < ε₀ := by
    change |(if (j : ℕ) < k then y j else z j) - x j| < ε₀
    split_ifs
    exacts [y_near j, z_near j]
  have first : way 0 = z := by
    ext j
    simp [way]
  have last : way 3 = y := by
    ext j
    simp [way, j.isLt]
  have next (i : Fin 3) (before : way i ∈ Ω) : way (i + 1) ∈ Ω := by
    have same : ∀ j ≠ i, way (i + 1) j = way i j := fun j ne => by
      have : (j : ℕ) < i + 1 ↔ (j : ℕ) < i := by
        have := Fin.val_ne_of_ne ne
        omega
      simp [way, this]
    have here : way (i + 1) i = y i := by simp [way]
    have there : way i i = z i := by simp [way]
    have go (up : Bool) (keep : Keeps Ω i up x) (order : if up then y i ≤ z i else z i ≤ y i) :
        way (i + 1) ∈ Ω :=
      step i up keep _ _ (fun j => (way_near _ j).trans_le (ε₀_le i up))
        (fun j => (way_near _ j).trans_le (ε₀_le i up)) same (by rwa [here, there]) before
    rcases keeps i with ⟨v_eq, keep⟩ | ⟨v_eq, keep⟩ | ⟨up, down⟩
    · refine go true keep ?_
      have := (signs i).resolve_right (by simp [v_eq])
      rw [v_eq] at this
      simp only [ite_true]
      linarith
    · refine go false keep ?_
      have := (signs i).resolve_right (by simp [v_eq])
      rw [v_eq] at this
      simp only [Bool.false_eq_true, ite_false]
      linarith
    · rcases le_total (y i) (z i) with le | le
      · exact go true up (by simpa using le)
      · exact go false down (by simpa using le)
  rw [← last]
  exact next 2 (next 1 (next 0 (first ▸ z_mem)))

/-- **A map of the line that rests at given numbers** and is near the identity. -/
private theorem exists_rest (C : Finset ℝ) {δ : ℝ} (δ_pos : 0 < δ) :
    ∃ ρ : ℝ → ℝ, ContDiff ℝ ∞ ρ ∧ (∀ s, |ρ s - s| ≤ δ) ∧ ∀ c ∈ C, ρ =ᶠ[𝓝 c] fun _ => c := by
  obtain ⟨r, r_pos, apart⟩ : ∃ r > 0, ∀ c ∈ C, ∀ c' ∈ C, c ≠ c' → r ≤ |c - c'| := by
    have each : ∀ p ∈ C ×ˢ C, ∃ r > 0, p.1 ≠ p.2 → r ≤ |p.1 - p.2| := fun p _ => by
      by_cases same : p.1 = p.2
      · exact ⟨1, one_pos, fun ne => absurd same ne⟩
      · exact ⟨_, abs_pos.mpr (sub_ne_zero.mpr same), fun _ => le_rfl⟩
    choose! r r_pos le using each
    rcases (C ×ˢ C).eq_empty_or_nonempty with empty | some
    · exact ⟨1, one_pos, fun c c_mem c' c'_mem =>
        absurd (Finset.mk_mem_product c_mem c'_mem) (empty ▸ Finset.notMem_empty _)⟩
    · obtain ⟨p, p_mem, least⟩ := (C ×ˢ C).exists_min_image r some
      exact ⟨r p, r_pos p p_mem, fun c c_mem c' c'_mem ne =>
        have mem := Finset.mk_mem_product c_mem c'_mem
        (least _ mem).trans (le _ mem ne)⟩
  let R : ℝ := min (r / 2) (δ / (C.card + 1))
  have R_pos : 0 < R := by positivity
  let bump (c : ℝ) : ContDiffBump c := ⟨R / 2, R, by positivity, by linarith⟩
  refine ⟨fun s => s - ∑ c ∈ C, bump c s * (s - c), ?_, fun s => ?_, fun c c_mem => ?_⟩
  · exact contDiff_id.sub (ContDiff.sum fun c _ => (bump c).contDiff.mul
      (contDiff_id.sub contDiff_const))
  · have each : ∀ c ∈ C, |bump c s * (s - c)| ≤ δ / (C.card + 1) := fun c _ => by
      by_cases near : dist s c < R
      · rw [abs_mul, abs_of_nonneg (bump c).nonneg]
        refine (mul_le_of_le_one_left (abs_nonneg _) (bump c).le_one).trans ?_
        exact (Real.dist_eq s c ▸ near.le).trans (min_le_right _ _)
      · rw [(bump c).zero_of_le_dist (not_lt.mp near), zero_mul, abs_zero]
        positivity
    rw [show s - ∑ c ∈ C, bump c s * (s - c) - s = -∑ c ∈ C, bump c s * (s - c) by ring, abs_neg]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ _ each).trans ?_)
    rw [nsmul_eq_mul, mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith
  · filter_upwards [Metric.ball_mem_nhds c (by positivity : 0 < R / 2)] with s s_mem
    have near : dist s c < R / 2 := s_mem
    rw [Finset.sum_eq_single_of_mem c c_mem fun c' c'_mem ne => ?_,
      (bump c).one_of_mem_closedBall (Metric.mem_closedBall.mpr near.le)]
    · ring
    · have far := apart c c_mem c' c'_mem ne.symm
      have half : R ≤ r / 2 := min_le_left _ _
      rw [(bump c').zero_of_le_dist, zero_mul]
      change R ≤ dist s c'
      have := dist_triangle_left c c' s
      rw [Real.dist_eq c c'] at this
      linarith

/-- **A smooth function with the sign of two sets**: it is minus one near one closed set, one near
another, and zero near a third. -/
private theorem exists_signs {A B Q : Set ℝ³} (closed_A : IsClosed A) (closed_B : IsClosed B)
    (closed_Q : IsClosed Q) (apart : Disjoint A B) (A_off : Disjoint A Q) (B_off : Disjoint B Q) :
    ∃ g : ℝ³ → ℝ, ContDiff ℝ ∞ g ∧ (∀ᶠ x in 𝓝ˢ A, g x = -1) ∧ (∀ᶠ x in 𝓝ˢ B, g x = 1) ∧
      ∀ᶠ x in 𝓝ˢ Q, g x = 0 := by
  obtain ⟨f, f_zero, f_one, -⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed 𝓘(ℝ, ℝ³)
    (n := (⊤ : ℕ∞)) (closed_A.union closed_Q) closed_B (apart.union_left B_off.symm)
  obtain ⟨h, h_zero, h_one, -⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed 𝓘(ℝ, ℝ³)
    (n := (⊤ : ℕ∞)) (closed_B.union closed_Q) closed_A (apart.symm.union_left A_off.symm)
  rw [nhdsSet_union, eventually_sup] at f_zero h_zero
  refine ⟨fun x => f x - h x, f.contMDiff.contDiff.sub h.contMDiff.contDiff, ?_, ?_, ?_⟩
  · filter_upwards [f_zero.1, h_one] with x one two
    simp [one, two]
  · filter_upwards [f_one, h_zero.1] with x one two
    simp [one, two]
  · filter_upwards [f_zero.2, h_zero.2] with x one two
    simp [one, two]

namespace Device

variable {σ : Type*} {device : Device σ} {axis : σ → Fin 3} {c : σ → ℝ}

/-- **Walls that face one way along each axis can be drawn off** the fluid. The set `Ω'` holds the
fluid, and goes on behind the ports. -/
theorem exists_drawsOff (bounded : Bornology.IsBounded device.Ω)
    (few : {p | (device.port p).Nonempty}.Finite) (closed : ∀ p, IsCompact (device.port p))
    (on : ∀ p, ∀ x ∈ device.port p, x (axis p) = c p) {Ω' : Set ℝ³} (over : device.Ω ⊆ Ω')
    (off : ∀ x ∈ closure device.wall, x ∉ Ω')
    (one_way : ∀ x ∈ closure device.wall, ∀ i, Keeps Ω' i true x ∨ Keeps Ω' i false x)
    (behind : ∀ p, ∀ x ∈ device.port p, ∀ up, Keeps Ω' (axis p) up x) :
    ∃ ν, device.DrawsOff axis ν := by
  have wall_sub : closure device.wall ⊆ closure device.Ω :=
    closure_minimal (sdiff_subset.trans frontier_subset_closure) isClosed_closure
  have wall_compact : IsCompact (closure device.wall) :=
    bounded.isCompact_closure.of_isClosed_subset isClosed_closure wall_sub
  -- where moving along an axis leads into the fluid, and the ports across it
  let enters (i : Fin 3) (up : Bool) : Set ℝ³ := closure device.wall ∩ {x | ¬Keeps Ω' i up x}
  let ports (i : Fin 3) : Set ℝ³ := ⋃ p ∈ few.toFinset, {x ∈ device.port p | axis p = i}
  have enters_closed (i up) : IsClosed (enters i up) :=
    isClosed_closure.inter (isOpen_keeps Ω' i up).isClosed_compl
  have ports_closed (i) : IsClosed (ports i) := by
    refine isClosed_biUnion_finset fun p _ => ?_
    by_cases same : axis p = i
    · simpa [same] using (closed p).isClosed
    · simp [same]
  have mem_ports {p : σ} {x : ℝ³} (x_mem : x ∈ device.port p) : x ∈ ports (axis p) :=
    mem_biUnion (few.mem_toFinset.mpr ⟨x, x_mem⟩) ⟨x_mem, rfl⟩
  have clear (i up) : Disjoint (enters i up) (ports i) := by
    refine disjoint_left.mpr fun x x_mem x_port => ?_
    obtain ⟨p, -, x_mem', rfl⟩ := mem_iUnion₂.mp x_port
    exact x_mem.2 (behind p x x_mem' up)
  choose g g_smooth g_true g_false g_ports using fun i => exists_signs (enters_closed i true)
    (enters_closed i false) (ports_closed i) (disjoint_left.mpr fun x x_mem x_mem' =>
      (one_way x x_mem.1 i).elim x_mem.2 x_mem'.2) (clear i true) (clear i false)
  -- there is some room about each of these sets
  have ports_compact (i) : IsCompact (ports i) := few.toFinset.isCompact_biUnion fun p _ => by
    by_cases same : axis p = i
    · simpa [same] using closed p
    · simp [same]
  have room {K : Set ℝ³} (compact : IsCompact K) {P : ℝ³ → Prop} (near : ∀ᶠ x in 𝓝ˢ K, P x) :
      ∃ δ > 0, ∀ x ∈ K, ∀ y, dist y x < δ → P y := by
    obtain ⟨δ, δ_pos, sub⟩ := (Metric.hasBasis_nhdsSet_thickening compact).mem_iff.mp near
    exact ⟨δ, δ_pos, fun x x_mem y y_near => sub (Metric.mem_thickening_iff.mpr ⟨x, x_mem, y_near⟩)⟩
  have enters_compact (i up) : IsCompact (enters i up) :=
    wall_compact.of_isClosed_subset (enters_closed i up) inter_subset_left
  choose d₁ d₁_pos near₁ using fun i => room (enters_compact i true) (g_true i)
  choose d₂ d₂_pos near₂ using fun i => room (enters_compact i false) (g_false i)
  choose d₃ d₃_pos near₃ using fun i => room (ports_compact i) (g_ports i)
  obtain ⟨d, d_pos, d_le⟩ : ∃ d > 0, ∀ i, d ≤ d₁ i ∧ d ≤ d₂ i ∧ d ≤ d₃ i := by
    obtain ⟨m, le⟩ := Finite.exists_min fun i => min (d₁ i) (min (d₂ i) (d₃ i))
    refine ⟨_, lt_min (d₁_pos m) (lt_min (d₂_pos m) (d₃_pos m)), fun i => ?_⟩
    exact ⟨(le i).trans (min_le_left _ _), (le i).trans ((min_le_right _ _).trans
      (min_le_left _ _)), (le i).trans ((min_le_right _ _).trans (min_le_right _ _))⟩
  -- the places are read where the planes of the ports rest
  obtain ⟨ρ, ρ_smooth, ρ_near, ρ_rests⟩ :=
    exists_rest (few.toFinset.image c) (by positivity : 0 < d / 6)
  let rest (x : ℝ³) : ℝ³ := WithLp.toLp 2 fun j => ρ (x j)
  have rest_smooth : ContDiff ℝ ∞ rest :=
    contDiff_piLp' 2 fun j => ρ_smooth.comp (contDiff_coordinate j)
  have rest_near (x : ℝ³) : dist (rest x) x ≤ d / 2 := by
    rw [EuclideanSpace.dist_eq]
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    have each (j : Fin 3) : dist (rest x j) (x j) ^ 2 ≤ (d / 6) ^ 2 :=
      pow_le_pow_left₀ dist_nonneg (ρ_near (x j)) 2
    rw [Fin.sum_univ_three]
    nlinarith [each 0, each 1, each 2]
  have value {i : Fin 3} {x y : ℝ³} (y_near : dist y x < d / 2) : dist (rest y) x < d := by
    linarith [dist_triangle (rest y) y x, rest_near y]
  let field (x : ℝ³) : ℝ³ := WithLp.toLp 2 fun i => g i (rest x)
  have field_smooth : ContDiff ℝ ∞ field :=
    contDiff_piLp' 2 fun i => (g_smooth i).comp rest_smooth
  obtain ⟨χ, χ_smooth, χ_compact, χ_one⟩ := exists_cutoff bounded.closure
  have same {x : ℝ³} (x_mem : x ∈ closure device.Ω) : (fun x => χ x • field x) =ᶠ[𝓝 x] field := by
    filter_upwards [χ_one x x_mem] with y one
    simp [one]
  have port_mem {p : σ} {x : ℝ³} (x_mem : x ∈ device.port p) : x ∈ closure device.Ω :=
    frontier_subset_closure (device.port_subset p x_mem)
  refine ⟨fun x => χ x • field x, χ_smooth.smul field_smooth, χ_compact.smul_right, ?_,
    fun p => ?_, fun p x x_mem j => ?_⟩
  · suffices leaves : ∀ᶠ t : ℝ in 𝓝 0, ∀ y ∈ closure device.wall, 0 < t →
        nudge (fun x => χ x • field x) t y ∉ closure device.Ω by
      obtain ⟨T, T_pos, sub⟩ := Metric.eventually_nhds_iff.mp leaves
      refine ⟨T / 2, by positivity, fun t t_mem x x_mem => sub ?_ x x_mem t_mem.1⟩
      rw [Real.dist_eq, sub_zero, abs_of_pos t_mem.1]
      linarith [t_mem.2]
    suffices each : ∀ x ∈ closure device.wall, ∀ᶠ z : ℝ × ℝ³ in 𝓝 (0, x),
        z.2 ∈ closure device.wall → 0 < z.1 →
          nudge (fun x => χ x • field x) z.1 z.2 ∉ closure device.Ω by
      filter_upwards [wall_compact.eventually_forall_of_forall_eventually (x₀ := (0 : ℝ))
        (P := fun t y => y ∈ closure device.wall → 0 < t →
          nudge (fun x => χ x • field x) t y ∉ closure device.Ω) each] with t all y y_mem
      exact all y y_mem y_mem
    intro x x_mem
    -- the sign of the field about `x`
    classical
    let v : ℝ³ := WithLp.toLp 2 fun i =>
      if x ∈ enters i true then -1 else if x ∈ enters i false then 1 else 0
    have v_eq (i : Fin 3) :
        v i = if x ∈ enters i true then -1 else if x ∈ enters i false then 1 else 0 := rfl
    have keeps (i : Fin 3) : v i = 1 ∧ Keeps Ω' i true x ∨ v i = -1 ∧ Keeps Ω' i false x ∨
        Keeps Ω' i true x ∧ Keeps Ω' i false x := by
      rw [v_eq]
      by_cases one : Keeps Ω' i true x <;> by_cases two : Keeps Ω' i false x
      · exact .inr (.inr ⟨one, two⟩)
      · simp [enters, one, two, x_mem]
      · simp [enters, one, two, x_mem]
      · exact absurd (one_way x x_mem i) (not_or.mpr ⟨one, two⟩)
    obtain ⟨ε, ε_pos, steps⟩ := exists_mem_of_steps keeps
    have moves : ContinuousAt (fun z : ℝ × ℝ³ => nudge (fun x => χ x • field x) z.1 z.2) (0, x) :=
      (continuous_snd.add (continuous_fst.smul
        ((χ_smooth.smul field_smooth).continuous.comp continuous_snd))).continuousAt
    have start : nudge (fun x => χ x • field x) 0 x = x := by simp [nudge]
    have near_x : ∀ᶠ y in 𝓝 x, dist y x < min (d / 2) ε :=
      Metric.ball_mem_nhds x (lt_min (by positivity) ε_pos)
    have near_z : ∀ᶠ z : ℝ × ℝ³ in 𝓝 (0, x),
        dist (nudge (fun x => χ x • field x) z.1 z.2) x < ε / 2 := by
      filter_upwards [moves.eventually (Metric.ball_mem_nhds _ (half_pos ε_pos))] with z z_near
      have close : dist (nudge (fun x => χ x • field x) z.1 z.2)
        (nudge (fun x => χ x • field x) 0 x) < ε / 2 := z_near
      rwa [start] at close
    filter_upwards [near_z, continuous_snd.continuousAt.eventually near_x,
      continuous_snd.continuousAt.eventually (same (wall_sub x_mem)),
      continuous_fst.continuousAt.eventually (Metric.ball_mem_nhds (0 : ℝ) ε_pos)]
        with ⟨t, y⟩ to_near y_near field_eq t_near y_mem t_pos inside
    simp only at to_near y_near field_eq t_pos inside
    have t_lt : t < ε := by
      have : dist t 0 < ε := t_near
      rwa [Real.dist_eq, sub_zero, abs_of_pos t_pos] at this
    obtain ⟨z, z_mem, z_near⟩ := Metric.mem_closure_iff.mp inside (t / 2) (by positivity)
    have to_eq (j : Fin 3) :
        nudge (fun x => χ x • field x) t y j = y j + t * g j (rest y) := by
      rw [nudge, field_eq]
      rfl
    have part (a b : ℝ³) (j : Fin 3) : |a j - b j| ≤ dist a b := by
      rw [dist_eq_norm, ← PiLp.sub_apply, ← Real.norm_eq_abs]
      exact PiLp.norm_apply_le (a - b) j
    refine off y y_mem (steps y z
      (fun j => (part y x j).trans_lt (y_near.trans_le (min_le_right _ _)))
      (fun j => (part z x j).trans_lt ?_) (fun j => ?_) (over z_mem))
    · linarith [dist_triangle_left z x (nudge (fun x => χ x • field x) t y)]
    · have gap := (abs_lt.mp ((part _ z j).trans_lt z_near))
      rw [to_eq] at gap
      have here := y_near.trans_le (min_le_left _ _)
      rw [v_eq]
      split_ifs with one two
      · have sign := near₁ j x one (rest y) ((value (i := j) here).trans_le (d_le j).1)
        rw [sign] at gap
        exact .inl (by linarith [gap.1, gap.2])
      · have sign := near₂ j x two (rest y) ((value (i := j) here).trans_le (d_le j).2.1)
        rw [sign] at gap
        exact .inl (by linarith [gap.1, gap.2])
      · exact .inr (by norm_num)
  · refine eventually_nhdsSet_iff_forall.mpr fun x x_mem => ?_
    filter_upwards [Metric.ball_mem_nhds x (half_pos d_pos)] with y y_near
    have none := near₃ (axis p) x (mem_ports x_mem) (rest y)
      ((value (i := axis p) y_near).trans_le (d_le _).2.2)
    change χ y * g (axis p) (rest y) = 0
    rw [none, mul_zero]
  · rw [stretch, (same (port_mem x_mem)).fderiv_eq]
    have slope : HasFDerivAt field (fderiv ℝ field x) x :=
      (field_smooth.differentiable (by simp) x).hasFDerivAt
    -- along the axis of the port the field is the same near the plane of the port
    let line (s : ℝ) : ℝ³ := x + s • EuclideanSpace.single (axis p) 1
    have line_slope : HasDerivAt line (EuclideanSpace.single (axis p) 1) 0 := by
      exact (((hasDerivAt_id (0 : ℝ)).smul_const
        (EuclideanSpace.single (axis p) 1 : ℝ³)).const_add x).congr_deriv (one_smul _ _)
    have along : HasDerivAt (fun s => field (line s))
        (fderiv ℝ field x (EuclideanSpace.single (axis p) 1)) 0 := by
      have slope' : HasFDerivAt field (fderiv ℝ field x) (line 0) := by simpa [line] using slope
      exact slope'.comp_hasDerivAt 0 line_slope
    have flat : (fun s => field (line s)) =ᶠ[𝓝 0] fun _ => field x := by
      have rests := ρ_rests (c p)
        (Finset.mem_image_of_mem c (few.mem_toFinset.mpr ⟨x, x_mem⟩))
      have at_x := on p x x_mem
      have goes : Tendsto (fun s : ℝ => c p + s) (𝓝 0) (𝓝 (c p)) := by
        have : ContinuousAt (fun s : ℝ => c p + s) 0 := by fun_prop
        simpa [ContinuousAt] using this
      filter_upwards [goes.eventually rests] with s s_rests
      have : rest (line s) = rest x := by
        ext j
        change ρ (line s j) = ρ (x j)
        by_cases here : j = axis p
        · subst here
          rw [at_x, rests.self_of_nhds]
          simpa [line, at_x] using s_rests
        · simp [line, here]
      change (WithLp.toLp 2 fun i => g i (rest (line s)) : ℝ³) = _
      rw [this]
    rw [along.unique ((hasDerivAt_const (0 : ℝ) (field x)).congr_of_eventuallyEq flat)]
    rfl

end Device

end MicroSimulator
