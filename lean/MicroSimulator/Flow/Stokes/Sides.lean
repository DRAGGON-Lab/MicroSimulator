module

public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension /- ContDiffBump -/
public import MicroSimulator.Flow.Stokes.Directions /- LeadsOut -/
public import MicroSimulator.Flow.Stokes.Squeeze /- hasTests_of_drawsOff -/

/-!
# Walls that can be drawn off the fluid

A device is snug if a smooth field draws its walls off the fluid. This module finds such a field
from how the fluid lies at the walls, `exists_drawsOff`. At each place of a wall some direction has
to lead out of the fluid, `LeadsOut`, and beside a port one that runs along the port. A port is no
wall, so the fluid is taken to go on behind it.

Such a direction exists at walls that stand along the axes and face one way along each of them,
`exists_leadsOut_of_keeps`. At a place of a wall take one axis. Moving up along it, however little,
may lead from a solid into the fluid, and so may moving down. If only one of them does, the
direction goes the other way there. If neither does, the fluid looks the same along the axis, and
the direction has no part along it. The one case that is excluded is that both do, `Keeps`, as at a
wall without thickness, or where two blocks touch in an edge. Then a small step along the direction,
one axis after another, never leads into the fluid from outside.
-/

@[expose] public section

open Set Filter Topology
open scoped ContDiff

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

/-- **At walls that face one way along each axis some direction leads out**, and it has no part
along an axis on which moving leads in neither way. -/
theorem exists_leadsOut_of_keeps {Ω : Set ℝ³} {x : ℝ³}
    (one_way : ∀ i, Keeps Ω i true x ∨ Keeps Ω i false x) :
    ∃ v, LeadsOut Ω x v ∧ ∀ i, (∀ up, Keeps Ω i up x) → v i = 0 := by
  classical
  let v : ℝ³ := WithLp.toLp 2 fun i =>
    if Keeps Ω i true x then if Keeps Ω i false x then 0 else 1 else -1
  have v_eq (i : Fin 3) :
      v i = if Keeps Ω i true x then if Keeps Ω i false x then 0 else 1 else -1 := rfl
  obtain ⟨ε, ε_pos, steps⟩ := exists_mem_of_steps (Ω := Ω) (x := x) (v := v) fun i => by
    rw [v_eq]
    by_cases one : Keeps Ω i true x <;> by_cases two : Keeps Ω i false x
    · simp [one, two]
    · simp [one, two]
    · simp [one, two]
    · exact absurd (one_way i) (not_or.mpr ⟨one, two⟩)
  refine ⟨v, ?_, fun i both => by simp [v_eq, both]⟩
  have start : Tendsto (fun p : ℝ³ × ℝ³ × ℝ => p.1) (𝓝 (x, v, 0)) (𝓝 x) :=
    Continuous.tendsto' (by fun_prop) _ _ rfl
  have stop : Tendsto (fun p : ℝ³ × ℝ³ × ℝ => p.1 + p.2.2 • p.2.1) (𝓝 (x, v, 0)) (𝓝 x) :=
    Continuous.tendsto' (by fun_prop) _ _ (by simp)
  have ways : Tendsto (fun p : ℝ³ × ℝ³ × ℝ => p.2.1) (𝓝 (x, v, 0)) (𝓝 v) :=
    Continuous.tendsto' (by fun_prop) _ _ rfl
  have part {a b : ℝ³} {r : ℝ} (near : a ∈ Metric.ball b r) (j : Fin 3) : |a j - b j| < r := by
    refine lt_of_le_of_lt ?_ near
    rw [dist_eq_norm, ← PiLp.sub_apply, ← Real.norm_eq_abs]
    exact PiLp.norm_apply_le (a - b) j
  filter_upwards [start.eventually (Metric.ball_mem_nhds x ε_pos),
    stop.eventually (Metric.ball_mem_nhds x ε_pos),
    ways.eventually (Metric.ball_mem_nhds v one_pos)] with ⟨y, w, t⟩ here there way t_pos off inside
  refine off (steps y _ (part here) (part there) (fun j => ?_) inside)
  have near := abs_lt.mp (part way j)
  have moved : (y + t • w) j - y j = t * w j := by simp
  simp only at near t_pos
  rw [moved]
  by_cases up : v j = 1
  · rw [up] at near ⊢
    exact .inl (mul_nonneg one_pos.le (mul_nonneg t_pos.le (by linarith)))
  by_cases down : v j = -1
  · rw [down] at near ⊢
    exact .inl (by nlinarith)
  · exact .inr ⟨up, down⟩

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

namespace Device

variable {σ : Type*} {device : Device σ} {axis : σ → Fin 3} {c : σ → ℝ}

/-- The walls are on the boundary of the fluid. -/
theorem closure_wall_subset : closure device.wall ⊆ closure device.Ω :=
  closure_minimal (sdiff_subset.trans frontier_subset_closure) isClosed_closure

/-- So those of a bounded device are compact. -/
theorem isCompact_closure_wall (bounded : Bornology.IsBounded device.Ω) :
    IsCompact (closure device.wall) :=
  bounded.isCompact_closure.of_isClosed_subset isClosed_closure closure_wall_subset

/-- **Walls can be drawn off the fluid** if at each of their places some direction leads out of it,
and beside a port one that runs along the port. The set `Ω'` holds the fluid, and goes on behind the
ports. -/
theorem exists_drawsOff (bounded : Bornology.IsBounded device.Ω) (flush : device.Flush axis c)
    {Ω' : Set ℝ³} (over : device.Ω ⊆ Ω') (off : ∀ x ∈ closure device.wall, x ∉ Ω')
    (out : ∀ x ∈ closure device.wall, ∃ v, LeadsOut Ω' x v)
    (beside : ∀ p, ∀ x ∈ device.port p, x ∈ closure device.wall →
      ∃ v, v (axis p) = 0 ∧ LeadsOut Ω' x v) :
    ∃ ν, device.DrawsOff axis ν := by
  have wall_compact := isCompact_closure_wall bounded
  obtain ⟨g, g_smooth, leads, δ, δ_pos, along⟩ := exists_leadsOut (Ω := Ω') isClosed_closure
    flush.busy flush.closed flush.apart (D := fun p => {v | v (axis p) = 0})
    (fun p v v_mem w w_mem a b _ _ _ => by
      simp only [mem_ofPred_eq] at v_mem w_mem ⊢
      simp [v_mem, w_mem]) (fun p => ⟨0, by simp⟩) out fun p _ => beside p
  -- the field may be read a little beside
  obtain ⟨d, d_pos, d_le, reads⟩ : ∃ d > 0, d ≤ δ ∧ ∀ x ∈ closure device.wall, ∀ y,
      dist y x < d → LeadsOut Ω' x (g y) := by
    have open_near := (LeadsOut.isOpen Ω').preimage (f := fun p : ℝ³ × ℝ³ => (p.1, g p.2))
        (continuous_fst.prodMk (g_smooth.continuous.comp continuous_snd))
    obtain ⟨d, d_pos, sub⟩ := (wall_compact.image (f := fun x => (x, x))
      (by fun_prop)).exists_thickening_subset_open open_near (image_subset_iff.mpr leads)
    refine ⟨min d δ, by positivity, min_le_right _ _, fun x x_mem y y_near => ?_⟩
    refine sub (a := (x, y)) (Metric.mem_thickening_iff.mpr ⟨(x, x), mem_image_of_mem _ x_mem, ?_⟩)
    rw [Prod.dist_eq, dist_self]
    exact max_lt d_pos (y_near.trans_le (min_le_left _ _))
  -- the places are read where the planes of the ports rest
  obtain ⟨ρ, ρ_smooth, ρ_near, ρ_rests⟩ :=
    exists_rest (flush.busy.image c) (by positivity : 0 < d / 6)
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
  let field (x : ℝ³) : ℝ³ := g (rest x)
  have field_smooth : ContDiff ℝ ∞ field := g_smooth.comp rest_smooth
  obtain ⟨χ, χ_smooth, χ_compact, χ_one⟩ := exists_cutoff bounded.closure
  have same {x : ℝ³} (x_mem : x ∈ closure device.Ω) : (fun x => χ x • field x) =ᶠ[𝓝 x] field := by
    filter_upwards [χ_one x x_mem] with y one
    simp [one]
  have port_mem {p : σ} {x : ℝ³} (x_mem : x ∈ device.port p) : x ∈ closure device.Ω :=
    frontier_subset_closure (device.port_subset p x_mem)
  have busy {p : σ} {x : ℝ³} (x_mem : x ∈ device.port p) : p ∈ flush.busy := by
    by_contra shut
    simp [flush.port_eq_empty shut] at x_mem
  refine ⟨fun x => χ x • field x, χ_smooth.smul field_smooth, χ_compact.smul_right, ?_,
    fun p => ?_, fun p x x_mem j => ?_⟩
  · obtain ⟨T, T_pos, steps⟩ := exists_steps_leadOut wall_compact off field_smooth.continuous
      fun x x_mem => reads x x_mem _ (by linarith [rest_near x])
    refine ⟨T, T_pos, fun t t_mem x x_mem inside => ?_⟩
    obtain ⟨z, z_mem, z_near⟩ :=
      Metric.mem_closure_iff.mp inside (T * t) (mul_pos T_pos t_mem.1)
    refine steps t t_mem x x_mem x (by simpa using T_pos.le) z ?_ (over z_mem)
    have here : χ x • field x = field x := (same (closure_wall_subset x_mem)).self_of_nhds
    rw [nudge, here, dist_comm] at z_near
    exact z_near.le
  · refine eventually_nhdsSet_iff_forall.mpr fun x x_mem => ?_
    filter_upwards [Metric.ball_mem_nhds x (half_pos d_pos)] with y y_near
    have y_near : dist y x < d / 2 := y_near
    have none : g (rest y) (axis p) = 0 := along p (busy x_mem) _
      (Metric.mem_cthickening_of_dist_le _ x _ _ x_mem
        (by linarith [dist_triangle (rest y) y x, rest_near y]))
    change χ y * g (rest y) (axis p) = 0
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
        (Finset.mem_image_of_mem c (busy x_mem))
      have at_x := flush.on p x x_mem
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
      change g (rest (line s)) = _
      rw [this]
    rw [along.unique ((hasDerivAt_const (0 : ℝ) (field x)).congr_of_eventuallyEq flat)]
    rfl

end Device

end MicroSimulator
