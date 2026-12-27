module

public import MicroSimulator.Coupling.Exchange.FlowReading /- siteRead -/
public import MicroSimulator.Coupling.Exchange.SideVelocity /- sideFace -/
public import MicroSimulator.Flow.Resolved.Stress /- the force `lag` of a solve -/

/-!
# The work of what the cells did before

A run solves its flow with the drag of the cells on the new velocity, and with what the cells push
by the velocity they read of the solve before. An error of that solve thus drives the next one, and
it is no smaller for a finer grid or a shorter step. What keeps it from growing is that the cells
return no more than they take.

Each cell `c` spreads its drag `ζ c` over the sites by its weights `p c`, and the drag on a face is
the mean of what lies beside it, `FluidGrid.sidesDrag`. It spreads a push `ζ c • r c` in the same
way, `FluidGrid.sidesPush`. The work of these pushes on an error `e` is at most half of what the
drag takes of `e`, and half of the squares of `r`, `FluidGrid.sum_mul_sidesPush_le`. Where `r c` is
what the cell read of an error before, a mean squared is at most the mean of the squares, and the
squares are at most what the drag took of that error, `FluidGrid.sum_siteRead_sq_le`. So half of the
drag's energy pays for the new error, and the other half is owed to the old one.

At a port a face has fluid on one side alone, and the mean there is that of one site. The weights of
a cell beside a port add up to a little more over the faces than over the sites. The number `S`
bounds them.
-/

@[expose] public section

open MeasureTheory Set
open MicroSimulator.Lattice (Direction)
open Filter Topology

namespace MicroSimulator.FluidGrid

variable {κ : Type*} [Fintype κ] {g : FluidGrid ℝ}

/-- **The weights of the fluid sites on all sites**, zero in the solid. -/
noncomputable def onSites (g : FluidGrid ℝ) (p : g.FluidSite → ℝ) (t : g.shape.Sites) : ℝ :=
  if fluid : g.fluid t then p ⟨t, fluid⟩ else 0

/-- **The drag on the faces** of cells with the drags `ζ` and the weights `p`, over the volume of a
site and the viscosity, `m = V μ`. -/
noncomputable def sidesDrag (g : FluidGrid ℝ) (p : κ → g.FluidSite → ℝ) (ζ : κ → ℝ) (m : ℝ)
    (x : g.shape.Face) : ℝ :=
  ∑ c, ζ c * g.meanBeside (g.onSites (p c)) x / m

/-- **The push on the faces** of cells that each push by its drag times `r c`. -/
noncomputable def sidesPush (g : FluidGrid ℝ) (p : κ → g.FluidSite → ℝ) (ζ : κ → ℝ) (m : ℝ)
    (r : κ → ℝ³) (x : g.shape.Face) : ℝ :=
  ∑ c, ζ c * r c x.1 * g.meanBeside (g.onSites (p c)) x / m

/-- The mean beside a face is not less than half of what stands on its two sides. -/
private theorem half_le_meanBeside {f : g.shape.Sites → ℝ} (nonneg : ∀ t, 0 ≤ f t)
    (solid : ∀ t, g.fluid t = false → f t = 0) (x : g.shape.Face) :
    ((g.shape.lowerSite x.1 x.2).elim 0 f + (g.shape.upperSite x.1 x.2).elim 0 f) / 2 ≤
      g.meanBeside f x := by
  unfold meanBeside
  rcases g.shape.lowerSite x.1 x.2 with _ | t <;> rcases g.shape.upperSite x.1 x.2 with _ | t' <;>
    simp only [Option.filter_none, Option.filter_some, Option.elim_none, Option.elim_some]
  · simp
  · cases fluid : g.fluid t'
    · simp [solid t' fluid]
    · simp only [↓reduceIte]
      linarith [nonneg t']
  · cases fluid : g.fluid t
    · simp [solid t fluid]
    · simp only [↓reduceIte]
      linarith [nonneg t]
  · cases fluid : g.fluid t <;> cases fluid' : g.fluid t' <;>
      simp only [Bool.false_eq_true, ↓reduceIte]
    · simp [solid t fluid, solid t' fluid']
    · linarith [nonneg t', solid t fluid]
    · linarith [nonneg t, solid t' fluid']
    · exact le_rfl

/-- No weight is negative. -/
theorem onSites_nonneg {p : g.FluidSite → ℝ} (nonneg : ∀ t, 0 ≤ p t) (t : g.shape.Sites) :
    0 ≤ g.onSites p t := by
  unfold onSites
  split_ifs
  exacts [nonneg _, le_rfl]

/-- A mean of what is not negative is not negative. -/
theorem meanBeside_onSites_nonneg {p : g.FluidSite → ℝ} (nonneg : ∀ t, 0 ≤ p t)
    (x : g.shape.Face) : 0 ≤ g.meanBeside (g.onSites p) x := by
  have all := onSites_nonneg nonneg
  refine le_trans ?_ (half_le_meanBeside all (fun t solid => by simp [onSites, solid]) x)
  have side (o : Option g.shape.Sites) : 0 ≤ o.elim 0 (g.onSites p) := by
    cases o
    exacts [le_rfl, all _]
  linarith [side (g.shape.lowerSite x.1 x.2), side (g.shape.upperSite x.1 x.2)]

/-- What stands on the two sides of the faces along an axis, by the faces and by the sites. -/
private theorem sum_halves (a : Fin 3) (G : g.shape.Faces a → ℝ) (f : g.shape.Sites → ℝ) :
    ∑ i, G i * (((g.shape.lowerSite a i).elim 0 f + (g.shape.upperSite a i).elim 0 f) / 2) =
      ∑ t, f t * ((G (g.shape.lowerFace a t) + G (g.shape.upperFace a t)) / 2) := by
  have lower : ∑ i, G i * (g.shape.upperSite a i).elim 0 f =
      ∑ t, f t * G (g.shape.lowerFace a t) := by
    have pick (i : g.shape.Faces a) : (g.shape.upperSite a i).elim 0 f =
        ∑ t, if i = g.shape.lowerFace a t then f t else 0 := by
      simp only [← Shape.upperSite_eq_some]
      cases g.shape.upperSite a i <;> simp
    simp only [pick, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun t _ => by simp [mul_comm]
  have upper : ∑ i, G i * (g.shape.lowerSite a i).elim 0 f =
      ∑ t, f t * G (g.shape.upperFace a t) := by
    have pick (i : g.shape.Faces a) : (g.shape.lowerSite a i).elim 0 f =
        ∑ t, if i = g.shape.upperFace a t then f t else 0 := by
      simp only [← Shape.lowerSite_eq_some]
      cases g.shape.lowerSite a i <;> simp
    simp only [pick, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun t _ => by simp [mul_comm]
  calc _ = (∑ i, G i * (g.shape.lowerSite a i).elim 0 f +
        ∑ i, G i * (g.shape.upperSite a i).elim 0 f) / 2 := by
        rw [← Finset.sum_add_distrib, Finset.sum_div]
        exact Finset.sum_congr rfl fun i _ => by ring
    _ = _ := by
        rw [lower, upper, ← Finset.sum_add_distrib, Finset.sum_div]
        exact Finset.sum_congr rfl fun t _ => by ring

/-- A sum over the fluid sites is one over all sites. -/
private theorem sum_onSites (p : g.FluidSite → ℝ) (F : g.shape.Sites → ℝ) :
    ∑ t, g.onSites p t * F t = ∑ t : g.FluidSite, p t * F t := by
  have solid : ∑ t : {t // ¬g.fluid t}, g.onSites p t * F t = 0 :=
    Finset.sum_eq_zero fun t _ => by simp [onSites, t.2]
  rw [← Fintype.sum_subtype_add_sum_subtype (fun t => g.fluid t = true), solid, add_zero]
  exact Finset.sum_congr rfl fun t _ => by simp [onSites, t.2]

/-- What the sites add up from their two faces along an axis is at most what the faces add up from
the means beside them. -/
private theorem sum_sides_le {p : g.FluidSite → ℝ} (nonneg : ∀ t, 0 ≤ p t)
    {G : g.shape.Face → ℝ} (G_nonneg : ∀ x, 0 ≤ G x) (a : Fin 3) :
    ∑ t, p t * ((G (g.sideFace t (a, false)) + G (g.sideFace t (a, true))) / 2) ≤
      ∑ i, G ⟨a, i⟩ * g.meanBeside (g.onSites p) ⟨a, i⟩ := by
  have halves := sum_halves a (fun i => G ⟨a, i⟩) (g.onSites p)
  rw [sum_onSites p fun t => (G ⟨a, g.shape.lowerFace a t⟩ + G ⟨a, g.shape.upperFace a t⟩) / 2]
    at halves
  exact halves.symm.trans_le (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
    (half_le_meanBeside (onSites_nonneg nonneg) (fun t solid => by simp [onSites, solid]) ⟨a, i⟩)
      (G_nonneg _))

/-- **What a cell reads of an error, squared**, is at most the mean of the squares beside it. -/
theorem norm_siteRead_sq_le {p : g.FluidSite → ℝ} (nonneg : ∀ t, 0 ≤ p t) (sum_le : ∑ t, p t ≤ 1)
    (e : g.shape.Face → ℝ) :
    ‖g.siteRead p e‖ ^ 2 ≤ ∑ x, e x ^ 2 * g.meanBeside (g.onSites p) x := by
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_sigma]
  refine Finset.sum_le_sum fun a _ => ?_
  let m (t : g.FluidSite) : ℝ := (e (g.sideFace t (a, false)) + e (g.sideFace t (a, true))) / 2
  have cauchy : (∑ t, p t * m t) ^ 2 ≤ (∑ t, p t) * ∑ t, p t * m t ^ 2 :=
    Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ (fun t _ => nonneg t)
      (fun t _ => mul_nonneg (nonneg t) (sq_nonneg _)) fun t _ => le_of_eq (by ring)
  have squares : 0 ≤ ∑ t, p t * m t ^ 2 :=
    Finset.sum_nonneg fun t _ => mul_nonneg (nonneg t) (sq_nonneg _)
  rw [Real.norm_eq_abs, sq_abs]
  refine (cauchy.trans (mul_le_of_le_one_left squares sum_le)).trans (le_trans
    (Finset.sum_le_sum fun t _ => mul_le_mul_of_nonneg_left ?_ (nonneg t))
      (sum_sides_le nonneg (G := fun x => e x ^ 2) (fun x => sq_nonneg _) a))
  simp only [m]
  linarith [sq_nonneg (e (g.sideFace t (a, false)) - e (g.sideFace t (a, true)))]

variable {p : κ → g.FluidSite → ℝ} {ζ : κ → ℝ} {m : ℝ}

/-- The mean beside a face adds up. -/
theorem meanBeside_sum (k : κ → ℝ) (f : κ → g.shape.Sites → ℝ) (x : g.shape.Face) :
    g.meanBeside (fun t => ∑ c, k c * f c t) x = ∑ c, k c * g.meanBeside (f c) x := by
  unfold meanBeside
  split
  · rw [← Finset.sum_add_distrib, Finset.sum_div]
    exact Finset.sum_congr rfl fun c _ => by ring
  all_goals simp

/-- The drag of the cells slows the fluid. -/
theorem sidesDrag_nonneg (nonneg : ∀ c t, 0 ≤ p c t) (ζ_nonneg : ∀ c, 0 ≤ ζ c) (m_pos : 0 < m)
    (x : g.shape.Face) : 0 ≤ g.sidesDrag p ζ m x :=
  Finset.sum_nonneg fun c _ => div_nonneg (mul_nonneg (ζ_nonneg c)
    (meanBeside_onSites_nonneg (nonneg c) x)) m_pos.le

/-- **What the cells read of an error weighs no more than what their drag takes of it.** -/
theorem sum_siteRead_sq_le (nonneg : ∀ c t, 0 ≤ p c t) (sum_le : ∀ c, ∑ t, p c t ≤ 1)
    (ζ_nonneg : ∀ c, 0 ≤ ζ c) (m_pos : 0 < m) (e : g.shape.Face → ℝ) :
    ∑ c, ζ c * ‖g.siteRead (p c) e‖ ^ 2 / m ≤ ∑ x, g.sidesDrag p ζ m x * e x ^ 2 := by
  have swapped : ∑ x, g.sidesDrag p ζ m x * e x ^ 2 =
      ∑ c, ζ c * (∑ x, e x ^ 2 * g.meanBeside (g.onSites (p c)) x) / m := by
    simp only [sidesDrag, Finset.sum_mul, Finset.mul_sum, Finset.sum_div]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun x _ => by ring
  rw [swapped]
  refine Finset.sum_le_sum fun c _ => div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (norm_siteRead_sq_le (nonneg c) (sum_le c) e) (ζ_nonneg c)) m_pos.le

/-- **The work of the cells' pushes on an error** is at most half of what their drag takes of it,
and half of the squares of what they push by. -/
theorem sum_mul_sidesPush_le (nonneg : ∀ c t, 0 ≤ p c t) (ζ_nonneg : ∀ c, 0 ≤ ζ c)
    (m_pos : 0 < m) {S : ℝ}
    (S_le : ∀ c a, ∑ i, (if g.carries ⟨a, i⟩ then g.meanBeside (g.onSites (p c)) ⟨a, i⟩ else 0) ≤ S)
    {e : g.shape.Face → ℝ} (idle : ∀ x, g.carries x = false → e x = 0) (r : κ → ℝ³) :
    ∑ x, e x * g.sidesPush p ζ m r x ≤
      (∑ x, g.sidesDrag p ζ m x * e x ^ 2) / 2 + S / 2 * ∑ c, ζ c * ‖r c‖ ^ 2 / m := by
  let q (c : κ) (x : g.shape.Face) : ℝ :=
    if g.carries x then g.meanBeside (g.onSites (p c)) x else 0
  have q_nonneg (c : κ) (x : g.shape.Face) : 0 ≤ q c x := by
    simp only [q]
    split_ifs
    exacts [meanBeside_onSites_nonneg (nonneg c) x, le_rfl]
  have spread (c : κ) : ∑ x : g.shape.Face, r c x.1 ^ 2 * q c x ≤ S * ‖r c‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_sigma, Finset.mul_sum]
    refine Finset.sum_le_sum fun a _ => ?_
    dsimp only
    rw [← Finset.mul_sum, Real.norm_eq_abs, sq_abs, mul_comm]
    exact mul_le_mul_of_nonneg_right (S_le c a) (sq_nonneg _)
  have young : ∑ x, e x * g.sidesPush p ζ m r x ≤ (∑ x, g.sidesDrag p ζ m x * e x ^ 2) / 2 +
      ∑ c, ζ c / m * (∑ x : g.shape.Face, r c x.1 ^ 2 * q c x) / 2 := by
    have swapped : ∑ c, ζ c / m * (∑ x : g.shape.Face, r c x.1 ^ 2 * q c x) / 2 =
        ∑ x : g.shape.Face, ∑ c, ζ c / m * (r c x.1 ^ 2 * q c x) / 2 := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun c _ => by rw [Finset.mul_sum, Finset.sum_div]
    rw [swapped, Finset.sum_div, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun x _ => ?_
    simp only [sidesPush, sidesDrag, Finset.mul_sum, Finset.sum_mul, Finset.sum_div,
      ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun c _ => ?_
    have weight : 0 ≤ ζ c / m * q c x :=
      mul_nonneg (div_nonneg (ζ_nonneg c) m_pos.le) (q_nonneg c x)
    have square := mul_nonneg weight (sq_nonneg (e x - r c x.1))
    have same : e x * g.meanBeside (g.onSites (p c)) x = e x * q c x := by
      by_cases carries : g.carries x
      · simp [q, carries]
      · simp [idle x (by simpa using carries)]
    calc e x * (ζ c * r c x.1 * g.meanBeside (g.onSites (p c)) x / m)
        = ζ c / m * r c x.1 * (e x * g.meanBeside (g.onSites (p c)) x) := by ring
      _ = ζ c / m * q c x * (e x * r c x.1) := by rw [same]; ring
      _ ≤ ζ c / m * q c x * (e x ^ 2 + r c x.1 ^ 2) / 2 := by linarith
      _ = ζ c / m * (e x * (e x * q c x)) / 2 + ζ c / m * (r c x.1 ^ 2 * q c x) / 2 := by ring
      _ = _ := by rw [← same]; ring
  refine young.trans (add_le_add_right ?_ _)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun c _ => ?_
  have := mul_le_mul_of_nonneg_left (spread c) (div_nonneg (ζ_nonneg c) m_pos.le)
  calc ζ c / m * (∑ x : g.shape.Face, r c x.1 ^ 2 * q c x) / 2
      ≤ ζ c / m * (S * ‖r c‖ ^ 2) / 2 := by linarith
    _ = _ := by ring

/-! ### The layer beside the ports -/

variable {σ : Type*} {device : Device σ} {axis : σ → Fin 3}

/-- The layer beside the ports fills as little as one likes. -/
private theorem exists_layer_le (bounded : Bornology.IsBounded device.Ω)
    (few : {i | (device.port i).Nonempty}.Finite) (closed : ∀ i, IsCompact (device.port i)) {ε : ℝ}
    (ε_pos : 0 < ε) : ∃ δ > 0, ∀ r, 0 < r → r ≤ δ →
      (volume.restrict device.Ω).real (Metric.cthickening r (⋃ i, device.port i)) ≤ ε := by
  set ports : Set ℝ³ := ⋃ i, device.port i with ports_eq
  have ports_closed : IsClosed ports := by
    have same : ports = ⋃ i ∈ {i | (device.port i).Nonempty}, device.port i := by
      ext x
      simp only [ports_eq, mem_iUnion, mem_ofPred_eq, exists_prop]
      exact ⟨fun ⟨i, x_mem⟩ => ⟨i, ⟨x, x_mem⟩, x_mem⟩, fun ⟨i, _, x_mem⟩ => ⟨i, x_mem⟩⟩
    rw [same]
    exact few.isClosed_biUnion fun i _ => (closed i).isClosed
  have outside : volume.restrict device.Ω ports = 0 := by
    rw [Measure.restrict_apply ports_closed.measurableSet]
    have none : ports ∩ device.Ω = ∅ := by
      refine disjoint_iff_inter_eq_empty.mp (disjoint_left.mpr fun x x_mem inside => ?_)
      obtain ⟨i, x_mem⟩ := mem_iUnion.mp x_mem
      exact (device.open_Ω.frontier_eq ▸ device.port_subset i x_mem).2 inside
    rw [none, measure_empty]
  have finite : IsFiniteMeasure (volume.restrict device.Ω) :=
    ⟨by simpa using bounded.measure_lt_top⟩
  have thin := tendsto_measure_cthickening_of_isClosed (μ := volume.restrict device.Ω)
    ⟨1, one_pos, measure_ne_top _ _⟩ ports_closed
  rw [outside] at thin
  have real := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp thin
  rw [ENNReal.toReal_zero] at real
  obtain ⟨δ, δ_pos, small⟩ := Metric.eventually_nhds_iff.mp (real.eventually (gt_mem_nhds ε_pos))
  refine ⟨δ / 2, half_pos δ_pos, fun r r_pos r_le => (small ?_).le⟩
  rw [Real.dist_eq, sub_zero, abs_of_pos r_pos]
  linarith

/-- Sites whose boxes lie in a set are no more than fill it. -/
private theorem card_mul_le_of_subset {o : ℝ³} (h_pos : ∀ a, 0 < g.h a)
    (bounded : Bornology.IsBounded device.Ω) (inside : ∀ t, g.fluid t → g.tile o t ⊆ device.Ω)
    {A : Set ℝ³} (T : Finset g.FluidSite) (within : ∀ t ∈ T, g.tile o t ⊆ A) :
    (T.card : ℝ) * ∏ a, g.h a ≤ (volume.restrict device.Ω).real A := by
  have finite : IsFiniteMeasure (volume.restrict device.Ω) :=
    ⟨by simpa using bounded.measure_lt_top⟩
  have box (t : g.shape.Sites) : MeasurableSet (g.tile o t) := isOpen_boxRegion.measurableSet
  have whole := measureReal_biUnion_finset (μ := volume.restrict device.Ω) (s := T)
    (f := fun t : g.FluidSite => g.tile o t)
    (fun t _ t' _ other => disjoint_tile h_pos fun same => other (Subtype.ext same))
    fun t _ => box t
  have own (t : g.FluidSite) :
      (volume.restrict device.Ω).real (g.tile o t) = ∏ a, g.h a := by
    rw [measureReal_restrict_apply (box t), inter_eq_left.mpr (inside t t.2), volume_tile h_pos]
  simp only [own, Finset.sum_const, nsmul_eq_mul] at whole
  rw [← whole]
  exact measureReal_mono (iUnion₂_subset within)

/-- **Beside the ports there is little room.** For a cell whose weights are at most `W` by volume,
the weights on the faces that carry flow add up to little more than one on a fine grid, whatever
the cell. -/
theorem exists_sum_meanBeside_le (bounded : Bornology.IsBounded device.Ω)
    (few : {i | (device.port i).Nonempty}.Finite)
    (closed : ∀ i, IsCompact (device.port i)) {W : ℝ} (W_nonneg : 0 ≤ W) {ε : ℝ} (ε_pos : 0 < ε) :
    ∃ δ > 0, ∀ {g : FluidGrid ℝ} {o : ℝ³} {P : σ → ℝ} {held : g.shape.Face → ℝ}, (∀ a, 0 < g.h a) →
      ∑ a, g.h a ≤ δ → g.IsLaidOver o device axis P held → ∀ {p : g.FluidSite → ℝ},
        (∀ t, 0 ≤ p t) → ∑ t, p t ≤ 1 → (∀ t, p t ≤ (∏ a, g.h a) * W) → ∀ a,
          ∑ i, (if g.carries ⟨a, i⟩ then g.meanBeside (g.onSites p) ⟨a, i⟩ else 0) ≤ 1 + ε := by
  classical
  let ports : Set ℝ³ := ⋃ i, device.port i
  obtain ⟨δ, δ_pos, small⟩ := exists_layer_le bounded few closed
    (by positivity : 0 < ε / (W + 1))
  refine ⟨δ, δ_pos, fun {g o P held} h_pos h_le laid p nonneg sum_le p_le a => ?_⟩
  have layer := small _ (Finset.sum_pos (fun a _ => h_pos a) Finset.univ_nonempty) h_le
  let V := ∏ a, g.h a
  have V_pos : 0 < V := Finset.prod_pos fun a _ => h_pos a
  let f := g.onSites p
  -- the sites beside the ports
  let T : Finset g.FluidSite := Finset.univ.filter fun t =>
    g.tile o t ⊆ Metric.cthickening (∑ a, g.h a) ports
  let f' := g.onSites fun t => if t ∈ T then p t else 0
  have f'_eq {t : g.shape.Sites} (within : g.tile o t ⊆ Metric.cthickening (∑ a, g.h a) ports) :
      f' t = f t := by
    simp [f', f, onSites, T, within]
  have f'_nonneg : ∀ t, 0 ≤ f' t := onSites_nonneg fun t => by
    split_ifs
    exacts [nonneg t, le_rfl]
  have f_nonneg : ∀ t, 0 ≤ f t := onSites_nonneg nonneg
  have beside (i : g.shape.Faces a) (carries : g.carries ⟨a, i⟩) (up : Bool) (t : g.shape.Sites)
      (none : (if up then g.shape.upperSite a i else g.shape.lowerSite a i) = Option.none)
      (i_eq : (⟨a, i⟩ : g.shape.Face) = g.sideOf t (a, up)) :
      g.tile o t ⊆ Metric.cthickening (∑ a, g.h a) ports := by
    obtain ⟨j, _, there⟩ := laid.port ⟨a, i⟩ up carries none
    intro y y_mem
    refine Metric.mem_cthickening_of_dist_le y (g.onFace o ⟨a, i⟩ middle) _ _
      (mem_iUnion.mpr ⟨j, there middle⟩) ?_
    rw [i_eq]
    exact dist_le_of_mem_closure_tile h_pos (subset_closure y_mem) (onFace_sideOf_mem h_pos t _ _)
  have each (i : g.shape.Faces a) :
      (if g.carries ⟨a, i⟩ then g.meanBeside f ⟨a, i⟩ else 0) ≤
        1 * (((g.shape.lowerSite a i).elim 0 f + (g.shape.upperSite a i).elim 0 f) / 2) +
          1 * (((g.shape.lowerSite a i).elim 0 f' + (g.shape.upperSite a i).elim 0 f') / 2) := by
    have side {F : g.shape.Sites → ℝ} (F_nonneg : ∀ t, 0 ≤ F t) (s : Option g.shape.Sites) :
        0 ≤ s.elim 0 F := by
      cases s
      exacts [le_rfl, F_nonneg _]
    have one := side f_nonneg (g.shape.lowerSite a i)
    have two := side f_nonneg (g.shape.upperSite a i)
    have three := side f'_nonneg (g.shape.lowerSite a i)
    have four := side f'_nonneg (g.shape.upperSite a i)
    split_ifs with carries
    swap
    · linarith
    have clear := laid.clear _ carries
    unfold isClear at clear
    rw [Bool.and_eq_true] at clear
    unfold meanBeside
    cases below : g.shape.lowerSite a i with
    | none =>
      cases above : g.shape.upperSite a i with
      | none => simp
      | some t =>
        have fluid : g.fluid t := by simpa [above] using clear.2
        have same := f'_eq (beside i carries false t (by simpa using below) (by
          simp [sideOf, (Shape.upperSite_eq_some g.shape).mp above]))
        simp only [fluid, Option.filter_some, Option.filter_none, ↓reduceIte,
          Option.elim_some, Option.elim_none, same]
        linarith
    | some t =>
      have fluid : g.fluid t := by simpa [below] using clear.1
      cases above : g.shape.upperSite a i with
      | none =>
        have same := f'_eq (beside i carries true t (by simpa using above) (by
          simp [sideOf, (Shape.lowerSite_eq_some g.shape).mp below]))
        simp only [fluid, Option.filter_some, Option.filter_none, ↓reduceIte,
          Option.elim_some, Option.elim_none, same]
        linarith
      | some t' =>
        have fluid' : g.fluid t' := by simpa [above] using clear.2
        have := f'_nonneg t
        have := f'_nonneg t'
        simp only [fluid, fluid', Option.filter_some, ↓reduceIte, Option.elim_some]
        linarith
  refine (Finset.sum_le_sum fun i _ => each i).trans ?_
  rw [Finset.sum_add_distrib, sum_halves a (fun _ => 1) f, sum_halves a (fun _ => 1) f',
    sum_onSites, sum_onSites]
  simp only [add_self_div_two, mul_one]
  -- they fill at most the layer
  have counted : (T.card : ℝ) * V ≤ ε / (W + 1) :=
    (card_mul_le_of_subset h_pos bounded laid.inside T
      fun t t_mem => (Finset.mem_filter.mp t_mem).2).trans layer
  have rest : ∑ t : g.FluidSite, (if t ∈ T then p t else 0) ≤ ε := by
    rw [Finset.sum_ite_mem, Finset.univ_inter]
    refine (Finset.sum_le_card_nsmul _ _ _ fun t _ => p_le t).trans ?_
    rw [nsmul_eq_mul]
    calc (T.card : ℝ) * (V * W) = T.card * V * W := by ring
      _ ≤ ε / (W + 1) * (W + 1) := by gcongr; linarith
      _ = ε := by field_simp
  linarith

end MicroSimulator.FluidGrid
