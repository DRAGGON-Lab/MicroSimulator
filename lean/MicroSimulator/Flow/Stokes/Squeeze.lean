module

public import MicroSimulator.Flow.Stokes.Carriers /- IsApproached -/
public import MicroSimulator.Flow.Stokes.Displaced /- nudge, displaced -/
public import MicroSimulator.Flow.Stokes.Mirror /- Flush, extend -/

/-!
# Devices that can be drawn off their walls

A device is snug if every motion that vanishes at its walls in the sense of integrals is a limit of
smooth motions that vanish near them. This module proves it for a device from which the walls can be
drawn off, `isSnug_of_drawsOff`: there is a smooth field `ν` along which every place of a wall
leaves the device at once, `DrawsOff`. At a port the field runs along the port.

Take a motion that clings weakly to the walls, continue it by nothing behind the walls and by its
mirror image behind the ports, and read it a little farther along `ν`. A place near a wall then
reads what is behind the wall, which is nothing. So smearing the motion over a small enough cube
leaves it zero near the walls. What is read is made incompressible again by the cofactors of the
displacement. The result is a test velocity, and it comes near the motion as the displacement and
the cube become small.

The slopes of the motion have no part in this but that they stay near. So the same holds of a flow
that slips along the walls: test velocities come near it in the mean square,
`isApproached_of_drawsOff`.

A wall without thickness has no such field, since a place of it that is moved off one side of it is
moved into the fluid on the other.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal Gradient RealInnerProductSpace

namespace MicroSimulator.Device

variable {σ : Type*} {device : Device σ} {axis : σ → Fin 3} {c : σ → ℝ} {ν : ℝ³ → ℝ³}

variable (device) in
/-- **A field that draws the walls off a device**: moved along it, however little, every place of a
wall lies outside. -/
structure DrawsOff (axis : σ → Fin 3) (ν : ℝ³ → ℝ³) : Prop where
  /-- the field is smooth -/
  smooth : ContDiff ℝ ∞ ν
  /-- it vanishes far away -/
  compact : HasCompactSupport ν
  /-- the walls leave the device -/
  leaves : ∃ T > 0, ∀ t ∈ Ioc 0 T, ∀ x ∈ closure device.wall, nudge ν t x ∉ closure device.Ω
  /-- near a port it runs along the port -/
  along : ∀ i, ∀ᶠ y in 𝓝ˢ (device.port i), ν y (axis i) = 0
  /-- at a port it does not change across the port -/
  straight : ∀ i, ∀ x ∈ device.port i, ∀ b, stretch ν b (axis i) x = 0

/-! ### How far around a port -/

variable (device) in
/-- **A distance around the ports** within which each is alone, the fluid lies on one side of its
plane, and the field `ν` runs along it. -/
structure Reach (axis : σ → Fin 3) (c : σ → ℝ) (ν : ℝ³ → ℝ³) (δ : ℝ) : Prop where
  /-- there is some room -/
  pos : 0 < δ
  /-- the ports are apart -/
  apart : ∀ i k, i ≠ k → Disjoint (Metric.thickening δ (device.port i))
    (Metric.thickening δ (device.port k))
  /-- the fluid lies on one side -/
  inward : ∀ i, ∃ s : ℝ, s ≠ 0 ∧ ∀ y ∈ Metric.cthickening (2 * δ) (device.port i),
    y ∈ closure device.Ω → 0 ≤ s * (y (axis i) - c i) ∧ (y (axis i) = c i → y ∈ device.port i)
  /-- the field runs along the port -/
  along : ∀ i, ∀ y ∈ Metric.cthickening (2 * δ) (device.port i), ν y (axis i) = 0

/-- **What each port has in the end, all have**, if a port that is not open has it from the
start. -/
private theorem eventually_ports (flush : device.Flush axis c) {l : Filter ℝ} {P : σ → ℝ → Prop}
    (each : ∀ i, ∀ᶠ δ in l, P i δ) (shut : ∀ i, device.port i = ∅ → ∀ δ, P i δ) :
    ∀ᶠ δ in l, ∀ i, P i δ := by
  filter_upwards [(Finset.eventually_all flush.busy).mpr fun i _ => each i] with δ all i
  by_cases i_mem : i ∈ flush.busy
  exacts [all i i_mem, shut i (flush.port_eq_empty i_mem) δ]

/-- Parts of the ports that are compact make up a compact set. -/
private theorem isCompact_ports (flush : device.Flush axis c) {A : σ → Set ℝ³}
    (compact : ∀ i, IsCompact (A i)) (shut : ∀ i, device.port i = ∅ → A i = ∅) :
    IsCompact (⋃ i, A i) := by
  have same : ⋃ i, A i = ⋃ i ∈ flush.busy, A i := by
    refine subset_antisymm (iUnion_subset fun i => ?_) (iUnion₂_subset fun i _ =>
      subset_iUnion A i)
    by_cases i_mem : i ∈ flush.busy
    · exact subset_iUnion₂ (s := fun i _ => A i) i i_mem
    · rw [shut i (flush.port_eq_empty i_mem)]
      exact empty_subset _
  rw [same]
  exact flush.busy.isCompact_biUnion fun i _ => compact i

/-- There is such a distance. -/
private theorem exists_reach (flush : device.Flush axis c)
    (draws : device.DrawsOff axis ν) : ∃ δ, device.Reach axis c ν δ := by
  -- what holds near a port holds within every distance that is small enough
  have within {P : ℝ³ → Prop} {i : σ} (holds : ∀ᶠ y in 𝓝ˢ (device.port i), P y) :
      ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ y ∈ Metric.cthickening (2 * δ) (device.port i), P y := by
    obtain ⟨U, U_open, port_U, U_P⟩ := mem_nhdsSet_iff_exists.mp holds
    obtain ⟨δ, δ_pos, small⟩ := (flush.closed i).exists_cthickening_subset_open U_open port_U
    filter_upwards [Ioo_mem_nhdsGT (half_pos δ_pos)] with d d_mem y y_mem
    exact U_P (small (Metric.cthickening_mono (by linarith [d_mem.2]) _ y_mem))
  have apart : ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ i k, i ≠ k → Disjoint
      (Metric.thickening δ (device.port i)) (Metric.thickening δ (device.port k)) := by
    refine eventually_ports flush (fun i => eventually_ports flush (fun k => ?_)
      fun k shut δ _ => by simp [shut]) fun i shut δ k _ => by simp [shut]
    by_cases same : i = k
    · exact .of_forall fun _ ne => absurd same ne
    obtain ⟨δ, δ_pos, clear⟩ :=
      (flush.apart i k same).exists_thickenings (flush.closed i) (flush.closed k).isClosed
    filter_upwards [Ioo_mem_nhdsGT δ_pos] with d d_mem _
    exact clear.mono (Metric.thickening_mono d_mem.2.le _) (Metric.thickening_mono d_mem.2.le _)
  choose s s_ne side using flush.inward
  obtain ⟨δ, ⟨⟨apart, inward⟩, along⟩, pos⟩ :=
    (((apart.and (eventually_ports flush (fun i => within (side i))
      fun i shut δ => by simp [shut])).and (eventually_ports flush
        (fun i => within (draws.along i)) fun i shut δ => by simp [shut])).and
          self_mem_nhdsWithin).exists
  exact ⟨δ, pos, apart, fun i => ⟨s i, s_ne i, inward i⟩, along⟩

variable {δ : ℝ}

variable (device axis c) in
/-- The image of the fluid behind a port, with its boundary. -/
private def image (δ : ℝ) (i : σ) : Set ℝ³ :=
  mirror (axis i) (c i) '' (closure device.Ω ∩ Metric.cthickening δ (device.port i))

variable (device axis c) in
/-- All places at which a continued motion can be other than nothing. -/
private def reached (δ : ℝ) : Set ℝ³ := closure device.Ω ∪ ⋃ i, device.image axis c δ i

/-- An image is compact. -/
private theorem isCompact_image (bounded : Bornology.IsBounded device.Ω) (i : σ) :
    IsCompact (device.image axis c δ i) :=
  (bounded.isCompact_closure.inter_right Metric.isClosed_cthickening).image
    (contDiff_mirror _ _).continuous

/-- So are all of them together. -/
private theorem isCompact_reached (flush : device.Flush axis c)
    (bounded : Bornology.IsBounded device.Ω) : IsCompact (device.reached axis c δ) :=
  bounded.isCompact_closure.union (isCompact_ports flush (fun i => isCompact_image bounded i)
    fun i shut => by simp [image, shut])

/-- An image stays as near the port as the fluid that it is of. -/
private theorem image_subset (flush : device.Flush axis c) (δ_pos : 0 < δ) (i : σ) :
    device.image axis c δ i ⊆ Metric.cthickening δ (device.port i) := by
  rintro _ ⟨y, ⟨_, near⟩, rfl⟩
  rw [(flush.closed i).cthickening_eq_biUnion_closedBall δ_pos.le] at near ⊢
  obtain ⟨p, p_mem, y_p⟩ := mem_iUnion₂.mp near
  refine mem_iUnion₂.mpr ⟨p, p_mem, Metric.mem_closedBall.mpr ?_⟩
  rw [← mirror_eq_self (flush.on i p p_mem), dist_mirror]
  exact y_p

/-- **An image meets the fluid in the port alone.** -/
private theorem image_inter (reach : device.Reach axis c ν δ) {i : σ} {p : ℝ³}
    (p_image : p ∈ device.image axis c δ i) {x : ℝ³} (x_mem : x ∈ closure device.Ω)
    (x_near : x ∈ Metric.cthickening (2 * δ) (device.port i))
    (level : x (axis i) = p (axis i)) : p ∈ device.port i := by
  obtain ⟨y, ⟨y_mem, y_near⟩, rfl⟩ := p_image
  obtain ⟨s, s_ne, side⟩ := reach.inward i
  have wide : Metric.cthickening δ (device.port i) ⊆ Metric.cthickening (2 * δ) (device.port i) :=
    Metric.cthickening_mono (by linarith [reach.pos]) _
  have one := side x x_near x_mem
  have two := side y (wide y_near) y_mem
  rw [level, mirror_same] at one
  have none : s * (y (axis i) - c i) = 0 := le_antisymm (by linarith [one.1]) two.1
  have on : y (axis i) = c i := sub_eq_zero.mp ((mul_eq_zero.mp none).resolve_left s_ne)
  rw [mirror_eq_self on]
  exact two.2 on

/-- **A wall leaves the images too.** -/
private theorem nudge_notMem_reached (flush : device.Flush axis c)
    (reach : device.Reach axis c ν δ) {t : ℝ} {x : ℝ³} (x_mem : x ∈ closure device.Ω)
    (small : ‖t • ν x‖ ≤ δ) (leaves : nudge ν t x ∉ closure device.Ω) :
    nudge ν t x ∉ device.reached axis c δ := by
  rintro (inside | inside)
  · exact leaves inside
  obtain ⟨i, inside⟩ := mem_iUnion.mp inside
  have x_near : x ∈ Metric.cthickening (2 * δ) (device.port i) := by
    have near := image_subset flush reach.pos i inside
    rw [(flush.closed i).cthickening_eq_biUnion_closedBall reach.pos.le] at near
    obtain ⟨y, y_mem, y_near⟩ := mem_iUnion₂.mp near
    refine Metric.mem_cthickening_of_dist_le x y _ _ y_mem ?_
    have moved : dist x (nudge ν t x) ≤ δ := by
      rw [dist_eq_norm, nudge, ← sub_sub, sub_self, zero_sub, norm_neg]
      exact small
    linarith [dist_triangle x (nudge ν t x) y, Metric.mem_closedBall.mp y_near]
  have level : x (axis i) = nudge ν t x (axis i) := by
    simp [nudge, reach.along i x x_near]
  exact leaves (frontier_subset_closure (device.port_subset i
    (image_inter reach inside x_mem x_near level)))

/-- **About every place of the fluid** the continued motion obeys the laws of a motion, as far as
some distance around it. -/
private theorem exists_isSmooth (flush : device.Flush axis c)
    (reach : device.Reach axis c ν δ) (bounded : Bornology.IsBounded device.Ω) :
    ∃ ρ > 0, ∀ x ∈ closure device.Ω, ∀ z, dist z x ≤ ρ → ∀ ψ : ℝ³ → ℝ,
      tsupport ψ ⊆ Metric.closedBall z ρ → device.IsSmooth axis c δ ψ := by
  have δ_pos := reach.pos
  -- away from the ports the images are apart from the fluid
  let far (i : σ) : Set ℝ³ := device.image axis c δ i \ Metric.thickening (δ / 2) (device.port i)
  have far_compact : IsCompact (⋃ i, far i) :=
    isCompact_ports flush (fun i => (isCompact_image bounded i).diff Metric.isOpen_thickening)
      fun i shut => by simp [far, image, shut]
  have clear : Disjoint (⋃ i, far i) (closure device.Ω) := by
    refine disjoint_iUnion_left.mpr fun i => disjoint_left.mpr fun p p_mem inside => ?_
    have near := Metric.cthickening_mono (by linarith : δ ≤ 2 * δ) _
      (image_subset flush δ_pos i p_mem.1)
    exact p_mem.2 (Metric.self_subset_thickening (half_pos δ_pos) _
      (image_inter reach p_mem.1 inside near rfl))
  obtain ⟨η, η_pos, separate⟩ := clear.exists_thickenings far_compact isClosed_closure
  refine ⟨min (η / 3) (δ / 8), by positivity, fun x x_mem z z_near ψ support => ?_⟩
  have to_η := min_le_left (η / 3) (δ / 8)
  have to_δ := min_le_right (η / 3) (δ / 8)
  by_cases near : ∃ i, z ∈ Metric.thickening (3 * δ / 4) (device.port i)
  · obtain ⟨i, z_mem⟩ := near
    refine .inr ⟨i, fun y y_mem => ?_⟩
    obtain ⟨p, p_mem, z_p⟩ := Metric.mem_thickening_iff.mp z_mem
    refine Metric.mem_thickening_iff.mpr ⟨p, p_mem, ?_⟩
    linarith [dist_triangle y z p, Metric.mem_closedBall.mp (support y_mem)]
  · have off (i : σ) {y : ℝ³} (y_mem : y ∈ tsupport ψ) :
        y ∉ Metric.thickening (δ / 2) (device.port i) := fun y_near => near ⟨i, by
      obtain ⟨p, p_mem, y_p⟩ := Metric.mem_thickening_iff.mp y_near
      refine Metric.mem_thickening_iff.mpr ⟨p, p_mem, ?_⟩
      linarith [dist_triangle z y p, Metric.mem_closedBall'.mp (support y_mem)]⟩
    refine .inl fun k => ⟨disjoint_left.mpr fun y y_mem y_port =>
      off k y_mem (Metric.self_subset_thickening (half_pos δ_pos) _ y_port),
        fun y y_mem image_mem => ?_⟩
    have p_far : mirror (axis k) (c k) y ∈ ⋃ i, far i :=
      mem_iUnion.mpr ⟨k, ⟨⟨y, ⟨subset_closure y_mem.1,
        Metric.thickening_subset_cthickening _ _ y_mem.2⟩, rfl⟩, off k image_mem⟩⟩
    refine disjoint_left.mp separate (Metric.self_subset_thickening η_pos _ p_far)
      (Metric.mem_thickening_iff.mpr ⟨x, x_mem, ?_⟩)
    have close := Metric.mem_closedBall.mp (support image_mem)
    have total := dist_triangle (mirror (axis k) (c k) y) z x
    linarith

/-! ### The continued motion, smeared -/

section Continued

variable {F : Finset σ}

/-- A continued field is nothing beyond the fluid and its images. -/
private theorem extend_eq_zero {s : σ → ℝ} {f : ℝ³ → ℝ} {y : ℝ³}
    (outside : y ∉ device.reached axis c δ) : device.extend F axis c δ s f y = 0 := by
  have first : y ∉ device.Ω := fun inside => outside (.inl (subset_closure inside))
  rw [extend, indicator_of_notMem first, zero_add]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [indicator_of_notMem, mul_zero]
  exact fun inside => outside (.inr (mem_iUnion.mpr ⟨i, _, ⟨subset_closure inside.1,
    Metric.thickening_subset_cthickening _ _ inside.2⟩, mirror_mirror _ _ _⟩))

/-- In the fluid it is the field. -/
private theorem extend_eq_self (flush : device.Flush axis c) (reach : device.Reach axis c ν δ)
    {s : σ → ℝ} {f : ℝ³ → ℝ} {y : ℝ³} (y_mem : y ∈ device.Ω) :
    device.extend F axis c δ s f y = f y := by
  rw [extend, indicator_of_mem y_mem, add_eq_left]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [indicator_of_notMem, mul_zero]
  intro inside
  have y_image : y ∈ device.image axis c δ i :=
    ⟨_, ⟨subset_closure inside.1, Metric.thickening_subset_cthickening _ _ inside.2⟩,
      mirror_mirror _ _ _⟩
  have near := Metric.cthickening_mono (by linarith [reach.pos] : δ ≤ 2 * δ) _
    (image_subset flush reach.pos i y_image)
  have on := device.port_subset i (image_inter reach y_image (subset_closure y_mem) near rfl)
  rw [device.open_Ω.frontier_eq] at on
  exact on.2 y_mem

/-- **A continued field has a finite energy** if the field has. -/
private theorem memLp_extend {s : σ → ℝ} {f : ℝ³ → ℝ}
    (mem : MemLp f 2 (MeasureTheory.volume.restrict device.Ω)) :
    MemLp (device.extend F axis c δ s f) 2 := by
  have measurable : MeasurableSet device.Ω := device.open_Ω.measurableSet
  refine MemLp.add ((memLp_indicator_iff_restrict measurable.nullMeasurableSet).mpr mem)
    (memLp_finsetSum _ fun i _ => MemLp.const_mul ?_ _)
  have part : MemLp ((device.Ω ∩ Metric.thickening δ (device.port i)).indicator f) 2 := by
    refine (memLp_indicator_iff_restrict
      (measurable.inter Metric.isOpen_thickening.measurableSet).nullMeasurableSet).mpr ?_
    exact mem.mono_measure (Measure.restrict_mono inter_subset_left le_rfl)
  exact part.comp_measurePreserving (measurePreserving_mirror _ _)

variable (axis c δ) in
/-- The continued motion along the axis `a`. -/
private noncomputable def going (F : Finset σ) (W : device.VelocityField) (a : Fin 3) : ℝ³ → ℝ :=
  device.extend F axis c δ (onward axis a) fun x => W.fst x a

variable (axis c δ) in
/-- Its slopes, continued. -/
private noncomputable def sloping (F : Finset σ) (W : device.VelocityField) (j a : Fin 3) :
    ℝ³ → ℝ :=
  device.extend F axis c δ (fun i => mirrorSign (axis i) j * onward axis a i) fun x => W.snd x j a

variable {W : device.VelocityField}

/-- Both have a finite energy. -/
private theorem memLp_going (a : Fin 3) : MemLp (going axis c δ F W a) 2 := by
  refine memLp_extend ?_
  have whole := (Lp.memLp W.fst).restrict device.Ω
  rw [device.restrict_volume] at whole
  exact (EuclideanSpace.proj a : ℝ³ →L[ℝ] ℝ).comp_memLp' whole

private theorem memLp_sloping (j a : Fin 3) : MemLp (sloping axis c δ F W j a) 2 := by
  refine memLp_extend ?_
  have whole := (Lp.memLp W.snd).restrict device.Ω
  rw [device.restrict_volume] at whole
  exact ((EuclideanSpace.proj a : ℝ³ →L[ℝ] ℝ).comp
    (PiLp.proj 2 (fun _ : Fin 3 => ℝ³) j : VelocityGradient →L[ℝ] ℝ³)).comp_memLp' whole

/-- A weight reaches twice as far as its cube is wide. -/
private theorem tsupport_source_subset {r : ℝ} (r_pos : 0 < r) (z : ℝ³) :
    tsupport (source r z) ⊆ Metric.closedBall z (2 * r) :=
  closure_minimal (fun y some => Metric.mem_closedBall.mpr (by
    rw [dist_eq_norm]
    exact not_lt.mp fun far => some (source_eq_zero_of_lt r_pos far))) Metric.isClosed_closedBall

/-- **The slope of the smeared motion is the smeared slope.** -/
private theorem fderiv_going (clings : device.ClingsWeakly axis W) (flush : device.Flush axis c)
    (reach : device.Reach axis c ν δ) (bounded : Bornology.IsBounded device.Ω) {r : ℝ}
    (r_pos : 0 < r) {z : ℝ³} (place : device.IsSmooth axis c δ (source r z)) (j a : Fin 3) :
    fderiv ℝ (smear r (going axis c δ flush.busy W a)) z (EuclideanSpace.single j 1) =
      smear r (sloping axis c δ flush.busy W j a) z := by
  rw [fderiv_smear r_pos ((memLp_going a).locallyIntegrable one_le_two), neg_eq_iff_add_eq_zero,
    add_comm]
  have law := clings.extend_slope flush bounded reach.pos reach.apart (contDiff_source z)
    (hasCompactSupport_source r_pos z) place j a
  simp only [mul_comm (source r z _), mul_comm (fderiv ℝ _ _ _)] at law
  exact law

/-- **The smeared motion is not compressed.** -/
private theorem sum_fderiv_going (passes : device.Passes W.fst)
    (flush : device.Flush axis c) (reach : device.Reach axis c ν δ)
    (bounded : Bornology.IsBounded device.Ω) {r : ℝ} (r_pos : 0 < r) {z : ℝ³}
    (place : device.IsSmooth axis c δ (source r z)) :
    ∑ a, fderiv ℝ (smear r (going axis c δ flush.busy W a)) z (EuclideanSpace.single a 1) = 0 := by
  have law := ClingsWeakly.extend_incompressible passes flush bounded reach.pos reach.apart
    (contDiff_source z) (hasCompactSupport_source r_pos z) place
  simp only [mul_comm (fderiv ℝ _ _ _)] at law
  simp only [fderiv_smear r_pos ((memLp_going _).locallyIntegrable one_le_two),
    Finset.sum_neg_distrib, neg_eq_zero]
  exact law

/-- **In the plane of a port the smeared motion crosses it along the normal.** -/
private theorem going_eq_zero (flush : device.Flush axis c) (reach : device.Reach axis c ν δ)
    (bounded : Bornology.IsBounded device.Ω) {r : ℝ} (r_pos : 0 < r) {z : ℝ³} {i : σ}
    (on : z (axis i) = c i)
    (near : Metric.closedBall z (2 * r) ⊆ Metric.thickening δ (device.port i)) {b : Fin 3}
    (ne : b ≠ axis i) : smear r (going axis c δ flush.busy W b) z = 0 := by
  have source_mirror (y : ℝ³) : source r z (mirror (axis i) (c i) y) = source r z y := by
    refine Finset.prod_congr rfl fun k _ => ?_
    by_cases same : k = axis i
    · subst same
      rw [mirror_same, on, ← pulse_neg]
      congr 1
      ring
    · rw [mirror_of_ne same]
  have values := ClingsWeakly.integrableOn_fst bounded W b
  have folded := integral_mul_extend flush.busy (axis := axis) (c := c) (δ := δ)
    (onward axis b) values (contDiff_source (r := r) z).continuous
    (hasCompactSupport_source r_pos z)
  simp only [ClingsWeakly.images_eq flush reach.apart ((tsupport_source_subset r_pos z).trans near),
    source_mirror, onward, mirrorSign, ite_eq_right ne] at folded
  have turned : smear r (going axis c δ flush.busy W b) z =
      ∫ y, source r z y *
        device.extend flush.busy axis c δ (onward axis b) (fun x => W.fst x b) y :=
    integral_congr_ae (.of_forall fun y => mul_comm _ _)
  rw [turned]
  refine Eq.trans ?_ (folded.trans (by simp))
  rfl

/-- The smeared motion is nothing where the weight meets no fluid and no image. -/
private theorem smear_going_eq_zero {r : ℝ} (r_pos : 0 < r) {z : ℝ³}
    (clear : Disjoint (Metric.closedBall z (2 * r)) (device.reached axis c δ)) (b : Fin 3) :
    smear r (going axis c δ F W b) z = 0 := by
  refine integral_eq_zero_of_ae (.of_forall fun y => ?_)
  by_cases y_mem : y ∈ device.reached axis c δ
  · have none : source r z y = 0 := image_eq_zero_of_notMem_tsupport fun y_near =>
      disjoint_left.mp clear (tsupport_source_subset r_pos z y_near) y_mem
    simp [none]
  · simp [going, extend_eq_zero y_mem]

/-! ### A test velocity near the motion -/

/-- **The displaced motion is a test velocity**, if the cube is small beside the displacement. -/
private theorem isTestVelocity_displaced (passes : device.Passes W.fst)
    (flush : device.Flush axis c) (draws : device.DrawsOff axis ν)
    (reach : device.Reach axis c ν δ) (bounded : Bornology.IsBounded device.Ω) {t r : ℝ}
    (r_pos : 0 < r)
    (place : ∀ x ∈ device.Ω, device.IsSmooth axis c δ (source r (nudge ν t x)))
    (dry : ∀ x ∈ closure device.wall, ∀ᶠ y in 𝓝 x,
      Disjoint (Metric.closedBall (nudge ν t y) (2 * r)) (device.reached axis c δ))
    (stays : ∀ i, ∀ x ∈ device.port i,
      Metric.closedBall (nudge ν t x) (2 * r) ⊆ Metric.thickening δ (device.port i)) :
    device.IsTestVelocity
      (displaced (nudge ν t) fun b => smear r (going axis c δ flush.busy W b)) := by
  have smooth := contDiff_nudge draws.smooth t
  have w_smooth (b : Fin 3) : ContDiff ℝ ∞ (smear r (going axis c δ flush.busy W b)) :=
    contDiff_smear r_pos ((memLp_going b).locallyIntegrable one_le_two)
  have still {x : ℝ³} (clear : Disjoint (Metric.closedBall (nudge ν t x) (2 * r))
      (device.reached axis c δ)) :
      displaced (nudge ν t) (fun b => smear r (going axis c δ flush.busy W b)) x = 0 := by
    ext a
    simp [displaced, smear_going_eq_zero r_pos clear]
  refine ⟨contDiff_displaced smooth w_smooth, ?_, ?_, fun x x_mem => ?_, fun i x x_mem => ?_⟩
  · -- far away nothing is moved, and nothing is there
    refine HasCompactSupport.of_support_subset_isCompact (K := tsupport ν ∪
      Metric.cthickening (2 * r) (device.reached axis c δ))
      (draws.compact.isCompact.union (isCompact_reached flush bounded).cthickening) fun x some => ?_
    by_contra outside
    rw [mem_union, not_or] at outside
    have same : nudge ν t x = x := by
      simp [nudge, image_eq_zero_of_notMem_tsupport outside.1]
    refine some (still (disjoint_left.mpr fun y y_near y_mem => outside.2 ?_))
    rw [same] at y_near
    exact Metric.mem_cthickening_of_dist_le x y _ _ y_mem (Metric.mem_closedBall'.mp y_near)
  · refine disjoint_left.mpr fun x x_support x_wall => ?_
    refine notMem_tsupport_iff_eventuallyEq.mpr ?_ x_support
    filter_upwards [dry x x_wall] with y clear using still clear
  · exact div_displaced smooth w_smooth
      (sum_fderiv_going passes flush reach bounded r_pos (place x x_mem))
  · have on : nudge ν t x (axis i) = c i := by
      have run := reach.along i x (Metric.self_subset_cthickening _ x_mem)
      simp [nudge, run, flush.on i x x_mem]
    have across {b : Fin 3} (ne : b ≠ axis i) : stretch (nudge ν t) b (axis i) x = 0 := by
      rw [stretch_nudge draws.smooth, draws.straight i x x_mem]
      simp [ne]
    by_cases walled : x ∈ closure device.wall
    · exact ⟨0, by rw [still (dry x walled).self_of_nhds, zero_smul]⟩
    obtain ⟨k, k_eq⟩ := flush.across i x x_mem walled
    refine ⟨cofactor (nudge ν t) (axis i) (axis i) x *
      smear r (going axis c δ flush.busy W (axis i)) (nudge ν t x) * k, ?_⟩
    rw [mul_smul, ← k_eq]
    ext a
    have only (a : Fin 3) : ∑ b, cofactor (nudge ν t) a b x *
        smear r (going axis c δ flush.busy W b) (nudge ν t x) = cofactor (nudge ν t) a (axis i) x *
          smear r (going axis c δ flush.busy W (axis i)) (nudge ν t x) := by
      refine Finset.sum_eq_single _ (fun b _ ne => ?_) (by simp)
      rw [going_eq_zero flush reach bounded r_pos on (stays i x x_mem) ne, mul_zero]
    change ∑ b, cofactor (nudge ν t) a b x *
      smear r (going axis c δ flush.busy W b) (nudge ν t x) = _
    rw [only]
    by_cases same : a = axis i
    · rw [same]
      simp
    · have none : cofactor (nudge ν t) a (axis i) x = 0 := by
        have each : ∀ n a : Fin 3, a ≠ n → (∀ b, b ≠ n → stretch (nudge ν t) b n x = 0) →
            cofactor (nudge ν t) a n x = 0 := by
          intro n a ne zero
          have one := zero (n + 1) (by fin_cases n <;> simp)
          have two := zero (n + 2) (by fin_cases n <;> simp)
          fin_cases n <;> fin_cases a <;> simp_all [cofactor]
        exact each _ a same fun b ne => across ne
      simp [none, same]

/-- Few small parts add up to little. -/
private theorem eLpNorm_sum_mul_le {ι : Type*} [Fintype ι] {μ : Measure ℝ³} {e h : ι → ℝ³ → ℝ}
    {η : ℝ} (e_le : ∀ k x, |e k x| ≤ η) (e_cont : ∀ k, Continuous (e k))
    (h_meas : ∀ k, AEStronglyMeasurable (h k) μ) :
    eLpNorm (fun x => ∑ k, e k x * h k x) 2 μ ≤ ENNReal.ofReal η * ∑ k, eLpNorm (h k) 2 μ := by
  have same : (fun x => ∑ k, e k x * h k x) = ∑ k, fun x => e k x * h k x := by
    funext x
    simp
  rw [same, Finset.mul_sum]
  refine (eLpNorm_sum_le (by norm_num)).trans (Finset.sum_le_sum fun k _ => ?_)
  refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul ((e_cont k).aestronglyMeasurable.mul (h_meas k))
    (.of_forall fun x => ?_) 2
  exact (norm_mul _ _).trans_le (mul_le_mul_of_nonneg_right (e_le k x) (norm_nonneg _))

/-- **A test velocity as near to a flow as one likes.** Its slopes are near those of the flow as
well, if the flow clings to the walls. -/
private theorem exists_test_near (passes : device.Passes W.fst)
    (flush : device.Flush axis c) (draws : device.DrawsOff axis ν)
    (bounded : Bornology.IsBounded device.Ω) {κ : ℝ≥0∞} (κ_pos : κ ≠ 0) :
    ∃ φ, device.IsTestVelocity φ ∧
      (∀ a, eLpNorm (fun x => φ x a - W.fst x a) 2 (MeasureTheory.volume.restrict device.Ω) ≤ κ) ∧
        (device.ClingsWeakly axis W → ∀ j a, eLpNorm (fun x => velocityGradient φ x j a -
          W.snd x j a) 2 (MeasureTheory.volume.restrict device.Ω) ≤ κ) := by
  obtain ⟨δ, reach⟩ := exists_reach flush draws
  have δ_pos := reach.pos
  obtain ⟨ρ, ρ_pos, smooth_near⟩ := exists_isSmooth flush reach bounded
  obtain ⟨T, T_pos, leaves⟩ := draws.leaves
  obtain ⟨T', T'_pos, spreads⟩ := exists_nudge_spreads draws.smooth draws.compact
  obtain ⟨C, C_nonneg, near⟩ := exists_cofactor_near draws.smooth draws.compact
  obtain ⟨B, B_le⟩ := draws.compact.exists_bound_of_continuous draws.smooth.continuous
  -- the motion and its slopes, in one family
  let F : Fin 3 ⊕ (Fin 3 × Fin 3) → ℝ³ → ℝ :=
    Sum.elim (going axis c δ flush.busy W) fun p => sloping axis c δ flush.busy W p.1 p.2
  have F_mem (k) : MemLp (F k) 2 := by
    rcases k with a | p
    exacts [memLp_going a, memLp_sloping p.1 p.2]
  let κ' : ℝ≥0∞ := min (κ / 2) 1
  have κ'_pos : κ' ≠ 0 := (lt_min (ENNReal.half_pos κ_pos) one_pos).ne'
  choose ε ε_pos close using fun k => exists_eLpNorm_smear_sub_le (F_mem k) κ'_pos
  let M : ℝ≥0∞ := ∑ k, (eLpNorm (F k) 2 + 1)
  have M_top : M ≠ ⊤ := ENNReal.sum_ne_top.mpr fun k _ =>
    ENNReal.add_ne_top.mpr ⟨(F_mem k).eLpNorm_ne_top, ENNReal.one_ne_top⟩
  -- a displacement that is small enough
  have shrinks : Tendsto (fun t : ℝ => t * B) (𝓝[>] 0) (𝓝 0) := by
    have line : Continuous fun t : ℝ => t * B := by fun_prop
    have whole := line.tendsto 0
    rw [zero_mul] at whole
    exact whole.mono_left nhdsWithin_le_nhds
  have fades : Tendsto (fun t : ℝ => ENNReal.ofReal (C * t) * M) (𝓝[>] 0) (𝓝 0) := by
    have line : Continuous fun t : ℝ => C * t := by fun_prop
    have whole := ENNReal.Tendsto.mul_const (ENNReal.tendsto_ofReal (line.tendsto 0)) (.inr M_top)
    simp only [mul_zero, ENNReal.ofReal_zero, zero_mul] at whole
    exact whole.mono_left nhdsWithin_le_nhds
  have quarter_pos : 0 < κ / 4 := ENNReal.div_pos κ_pos (by norm_num)
  have early {b : ℝ} (b_pos : 0 < b) : ∀ᶠ t : ℝ in 𝓝[>] 0, t ∈ Ioc 0 b := Ioc_mem_nhdsGT b_pos
  have earlier {b : ℝ} (b_pos : 0 < b) : ∀ᶠ t : ℝ in 𝓝[>] 0, t ∈ Ioo 0 b := Ioo_mem_nhdsGT b_pos
  obtain ⟨t, ⟨⟨⟨⟨⟨t_T, t_T'⟩, t_one⟩, t_δ⟩, t_ρ⟩, t_ε⟩, t_M⟩ :=
    ((((((early T_pos).and (early T'_pos)).and (early one_pos)).and
      (shrinks.eventually (gt_mem_nhds (half_pos δ_pos)))).and
        (shrinks.eventually (gt_mem_nhds ρ_pos))).and
          (eventually_all.mpr fun k => shrinks.eventually (gt_mem_nhds (ε_pos k)))).and
            (fades.eventually (gt_mem_nhds quarter_pos)) |>.exists
  have t_pos : 0 < t := t_T.1
  have t_unit : t ∈ Icc (0 : ℝ) 1 := ⟨t_pos.le, t_one.2⟩
  have moved (x : ℝ³) : ‖t • ν x‖ ≤ t * B := by
    rw [norm_smul, Real.norm_of_nonneg t_pos.le]
    exact mul_le_mul_of_nonneg_left (B_le x) t_pos.le
  have moved_dist (x : ℝ³) : dist (nudge ν t x) x ≤ t * B := by
    rw [dist_eq_norm, nudge, add_sub_cancel_left]
    exact moved x
  have nudge_continuous : Continuous (nudge ν t) := (contDiff_nudge draws.smooth t).continuous
  -- the walls are moved clear of the fluid and its images
  have wall_subset : closure device.wall ⊆ closure device.Ω :=
    closure_minimal (sdiff_subset.trans frontier_subset_closure) isClosed_closure
  have wall_compact : IsCompact (nudge ν t '' closure device.wall) :=
    (bounded.isCompact_closure.of_isClosed_subset isClosed_closure wall_subset).image
      nudge_continuous
  have clear : Disjoint (nudge ν t '' closure device.wall) (device.reached axis c δ) := by
    refine disjoint_left.mpr ?_
    rintro _ ⟨x, x_mem, rfl⟩
    exact nudge_notMem_reached flush reach (wall_subset x_mem)
      ((moved x).trans (by linarith)) (leaves t t_T x x_mem)
  obtain ⟨η, η_pos, separate⟩ :=
    clear.exists_thickenings wall_compact (isCompact_reached flush bounded).isClosed
  -- a cube that is small beside all of these
  obtain ⟨r, ⟨⟨⟨r_ε, r_δ⟩, r_ρ⟩, r_η⟩⟩ :=
    (((eventually_all.mpr fun k => earlier (ε_pos k)).and
      (earlier (by positivity : 0 < δ / 4))).and
        (earlier (half_pos ρ_pos))).and
          (earlier (by positivity : 0 < η / 4)) |>.exists
  have r_pos : 0 < r := r_δ.1
  have place (x : ℝ³) (x_mem : x ∈ device.Ω) :
      device.IsSmooth axis c δ (source r (nudge ν t x)) :=
    smooth_near x (subset_closure x_mem) _ ((moved_dist x).trans t_ρ.le) _
      ((tsupport_source_subset r_pos _).trans
        (Metric.closedBall_subset_closedBall (by linarith [r_ρ.2])))
  have test := isTestVelocity_displaced passes flush draws reach bounded (t := t) r_pos place
    (fun x x_mem => by
      have here : nudge ν t x ∈ Metric.thickening (η / 2) (nudge ν t '' closure device.wall) :=
        Metric.self_subset_thickening (half_pos η_pos) _ (mem_image_of_mem _ x_mem)
      filter_upwards [nudge_continuous.continuousAt.eventually
        (Metric.isOpen_thickening.mem_nhds here)] with y y_mem
      obtain ⟨p, p_mem, y_p⟩ := Metric.mem_thickening_iff.mp y_mem
      refine separate.mono (fun q q_mem => Metric.mem_thickening_iff.mpr ⟨p, p_mem, ?_⟩)
        (Metric.self_subset_thickening η_pos _)
      linarith [dist_triangle q (nudge ν t y) p, Metric.mem_closedBall.mp q_mem, r_η.2])
    fun i x x_mem q q_mem => Metric.mem_thickening_iff.mpr ⟨x, x_mem, by
      linarith [dist_triangle q (nudge ν t x) x, Metric.mem_closedBall.mp q_mem, r_δ.2,
        moved_dist x]⟩
  let read (k) (x : ℝ³) : ℝ := smear r (F k) (nudge ν t x)
  have F_loc (k) : LocallyIntegrable (F k) := (F_mem k).locallyIntegrable one_le_two
  have read_continuous (k) : Continuous (read k) :=
    (contDiff_smear r_pos (F_loc k)).continuous.comp nudge_continuous
  have read_near (k) : eLpNorm (fun x => read k x - F k x) 2 ≤ κ' :=
    close k r (r_ε k) _ ((contDiff_nudge draws.smooth t).differentiable (by simp))
      (spreads t ⟨t_pos.le, t_T'.2⟩).1 (spreads t ⟨t_pos.le, t_T'.2⟩).2 fun x => by
        rw [← dist_eq_norm]
        exact (moved_dist x).trans (t_ε k).le
  let μ : Measure ℝ³ := MeasureTheory.volume.restrict device.Ω
  have below : μ ≤ MeasureTheory.volume := Measure.restrict_le_self
  have read_le (k) : eLpNorm (read k) 2 μ ≤ eLpNorm (F k) 2 + 1 := by
    refine (eLpNorm_mono_measure _ below).trans ?_
    have split : read k = F k + fun x => read k x - F k x := by
      funext x
      simp
    rw [split]
    exact (eLpNorm_add_le (by norm_num)).trans
      (add_le_add_right ((read_near k).trans (min_le_right _ _)) _)
  have near_le (k) : eLpNorm (fun x => read k x - F k x) 2 μ ≤ κ / 2 :=
    (eLpNorm_mono_measure _ below).trans ((read_near k).trans (min_le_left _ _))
  have total : ∑ b, eLpNorm (read (.inl b)) 2 μ ≤ M ∧ ∑ p, eLpNorm (read (.inr p)) 2 μ ≤ M := by
    have whole : ∑ k, eLpNorm (read k) 2 μ ≤ M := Finset.sum_le_sum fun k _ => read_le k
    rw [Fintype.sum_sum_type] at whole
    exact ⟨le_self_add.trans whole, le_add_self.trans whole⟩
  have quarters : κ / 4 + κ / 4 = κ / 2 := by
    have four : (4 : ℝ≥0∞) = 2 * 2 := by norm_num
    have half : κ / 4 = κ / 2 / 2 := by
      rw [four, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, mul_assoc,
        ENNReal.mul_inv (by norm_num) (by norm_num)]
    rw [half, ENNReal.add_halves]
  have small {S : ℝ≥0∞} (S_le : S ≤ M) : ENNReal.ofReal (C * t) * S ≤ κ / 4 :=
    (mul_le_mul_right S_le _).trans t_M.le
  have inside {s : σ → ℝ} {f : ℝ³ → ℝ} {x : ℝ³} (x_mem : x ∈ device.Ω) :
      device.extend flush.busy axis c δ s f x = f x := extend_eq_self flush reach x_mem
  have measurable : MeasurableSet device.Ω := device.open_Ω.measurableSet
  have cofactor_continuous (a b : Fin 3) : Continuous (cofactor (nudge ν t) a b) :=
    (contDiff_cofactor (contDiff_nudge draws.smooth t) a b).continuous
  refine ⟨_, test, fun a => ?_, fun clings j a => ?_⟩
  · have split : (fun x =>
        displaced (nudge ν t) (fun b => smear r (going axis c δ flush.busy W b)) x a -
          W.fst x a) =ᵐ[μ] (fun x => ∑ b, (cofactor (nudge ν t) a b x - if a = b then 1 else 0) *
            read (.inl b) x) + fun x => read (.inl a) x - F (.inl a) x := by
      filter_upwards [ae_restrict_mem measurable] with x x_mem
      have value : F (.inl a) x = W.fst x a := inside x_mem
      rw [Pi.add_apply, value]
      simp only [sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
        Finset.mem_univ, ite_true]
      change (∑ b, cofactor (nudge ν t) a b x * read (.inl b) x) - _ = _
      ring
    rw [eLpNorm_congr_ae split]
    refine (eLpNorm_add_le (by norm_num)).trans ?_
    have first := eLpNorm_sum_mul_le (μ := μ) (h := fun b => read (.inl b))
      (fun b x => (near t t_unit x a b).1)
      (fun b => (cofactor_continuous a b).sub continuous_const)
      fun b => (read_continuous _).aestronglyMeasurable
    refine (add_le_add (first.trans (small total.1)) (near_le _)).trans ?_
    calc κ / 4 + κ / 2 ≤ κ / 4 + κ / 4 + κ / 2 := add_le_add_left le_self_add _
      _ = κ := by rw [quarters, ENNReal.add_halves]
  · have split : (fun x => velocityGradient
        (displaced (nudge ν t) fun b => smear r (going axis c δ flush.busy W b)) x j a -
          W.snd x j a) =ᵐ[μ]
          ((fun x => ∑ b, fderiv ℝ (cofactor (nudge ν t) a b) x (EuclideanSpace.single j 1) *
            read (.inl b) x) + fun x => ∑ p : Fin 3 × Fin 3,
              (cofactor (nudge ν t) a p.2 x * stretch (nudge ν t) p.1 j x -
                (if a = p.2 then 1 else 0) * (if p.1 = j then 1 else 0)) * read (.inr p) x) +
                  fun x => read (.inr (j, a)) x - F (.inr (j, a)) x := by
      filter_upwards [ae_restrict_mem measurable] with x x_mem
      have value : F (.inr (j, a)) x = W.snd x j a := inside x_mem
      have slope : velocityGradient
          (displaced (nudge ν t) fun b => smear r (going axis c δ flush.busy W b)) x j a =
            ∑ b, (fderiv ℝ (cofactor (nudge ν t) a b) x (EuclideanSpace.single j 1) *
            read (.inl b) x + ∑ d, cofactor (nudge ν t) a b x * stretch (nudge ν t) d j x *
              read (.inr (d, b)) x) := by
        refine (fderiv_displaced (contDiff_nudge draws.smooth t)
          (fun b => contDiff_smear r_pos (F_loc (.inl b))) a j x).trans ?_
        refine Finset.sum_congr rfl fun b _ => congrArg _ (Finset.sum_congr rfl fun d _ => ?_)
        exact congrArg _ (fderiv_going clings flush reach bounded r_pos (place x x_mem) d b)
      rw [Pi.add_apply, Pi.add_apply, value, slope, Finset.sum_add_distrib]
      simp only [sub_mul, Finset.sum_sub_distrib, Fintype.sum_prod_type]
      rw [Finset.sum_comm (f := fun b d => cofactor (nudge ν t) a b x *
        stretch (nudge ν t) d j x * read (.inr (d, b)) x)]
      simp
      ring
    rw [eLpNorm_congr_ae split]
    refine (eLpNorm_add_le (by norm_num)).trans
      ((add_le_add (eLpNorm_add_le (by norm_num)) (near_le _)).trans ?_)
    have first := eLpNorm_sum_mul_le (μ := μ) (h := fun b => read (.inl b))
      (fun b x => (near t t_unit x a b).2.1 j)
      (fun b => ((contDiff_cofactor (contDiff_nudge draws.smooth t) a b).continuous_fderiv
        (by simp)).clm_apply continuous_const)
      fun b => (read_continuous _).aestronglyMeasurable
    have second := eLpNorm_sum_mul_le (μ := μ) (h := fun p => read (.inr p))
      (fun (p : Fin 3 × Fin 3) x => (near t t_unit x a p.2).2.2 p.1 j)
      (fun p => ((cofactor_continuous a p.2).mul
        (contDiff_stretch (contDiff_nudge draws.smooth t) p.1 j).continuous).sub continuous_const)
      fun p => (read_continuous _).aestronglyMeasurable
    refine (add_le_add_left (add_le_add (first.trans (small total.1))
      (second.trans (small total.2))) _).trans_eq ?_
    rw [quarters, ENNReal.add_halves]

end Continued

/-- A field is no larger than its parts together. -/
private theorem eLpNorm_le_sum_apply {E : Type*} [NormedAddCommGroup E] {μ : Measure ℝ³}
    {f : ℝ³ → PiLp 2 fun _ : Fin 3 => E} (measurable : AEStronglyMeasurable f μ) :
    eLpNorm f 2 μ ≤ ∑ a, eLpNorm (fun x => f x a) 2 μ := by
  have part (a : Fin 3) : AEStronglyMeasurable (fun x => f x a) μ :=
    (PiLp.continuous_apply 2 _ a).comp_aestronglyMeasurable measurable
  have single (a : Fin 3) : Continuous fun e : E => (PiLp.single 2 a e : PiLp 2 fun _ => E) :=
    (Isometry.of_dist_eq fun e e' => by
      rw [dist_eq_norm, dist_eq_norm, ← PiLp.single_sub, PiLp.norm_single]).continuous
  have split : f = ∑ a, fun x => (PiLp.single 2 a (f x a) : PiLp 2 fun _ : Fin 3 => E) := by
    funext x
    ext b : 1
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [split]
  refine (eLpNorm_sum_le (by norm_num)).trans (Finset.sum_le_sum fun a _ => ?_)
  exact eLpNorm_mono ((single a).comp_aestronglyMeasurable (part a)) fun x => by simp

/-- A field that is nothing outside the fluid is as large as it is in the fluid. -/
private theorem norm_le_of_indicator {F : Type*} [NormedAddCommGroup F] {E : Lp F 2 device.volume}
    {f : ℝ³ → F} (same : E =ᵐ[device.volume] device.Ω.indicator f) {κ : ℝ} (κ_nonneg : 0 ≤ κ)
    (le : eLpNorm f 2 (MeasureTheory.volume.restrict device.Ω) ≤ ENNReal.ofReal κ) : ‖E‖ ≤ κ := by
  rw [Lp.norm_def, eLpNorm_congr_ae same,
    eLpNorm_indicator_eq_eLpNorm_restrict device.open_Ω.measurableSet.nullMeasurableSet,
    device.restrict_volume]
  exact ENNReal.toReal_le_of_le_ofReal κ_nonneg le

variable {W : device.VelocityField} {φ : ℝ³ → ℝ³}

/-- A test velocity whose parts are near those of a velocity is near it. -/
private theorem norm_sub_le_of_parts (test : device.IsTestVelocity φ) {u : Lp ℝ³ 2 device.volume}
    (same : u =ᵐ[device.volume] device.Ω.indicator W.fst) {κ : ℝ} (κ_nonneg : 0 ≤ κ)
    (values : ∀ a, eLpNorm (fun x => φ x a - W.fst x a) 2
      (MeasureTheory.volume.restrict device.Ω) ≤ ENNReal.ofReal κ) :
    ‖test.toMotion.fst - u‖ ≤ 3 * κ := by
  have W_fst : AEStronglyMeasurable W.fst (MeasureTheory.volume.restrict device.Ω) := by
    rw [← device.restrict_volume]
    exact (Lp.aestronglyMeasurable W.fst).restrict
  refine norm_le_of_indicator (f := fun x => φ x - W.fst x) ?_ (by positivity) ?_
  · filter_upwards [Lp.coeFn_sub test.toMotion.fst u, test.coeFn_fst, same] with x split one two
    rw [split, Pi.sub_apply, one, two]
    by_cases x_mem : x ∈ device.Ω <;> simp [x_mem]
  · refine (eLpNorm_le_sum_apply (test.smooth.continuous.aestronglyMeasurable.sub
      W_fst)).trans ((Finset.sum_le_sum fun a _ => values a).trans_eq ?_)
    rw [ENNReal.ofReal_mul (by norm_num)]
    simp

/-- **A device whose walls can be drawn off is snug.** -/
theorem isSnug_of_drawsOff (flush : device.Flush axis c) (draws : device.DrawsOff axis ν)
    (bounded : Bornology.IsBounded device.Ω) : device.IsSnug axis := by
  intro W clings
  have measurable : MeasurableSet device.Ω := device.open_Ω.measurableSet
  have first : MemLp (device.Ω.indicator W.fst) 2 device.volume :=
    (Lp.memLp W.fst).indicator measurable.nullMeasurableSet
  have second : MemLp (device.Ω.indicator W.snd) 2 device.volume :=
    (Lp.memLp W.snd).indicator measurable.nullMeasurableSet
  have within {F : Type} [NormedAddCommGroup F] {f : ℝ³ → F}
      (mem : MemLp (device.Ω.indicator f) 2 device.volume) :
      mem.toLp =ᵐ[MeasureTheory.volume.restrict device.Ω] f := by
    have whole := ae_restrict_of_ae (s := device.Ω) mem.coeFn_toLp
    rw [device.restrict_volume] at whole
    filter_upwards [whole, ae_restrict_mem measurable] with x x_eq x_mem
    rw [x_eq, indicator_of_mem x_mem]
  refine ⟨WithLp.toLp 2 (first.toLp, second.toLp), ?_, within first, within second⟩
  refine Metric.mem_closure_iff.mpr fun ε ε_pos => ?_
  obtain ⟨φ, test, values, slopes⟩ := exists_test_near clings.passes flush draws bounded
    (κ := ENNReal.ofReal (ε / 27)) (by simpa using ε_pos)
  refine ⟨_, ⟨φ, test, rfl⟩, ?_⟩
  have third (E : ℝ≥0∞) : ∑ _a : Fin 3, E = 3 * E := by simp
  have combine (n : ℕ) {κ : ℝ} (κ_nonneg : 0 ≤ κ) :
      (n : ℝ≥0∞) * ENNReal.ofReal κ = ENNReal.ofReal (n * κ) := by
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]
  have W_snd : AEStronglyMeasurable W.snd (MeasureTheory.volume.restrict device.Ω) := by
    rw [← device.restrict_volume]
    exact (Lp.aestronglyMeasurable W.snd).restrict
  have slope_continuous : Continuous (velocityGradient φ) :=
    continuous_velocityGradient (test.smooth.of_le (by simp))
  have value_le : ‖test.toMotion.fst - first.toLp‖ ≤ 3 * (ε / 27) :=
    norm_sub_le_of_parts test first.coeFn_toLp (by positivity) values
  have slope_le : ‖test.toMotion.snd - second.toLp‖ ≤ 9 * (ε / 27) := by
    refine norm_le_of_indicator (f := fun x => velocityGradient φ x - W.snd x) ?_ (by positivity) ?_
    · filter_upwards [Lp.coeFn_sub test.toMotion.snd second.toLp, test.coeFn_snd,
        second.coeFn_toLp] with x split one two
      rw [split, Pi.sub_apply, one, two]
      by_cases x_mem : x ∈ device.Ω <;> simp [x_mem]
    · have whole := slope_continuous.aestronglyMeasurable.sub W_snd
      refine (eLpNorm_le_sum_apply whole).trans ((Finset.sum_le_sum fun j _ =>
        (eLpNorm_le_sum_apply ((PiLp.continuous_apply 2 _ j).comp_aestronglyMeasurable
          whole)).trans (Finset.sum_le_sum fun a _ => slopes clings j a)).trans_eq ?_)
      rw [third, third, ← mul_assoc]
      norm_num
  rw [dist_comm, dist_eq_norm]
  have parts (A : device.VelocityField) : ‖A‖ ≤ ‖A.fst‖ + ‖A.snd‖ := by
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    rw [WithLp.prod_norm_sq_eq_of_L2]
    nlinarith [norm_nonneg A.fst, norm_nonneg A.snd]
  refine (parts _).trans_lt ((add_le_add value_le slope_le).trans_lt ?_)
  linarith

/-- **Test velocities come near every flow** through a device whose walls can be drawn off, though a
flow may slip along the walls and they do not. -/
theorem isApproached_of_drawsOff (flush : device.Flush axis c) (draws : device.DrawsOff axis ν)
    (bounded : Bornology.IsBounded device.Ω) : device.IsApproached := by
  classical
  intro u u_mem
  have passes : device.Passes u := Flow.passes ⟨u, u_mem⟩
  let W : device.VelocityField := WithLp.toLp 2 (u, 0)
  refine Metric.mem_closure_iff.mpr fun ε ε_pos => ?_
  obtain ⟨φ, test, values, -⟩ := exists_test_near (W := W) passes flush draws bounded
    (κ := ENNReal.ofReal (ε / 6)) (by simpa using ε_pos)
  refine ⟨_, ⟨_, ⟨φ, test, rfl⟩, rfl⟩, ?_⟩
  rw [dist_comm, dist_eq_norm]
  refine (norm_sub_le_of_parts test (coeFn_inFluid u) (by positivity) values).trans_lt ?_
  linarith

end MicroSimulator.Device
