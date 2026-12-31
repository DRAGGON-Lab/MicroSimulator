module

public import MicroSimulator.Flow.Stokes.Plates /- Plate, plated -/

/-!
# Motions pushed into a plated device

A device has tests if the device has that a plate leaves of it, `Device.hasTests_of_plated`. Two
nudges carry its motions there. The first goes along the port and away from its middle, near the
edges of the frame alone, `Frame.spread`. What is read from there leaves the fluid at the edges,
where a motion is nothing or the frame ends. So what comes through the port is read a little within
the edges, and the frame may take that much from the port. The second goes along the axis of the
port, `Frame.lift`. It lifts the motion off the wall by the height of the plate, and it leaves alone
what comes through the port.

The same nudges read the fields of a signal from the plated device, `Device.reads_plated`. There the
first goes toward the middle of the port. The second takes what is over the wall up above the plate,
and what is in the port to a place behind it.
-/

@[expose] public section

open Set Filter Topology
open scoped ContDiff

namespace MicroSimulator

/-- **A field that is the same along an axis** does not change along it. -/
theorem stretch_eq_zero {ν : ℝ³ → ℝ³} (smooth : ContDiff ℝ ∞ ν) {c a : Fin 3} {x : ℝ³}
    (same : ∀ᶠ y in 𝓝 x, ∀ s : ℝ, y = shift a s x → ν y c = ν x c) : stretch ν c a x = 0 := by
  let line (s : ℝ) : ℝ³ := shift a s x
  have slope : HasFDerivAt ν (fderiv ℝ ν x) (line 0) := by
    simpa [line, shift] using (smooth.differentiable (by simp) x).hasFDerivAt
  have moves : HasDerivAt line (EuclideanSpace.single a 1) 0 :=
    (((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single a 1 : ℝ³)).const_add
      x).congr_deriv (one_smul _ _)
  have along := (EuclideanSpace.proj c : ℝ³ →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt 0
    (slope.comp_hasDerivAt 0 moves)
  have flat : (fun s => ν (line s) c) =ᶠ[𝓝 0] fun _ => ν x c := by
    have goes : Tendsto line (𝓝 0) (𝓝 x) := by
      simpa [line, shift] using moves.continuousAt.tendsto
    filter_upwards [goes.eventually same] with s same
    exact same s rfl
  exact along.unique ((hasDerivAt_const (0 : ℝ) (ν x c)).congr_of_eventuallyEq flat)

namespace Frame

variable (frame : Frame) {Ω S U : Set ℝ³} {x y : ℝ³} {ε t : ℝ}

/-- **Away from the middle of the frame**, near its edges alone. -/
noncomputable def spread (g : ℝ³ → ℝ) (κ : ℝ → ℝ) (x : ℝ³) : ℝ³ :=
  g x • WithLp.toLp 2 fun j =>
    if j = frame.axis then 0 else κ (x j - frame.high j) - κ (x j - frame.low j)

/-- **Along the axis**, by a given height. -/
noncomputable def lift (l : ℝ³ → ℝ) (x : ℝ³) : ℝ³ :=
  (frame.side * l x) • EuclideanSpace.single frame.axis 1

/-- **What cuts off near a frame**: in space, and near the edges. -/
structure Cut (ε : ℝ) (g : ℝ³ → ℝ) (κ : ℝ → ℝ) : Prop where
  /-- the cut-off is smooth -/
  smooth : ContDiff ℝ ∞ g
  /-- it is a share -/
  share : ∀ x, 0 ≤ g x ∧ g x ≤ 1
  /-- it is whole near the frame -/
  one : ∀ x ∈ frame.closedBox (ε / 4), ∀ᶠ y in 𝓝 x, g y = 1
  /-- it is nothing farther off -/
  zero : ∀ x ∉ frame.box (ε / 2), ∀ᶠ y in 𝓝 x, g y = 0
  /-- the cut-off at an edge is smooth -/
  smooth' : ContDiff ℝ ∞ κ
  /-- it is a share -/
  share' : ∀ r, 0 ≤ κ r ∧ κ r ≤ 1
  /-- it is whole near the edge -/
  one' : ∀ r, |r| ≤ ε / 8 → κ r = 1
  /-- it is nothing farther off -/
  zero' : ∀ r, ε / 4 ≤ |r| → κ r = 0

/-- **There are such cut-offs**, and plates by them that are as thin as one likes. -/
theorem exists_cut (ε_pos : 0 < ε) : ∃ g κ, frame.Cut ε g κ ∧ ∃ H > 0, ∀ h ∈ Ioc 0 H,
    ∀ τ ∈ Ioo 0 (ε / 8), ∃ plate : frame.Plate ε, plate.g = g ∧ plate.h = h ∧ plate.τ = τ := by
  obtain ⟨g, smooth, share, one, zero⟩ := exists_share_between (A := frame.closedBox (ε / 4))
    (B := (frame.box (ε / 2))ᶜ) isClosed_closedBox isOpen_box.isClosed_compl
      (disjoint_compl_right_iff_subset.mpr (closedBox_subset_box (by linarith)))
  let κ : ContDiffBump (0 : ℝ) := ⟨ε / 8, ε / 4, by positivity, by linarith⟩
  refine ⟨g, κ, ⟨smooth, share, one, zero, κ.contDiff, fun r => ⟨κ.nonneg, κ.le_one⟩,
    fun r small => κ.one_of_mem_closedBall (by simpa using small),
    fun r large => κ.zero_of_le_dist (by simpa using large)⟩, ?_⟩
  have compact : HasCompactSupport g := by
    refine .intro (isCompact_closedBox (frame := frame) (ε := ε / 2)) fun x x_off => ?_
    exact (zero x fun inside => x_off (box_subset_closedBox inside)).self_of_nhds
  obtain ⟨K, K_le⟩ := (compact.fderiv (𝕜 := ℝ)).exists_bound_of_continuous
    (smooth.continuous_fderiv (by simp))
  have K_nonneg : 0 ≤ K := (norm_nonneg _).trans (K_le 0)
  refine ⟨1 / (2 * (K + 1)), by positivity, fun h h_mem τ τ_mem =>
    ⟨⟨g, h, τ, smooth, share, one, zero, h_mem.1, τ_mem.1, τ_mem.2, fun x y => ?_⟩, rfl, rfl, rfl⟩⟩
  have rises : ‖g x - g y‖ ≤ K * ‖x - y‖ := convex_univ.norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => smooth.differentiable (by simp) z) (fun z _ => K_le z) (mem_univ y) (mem_univ x)
  have low : h * (2 * (K + 1)) ≤ 1 := (le_div_iff₀ (by positivity)).mp h_mem.2
  rw [Real.norm_eq_abs] at rises
  have := mul_le_mul_of_nonneg_left rises h_mem.1.le
  have := mul_nonneg h_mem.1.le (norm_nonneg (x - y))
  have := mul_le_mul_of_nonneg_right low (norm_nonneg (x - y))
  linarith

variable {frame} {g : ℝ³ → ℝ} {κ : ℝ → ℝ}

/-- How fast the first field goes along an axis. -/
theorem spread_apply (x : ℝ³) (j : Fin 3) : frame.spread g κ x j =
    g x * if j = frame.axis then 0 else κ (x j - frame.high j) - κ (x j - frame.low j) := rfl

/-- The second field is smooth if the height is. -/
theorem contDiff_lift {l : ℝ³ → ℝ} (smooth : ContDiff ℝ ∞ l) : ContDiff ℝ ∞ (frame.lift l) :=
  (contDiff_const.mul smooth).smul contDiff_const

/-- A place lifted by it. -/
theorem nudge_lift (l : ℝ³ → ℝ) (t : ℝ) (x : ℝ³) :
    nudge (frame.lift l) t x = shift frame.axis (t * (frame.side * l x)) x := by
  rw [nudge, lift, shift, smul_smul]

/-- How deep a place lies once it is lifted. -/
theorem depth_lift (flat : frame.IsFlat) (l : ℝ³ → ℝ) (t : ℝ) (x : ℝ³) :
    frame.depth (nudge (frame.lift l) t x) = frame.depth x + t * l x := by
  have square : frame.side * frame.side = 1 := by
    rcases flat.side with side | side <;> simp [side]
  rw [nudge_lift, depth, depth, shift_apply, ite_eq_left rfl]
  linear_combination (t * l x) * square

/-- A lifted place lies over the same place of the frame. -/
theorem lift_apply_of_ne (l : ℝ³ → ℝ) (t : ℝ) (x : ℝ³) {j : Fin 3} (ne : j ≠ frame.axis) :
    nudge (frame.lift l) t x j = x j := by
  rw [nudge_lift, shift_apply, ite_eq_right ne, add_zero]

/-- It is near. -/
theorem mem_box_lift (flat : frame.IsFlat) {l : ℝ³ → ℝ} {δ : ℝ} (small : |t * l x| ≤ δ)
    (x_mem : x ∈ frame.closedBox ε) : nudge (frame.lift l) t x ∈ frame.closedBox (ε + δ) := by
  have δ_nonneg := (abs_nonneg _).trans small
  intro j
  rw [nudge_lift, shift_apply]
  have := x_mem j
  have moved : |t * (frame.side * l x)| ≤ δ := by
    rcases flat.side with side | side <;> simpa [side] using small
  have := abs_le.mp moved
  split_ifs <;> constructor <;> linarith

namespace Cut

variable (cut : frame.Cut ε g κ)
include cut

/-- Farther off the cut-off is nothing. -/
theorem eq_zero (x_off : x ∉ frame.closedBox (ε / 2)) : ∀ᶠ y in 𝓝 x, g y = 0 :=
  cut.zero x fun inside => x_off (box_subset_closedBox inside)

/-- So it has a compact support. -/
theorem compact : HasCompactSupport g :=
  .intro (isCompact_closedBox (frame := frame) (ε := ε / 2)) fun _ x_off =>
    (cut.eq_zero x_off).self_of_nhds

/-- The first field is smooth. -/
theorem contDiff_spread : ContDiff ℝ ∞ (frame.spread g κ) := by
  refine cut.smooth.smul (contDiff_piLp' 2 fun j => ?_)
  change ContDiff ℝ ∞ fun x : ℝ³ =>
    if j = frame.axis then 0 else κ (x j - frame.high j) - κ (x j - frame.low j)
  split_ifs
  · exact contDiff_const
  · exact (cut.smooth'.comp ((contDiff_coordinate j).sub contDiff_const)).sub
      (cut.smooth'.comp ((contDiff_coordinate j).sub contDiff_const))

/-- It has a compact support too. -/
theorem compact_spread : HasCompactSupport (frame.spread g κ) := cut.compact.smul_right

/-- **Where the field goes along an axis**, it goes outward, and a place there is near an edge. -/
theorem spread_cases (wide : ∀ j ≠ frame.axis, 8 * ε < frame.high j - frame.low j) (ε_pos : 0 < ε)
    (x : ℝ³) (j : Fin 3) : frame.spread g κ x j = 0 ∨ j ≠ frame.axis ∧
      (0 ≤ frame.spread g κ x j ∧ frame.high j - ε / 4 < x j ∨
        frame.spread g κ x j ≤ 0 ∧ x j < frame.low j + ε / 4) := by
  by_cases same : j = frame.axis
  · exact .inl (by simp [spread_apply, same])
  have := wide j same
  rw [spread_apply, ite_eq_right same]
  have g_nonneg := (cut.share x).1
  by_cases high : |x j - frame.high j| < ε / 4
  · have := abs_lt.mp high
    have none : κ (x j - frame.low j) = 0 :=
      cut.zero' _ (le_trans (by linarith) (le_abs_self _))
    rw [none, sub_zero]
    exact .inr ⟨same, .inl ⟨mul_nonneg g_nonneg (cut.share' _).1, by linarith⟩⟩
  by_cases low : |x j - frame.low j| < ε / 4
  · have := abs_lt.mp low
    have none : κ (x j - frame.high j) = 0 := cut.zero' _ (not_lt.mp high)
    rw [none, zero_sub]
    exact .inr ⟨same, .inr ⟨by nlinarith [(cut.share' (x j - frame.low j)).1], by linarith⟩⟩
  · left
    rw [cut.zero' _ (not_lt.mp high), cut.zero' _ (not_lt.mp low), sub_zero, mul_zero]

/-- It goes no faster than one. -/
theorem abs_spread_le (x : ℝ³) (j : Fin 3) : |frame.spread g κ x j| ≤ 1 := by
  rw [spread_apply, abs_mul, abs_of_nonneg (cut.share x).1]
  refine (mul_le_of_le_one_left (abs_nonneg _) (cut.share x).2).trans ?_
  split_ifs
  · simp
  · have one := cut.share' (x j - frame.high j)
    have two := cut.share' (x j - frame.low j)
    exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- **At an edge it goes outward by one.** -/
theorem spread_edge (wide : ∀ j ≠ frame.axis, 8 * ε < frame.high j - frame.low j) (ε_pos : 0 < ε)
    (x_mem : x ∈ frame.closedBox (ε / 8)) {j : Fin 3} (ne : j ≠ frame.axis) :
    (frame.high j - ε / 8 ≤ x j → frame.spread g κ x j = 1) ∧
      (x j ≤ frame.low j + ε / 8 → frame.spread g κ x j = -1) := by
  have whole : g x = 1 := (cut.one x fun j =>
    ⟨by linarith [(x_mem j).1], by linarith [(x_mem j).2]⟩).self_of_nhds
  have := wide j ne
  have within := x_mem j
  rw [spread_apply, whole, one_mul, ite_eq_right ne]
  refine ⟨fun high => ?_, fun low => ?_⟩
  · rw [cut.one' _ (abs_le.mpr ⟨by linarith, by linarith⟩),
      cut.zero' _ (le_trans (by linarith) (le_abs_self _)), sub_zero]
  · rw [cut.one' (x j - frame.low j) (abs_le.mpr ⟨by linarith, by linarith⟩),
      cut.zero' _ (le_trans (by linarith) (neg_le_abs _)), zero_sub]

end Cut

/-- **A step outward near the edges** does not lead into the set. -/
theorem Margin.mem_of_step (margin : frame.Margin Ω S U ε) {d : ℝ³} (y_mem : y ∈ frame.box ε)
    (there : y + d ∈ frame.box ε) (step : ∀ j, d j = 0 ∨ j ≠ frame.axis ∧
      (0 ≤ d j ∧ frame.high j - ε < y j ∨ d j ≤ 0 ∧ y j < frame.low j + ε))
    (inside : y + d ∈ S) : y ∈ S := by
  have one (j : Fin 3) (z : ℝ³) (z_eq : z j = y j) (z_mem : z ∈ frame.box ε)
      (moved : shift j (d j) z ∈ frame.box ε) (inside : shift j (d j) z ∈ S) : z ∈ S := by
    rcases step j with none | ⟨ne, ⟨sign, edge⟩ | ⟨sign, edge⟩⟩
    · simpa [none, shift] using inside
    · exact margin.upper j ne z z_mem _ sign (z_eq ▸ edge) moved inside
    · refine margin.lower j ne z z_mem (-d j) (neg_nonneg.mpr sign) (z_eq ▸ edge) ?_ ?_ <;>
        rwa [neg_neg]
  have mem (z : ℝ³) (each : ∀ j, z j = y j ∨ z j = (y + d) j) : z ∈ frame.box ε := fun j => by
    rcases each j with same | same <;> rw [same]
    exacts [y_mem j, there j]
  have whole : y + d = shift 2 (d 2) (shift 1 (d 1) (shift 0 (d 0) y)) := by
    ext j
    fin_cases j <;> simp [shift_apply]
  rw [whole] at inside
  refine one 0 y rfl y_mem (mem _ fun j => ?_) (one 1 _ (by simp [shift_apply]) (mem _ fun j => ?_)
    (mem _ fun j => ?_) (one 2 _ (by simp [shift_apply]) (mem _ fun j => ?_) (mem _ fun j => ?_)
      inside))
  all_goals fin_cases j <;> simp [shift_apply]

end Frame

namespace Device

variable {σ : Type*} {device : Device σ} {frame : Frame} {ε t : ℝ} {S U : Set ℝ³} {p : σ}
  {axis : σ → Fin 3} {g : ℝ³ → ℝ} {κ : ℝ → ℝ}

/-- A place at which a nudge rests is read from itself. -/
private theorem rests {ν Ψ : ℝ³ → ℝ³} (undoes : Undoes (nudge ν t) Ψ) {x : ℝ³}
    (still : ν =ᶠ[𝓝 x] 0) : Ψ x = x ∧ ∀ c a, ∀ᶠ z in 𝓝 (Ψ x), stretch ν c a z = 0 := by
  have back : Ψ x = x := by
    have := undoes.left x
    rwa [nudge, still.self_of_nhds, Pi.zero_apply, smul_zero, add_zero] at this
  refine ⟨back, fun c a => ?_⟩
  rw [back]
  filter_upwards [eventually_eventually_nhds.mpr still] with z z_still
  have flat : fderiv ℝ ν z = 0 := by
    rw [Filter.EventuallyEq.fderiv_eq z_still]
    exact fderiv_const_apply _
  simp [stretch, flat]

open Classical in
/-- **The device with less of a port**, by `t` within the edges of its frame. -/
def shrunk (device : Device σ) (p : σ) (frame : Frame) (t : ℝ) : Device σ where
  Ω := device.Ω
  port i := if i = p then device.port p ∩ frame.closedCore t else device.port i
  n := device.n
  area := device.area
  open_Ω := device.open_Ω
  port_subset i := by
    split_ifs
    exacts [inter_subset_left.trans (device.port_subset p), device.port_subset i]

/-- The middle of a set within its frame. -/
private theorem exists_middle (cut : frame.Cut ε g κ) (ε_pos : 0 < ε) (t_pos : 0 < t) :
    ∃ θ : ℝ³ → ℝ, ContDiff ℝ ∞ θ ∧ (∀ x, 0 ≤ θ x ∧ θ x ≤ g x) ∧
      (∀ x ∈ frame.rect ∩ frame.closedCore t, ∀ᶠ y in 𝓝 x, θ y = 1) ∧
        ∀ x, x ∉ frame.core (t / 2) ∨ x ∉ frame.closedBox (ε / 8) → ∀ᶠ y in 𝓝 x, θ y = 0 := by
  obtain ⟨θ, smooth, share, one, zero⟩ := exists_share_between
    (A := frame.rect ∩ frame.closedCore t) (B := (frame.core (t / 2) ∩ frame.box (ε / 8))ᶜ)
    (Frame.isCompact_rect.isClosed.inter Frame.isClosed_closedCore)
    (Frame.isOpen_core.inter Frame.isOpen_box).isClosed_compl
    (disjoint_compl_right_iff_subset.mpr fun x x_mem => ⟨fun j ne =>
      ⟨by linarith [(x_mem.2 j ne).1], by linarith [(x_mem.2 j ne).2]⟩,
        Frame.rect_subset_box (by positivity) x_mem.1⟩)
  have zero (x : ℝ³) (x_off : x ∉ frame.core (t / 2) ∨ x ∉ frame.closedBox (ε / 8)) :
      ∀ᶠ y in 𝓝 x, θ y = 0 := zero x fun both => x_off.elim (· both.1)
    (· (Frame.box_subset_closedBox both.2))
  refine ⟨θ, smooth, fun x => ⟨(share x).1, ?_⟩, one, zero⟩
  by_cases near : x ∈ frame.closedBox (ε / 8)
  · rw [(cut.one x (Frame.box_subset_closedBox
      (Frame.closedBox_subset_box (by linarith) near))).self_of_nhds]
    exact (share x).2
  · rw [(zero x (.inr near)).self_of_nhds]
    exact (cut.share x).1

section Facts

variable (flat : frame.IsFlat) (upright : ∀ x a, shift frame.axis a x ∈ S ↔ x ∈ S)
  (fills : device.Fills p frame ε) (margin : frame.Margin device.Ω S U ε)
  (cut : frame.Cut ε g κ)
include flat fills margin cut

omit flat fills in
/-- **Outward from the fluid** does not lead into it from outside. -/
private theorem mem_of_spread (t_mem : t ∈ Ioc 0 (ε / 8)) {y : ℝ³}
    (inside : nudge (frame.spread g κ) t y ∈ device.Ω) : y ∈ device.Ω := by
  have ε_pos := margin.pos
  by_cases near : y ∈ frame.closedBox (ε / 2)
  swap
  · rwa [nudge, Frame.spread, (cut.eq_zero near).self_of_nhds, zero_smul, smul_zero,
      add_zero] at inside
  have small (j : Fin 3) : |t * frame.spread g κ y j| ≤ ε / 8 := by
    rw [abs_mul, abs_of_pos t_mem.1]
    exact (mul_le_of_le_one_right t_mem.1.le (cut.abs_spread_le y j)).trans t_mem.2
  have there : nudge (frame.spread g κ) t y ∈ frame.box ε := fun j => by
    have := near j
    have := abs_le.mp (small j)
    simp only [nudge, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    constructor <;> linarith
  have y_box := Frame.closedBox_half_subset ε_pos near
  obtain ⟨deep, y_S⟩ := (margin.fluid _ there).mp inside
  refine (margin.fluid y y_box).mpr ⟨?_, margin.mem_of_step y_box there (fun j => ?_) y_S⟩
  · simpa [Frame.depth, nudge, Frame.spread_apply] using deep
  · simp only [PiLp.smul_apply, smul_eq_mul]
    rcases cut.spread_cases margin.wide ε_pos y j with none | ⟨ne, ⟨sign, edge⟩ | ⟨sign, edge⟩⟩
    · exact .inl (by rw [none, mul_zero])
    · exact .inr ⟨ne, .inl ⟨mul_nonneg t_mem.1.le sign, by linarith⟩⟩
    · exact .inr ⟨ne, .inr ⟨mul_nonpos_of_nonneg_of_nonpos t_mem.1.le sign, by linarith⟩⟩

omit flat fills in
/-- **Toward the middle** it stays in the fluid. -/
private theorem mem_spread_neg (t_mem : t ∈ Ioc 0 (ε / 8)) {x : ℝ³} (inside : x ∈ device.Ω) :
    nudge (fun x => -frame.spread g κ x) t x ∈ device.Ω := by
  have ε_pos := margin.pos
  by_cases near : x ∈ frame.closedBox (ε / 2)
  swap
  · rwa [nudge, Frame.spread, (cut.eq_zero near).self_of_nhds, zero_smul, neg_zero, smul_zero,
      add_zero]
  have small (j : Fin 3) : |t * frame.spread g κ x j| ≤ ε / 8 := by
    rw [abs_mul, abs_of_pos t_mem.1]
    exact (mul_le_of_le_one_right t_mem.1.le (cut.abs_spread_le x j)).trans t_mem.2
  let y := nudge (fun x => -frame.spread g κ x) t x
  have y_eq (j : Fin 3) : y j = x j - t * frame.spread g κ x j := by
    simp [y, nudge, sub_eq_add_neg]
  have back : y + t • frame.spread g κ x = x := by simp [y, nudge]
  have y_box : y ∈ frame.box ε := fun j => by
    have := near j
    have := abs_le.mp (small j)
    rw [y_eq]
    constructor <;> linarith
  have x_box := Frame.closedBox_half_subset ε_pos near
  obtain ⟨deep, x_S⟩ := (margin.fluid _ x_box).mp inside
  refine (margin.fluid y y_box).mpr ⟨?_, margin.mem_of_step (d := t • frame.spread g κ x) y_box
    (by rwa [back]) (fun j => ?_) (by rwa [back])⟩
  · rw [Frame.depth, y_eq, Frame.spread_apply, ite_eq_left rfl, mul_zero, mul_zero, sub_zero]
    exact deep
  · have := abs_le.mp (small j)
    rw [y_eq]
    simp only [PiLp.smul_apply, smul_eq_mul]
    rcases cut.spread_cases margin.wide ε_pos x j with none | ⟨ne, ⟨sign, edge⟩ | ⟨sign, edge⟩⟩
    · exact .inl (by rw [none, mul_zero])
    · exact .inr ⟨ne, .inl ⟨mul_nonneg t_mem.1.le sign, by linarith⟩⟩
    · exact .inr ⟨ne, .inr ⟨mul_nonpos_of_nonneg_of_nonpos t_mem.1.le sign, by linarith⟩⟩

omit flat in
/-- **The first nudge** carries the motions of the device to one with less of the port. -/
private theorem carriedBy_spread (axis_eq : axis p = frame.axis) (t_mem : t ∈ Ioc 0 (ε / 8)) :
    CarriedBy device (device.shrunk p frame t) axis (frame.spread g κ) t := by
  intro Ψ undoes
  have ε_pos := margin.pos
  have smooth := cut.contDiff_spread
  have far {i : σ} (ne : i ≠ p) {x : ℝ³} (x_mem : x ∈ device.port i) :
      frame.spread g κ =ᶠ[𝓝 x] 0 := by
    have x_off : x ∉ frame.closedBox (ε / 2) := fun near =>
      fills.others i ne x x_mem (Frame.closedBox_half_subset ε_pos near)
    filter_upwards [cut.eq_zero x_off] with y none
    simp [Frame.spread, none]
  -- a place of the port is read from within its edges
  have reads {x : ℝ³} (x_mem : x ∈ device.port p) :
      Ψ x ∈ frame.rect ∩ frame.closedCore t := by
    rw [fills.port_eq] at x_mem
    have x_eq (j : Fin 3) : x j = Ψ x j + t * frame.spread g κ (Ψ x) j :=
      congrArg (fun v : ℝ³ => v j) (undoes.right x).symm
    have small (j : Fin 3) : |t * frame.spread g κ (Ψ x) j| ≤ t := by
      rw [abs_mul, abs_of_pos t_mem.1]
      exact mul_le_of_le_one_right t_mem.1.le (cut.abs_spread_le _ j)
    have t_le := t_mem.2
    have near : Ψ x ∈ frame.closedBox (ε / 8) := fun j => by
      have := x_mem.1 j
      have := abs_le.mp (small j)
      have := x_eq j
      constructor <;> linarith
    have core : Ψ x ∈ frame.closedCore t := fun j ne => by
      obtain ⟨high, low⟩ := cut.spread_edge margin.wide ε_pos near ne
      have := x_mem.1 j
      have := x_eq j
      constructor
      · by_contra! out
        rw [low (by linarith)] at this
        linarith
      · by_contra! out
        rw [high (by linarith)] at this
        linarith
    refine ⟨fun j => ?_, core⟩
    by_cases same : j = frame.axis
    · have := x_eq j
      rw [Frame.spread_apply, ite_eq_left same, mul_zero, mul_zero, add_zero] at this
      exact this ▸ x_mem.1 j
    · have := core j same
      have := t_mem.1
      constructor <;> linarith
  refine ⟨fun y inside => mem_of_spread margin cut t_mem inside, fun i x x_mem => ?_,
    fun i x x_mem => ?_, fun i x x_mem => ?_⟩
  · by_cases same : i = p
    · subst same
      obtain ⟨rect, core⟩ := reads x_mem
      simp only [shrunk, ite_true]
      refine ⟨?_, core⟩
      rw [fills.port_eq] at x_mem ⊢
      refine ⟨rect, map_mem_closure undoes.smooth'.continuous x_mem.2 fun w w_mem => ?_⟩
      exact mem_of_spread margin cut t_mem ((undoes.right w).symm ▸ w_mem)
    · simpa only [shrunk, ite_eq_right same, (rests undoes (far same x_mem)).1] using x_mem
  · refine eventually_all.mpr fun j => ?_
    by_cases same : i = p
    · subst same
      refine .of_forall fun z ne => ?_
      rw [stretch_nudge smooth, ite_eq_right (Ne.symm ne), zero_add, axis_eq,
        stretch_eq_zero smooth (.of_forall fun y s _ => ?_), mul_zero]
      simp [Frame.spread_apply]
    · filter_upwards [(rests undoes (far same x_mem)).2 (axis i) j] with z flat ne
      rw [stretch_nudge smooth, ite_eq_right (Ne.symm ne), zero_add, flat, mul_zero]
  · refine eventually_all.mpr fun b => ?_
    by_cases same : i = p
    · subst same
      have whole := cut.one (Ψ x) (Frame.box_subset_closedBox
        (Frame.rect_subset_box (by positivity) (reads x_mem).1))
      filter_upwards [eventually_eventually_nhds.mpr whole] with z z_one ne
      rw [stretch_nudge smooth, ite_eq_right ne, zero_add, stretch_eq_zero smooth, mul_zero]
      filter_upwards [z_one] with y y_one s y_eq
      rw [axis_eq] at ne y_eq
      rw [Frame.spread_apply, Frame.spread_apply, y_one, z_one.self_of_nhds, y_eq]
      simp only [shift_apply, ite_eq_right ne, add_zero]
    · filter_upwards [(rests undoes (far same x_mem)).2 b (axis i)] with z flat ne
      rw [stretch_nudge smooth, ite_eq_right ne, zero_add, flat, mul_zero]

include upright

/-- **The second** carries them into the device with the plate. -/
private theorem carriedBy_lift (t_pos : 0 < t) {θ : ℝ³ → ℝ} (θ_smooth : ContDiff ℝ ∞ θ)
    (θ_share : ∀ x, 0 ≤ θ x ∧ θ x ≤ g x)
    (θ_one : ∀ x ∈ frame.rect ∩ frame.closedCore t, ∀ᶠ y in 𝓝 x, θ y = 1)
    (θ_zero : ∀ x, x ∉ frame.core (t / 2) ∨ x ∉ frame.closedBox (ε / 8) → ∀ᶠ y in 𝓝 x, θ y = 0)
    {plate : frame.Plate ε} (plate_g : plate.g = g) (plate_τ : plate.τ = t / 2)
    (plate_h : plate.h ≤ ε / 8) : CarriedBy (device.shrunk p frame t) (device.plated p plate) axis
      (frame.lift fun x => θ x - g x) plate.h := by
  intro Ψ undoes
  have ε_pos := margin.pos
  have h_pos := plate.h_pos
  have smooth : ContDiff ℝ ∞ (frame.lift fun x => θ x - g x) :=
    Frame.contDiff_lift (θ_smooth.sub cut.smooth)
  have le (x : ℝ³) : θ x ≤ g x := (θ_share x).2
  have still {i : σ} {x : ℝ³} (x_mem : x ∈ (device.shrunk p frame t).port i) :
      (frame.lift fun x => θ x - g x) =ᶠ[𝓝 x] 0 := by
    by_cases same : i = p
    · subst same
      simp only [shrunk, ite_true, fills.port_eq] at x_mem
      filter_upwards [θ_one x ⟨x_mem.1.1, x_mem.2⟩, cut.one x (Frame.box_subset_closedBox
        (Frame.rect_subset_box (by positivity) x_mem.1.1))] with y one one'
      simp [Frame.lift, one, one']
    · simp only [shrunk, ite_eq_right same] at x_mem
      have x_off := fills.others i same x x_mem
      filter_upwards [cut.zero x fun near => x_off (Frame.box_subset (by linarith) near),
        θ_zero x (.inr fun near => x_off (Frame.closedBox_subset_box (by linarith) near))]
        with y none none'
      simp [Frame.lift, none, none']
  refine ⟨fun y inside => ?_, fun i x x_mem => ?_, fun i x x_mem => ?_, fun i x x_mem => ?_⟩
  · change nudge _ _ y ∈ device.Ω at inside
    change y ∈ plate.left device.Ω
    by_cases near : y ∈ frame.closedBox (ε / 2)
    swap
    · have none : θ y = 0 := (θ_zero y (.inr fun h => near
        (Frame.box_subset_closedBox (Frame.closedBox_subset_box (by linarith) h)))).self_of_nhds
      rw [nudge, Frame.lift, none, (cut.eq_zero near).self_of_nhds, sub_zero, mul_zero, zero_smul,
        smul_zero, add_zero] at inside
      exact ⟨inside, .inr (.inr near)⟩
    have small : |plate.h * (θ y - g y)| ≤ ε / 8 := by
      rw [abs_mul, abs_of_pos h_pos]
      refine (mul_le_of_le_one_right h_pos.le (abs_le.mpr ⟨?_, ?_⟩)).trans plate_h
      · linarith [(θ_share y).1, (cut.share y).2]
      · linarith [le y]
    have there := Frame.closedBox_subset_box (δ := ε / 2 + ε / 8) (ε := ε) (by linarith)
      (Frame.mem_box_lift flat (l := fun x => θ x - g x) small near)
    obtain ⟨deep, y_S⟩ := (margin.fluid _ there).mp inside
    rw [Frame.depth_lift flat] at deep
    rw [Frame.nudge_lift, upright] at y_S
    have falls := mul_nonneg h_pos.le (sub_nonneg.mpr (le y))
    refine (Frame.Plate.mem_left margin (Frame.closedBox_half_subset ε_pos near)).mpr
      ⟨by linarith, y_S, ?_⟩
    by_cases over : y ∈ frame.core plate.τ
    · exact .inr over
    · have none : θ y = 0 := (θ_zero y (.inl (plate_τ ▸ over))).self_of_nhds
      rw [none] at deep
      rw [plate_g]
      exact .inl (by linarith)
  · rw [(rests undoes (still x_mem)).1]
    by_cases same : i = p
    · subst same
      simp only [shrunk, ite_true, fills.port_eq] at x_mem
      obtain ⟨⟨x_rect, x_closure⟩, x_core⟩ := x_mem
      have over : x ∈ frame.core plate.τ := fun j ne => by
        have := x_core j ne
        rw [plate_τ]
        constructor <;> linarith
      refine mem_port_plated margin flat x_rect (fun j ne => ⟨(over j ne).1.le, (over j ne).2.le⟩)
        ((mem_closure_congr_nhds (Frame.Plate.left_beside (fun solid => solid.2.1 over)
          fun _ => (depth_eq_zero flat x_rect).ge)).mpr x_closure)
    · rw [port_plated fills margin same]
      simpa only [shrunk, ite_eq_right same] using x_mem
  · refine eventually_all.mpr fun j => ?_
    filter_upwards [(rests undoes (still x_mem)).2 (axis i) j] with z none ne
    rw [stretch_nudge smooth, ite_eq_right (Ne.symm ne), zero_add, none, mul_zero]
  · refine eventually_all.mpr fun b => ?_
    filter_upwards [(rests undoes (still x_mem)).2 b (axis i)] with z none ne
    rw [stretch_nudge smooth, ite_eq_right ne, zero_add, none, mul_zero]

end Facts

/-- **A device has tests** if every device has that a plate around one of its ports leaves of it. -/
theorem hasTests_of_plated (flat : frame.IsFlat)
    (upright : ∀ x a, shift frame.axis a x ∈ S ↔ x ∈ S) (fills : device.Fills p frame ε)
    (margin : frame.Margin device.Ω S U ε) (axis_eq : axis p = frame.axis)
    (has : ∀ plate : frame.Plate ε, (device.plated p plate).HasTests axis) :
    device.HasTests axis := by
  have ε_pos := margin.pos
  obtain ⟨g, κ, cut, H, H_pos, plates⟩ := frame.exists_cut ε_pos
  refine hasTests_of_carried cut.contDiff_spread cut.compact_spread fun T T_pos => ?_
  let t := min T (ε / 8)
  have t_mem : t ∈ Ioc 0 (ε / 8) := ⟨lt_min T_pos (by positivity), min_le_right _ _⟩
  obtain ⟨θ, θ_smooth, θ_share, θ_one, θ_zero⟩ := exists_middle cut ε_pos t_mem.1
  refine ⟨t, ⟨t_mem.1, min_le_left _ _⟩, device.shrunk p frame t, frame.lift fun x => θ x - g x,
    carriedBy_spread fills margin cut axis_eq t_mem,
    Frame.contDiff_lift (θ_smooth.sub cut.smooth), ?_, fun T' T'_pos => ?_⟩
  · refine .intro (Frame.isCompact_closedBox (frame := frame) (ε := ε / 2)) fun x x_off => ?_
    simp [Frame.lift, (cut.eq_zero x_off).self_of_nhds, (θ_zero x (.inr fun h => x_off
      (Frame.box_subset_closedBox (Frame.closedBox_subset_box (by linarith) h)))).self_of_nhds]
  obtain ⟨plate, plate_g, plate_h, plate_τ⟩ := plates (min T' (min H (ε / 8)))
    ⟨lt_min T'_pos (lt_min H_pos (by positivity)), (min_le_right _ _).trans (min_le_left _ _)⟩
    (t / 2) ⟨by linarith [t_mem.1], by linarith [t_mem.1, t_mem.2]⟩
  have low : plate.h ≤ ε / 8 := plate_h ▸ (min_le_right _ _).trans (min_le_right _ _)
  exact ⟨plate.h, ⟨plate.h_pos, plate_h ▸ min_le_left _ _⟩, device.plated p plate, plate.solid,
    carriedBy_lift flat upright fills margin cut t_mem.1 θ_smooth θ_share θ_one θ_zero plate_g
      plate_τ low, inside_plated fills margin flat, has plate⟩

/-- **The fluid of a device is read from that of a plated one**, and from places `B` behind its
port, by two small nudges, and so are its ports. -/
theorem reads_plated (flat : frame.IsFlat)
    (upright : ∀ x a, shift frame.axis a x ∈ S ↔ x ∈ S) (fills : device.Fills p frame ε)
    (margin : frame.Margin device.Ω S U ε) :
    ∃ ν : ℝ³ → ℝ³, ContDiff ℝ ∞ ν ∧ HasCompactSupport ν ∧ ∀ T > 0, ∃ t ∈ Ioc 0 T,
      ∃ ν' : ℝ³ → ℝ³, ContDiff ℝ ∞ ν' ∧ HasCompactSupport ν' ∧ ∀ T' > 0, ∃ t' ∈ Ioc 0 T',
        ∃ (plate : frame.Plate ε) (B : Set ℝ³), IsClosed B ∧ (∀ x ∈ B, x ∉ device.Ω) ∧
          (∀ x ∈ B, x ∈ closure (device.plated p plate).Ω →
            ∃ i, x ∈ (device.plated p plate).port i) ∧
          (∀ x ∈ device.Ω, nudge ν' t' (nudge ν t x) ∈ (device.plated p plate).Ω ∪ B) ∧
          ∀ i, ∀ x ∈ device.port i, nudge ν' t' (nudge ν t x) ∈ B ∨
            ∃ k, nudge ν' t' (nudge ν t x) ∈ (device.plated p plate).port k := by
  have ε_pos := margin.pos
  obtain ⟨g, κ, cut, H, H_pos, plates⟩ := frame.exists_cut ε_pos
  refine ⟨fun x => -frame.spread g κ x, cut.contDiff_spread.neg, cut.compact_spread.neg,
    fun T T_pos => ?_⟩
  let t := min T (ε / 8)
  have t_mem : t ∈ Ioc 0 (ε / 8) := ⟨lt_min T_pos (by positivity), min_le_right _ _⟩
  have t_pos := t_mem.1
  have t_le := t_mem.2
  obtain ⟨θ, θ_smooth, θ_share, θ_one, θ_zero⟩ := exists_middle cut ε_pos t_pos
  let l (x : ℝ³) : ℝ := g x - 2 * θ x
  have l_off {x : ℝ³} (x_off : x ∉ frame.closedBox (ε / 2)) : l x = 0 := by
    simp [l, (cut.eq_zero x_off).self_of_nhds, (θ_zero x (.inr fun h => x_off
      (Frame.box_subset_closedBox (Frame.closedBox_subset_box (by linarith) h)))).self_of_nhds]
  refine ⟨t, ⟨t_pos, min_le_left _ _⟩, frame.lift l,
    Frame.contDiff_lift (cut.smooth.sub (contDiff_const.mul θ_smooth)), ?_, fun T' T'_pos => ?_⟩
  · refine .intro (Frame.isCompact_closedBox (frame := frame) (ε := ε / 2)) fun x x_off => ?_
    simp [Frame.lift, l_off x_off]
  obtain ⟨plate, plate_g, plate_h, plate_τ⟩ := plates (min (T' / 2) (min H (ε / 16)))
    ⟨lt_min (by positivity) (lt_min H_pos (by positivity)),
      (min_le_right _ _).trans (min_le_left _ _)⟩
    (t / 2) ⟨by linarith, by linarith⟩
  have h_pos := plate.h_pos
  have low : plate.h ≤ ε / 16 := plate_h ▸ (min_le_right _ _).trans (min_le_right _ _)
  let B : Set ℝ³ :=
    {x ∈ frame.closedBox (ε / 2) | frame.depth x ≤ 0 ∧ x ∈ frame.closedCore plate.τ}
  have small (y : ℝ³) : |2 * plate.h * l y| ≤ ε / 8 := by
    rw [abs_mul, abs_of_pos (by positivity)]
    refine (mul_le_of_le_one_right (by positivity) ?_).trans
      (show 2 * plate.h ≤ ε / 8 by linarith)
    have one := cut.share y
    have two := θ_share y
    simp only [l]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have soon : plate.h ≤ T' / 2 := plate_h ▸ min_le_left _ _
  refine ⟨2 * plate.h, ⟨by positivity, by linarith⟩, plate, B, ?_, fun x x_mem inside => ?_,
    fun x x_mem x_closure => ⟨p, ?_⟩, fun x inside => ?_, fun i x x_mem => ?_⟩
  · exact Frame.isClosed_closedBox.inter ((isClosed_le Frame.continuous_depth
      continuous_const).inter Frame.isClosed_closedCore)
  · exact ((margin.fluid x (Frame.closedBox_half_subset ε_pos x_mem.1)).mp inside).1.not_ge
      x_mem.2.1
  · have level : frame.depth x = 0 := le_antisymm x_mem.2.1 (Frame.Plate.depth_nonneg margin
      (closure_mono (fun y y_mem => y_mem.1) x_closure)
        (Frame.closedBox_half_subset ε_pos x_mem.1))
    refine mem_port_plated margin flat (fun j => ?_) x_mem.2.2 x_closure
    by_cases same : j = frame.axis
    · have level_eq := flat.flat
      have : x frame.axis = frame.low frame.axis := by
        unfold Frame.depth at level
        rcases flat.side with side | side <;> rw [side] at level <;> linarith
      rw [same]
      constructor <;> linarith
    · have := x_mem.2.2 j same
      have := plate.τ_pos
      constructor <;> linarith
  · -- fluid is lifted above the plate, or goes through the hole
    have y_mem := mem_spread_neg margin cut t_mem inside
    generalize nudge (fun x => -frame.spread g κ x) t x = y at y_mem
    by_cases near : y ∈ frame.closedBox (ε / 2)
    swap
    · rw [nudge, Frame.lift, l_off near, mul_zero, zero_smul, smul_zero, add_zero]
      exact .inl ⟨y_mem, .inr (.inr near)⟩
    obtain ⟨deep, y_S⟩ := (margin.fluid y (Frame.closedBox_half_subset ε_pos near)).mp y_mem
    let z := nudge (frame.lift l) (2 * plate.h) y
    have z_depth : frame.depth z = frame.depth y + 2 * plate.h * l y := Frame.depth_lift flat _ _ _
    have z_S : z ∈ S := by
      change nudge (frame.lift l) (2 * plate.h) y ∈ S
      rwa [Frame.nudge_lift, upright]
    have z_box := Frame.closedBox_subset_box (δ := ε / 2 + ε / 8) (ε := ε) (by linarith)
      (Frame.mem_box_lift flat (small y) near)
    have z_core : z ∈ frame.core plate.τ ↔ y ∈ frame.core plate.τ :=
      forall₂_congr fun j ne => by rw [Frame.lift_apply_of_ne _ _ _ ne]
    by_cases middle : y ∈ frame.core plate.τ ∧ y ∈ frame.closedBox (ε / 8)
    · by_cases above : 0 < frame.depth z
      · exact .inl ((Frame.Plate.mem_left margin z_box).mpr
          ⟨above, z_S, .inr (z_core.mpr middle.1)⟩)
      · refine .inr ⟨Frame.box_subset_closedBox (Frame.closedBox_subset_box (by linarith)
          (Frame.mem_box_lift flat (small y) middle.2)), not_lt.mp above, fun j ne => ?_⟩
        have := z_core.mpr middle.1 j ne
        exact ⟨this.1.le, this.2.le⟩
    · have none : θ y = 0 := (θ_zero y ((not_and_or.mp middle).imp_left
        (plate_τ ▸ ·))).self_of_nhds
      have rises : frame.depth z = frame.depth y + 2 * plate.h * g y := by
        rw [z_depth]
        simp only [l, none, mul_zero, sub_zero]
      have g_nonneg := mul_nonneg h_pos.le (cut.share y).1
      have moved : ‖z - y‖ = 2 * plate.h * g y := by
        have : z - y = (2 * plate.h * (frame.side * l y)) •
            (EuclideanSpace.single frame.axis 1 : ℝ³) := by
          simp only [z, Frame.nudge_lift, shift, add_sub_cancel_left]
        rw [this, norm_smul]
        simp only [l, none, mul_zero, sub_zero]
        have unit : |frame.side| = 1 := by rcases flat.side with side | side <;> simp [side]
        simp [unit, abs_of_pos h_pos, abs_of_nonneg (cut.share y).1]
      have gentle := plate.gentle z y
      rw [moved, plate_g] at gentle
      have change := mul_le_mul_of_nonneg_left (le_abs_self (g z - g y)) h_pos.le
      refine .inl ((Frame.Plate.mem_left margin z_box).mpr ⟨by linarith, z_S, .inl ?_⟩)
      rw [plate_g]
      linarith
  · by_cases same : i = p
    swap
    · have x_off := fills.others i same x x_mem
      have x_far : x ∉ frame.closedBox (ε / 2) := fun near =>
        x_off (Frame.closedBox_half_subset ε_pos near)
      have first : nudge (fun x => -frame.spread g κ x) t x = x := by
        simp [nudge, Frame.spread, (cut.eq_zero x_far).self_of_nhds]
      rw [first, nudge, Frame.lift, l_off x_far, mul_zero, zero_smul, smul_zero, add_zero]
      exact .inr ⟨i, by rwa [port_plated fills margin same]⟩
    subst same
    left
    rw [fills.port_eq] at x_mem
    have x_near : x ∈ frame.closedBox (ε / 8) :=
      Frame.box_subset_closedBox (Frame.rect_subset_box (by positivity) x_mem.1)
    let y := nudge (fun x => -frame.spread g κ x) t x
    have y_eq (j : Fin 3) : y j = x j - t * frame.spread g κ x j := by
      simp [y, nudge, sub_eq_add_neg]
    have y_core : y ∈ frame.closedCore t := fun j ne => by
      have within := x_mem.1 j
      have wide := margin.wide j ne
      have moved : |t * frame.spread g κ x j| ≤ t := by
        rw [abs_mul, abs_of_pos t_pos]
        exact mul_le_of_le_one_right t_pos.le (cut.abs_spread_le _ j)
      have moved := abs_le.mp moved
      obtain ⟨high, low⟩ := cut.spread_edge margin.wide ε_pos x_near ne
      rw [y_eq]
      by_cases at_high : frame.high j - ε / 8 ≤ x j
      · rw [high at_high]
        constructor <;> linarith
      by_cases at_low : x j ≤ frame.low j + ε / 8
      · rw [low at_low]
        constructor <;> linarith
      rcases cut.spread_cases margin.wide ε_pos x j with none | ⟨-, ⟨sign, edge⟩ | ⟨sign, edge⟩⟩
      · rw [none, mul_zero]
        constructor <;> linarith
      · have := mul_nonneg t_pos.le sign
        constructor <;> linarith
      · have := mul_nonpos_of_nonneg_of_nonpos t_pos.le sign
        constructor <;> linarith
    have y_rect : y ∈ frame.rect := fun j => by
      by_cases same : j = frame.axis
      · rw [y_eq, Frame.spread_apply, ite_eq_left same, mul_zero, mul_zero, sub_zero]
        exact x_mem.1 j
      · have := y_core j same
        constructor <;> linarith
    have l_eq : l y = -1 := by
      have one := (θ_one y ⟨y_rect, y_core⟩).self_of_nhds
      have one' := (cut.one y (Frame.box_subset_closedBox
        (Frame.rect_subset_box (by positivity) y_rect))).self_of_nhds
      simp only [l, one, one']
      norm_num
    have y_near : y ∈ frame.closedBox (ε / 8) :=
      Frame.box_subset_closedBox (Frame.rect_subset_box (by positivity) y_rect)
    refine ⟨Frame.box_subset_closedBox (Frame.closedBox_subset_box (by linarith)
      (Frame.mem_box_lift flat (small y) y_near)), ?_, fun j ne => ?_⟩
    · rw [Frame.depth_lift flat, l_eq, depth_eq_zero flat y_rect]
      linarith
    · rw [Frame.lift_apply_of_ne _ _ _ ne]
      have := y_core j ne
      rw [plate_τ]
      constructor <;> linarith

end Device

end MicroSimulator
