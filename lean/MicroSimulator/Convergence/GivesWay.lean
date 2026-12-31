module

public import MicroSimulator.Convergence.TightInside /- isTight_of_read -/
public import MicroSimulator.Flow.Stokes.Pushed /- hasTests_of_plated, reads_plated -/

/-!
# Walls that give way

A run is compared with the weak flow of the model in a device that is snug, and with its signals in
one that is tight. This module gives both, `Device.IsFit`, from how the fluid lies at the walls.

The walls of a device may give way, `Device.GivesWay`: at each place of a wall some direction leads
out of the fluid, and one that runs along the port if there is a port. Then the walls can be drawn
off the fluid, and the device is snug. The fluid can be drawn off the walls too, so the device is
also tight. A shallow flow may slip along the walls. Test velocities come near it as well, which is
what the convergence of the shallow solver asks for.

At a port that is narrower than its wall no direction that runs along the port leads out. Such a
port has a frame, `Device.IsFramed`. A plate around it leaves a device in which the port is a whole
end of the fluid, and what the plated device has, the device has. So the narrow ports are plated one
after the other, until the walls give way, `IsFramed.isFit`.
-/

@[expose] public section

open Set Filter Topology

namespace MicroSimulator.Device

variable {σ : Type*} {device : Device σ} {axis : σ → Fin 3}

variable (device) in
/-- **A device is fit for a comparison** with a run if test velocities come near every flow, test
fields come near every signal, and the ports lie across their axes. -/
structure IsFit (axis : σ → Fin 3) : Prop where
  /-- it has bounds -/
  isBounded : Bornology.IsBounded device.Ω
  /-- its ports lie across their axes -/
  liesAcross : device.LiesAcross axis
  /-- there are tests of its flows -/
  hasTests : device.HasTests axis
  /-- and of its signals -/
  isTight : device.IsTight

namespace IsFit

variable (fit : device.IsFit axis)
include fit

/-- **Such a device is snug.** -/
theorem isSnug : device.IsSnug axis := fit.hasTests.isSnug

/-- **Test velocities come near every flow** through it. -/
theorem isApproached : device.IsApproached := fit.hasTests.isApproached

end IsFit

variable (device) in
/-- **The walls of a bounded device give way**: its ports are flush, and at each place of a wall
some direction leads out of the fluid, one that runs along the port if there is one. The set `Ω'`
holds the fluid, and goes on behind the ports. -/
def GivesWay (axis : σ → Fin 3) : Prop :=
  ∃ c Ω', Bornology.IsBounded device.Ω ∧ device.Flush axis c ∧ device.Ω ⊆ Ω' ∧
    (∀ x ∈ closure device.wall, x ∉ Ω') ∧ (∀ x ∈ closure device.wall, ∃ v, LeadsOut Ω' x v) ∧
      ∀ p, ∀ x ∈ device.port p, x ∈ closure device.wall →
        ∃ v, v (axis p) = 0 ∧ LeadsOut Ω' x v

namespace GivesWay

variable (gives : device.GivesWay axis)
include gives

/-- **Such a device has tests**, which come near every flow. -/
private theorem hasTests : device.HasTests axis := by
  obtain ⟨c, Ω', bounded, flush, over, off, out, beside⟩ := gives
  obtain ⟨ν, draws⟩ := exists_drawsOff bounded flush over off out beside
  exact hasTests_of_drawsOff flush draws bounded

/-- **It is tight** as well. -/
private theorem isTight : device.IsTight := by
  obtain ⟨c, Ω', bounded, flush, over, off, out, beside⟩ := gives
  obtain ⟨μ, draws⟩ := exists_drawsIn bounded flush over off out beside
  refine isTight_of_drawsIn draws bounded ?_
  have open_ports : ⋃ n, device.port n = ⋃ n ∈ flush.busy, device.port n := by
    refine subset_antisymm (iUnion_subset fun n x x_mem => ?_)
      (iUnion₂_subset fun n _ => subset_iUnion _ n)
    refine mem_biUnion (?_ : n ∈ flush.busy) x_mem
    by_contra shut
    simp [flush.port_eq_empty shut] at x_mem
  rw [open_ports]
  exact isClosed_biUnion_finset fun n _ => (flush.closed n).isClosed

/-- **So it is fit for a comparison** with a run. -/
theorem isFit : device.IsFit axis := by
  obtain ⟨c, Ω', bounded, flush, over, off, out, beside⟩ := id gives
  exact ⟨bounded, flush.across, gives.hasTests, gives.isTight⟩

end GivesWay

/-- **The walls of a convex device without ports give way**: what goes away from a place inside
leads out. -/
theorem givesWay_of_convex (convex : Convex ℝ device.Ω) (bounded : Bornology.IsBounded device.Ω)
    (some : device.Ω.Nonempty) (shut : ∀ p, device.port p = ∅) : device.GivesWay axis := by
  obtain ⟨o, o_mem⟩ := some
  refine ⟨0, device.Ω, bounded, ⟨fun p => ?_, fun p q _ => ?_, fun p x x_mem => ?_,
    fun p x x_mem => ?_, ?_, fun p => ⟨1, one_ne_zero, ?_⟩⟩, subset_rfl, fun x x_mem inside => ?_,
      fun x _ => ⟨x - o, LeadsOut.of_convex convex (device.open_Ω.mem_nhds o_mem) x⟩,
        fun p x x_mem _ => ?_⟩
  · simp [shut]
  · simp [shut]
  · simp [shut] at x_mem
  · simp [shut] at x_mem
  · simp [shut]
  · simp [shut]
  · have on : closure device.wall ⊆ frontier device.Ω :=
      closure_minimal sdiff_subset isClosed_frontier
    have := on x_mem
    rw [device.open_Ω.frontier_eq] at this
    exact this.2 inside
  · simp [shut] at x_mem

/-! ### Narrow ports -/

variable (device) in
/-- **A device with some narrow ports**, each in its frame. The set `Ω'` holds the fluid, and goes
on behind the ports that are not narrow. Some direction leads out of it at each place of a wall. -/
structure IsFramed (axis : σ → Fin 3) (frame : σ → Frame) (busy narrow : Finset σ)
    (Ω' : Set ℝ³) : Prop where
  /-- the device has bounds -/
  bounded : Bornology.IsBounded device.Ω
  /-- its ports lie across their axes -/
  across : device.LiesAcross axis
  /-- so do their frames -/
  axis_eq : ∀ i ∈ busy, (frame i).axis = axis i
  /-- all other ports are shut -/
  shut : ∀ i ∉ busy, device.port i = ∅
  /-- a port holds its edges -/
  compact : ∀ i, IsCompact (device.port i)
  /-- it lies in its frame -/
  sub : ∀ i, device.port i ⊆ (frame i).rect
  /-- it lies in its plane -/
  on : ∀ i, ∀ x ∈ device.port i, x (axis i) = (frame i).low (axis i)
  /-- no two frames touch -/
  apart : ∀ i ∈ busy, ∀ k ∈ busy, i ≠ k → Disjoint (frame i).rect (frame k).rect
  /-- the fluid goes on -/
  over : device.Ω ⊆ Ω'
  /-- it does not reach the walls -/
  off : ∀ x ∈ closure device.wall, x ∉ Ω'
  /-- some direction leads out there -/
  out : ∀ x ∈ closure device.wall, ∃ v, LeadsOut Ω' x v
  /-- a narrow port is open -/
  narrow_sub : narrow ⊆ busy
  /-- the fluid lies at its frame as it should -/
  borders : ∀ p ∈ narrow, ∃ S, (frame p).Borders device.Ω S
  /-- the port is what it touches of the frame -/
  fills : ∀ p ∈ narrow, device.port p = (frame p).rect ∩ closure device.Ω
  /-- it does not go on there -/
  ends : ∀ p ∈ narrow, ∀ x ∈ (frame p).rect, ∀ᶠ y in 𝓝 x, y ∈ Ω' ↔ y ∈ device.Ω
  /-- a port that is not narrow is a whole end of the fluid -/
  inward : ∀ p ∉ narrow, ∃ s : ℝ, s ≠ 0 ∧ ∀ᶠ y in 𝓝ˢ (device.port p), y ∈ closure device.Ω →
    0 ≤ s * (y (axis p) - (frame p).low (axis p)) ∧
      (y (axis p) = (frame p).low (axis p) → y ∈ device.port p)
  /-- and beside it a direction runs along it -/
  beside : ∀ p ∉ narrow, ∀ x ∈ device.port p, x ∈ closure device.wall →
    ∃ v, v (axis p) = 0 ∧ LeadsOut Ω' x v

namespace IsFramed

variable {frame : σ → Frame} {busy narrow : Finset σ} {Ω' : Set ℝ³}

/-- **Without narrow ports** the walls give way. -/
private theorem givesWay (framed : device.IsFramed axis frame busy ∅ Ω') :
    device.GivesWay axis := by
  refine ⟨fun p => (frame p).low (axis p), Ω', framed.bounded, ⟨framed.compact, fun i k ne => ?_,
    framed.on, framed.across, busy.finite_toSet.subset fun i open_i => ?_,
      fun p => framed.inward p (Finset.notMem_empty p)⟩, framed.over, framed.off, framed.out,
        fun p => framed.beside p (Finset.notMem_empty p)⟩
  · by_cases i_mem : i ∈ busy
    · by_cases k_mem : k ∈ busy
      · exact (framed.apart i i_mem k k_mem ne).mono (framed.sub i) (framed.sub k)
      · simp [framed.shut k k_mem]
    · simp [framed.shut i i_mem]
  · by_contra shut
    simp [framed.shut i shut] at open_i

/-- **A margin around a narrow port** that nothing else comes near. -/
private theorem exists_margin (framed : device.IsFramed axis frame busy narrow Ω') {p : σ}
    (p_mem : p ∈ narrow) : ∃ (S U : Set ℝ³) (ε : ℝ), (frame p).Borders device.Ω S ∧
      (frame p).Margin device.Ω S U ε ∧ device.Fills p (frame p) ε ∧
        (∀ i ∈ busy, i ≠ p → ∀ x ∈ (frame i).rect, x ∉ (frame p).box ε) ∧
          ∀ y ∈ (frame p).box ε, y ∈ Ω' ↔ y ∈ device.Ω := by
  obtain ⟨S, borders⟩ := framed.borders p p_mem
  have p_busy := framed.narrow_sub p_mem
  let U : Set ℝ³ := {y | (∀ i ∈ busy, i ≠ p → y ∉ (frame i).rect) ∧ (y ∈ Ω' ↔ y ∈ device.Ω)}
  obtain ⟨ε, margin⟩ := borders.exists_margin (U := U) fun x x_mem => by
    refine Filter.inter_mem ((Filter.eventually_all_finset _).mpr fun i i_mem => ?_)
      (framed.ends p p_mem x x_mem)
    by_cases same : i = p
    · exact .of_forall fun _ ne => absurd same ne
    · filter_upwards [Frame.isCompact_rect.isClosed.isOpen_compl.mem_nhds
        (disjoint_left.mp (framed.apart p p_busy i i_mem (Ne.symm same)) x_mem)] with y y_off _
      exact y_off
  have others (i : σ) (i_mem : i ∈ busy) (ne : i ≠ p) (x : ℝ³) (x_mem : x ∈ (frame i).rect) :
      x ∉ (frame p).box ε := fun near => (margin.sub near).1 i i_mem ne x_mem
  refine ⟨S, U, ε, borders, margin, ⟨framed.fills p p_mem, fun i ne x x_mem => ?_⟩, others,
    fun y y_mem => (margin.sub y_mem).2⟩
  by_cases i_mem : i ∈ busy
  · exact others i i_mem ne x (framed.sub i x_mem)
  · simp [framed.shut i i_mem] at x_mem

variable {p : σ} {S U : Set ℝ³} {ε : ℝ}

/-- **A plate does away with a narrow port.** -/
private theorem plated [DecidableEq σ] (framed : device.IsFramed axis frame busy narrow Ω')
    (p_mem : p ∈ narrow) (borders : (frame p).Borders device.Ω S)
    (margin : (frame p).Margin device.Ω S U ε) (fills : device.Fills p (frame p) ε)
    (others : ∀ i ∈ busy, i ≠ p → ∀ x ∈ (frame i).rect, x ∉ (frame p).box ε)
    (same : ∀ y ∈ (frame p).box ε, y ∈ Ω' ↔ y ∈ device.Ω) (plate : (frame p).Plate ε) :
    (device.plated p plate).IsFramed axis frame busy (narrow.erase p) (plate.onward Ω' S) := by
  have ε_pos := margin.pos
  have flat := borders.flat
  have p_axis := framed.axis_eq p (framed.narrow_sub p_mem)
  have inside := inside_plated (plate := plate) fills margin flat
  have closure_sub : closure (device.plated p plate).Ω ⊆ closure device.Ω :=
    closure_mono inside.sub
  have half := Frame.closedBox_half_subset (frame := frame p) ε_pos
  have far_onward {x : ℝ³} (x_far : x ∉ (frame p).closedBox (ε / 2)) :
      ∀ᶠ y in 𝓝 x, y ∈ Ω' ↔ y ∈ plate.onward Ω' S := by
    filter_upwards [Frame.isClosed_closedBox.isOpen_compl.mem_nhds x_far] with y y_far
    exact ⟨fun y_mem => .inl ⟨y_mem, .inr y_far⟩, fun y_mem =>
      y_mem.elim (fun both => both.1) fun both => absurd both.2.2 y_far⟩
  have far_wall {x : ℝ³} (x_far : x ∉ (frame p).closedBox (ε / 2))
      (x_mem : x ∈ closure (device.plated p plate).wall) : x ∈ closure device.wall := by
    refine (mem_closure_congr_nhds ?_).mp x_mem
    filter_upwards [Frame.isClosed_closedBox.isOpen_compl.mem_nhds x_far] with y y_far
    refine and_congr (mem_frontier_congr_nhds (Frame.Plate.left_far y_far)) (not_congr ?_)
    refine ⟨fun y_mem => iUnion_mono inside.port_sub y_mem, fun y_mem => ?_⟩
    obtain ⟨i, y_mem⟩ := mem_iUnion.mp y_mem
    refine mem_iUnion.mpr ⟨i, ?_⟩
    by_cases here : i = p
    · subst here
      exact absurd (Frame.box_subset_closedBox
        (Frame.rect_subset_box (by positivity) (framed.sub i y_mem))) y_far
    · rwa [port_plated fills margin here]
  have before {x : ℝ³} (x_mem : x ∈ closure (device.plated p plate).wall)
      (x_near : x ∈ (frame p).closedBox (ε / 2)) : 0 ≤ (frame p).depth x :=
    Frame.Plate.depth_nonneg margin (closure_sub (closure_wall_subset x_mem)) (half x_near)
  -- the plane of the frame
  have level {x : ℝ³} (shallow : (frame p).depth x = 0)
      (x_core : x ∈ (frame p).closedCore plate.τ) : x ∈ (frame p).rect := fun j => by
    by_cases along : j = (frame p).axis
    · have level_eq := flat.flat
      have : x (frame p).axis = (frame p).low (frame p).axis := by
        unfold Frame.depth at shallow
        rcases flat.side with side | side <;> rw [side] at shallow <;> linarith
      rw [along]
      constructor <;> linarith
    · have := x_core j along
      have := plate.τ_pos
      constructor <;> linarith
  refine ⟨framed.bounded.subset inside.sub, fun i x x_mem x_off => ?_, framed.axis_eq,
    fun i i_mem => ?_, fun i => ?_, fun i => (inside.port_sub i).trans (framed.sub i),
    fun i x x_mem => framed.on i x (inside.port_sub i x_mem), framed.apart, fun x x_mem => ?_,
    fun x x_mem x_in => ?_, fun x x_mem => ?_, (narrow.erase_subset p).trans framed.narrow_sub,
    fun q q_mem => ?_, fun q q_mem => ?_, fun q q_mem x x_mem => ?_, fun i i_mem => ?_,
    fun i i_mem x x_mem x_wall => ?_⟩
  · refine framed.across i x (inside.port_sub i x_mem) fun x_wall => x_off ?_
    exact (inside.wall_rest x x_wall).elim id fun solid => inside.meets x solid
      (frontier_subset_closure ((device.plated p plate).port_subset i x_mem))
  · exact subset_empty_iff.mp ((inside.port_sub i).trans (framed.shut i i_mem).subset)
  · by_cases here : i = p
    · subst here
      refine (IsCompact.inter_right ?_ isClosed_frontier)
      simp only [ite_true]
      exact Frame.isCompact_rect.inter_right Frame.isClosed_closedCore
    · exact port_plated fills margin here ▸ framed.compact i
  · obtain ⟨x_in, above | core | far⟩ := x_mem
    · exact .inl ⟨framed.over x_in, .inl above⟩
    · by_cases near : x ∈ (frame p).closedBox (ε / 2)
      · exact .inr ⟨((margin.fluid x (half near)).mp x_in).2, core, near⟩
      · exact .inl ⟨framed.over x_in, .inr near⟩
    · exact .inl ⟨framed.over x_in, .inr far⟩
  · by_cases near : x ∈ (frame p).closedBox (ε / 2)
    swap
    · exact framed.off x (far_wall near x_mem) ((far_onward near).self_of_nhds.mpr x_in)
    -- places of the boundary near it are in the port
    have deep : -(ε / 2) < (frame p).depth x := by linarith [before x_mem near]
    obtain ⟨x_S, x_open⟩ :=
      (Frame.Plate.mem_onward margin flat same (half near) deep).mp x_in
    have around : ∀ᶠ y in 𝓝 x, y ∈ (frame p).box ε ∧ y ∈ S ∧
        (plate.h * plate.g y < (frame p).depth y ∨ y ∈ (frame p).core plate.τ) := by
      refine Filter.Eventually.and (Frame.isOpen_box.mem_nhds (half near))
        (Filter.Eventually.and (borders.open_S.mem_nhds x_S) ?_)
      exact ((isOpen_lt (continuous_const.mul plate.smooth.continuous)
        Frame.continuous_depth).union Frame.isOpen_core).mem_nhds x_open
    obtain ⟨y, y_wall, y_box, y_S, y_open⟩ :=
      ((mem_closure_iff_frequently.mp x_mem).and_eventually around).exists
    have y_closure := frontier_subset_closure y_wall.1
    rcases (Frame.Plate.depth_nonneg margin (closure_sub y_closure) y_box).eq_or_lt
      with shallow | deep
    · have core := y_open.resolve_left (by
        rw [← shallow]
        exact not_lt.mpr (mul_nonneg plate.h_pos.le (plate.share y).1))
      have core : y ∈ (frame p).closedCore plate.τ :=
        fun j ne => ⟨(core j ne).1.le, (core j ne).2.le⟩
      exact y_wall.2 (mem_iUnion.mpr ⟨p, mem_port_plated margin flat (level shallow.symm core) core
        y_closure⟩)
    · have y_on := y_wall.1
      rw [(device.plated p plate).open_Ω.frontier_eq] at y_on
      exact y_on.2 ((Frame.Plate.mem_left margin y_box).mpr ⟨deep, y_S, y_open⟩)
  · by_cases near : x ∈ (frame p).closedBox (ε / 2)
    · obtain ⟨v, out, -⟩ := Frame.Plate.exists_leadsOut (plate := plate) margin flat
        borders.upright same near (before x_mem near)
      exact ⟨v, out⟩
    · obtain ⟨v, out⟩ := framed.out x (far_wall near x_mem)
      exact ⟨v, out.congr (far_onward near)⟩
  · obtain ⟨ne, q_mem⟩ := Finset.mem_erase.mp q_mem
    obtain ⟨S', borders'⟩ := framed.borders q q_mem
    refine ⟨S', { borders' with fluid := fun x x_mem => ?_ }⟩
    have x_far := others q (framed.narrow_sub q_mem) ne x x_mem
    filter_upwards [borders'.fluid x x_mem,
      Frame.Plate.left_far (plate := plate) (Ω := device.Ω) fun near => x_far (half near)]
      with y one two
    exact two.trans one
  · obtain ⟨ne, q_mem⟩ := Finset.mem_erase.mp q_mem
    rw [port_plated fills margin ne, framed.fills q q_mem]
    ext x
    refine and_congr_right fun x_mem => (mem_closure_congr_nhds ?_).symm
    exact Frame.Plate.left_far fun near =>
      others q (framed.narrow_sub q_mem) ne x x_mem (half near)
  · obtain ⟨ne, q_mem⟩ := Finset.mem_erase.mp q_mem
    have x_far : x ∉ (frame p).closedBox (ε / 2) := fun near =>
      others q (framed.narrow_sub q_mem) ne x x_mem (half near)
    filter_upwards [framed.ends q q_mem x x_mem, far_onward x_far,
      Frame.Plate.left_far (plate := plate) (Ω := device.Ω) x_far] with y one two three
    exact two.symm.trans (one.trans three.symm)
  · by_cases here : i = p
    · subst here
      refine ⟨(frame i).side, by rcases flat.side with side | side <;> simp [side],
        eventually_nhdsSet_iff_forall.mpr fun x x_mem => ?_⟩
      have x_rect := framed.sub i (inside.port_sub i x_mem)
      filter_upwards [Frame.isOpen_box.mem_nhds (Frame.rect_subset_box
        (ε := ε / 4) (by positivity) x_rect), Frame.continuous_depth.continuousAt.eventually
          (gt_mem_nhds ((depth_eq_zero flat x_rect).trans_lt plate.h_pos))]
        with y y_box shallow y_mem
      rw [← p_axis]
      refine ⟨Frame.Plate.depth_nonneg margin (closure_sub y_mem)
        (Frame.box_subset (by linarith) y_box), fun y_on => ?_⟩
      have core : y ∈ (frame i).closedCore plate.τ := by
        refine Frame.isClosed_closedCore.closure_subset (mem_closure_iff_frequently.mpr
          (((mem_closure_iff_frequently.mp y_mem).and_eventually
            (Filter.Eventually.and (Frame.isOpen_box.mem_nhds y_box)
              (Frame.continuous_depth.continuousAt.eventually (gt_mem_nhds shallow)))).mono ?_))
        rintro z ⟨z_mem, z_box, z_shallow⟩ j ne
        have := ((Frame.Plate.mem_left margin (Frame.box_subset (by linarith) z_box)).mp
          z_mem).2.2.resolve_left (by
            rw [(plate.one z (Frame.box_subset_closedBox z_box)).self_of_nhds, mul_one]
            exact not_lt.mpr z_shallow.le) j ne
        exact ⟨this.1.le, this.2.le⟩
      exact mem_port_plated margin flat (level (by rw [Frame.depth, y_on, sub_self, mul_zero])
        core) core y_mem
    · obtain ⟨s, s_ne, inward⟩ := framed.inward i fun h => i_mem (Finset.mem_erase.mpr ⟨here, h⟩)
      rw [port_plated fills margin here]
      exact ⟨s, s_ne, inward.mono fun y found y_mem => found (closure_sub y_mem)⟩
  · by_cases here : i = p
    · subst here
      have x_rect := framed.sub i (inside.port_sub i x_mem)
      have near : x ∈ (frame i).closedBox (ε / 2) :=
        Frame.box_subset_closedBox (Frame.rect_subset_box (by positivity) x_rect)
      obtain ⟨v, out, along⟩ := Frame.Plate.exists_leadsOut (plate := plate) margin flat
        borders.upright same near (before x_wall near)
      refine ⟨v, p_axis ▸ along ?_, out⟩
      rw [depth_eq_zero flat x_rect, (plate.one x (Frame.box_subset_closedBox
        (Frame.rect_subset_box (by positivity) x_rect))).self_of_nhds, mul_one]
      exact plate.h_pos
    · rw [port_plated fills margin here] at x_mem
      have x_far : x ∉ (frame p).closedBox (ε / 2) := fun near =>
        fills.others i here x x_mem (half near)
      obtain ⟨v, along, out⟩ := framed.beside i
        (fun h => i_mem (Finset.mem_erase.mpr ⟨here, h⟩)) x x_mem (far_wall x_far x_wall)
      exact ⟨v, along, out.congr (far_onward x_far)⟩

/-- **A device whose narrow ports have frames is fit** for a comparison with a run. -/
theorem isFit (framed : device.IsFramed axis frame busy narrow Ω') : device.IsFit axis := by
  classical
  induction narrow using Finset.induction_on generalizing device Ω' with
  | empty => exact framed.givesWay.isFit
  | insert p rest p_notMem hyp =>
    obtain ⟨S, U, ε, borders, margin, fills, others, same⟩ :=
      framed.exists_margin (Finset.mem_insert_self p rest)
    have fit (plate : (frame p).Plate ε) : (device.plated p plate).IsFit axis := by
      refine hyp (Ω' := plate.onward Ω' S) ?_
      have := framed.plated (Finset.mem_insert_self p rest) borders margin fills others same plate
      rwa [Finset.erase_insert p_notMem] at this
    have p_axis := framed.axis_eq p (framed.narrow_sub (Finset.mem_insert_self p rest))
    refine ⟨framed.bounded, framed.across, hasTests_of_plated borders.flat borders.upright fills
      margin p_axis.symm fun plate => (fit plate).hasTests, ?_⟩
    obtain ⟨ν, smooth, compact, step⟩ :=
      reads_plated borders.flat borders.upright fills margin
    refine isTight_of_read smooth compact fun T T_pos => ?_
    obtain ⟨t, t_mem, ν', smooth', compact', step⟩ := step T T_pos
    refine ⟨t, t_mem, ν', smooth', compact', fun T' T'_pos => ?_⟩
    obtain ⟨t', t'_mem, plate, B, facts⟩ := step T' T'_pos
    exact ⟨t', t'_mem, device.plated p plate, plate.solid, B,
      inside_plated fills margin borders.flat, (fit plate).isTight, facts⟩

end IsFramed

end MicroSimulator.Device
