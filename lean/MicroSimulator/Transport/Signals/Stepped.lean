module

public import MicroSimulator.Transport.Evolution.Stretches /- Integrates.append, memLp_append -/
public import MicroSimulator.Transport.Signals.Approached /- exists_isCarried_moving -/

/-!
# Levels that change in steps and at a bounded rate

A document sets the concentration in a port for some time, and then sets another, or lets it move
to the next in a straight line. Where cells turn the flow around in a port, what stands outside it
follows them. Between two steps a field moves with the levels, and
`Device.exists_isCarried_moving` gives the signal. At the time of a step the signal itself does not
jump, only what it is held at does. So the signal of the next stretch starts from where the last one
ended, and `IsCarried.append` joins the two.

`Device.IsStepped` says that a field moves with the levels of the ports but at finitely many
times. It says so of a set of levels, which step together and for which one bound holds. For such
levels there is a signal from every bounded start and in every flow of finite energy that leaves no
reservoir to run dry, `Device.exists_isCarried`. The flow may jump at any time, because the weak
equation asks only that it can be measured.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Gradient RealInnerProductSpace

namespace MicroSimulator

variable {σ : Type*} {device : Device σ} {level level' : ℝ → σ → ℝ}
  {D : ℝ → Lp ℝ ⊤ device.volume} {v T S N G α β : ℝ}
  {u : ℝ → device.Flow} {p p' : ℝ → device.SoluteField} {g g' : ℝ → Lp ℝ 2 device.volume}

namespace Device

/-- **What counts of a signal** is its value at each time, and its gradient, its levels, and what is
made of it at almost every one. -/
theorem IsCarried.congr (signal : device.IsCarried level D v u T p g) (T_nonneg : 0 ≤ T)
    (same : ∀ t ∈ Icc 0 T, (p t).fst = (p' t).fst) (same_p : ∀ᵐ t, t ∈ Icc 0 T → p t = p' t)
    (same_level : ∀ᵐ t, t ∈ Icc 0 T → level t = level' t)
    (same_g : ∀ᵐ t, t ∈ Icc 0 T → g t = g' t) : device.IsCarried level' D v u T p' g' where
  continuousOn := signal.continuousOn.congr fun t t_mem => (same t t_mem).symm
  bounded := signal.bounded.imp fun _ le t t_mem => same t t_mem ▸ le t t_mem
  square_integrable := signal.square_integrable.ae_eq
    ((ae_restrict_iff' measurableSet_Icc).mpr same_p)
  mem := by
    filter_upwards [signal.mem, same_p, same_level] with t t_mem p_eq level_eq inside
    rw [← p_eq inside, ← level_eq inside]
    exact t_mem inside
  supplies := signal.supplies
  weak φ test := by
    refine (signal.weak φ test).congr_ae T_nonneg (fun t t_mem => by rw [same t t_mem]) ?_
    filter_upwards [same_p, same_g] with t p_eq g_eq inside
    rw [p_eq inside, g_eq inside]

/-- **A signal over two stretches of time** is one over both. -/
theorem IsCarried.append (T_nonneg : 0 ≤ T) (S_nonneg : 0 ≤ S)
    (first : device.IsCarried level D v u T p g)
    (second : device.IsCarried (fun t => level (t + T)) (fun t => D (t + T)) v
      (fun t => u (t + T)) S (fun t => p (t + T)) fun t => g (t + T)) :
    device.IsCarried level D v u (T + S) p g where
  continuousOn := continuousOn_append first.continuousOn second.continuousOn
  bounded := by
    obtain ⟨M, le⟩ := first.bounded
    obtain ⟨M', le'⟩ := second.bounded
    refine ⟨max M M', fun t t_mem => ?_⟩
    rcases le_total t T with before | after
    · exact (le t ⟨t_mem.1, before⟩).mono fun _ le => le.trans (le_max_left _ _)
    · have := le' (t - T) ⟨sub_nonneg.mpr after, by linarith [t_mem.2]⟩
      rw [sub_add_cancel] at this
      exact this.mono fun _ le => le.trans (le_max_right _ _)
  square_integrable := memLp_append first.square_integrable second.square_integrable
  mem := ae_append first.mem second.mem
  supplies t t_mem := by
    rcases le_total t T with before | after
    · exact first.supplies t ⟨t_mem.1, before⟩
    · have := second.supplies (t - T) ⟨sub_nonneg.mpr after, by linarith [t_mem.2]⟩
      rwa [sub_add_cancel] at this
  weak φ test := (first.weak φ test).append T_nonneg S_nonneg (second.weak φ test)

/-- What counts of a flow is what it is at almost every time, if no reservoir runs dry. -/
theorem IsCarried.congr_flow_ae (signal : device.IsCarried level D v u T p g) (T_nonneg : 0 ≤ T)
    {u' : ℝ → device.Flow} (same : ∀ᵐ t, t ∈ Icc 0 T → u t = u' t)
    (supplies : ∀ t ∈ Icc 0 T, device.Supplies (u' t).1) :
    device.IsCarried level D v u' T p g :=
  { signal with
    supplies := supplies
    weak := fun φ test => (signal.weak φ test).congr_ae T_nonneg (fun _ _ => rfl) <| by
      filter_upwards [same] with t same t_mem
      rw [same t_mem] }

/-- What counts of it is what it is at the times of the signal. -/
theorem IsCarried.congr_flow (signal : device.IsCarried level D v u T p g) (T_nonneg : 0 ≤ T)
    {u' : ℝ → device.Flow} (same : ∀ t ∈ Icc 0 T, u t = u' t) :
    device.IsCarried level D v u' T p g :=
  signal.congr_flow_ae T_nonneg (.of_forall same) fun t t_mem =>
    same t t_mem ▸ signal.supplies t t_mem

/-- What counts of a diffusivity is what it is at the times of the signal. -/
theorem IsCarried.congr_diffusivity (signal : device.IsCarried level D v u T p g)
    (T_nonneg : 0 ≤ T) {D' : ℝ → Lp ℝ ⊤ device.volume} (same : ∀ t ∈ Icc 0 T, D t = D' t) :
    device.IsCarried level D' v u T p g :=
  { signal with
    weak := fun φ test => (signal.weak φ test).congr T_nonneg fun t t_mem => by
      rw [same t t_mem] }

/-- **A signal goes on from each of its states**, in the flow and between the levels that come. -/
theorem IsCarried.later (signal : device.IsCarried level D v u T p g) {r : ℝ}
    (r_mem : r ∈ Icc 0 T) : device.IsCarried (fun t => level (t + r)) (fun t => D (t + r)) v
      (fun t => u (t + r)) (T - r) (fun t => p (t + r)) fun t => g (t + r) where
  continuousOn := signal.continuousOn.comp (by fun_prop) fun t t_mem =>
    ⟨by linarith [t_mem.1, r_mem.1], by linarith [t_mem.2]⟩
  bounded := signal.bounded.imp fun _ le t t_mem =>
    le (t + r) ⟨by linarith [t_mem.1, r_mem.1], by linarith [t_mem.2]⟩
  square_integrable := memLp_later r_mem.1 (by
    rw [add_sub_cancel]
    exact signal.square_integrable)
  mem := by
    filter_upwards [(measurePreserving_add_right MeasureTheory.volume
      r).quasiMeasurePreserving.ae signal.mem]
      with t inside t_mem
    exact inside ⟨by linarith [t_mem.1, r_mem.1], by linarith [t_mem.2]⟩
  supplies t t_mem :=
    signal.supplies (t + r) ⟨by linarith [t_mem.1, r_mem.1], by linarith [t_mem.2]⟩
  weak φ test := by
    have law := (signal.weak φ test).restart r_mem
    simp only [add_comm r] at law
    exact law

/-- In no time a signal stays where it is. -/
theorem isCarried_zero {p : ℝ → device.SoluteField} (start_le : ∀ᵐ x ∂device.volume,
    |(p 0).fst x| ≤ N) (supplies : device.Supplies (u 0).1) :
    device.IsCarried level D v u 0 p g where
  continuousOn := by
    rw [Icc_self]
    exact continuousOn_singleton _ _
  bounded := ⟨N, fun t t_mem => le_antisymm t_mem.2 t_mem.1 ▸ start_le⟩
  square_integrable := by simp
  mem := by
    have zero : ∀ᵐ t : ℝ, t ≠ 0 := by simp [ae_iff]
    filter_upwards [zero] with t nonzero t_mem
    exact absurd (le_antisymm t_mem.2 t_mem.1) nonzero
  supplies t t_mem := le_antisymm t_mem.2 t_mem.1 ▸ supplies
  weak φ _ := by
    refine ⟨IntervalIntegrable.refl, fun t t_mem => ?_⟩
    rw [le_antisymm t_mem.2 t_mem.1, intervalIntegral.integral_same, add_zero]

/-! ### Existence -/

/-- **Levels that change in steps** over the times from zero to `T`: between two steps a field moves
with the levels of the ports. Many levels do so alike if they step at the same times and one number
is above the fields and their rates. -/
inductive IsStepped (device : Device σ) (levels : Set (ℝ → σ → ℝ)) : ℝ → Prop
  /-- there is nothing to say about no time -/
  | start : IsStepped device levels 0
  /-- after some steps, one more stretch of time -/
  | step {T T' : ℝ} (before : IsStepped device levels T) (le : T ≤ T') {K : ℝ}
    (moving : ∀ level ∈ levels, ∃ now held rate, device.IsMoving now held rate K ∧
      (∀ t ∈ Icc T T', ‖held t‖ ≤ K ∧ ∀ᵐ x ∂device.volume, |(held t).fst x| ≤ K) ∧
        ∀ t ∈ Ioo T T', level t = now t) : IsStepped device levels T'

/-- Time runs forward. -/
theorem IsStepped.nonneg {levels : Set (ℝ → σ → ℝ)} (stepped : device.IsStepped levels T) :
    0 ≤ T := by
  induction stepped with
  | start => exact le_rfl
  | step _ le _ known => exact known.trans le

/-- Some of the levels change in steps if all do. -/
theorem IsStepped.subset {levels levels' : Set (ℝ → σ → ℝ)} (stepped : device.IsStepped levels T)
    (sub : levels' ⊆ levels) : device.IsStepped levels' T := by
  induction stepped with
  | start => exact .start
  | step _ le moving known => exact .step known le fun level mem => moving level (sub mem)

/-- A field moves with levels that change in steps in the last moment. -/
theorem IsStepped.exists_last (stepped : device.IsStepped {level} T) (T_pos : 0 < T) :
    ∃ η > 0, ∃ now held rate K, device.IsMoving now held rate K ∧
      ∀ t ∈ Ioo (T - η) T, level t = now t := by
  induction stepped with
  | start => exact absurd T_pos (lt_irrefl 0)
  | @step T T' before le K moving known =>
    rcases le.eq_or_lt with rfl | later
    · exact known T_pos
    · obtain ⟨now, held, rate, moving, -, same⟩ := moving level rfl
      exact ⟨T' - T, sub_pos.mpr later, now, held, rate, K, moving, by rwa [sub_sub_cancel]⟩

variable [IsFiniteMeasure device.volume]

/-- **There is a signal from every bounded start**, in every flow of finite energy that leaves no
reservoir to run dry, for ports whose levels change in steps. -/
theorem exists_isCarried (stepped : device.IsStepped {level} T)
    (bounded : Bornology.IsBounded device.Ω) (diffuses : device.Diffuses (Icc 0 T) D α β)
    (v_nonneg : 0 ≤ v) (u_square : MemLp u 2 (MeasureTheory.volume.restrict (Icc 0 T)))
    (supplies : ∀ t ∈ Icc 0 T, device.Supplies (u t).1)
    (g_square : MemLp g 2 (MeasureTheory.volume.restrict (Icc 0 T)))
    (level_le : ∀ t i, |level t i| ≤ N)
    (g_le : ∀ᵐ t, t ∈ Icc 0 T → ∀ᵐ y ∂device.volume, |g t y| ≤ G)
    {x : Lp ℝ 2 device.volume} {M : ℝ} (start_le : ∀ᵐ y ∂device.volume, |x y| ≤ M) :
    ∃ p, device.IsCarried level D v u T p g ∧ (p 0).fst = x := by
  induction stepped with
  | start => exact ⟨fun _ => WithLp.toLp 2 (x, 0),
      isCarried_zero start_le (supplies 0 ⟨le_rfl, le_rfl⟩), rfl⟩
  | @step T T' before le K moves known =>
    obtain ⟨now, held, rate, moving, -, same⟩ := moves level rfl
    have T_nonneg := before.nonneg
    have less :
        MeasureTheory.volume.restrict (Icc 0 T) ≤ MeasureTheory.volume.restrict (Icc 0 T') :=
      Measure.restrict_mono (Icc_subset_Icc_right le) le_rfl
    obtain ⟨first, first_carried, first_start⟩ := known
      (diffuses.mono (Icc_subset_Icc_right le)) (u_square.mono_measure less)
      (fun t t_mem => supplies t ⟨t_mem.1, t_mem.2.trans le⟩)
      (g_square.mono_measure less) (by
        filter_upwards [g_le] with t g_le t_mem
        exact g_le ⟨t_mem.1, t_mem.2.trans le⟩)
    rcases le.eq_or_lt with rfl | later
    · exact ⟨first, first_carried, first_start⟩
    obtain ⟨S, rfl⟩ : ∃ S, T' = T + S := ⟨T' - T, by ring⟩
    have S_pos : 0 < S := by linarith
    obtain ⟨M', first_le⟩ := first_carried.bounded
    have later_diffuses := diffuses.restart (r := T) ⟨T_nonneg, le⟩
    rw [add_sub_cancel_left] at later_diffuses
    obtain ⟨second, second_carried, second_start⟩ := exists_isCarried_moving (N := max N M')
      (moving.later T) S_pos bounded later_diffuses v_nonneg (memLp_later T_nonneg u_square)
      (fun t t_mem => supplies (t + T) ⟨by linarith [t_mem.1], by linarith [t_mem.2]⟩)
      (memLp_later T_nonneg g_square) (fun t t_mem i => by
        rw [← same (T + t) ⟨by linarith [t_mem.1], by linarith [t_mem.2]⟩]
        exact (level_le _ i).trans (le_max_left _ _))
      ((first_le T ⟨T_nonneg, le_rfl⟩).mono fun _ le => le.trans (le_max_right _ _)) (by
        filter_upwards [(measurePreserving_add_right MeasureTheory.volume
          T).quasiMeasurePreserving.ae g_le] with t g_le t_mem
        exact g_le ⟨by linarith [t_mem.1], by linarith [t_mem.2]⟩)
    let joined (t : ℝ) : device.SoluteField := if t ≤ T then first t else second (t - T)
    have joined_first (t : ℝ) (le : t ≤ T) : joined t = first t := ite_eq_left le
    have joined_second (t : ℝ) (pos : 0 < t) : joined (t + T) = second t := by
      have : ¬t + T ≤ T := by linarith
      simp only [joined, ite_eq_right this, add_sub_cancel_right]
    have nonzero : ∀ᵐ t : ℝ, t ≠ 0 := by simp [ae_iff]
    have nonlast : ∀ᵐ t : ℝ, t ≠ S := by simp [ae_iff]
    refine ⟨joined, .append T_nonneg S_pos.le (first_carried.congr T_nonneg
      (fun t t_mem => by rw [joined_first t t_mem.2])
      (.of_forall fun t t_mem => (joined_first t t_mem.2).symm) (.of_forall fun _ _ => rfl)
      (.of_forall fun _ _ => rfl)) (second_carried.congr S_pos.le (fun t t_mem => ?_) ?_ ?_
        (.of_forall fun _ _ => rfl)), by rw [joined_first 0 T_nonneg, first_start]⟩
    · rcases t_mem.1.eq_or_lt with rfl | pos
      · rw [zero_add, joined_first T le_rfl, second_start]
      · rw [joined_second t pos]
    · filter_upwards [nonzero] with t t_ne t_mem
      exact (joined_second t (lt_of_le_of_ne t_mem.1 t_ne.symm)).symm
    · filter_upwards [nonzero, nonlast] with t t_ne t_ne' t_mem
      rw [add_comm t]
      refine (same (T + t) ⟨?_, ?_⟩).symm
      · linarith [lt_of_le_of_ne t_mem.1 t_ne.symm]
      · linarith [lt_of_le_of_ne t_mem.2 t_ne']

end Device

end MicroSimulator
