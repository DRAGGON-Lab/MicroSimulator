module

public import MicroSimulator.Convergence.Lone /- isLone -/
public import MicroSimulator.Convergence.Stretch /- exists_stretch_near -/
public import MicroSimulator.WellPosedness.Equations.Programs /- exists_course_between -/

/-!
# Runs approach the solution of their document

Between two events the runs of a document converge to its solution, `Model.exists_run_near_signals`.
A run is held against the laws of the document at its own numbers and by its own clock,
`Model.IsRun`, and it may begin from cells, from concentrations, and at a time that are a little
off. This is how a run stands after an event, so the theorem holds from each event to the next, as
`Leg` and `Events` show.

What the ports and the media state may jump, and neither the run nor the model stops there. The
proof goes from one jump to the next. The document states nothing that jumps for a while after each
time and for a while before it. Over such a stretch the solution is a course under a program that
does not jump, `Model.exists_course_between`, and what is left of the run stays near it, if it
begins near it, `Model.exists_stretch_near`. The clock of the run is a little off, and its steps do
not end at the jump, so it takes the last step before a jump with the levels after it, and the first
one after it a little late. Both change little, as the steps get short.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open MicroSimulator.Lattice (Direction)

namespace MicroSimulator.Model

open Document MovingColony

variable {model : Model} {start : model.State} {limits : model.Limits} {reach T : ℝ}

/-! ### Where a run is near a course -/

/-- **Two fields differ on a grid by no more than a multiple of their distance**, by the amounts of
their site means and of their values in the reservoirs. -/
theorem off_siteMean_le {g : FluidGrid ℝ} {o : ℝ³} (h_pos : ∀ a, 0 < g.h a)
    [IsFiniteMeasure model.device.volume]
    (inside : ∀ t, g.fluid t → g.tile o t ⊆ model.device.Ω)
    (f f' : Lp ℝ 2 model.device.volume) :
    g.off model.device o (fun i => g.siteMean o f i)
      (fun j => f (model.device.reservoirs.mouth j)) f' ≤
        ‖toAmount model.device.volume‖ * ‖f - f'‖ := by
  have within : g.filled o ⊆ model.device.Ω := iUnion_subset fun i : g.FluidSite => inside i i.2
  have field (f : Lp ℝ 2 model.device.volume) : IntegrableOn f model.device.Ω :=
    (memLp_one_iff_integrable.mp (memLp_one f)).mono_measure model.device.restrict_le_volume
  have means := FluidGrid.sum_abs_siteMean_sub_le h_pos ((field f).mono_set within)
    ((field f').mono_set within)
  have whole : ∫ x in g.filled o, |f x - f' x| ≤ ∫ x in model.device.Ω, |f x - f' x| :=
    setIntegral_mono_set ((field f).sub (field f')).abs (.of_forall fun _ => abs_nonneg _)
      within.eventuallyLE
  have split := model.device.integral_volume_eq_add ((field f).sub (field f')).abs
  have norm : ∫ x, |f x - f' x| ∂model.device.volume = ‖toAmount model.device.volume (f - f')‖ := by
    rw [L1.norm_eq_integral_norm]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_toAmount (f - f'), Lp.coeFn_sub f f'] with x amount same
    rw [amount, same]
    rfl
  refine (add_le_add_left (means.trans whole) _).trans (split.symm.trans_le ?_)
  exact norm.trans_le ((toAmount model.device.volume).le_opNorm (f - f'))

variable (start) in
/-- **What a colony has at a time**: its numbers, the signals around it, and what its cells hear. -/
abbrev Trace : Type := (Number start → ℝ) × (Fin model.names.signals → Lp ℝ 2 model.device.volume) ×
  (start.alive → Fin model.names.signals → ℝ)

/-- What a course has at the time `t`. -/
noncomputable def traceOf (c : ℝ → Fin model.names.signals → model.device.SoluteField)
    (z : ℝ → Number start → ℝ) (t : ℝ) : Trace start :=
  (z t, fun k => (c t k).fst, (sensedOf c z t).1)

/-- **A run is within `ε` of such a trace** at its step `n`, the signals by amount. -/
def Record.IsNear {alike : Alike limits reach start} {g : FluidGrid ℝ}
    (record : Record alike.state g) (o : ℝ³) (n : ℕ) (x : Trace start) (ε : ℝ) : Prop :=
  ‖record.Z n - x.1‖ ≤ ε ∧
    (∀ k, g.off model.device o (record.c n k) (record.b n k) (x.2.1 k) ≤ ε) ∧
      ‖record.hear n - x.2.2‖ ≤ ε

/-- So it is near one that is near. -/
theorem Record.IsNear.of_near [IsFiniteMeasure model.device.volume]
    {alike : Alike limits reach start} {g : FluidGrid ℝ} {record : Record alike.state g} {o : ℝ³}
    {n : ℕ} {x y : Trace start} {ε δ : ℝ} (near : record.IsNear o n x ε)
    (h_pos : ∀ a, 0 < g.h a) (inside : ∀ t, g.fluid t → g.tile o t ⊆ model.device.Ω)
    (close : (1 + ‖toAmount model.device.volume‖) * ‖x - y‖ ≤ δ) : record.IsNear o n y (ε + δ) := by
  have more := mul_nonneg (norm_nonneg (toAmount model.device.volume)) (norm_nonneg (x - y))
  have one : ‖x - y‖ ≤ δ := by linarith
  refine ⟨(norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    (add_le_add near.1 ((norm_fst_le (x - y)).trans one)), fun k => ?_,
      (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add near.2.2
        (((norm_snd_le (x - y).2).trans (norm_snd_le (x - y))).trans one))⟩
  have parts := FluidGrid.amount_sub_le (device := model.device) h_pos (record.c n k)
    (fun i => g.siteMean o (x.2.1 k) i) (fun i => g.siteMean o (y.2.1 k) i) (record.b n k)
      (fun j => x.2.1 k (model.device.reservoirs.mouth j))
        (fun j => y.2.1 k (model.device.reservoirs.mouth j))
  have moved := off_siteMean_le h_pos inside (x.2.1 k) (y.2.1 k)
  have part : ‖x.2.1 k - y.2.1 k‖ ≤ ‖x - y‖ := (norm_le_pi_norm (x - y).2.1 k).trans
    ((norm_fst_le (x - y).2).trans (norm_snd_le (x - y)))
  have := mul_le_mul_of_nonneg_left part (norm_nonneg (toAmount model.device.volume))
  linarith [near.2.1 k, norm_nonneg (x - y)]

/-- What a course has does not jump. -/
theorem continuousOn_traceOf (sound : model.isSound) (inRange : InRange limits reach start)
    (T_nonneg : 0 ≤ T) [IsFiniteMeasure model.device.volume]
    {weights : Weights start model.device.volume} (tents : weights.AreTents)
    {now : ℝ → model.Statement} (program : IsProgram now) {a : ℝ}
    {c₀ : Fin model.names.signals → Lp ℝ 2 model.device.volume} {z₀ : Number start → ℝ}
    {c : ℝ → Fin model.names.signals → model.device.SoluteField} {z : ℝ → Number start → ℝ}
    (course : IsCourseBy sound inRange program weights a T c₀ z₀ c z) :
    ContinuousOn (traceOf c z) (Icc 0 T) := by
  have senses := continuousOn_sensedOf sound inRange tents program course T_nonneg
  exact ContinuousOn.prodMk senses.snd
    ((continuousOn_pi.mpr fun k => (course.signals k).continuousOn).prodMk senses.fst)

/-- What a course has changes little in a short time. -/
private theorem exists_trace_near {f : ℝ → Trace start} (continuous : ContinuousOn f (Icc 0 T))
    [IsFiniteMeasure model.device.volume] {η : ℝ} (η_pos : 0 < η) :
    ∃ ρ > 0, ∀ t ∈ Icc 0 T, ∀ t' ∈ Icc 0 T, |t - t'| < ρ →
      (1 + ‖toAmount model.device.volume‖) * ‖f t - f t'‖ ≤ η := by
  have A_pos : 0 < 1 + ‖toAmount model.device.volume‖ := by positivity
  obtain ⟨ρ, ρ_pos, near⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous continuous) (η / _) (div_pos η_pos A_pos)
  refine ⟨ρ, ρ_pos, fun t t_mem t' t'_mem close => ?_⟩
  have := mul_le_mul_of_nonneg_left (near t t_mem t' t'_mem close).le A_pos.le
  rwa [mul_div_cancel₀ _ A_pos.ne', dist_eq_norm] at this

/-- **A course that follows a stretch of another and goes on a little beyond it** is near it for a
while there too. -/
private theorem exists_traces_near {f f' : ℝ → Trace start} {r L S : ℝ}
    (continuous : ContinuousOn f (Icc 0 T)) (continuous' : ContinuousOn f' (Icc 0 (L + S)))
    (same : ∀ t ∈ Icc 0 L, f' t = f (t + r)) (r_nonneg : 0 ≤ r) (L_nonneg : 0 ≤ L)
    (ends : r + L ≤ T) (S_pos : 0 < S) [IsFiniteMeasure model.device.volume] {η : ℝ}
    (η_pos : 0 < η) :
    ∃ ρ > 0, ρ ≤ S ∧ (∀ t ∈ Icc 0 T, ∀ t' ∈ Icc 0 T, |t - t'| ≤ ρ →
        (1 + ‖toAmount model.device.volume‖) * ‖f t - f t'‖ ≤ η) ∧
      ∀ s, 0 ≤ s → s ≤ L + ρ → ∀ t ∈ Icc 0 T, |r + s - t| ≤ ρ →
        (1 + ‖toAmount model.device.volume‖) * ‖f' s - f t‖ ≤ η := by
  obtain ⟨ρ, ρ_pos, near⟩ := exists_trace_near continuous (half_pos η_pos)
  obtain ⟨ρ', ρ'_pos, near'⟩ := exists_trace_near continuous' (half_pos η_pos)
  let κ : ℝ := min (min (ρ / 3) (ρ' / 2)) S
  have ⟨κ_le, κ_S⟩ := le_min_iff.mp (le_refl κ)
  have ⟨κ_ρ, κ_ρ'⟩ := le_min_iff.mp κ_le
  have κ_pos : 0 < κ := by positivity
  refine ⟨κ, κ_pos, κ_S, fun t t_mem t' t'_mem close =>
    (near t t_mem t' t'_mem (by linarith)).trans (half_le_self η_pos.le),
      fun s s_nonneg s_le t t_mem close => ?_⟩
  let u : ℝ := min s L
  have u_mem : u ∈ Icc 0 L := ⟨le_min s_nonneg L_nonneg, min_le_right _ _⟩
  have u_near : |s - u| ≤ κ := by
    rw [abs_of_nonneg (sub_nonneg.mpr (min_le_left _ _)), sub_le_comm]
    exact le_min (by linarith) (by linarith)
  have ⟨u₁, u₂⟩ := abs_le.mp u_near
  have ⟨t₁, t₂⟩ := abs_le.mp close
  have one := near' s ⟨s_nonneg, by linarith⟩ u ⟨u_mem.1, by linarith [u_mem.2]⟩ (by linarith)
  have two := near (u + r) ⟨by linarith [u_mem.1], by linarith [u_mem.2]⟩ t t_mem
    (abs_lt.mpr ⟨by linarith, by linarith⟩)
  rw [← same u u_mem] at two
  have := mul_le_mul_of_nonneg_left (norm_sub_le_norm_sub_add_norm_sub (f' s) (f' u) (f t))
    (by positivity : 0 ≤ 1 + ‖toAmount model.device.volume‖)
  linarith

/-! ### From one jump to the next -/

/-- **The first step of a clock at a time or after it** comes soon after it, or soon after the start
if that is later. -/
private theorem exists_first_step {t t₀ σ Δt e : ℝ} (late : |t - t₀| ≤ e) (Δt_nonneg : 0 ≤ Δt)
    (Δt_le : Δt ≤ e) {n : ℕ} (some : ¬ ∀ m < n, t + m * Δt < σ) :
    ∃ m < n, σ ≤ t + m * Δt ∧ (∀ m' < m, t + m' * Δt < σ) ∧ |t + m * Δt - max σ t₀| ≤ e := by
  classical
  push Not at some
  obtain ⟨m_lt, m_ge⟩ := Nat.find_spec some
  have least {m : ℕ} (m_lt' : m < Nat.find some) : t + m * Δt < σ := by
    have := Nat.find_min some m_lt'
    push Not at this
    exact this (m_lt'.trans m_lt)
  generalize Nat.find some = m at m_lt m_ge least
  refine ⟨m, m_lt, m_ge, fun m' => least, ?_⟩
  have ⟨late₁, late₂⟩ := abs_le.mp late
  rcases m with _ | m
  · simp only [Nat.cast_zero, zero_mul, add_zero] at m_ge ⊢
    rcases max_cases σ t₀ with ⟨eq, le⟩ | ⟨eq, le⟩ <;> rw [eq] <;>
      exact abs_le.mpr ⟨by linarith, by linarith⟩
  · have one := least m.lt_succ_self
    have : 0 ≤ (m : ℝ) * Δt := by positivity
    push_cast at m_ge ⊢
    rcases max_cases σ t₀ with ⟨eq, le⟩ | ⟨eq, le⟩ <;> rw [eq] <;>
      exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- **The steps of a run after the first `n`** are a run, up to each number `m` of them. -/
private theorem exists_rest {g : FluidGrid ℝ} {record : Record start g}
    {here : ℕ → model.Statement} {o : ℝ³}
    {behind : g.FluidSite → Direction → Behind g.FluidSite ℕ} {lag : ℕ} {H G R α D₁ d Δt G' : ℝ}
    (run : IsRunBy record here o behind lag H G R α D₁ d Δt) {n m : ℕ} (le : n + m ≤ record.N)
    (starts : record.IsGiven n G') (nonneg : ∀ k i, 0 ≤ record.c n k i) :
    ∃ rest : Record start g,
      IsRunBy rest (fun j => here (n + j)) o behind lag H G' R α D₁ d Δt ∧ rest.N = m ∧
        ∀ j, rest.Z j = record.Z (n + j) ∧ rest.c j = record.c (n + j) ∧
          rest.hear j = record.hear (n + j) ∧ rest.fed j = record.fed (n + j) ∧
            rest.b j = record.b (n + j) ∧ rest.reads j = record.reads (n + j) :=
  ⟨_, (run.take le).drop (Nat.le_add_right n m)
    ⟨starts.fed, fun i i_lt => starts.lam i (i_lt.trans_le le),
      fun i i_lt => starts.kept i (i_lt.trans_le le), starts.most⟩ nonneg,
    Nat.add_sub_cancel_left n m, fun _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩

/-- **What a document states by a clock that is a little off** is nearly what the program says that
continues it between two jumps. At the first step this holds of the ports, since that step may come
at the jump. -/
private theorem statement_near {now : ℝ → model.Statement} {K : NNReal}
    (lipschitz : LipschitzWith K now) {σ σ' : ℝ}
    (now_eq : ∀ t ∈ Ioo σ σ', now t = model.statement t)
    (now_first : (now σ).1 = model.settings σ) {t θ Δt e d : ℝ} {n m : ℕ} (Δt_pos : 0 < Δt)
    (first : σ ≤ t + n * Δt) (near : |t + n * Δt - θ| ≤ e) (e_le : e ≤ d / (K + 1)) (d_pos : 0 < d)
    (before : ∀ m' < m, t + (n + m' : ℕ) * Δt < σ') :
    ∀ m' < m, ‖(model.statement (t + (n + m' : ℕ) * Δt)).1 - (now (θ + m' * Δt)).1‖ ≤ d ∧
      (0 < m' → ‖model.statement (t + (n + m' : ℕ) * Δt) - now (θ + m' * Δt)‖ ≤ d) := by
  intro m' m'_lt
  have ends := before m' m'_lt
  have states : ‖now (t + (n + m' : ℕ) * Δt) - now (θ + m' * Δt)‖ ≤ d := by
    rw [← dist_eq_norm]
    refine (lipschitz.dist_le_mul _ _).trans ?_
    have gap : dist (t + (n + m' : ℕ) * Δt) (θ + m' * Δt) ≤ e := by
      rw [Real.dist_eq]
      convert near using 2
      push_cast
      ring
    refine (mul_le_mul_of_nonneg_left (gap.trans e_le) K.2).trans ?_
    have whole : (K + 1 : ℝ) * (d / (K + 1)) = d := mul_div_cancel₀ _ (by positivity)
    have : 0 ≤ d / (K + 1 : ℝ) := by positivity
    change (K : ℝ) * (d / (K + 1)) ≤ d
    linarith
  have later (pos : 0 < m') : now (t + (n + m' : ℕ) * Δt) =
      model.statement (t + (n + m' : ℕ) * Δt) := by
    refine now_eq _ ⟨?_, ends⟩
    have : 0 < (m' : ℝ) * Δt := by positivity
    push_cast
    linarith
  refine ⟨?_, fun pos => later pos ▸ states⟩
  rcases Nat.eq_zero_or_pos m' with rfl | pos
  · rcases first.eq_or_lt with eq | gt
    · refine le_trans (le_of_eq ?_) ((norm_fst_le _).trans states)
      rw [Prod.fst_sub, add_zero, ← eq, now_first]
      rfl
    · rw [add_zero] at ends states ⊢
      rw [← now_eq _ ⟨gt, ends⟩]
      exact (norm_fst_le _).trans states
  · rw [← later pos]
    exact (norm_fst_le _).trans states

section Jumps

variable (inRange : InRange limits reach start) (T : ℝ)
  (c : ℝ → Fin model.names.signals → model.device.SoluteField) (z : ℝ → Number start → ℝ)
  (lag : ℕ) (H G α D₁ : ℝ)

/-- **Runs are near a course until the time `σ`** of their clocks: at each step before which the
clock shows less. What the cells read and what a solve is given for them has a bound until then, as
do the concentrations, of which none is negative. -/
private def IsNearUntil (σ : ℝ) : Prop :=
  ∃ R G', ∀ ε > 0, ∃ d₀ > 0, ∀ᶠ alike in 𝓝 (Alike.self inRange),
    alike.HasRadii → |alike.t - start.t| ≤ d₀ →
      ‖(numbersOf alike.cell : Number start → ℝ) - numbersOf start.cell‖ ≤ d₀ →
      ∀ {g : FluidGrid ℝ} {o : ℝ³} {behind : g.FluidSite → Direction → Behind g.FluidSite ℕ}
        {d Δt : ℝ} {record : Record alike.state g}, d ≤ d₀ →
        IsRun record o behind lag H G R α D₁ d Δt → record.N * Δt ≤ T →
        (∀ k, g.off model.device o (record.c 0 k) (record.b 0 k) (start.c k) ≤ d₀) →
        ∀ n ≤ record.N, (∀ m < n, alike.t + m * Δt < σ) →
          record.IsNear o n (traceOf c z (n * Δt)) ε ∧ (∀ j, ‖record.fed n j‖ ≤ G') ∧
            (∀ k i, 0 ≤ record.c n k i) ∧ (∀ k, (∀ i, record.c n k i ≤ G') ∧
              ∀ j ∈ model.device.reservoirs.held, record.b n k j ≤ G') ∧
                ∀ m, m + 1 = n → ‖record.reads m‖ ≤ G'

variable {inRange T c z lag H G α D₁}

/-- So they are until an earlier time. -/
private theorem IsNearUntil.mono {σ σ' : ℝ}
    (near : IsNearUntil inRange T c z lag H G α D₁ σ') (le : σ ≤ σ') :
    IsNearUntil inRange T c z lag H G α D₁ σ := by
  obtain ⟨R, G', near⟩ := near
  refine ⟨R, G', fun ε ε_pos => ?_⟩
  obtain ⟨d₀, d₀_pos, near⟩ := near ε ε_pos
  refine ⟨d₀, d₀_pos, near.mono fun alike near radii late numbers g o behind d Δt record d_le run
    lasts signals n n_le before => near radii late numbers d_le run lasts signals n n_le
      fun m m_lt => (before m m_lt).trans_le le⟩

omit inRange in
/-- **The document states nothing that jumps** for a while before each time and after it. -/
private theorem exists_steady (t : ℝ) :
    (∃ l < t, ∃ C, LipschitzOnWith C model.statement (Ioo l t)) ∧
      ∃ u > t, ∃ C, LipschitzOnWith C model.statement (Ioo t u) := by
  obtain ⟨⟨C, s, s_mem, below⟩, C', s', s'_mem, above⟩ := model.isGradual_statement 0 t
  obtain ⟨l, l_lt, l_sub⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp s_mem
  obtain ⟨u, u_gt, u_sub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp s'_mem
  simp only [zero_add] at below above
  exact ⟨⟨l, l_lt, C, (below ()).1.mono l_sub⟩, u, u_gt, C', (above ()).1.mono u_sub⟩

variable (sound : model.isSound) (covered : model.isCovered)
  (faces : model.environment.device.facesOneWay)
  [IsFiniteMeasure model.device.volume] {weights : Weights start model.device.volume}
  (tents : weights.AreTents) (T_pos : 0 < T)
  (course : IsCourseBy sound inRange isProgram_statement weights start.t T start.c
    (numbersOf start.cell) c z) (H_pos : 0 < H) (α_pos : 0 < α)
include sound covered faces tents T_pos course H_pos α_pos

/-- **Runs are near when they begin.** -/
private theorem isNearUntil_first {σ : ℝ} (lt : σ < start.t) :
    IsNearUntil inRange T c z lag H G α D₁ σ := by
  have bounded := (isFit_device (opensApart_of_isSound sound) faces).isBounded
  obtain ⟨-, u, u_gt, C, steady⟩ := exists_steady (model := model) start.t
  obtain ⟨now, program, ⟨K, now_lipschitz⟩, -, -⟩ := exists_program_between u_gt steady
  obtain ⟨S, S_pos, c', z', stretch, same⟩ := exists_course_between sound inRange program covered
    bounded tents course (r := 0) (L := 0) le_rfl le_rfl (by linarith) fun t t_mem => by
      simp at t_mem
  obtain ⟨c_eq, z_eq⟩ := same 0 ⟨le_rfl, le_rfl⟩
  obtain ⟨R, G', near⟩ := exists_stretch_near sound covered faces inRange (by linarith) tents
    program now_lipschitz.continuous stretch (lag := lag) (G := G) (D₁ := D₁) H_pos α_pos
  refine ⟨R, G, fun ε ε_pos => ?_⟩
  obtain ⟨d₀, d₀_pos, near⟩ := near ε ε_pos
  let e : ℝ := min (d₀ / 2) ((start.t - σ) / 2)
  have ⟨e_d, e_σ⟩ := le_min_iff.mp (le_refl e)
  refine ⟨e, lt_min (half_pos d₀_pos) (by linarith), ?_⟩
  filter_upwards [near] with alike near
  intro radii late numbers g o behind d Δt record d_le run lasts signals n n_le before
  obtain rfl : n = 0 := by
    by_contra ne
    have := before 0 (Nat.pos_of_ne_zero ne)
    rw [Nat.cast_zero, zero_mul, add_zero] at this
    linarith [(abs_le.mp late).1]
  obtain ⟨c_start, z_start, -⟩ := isCourse_later_iff.mp course
  obtain ⟨rest, rest_run, count, rest_eq⟩ :=
    exists_rest run.toIsRunBy (n := 0) (m := 0) (Nat.zero_le _) run.starts
      run.c_start
  have part := near radii (record := rest) (by linarith) rest_run (by rw [count]; simp; linarith)
    (by
      rw [(rest_eq 0).1, z_start]
      exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
        ((add_le_add run.begins numbers).trans (by linarith)))
    (fun k => by
      rw [(rest_eq 0).2.1, (rest_eq 0).2.2.2.2.1, c_start]
      exact (signals k).trans (by linarith))
    (fun _ => isStated_statement _) (fun m' m'_lt => absurd (count ▸ m'_lt) (Nat.not_lt_zero _))
    (fun m' m'_lt => absurd (count ▸ m'_lt) (Nat.not_lt_zero _))
  obtain ⟨cells, amounts, hears, -⟩ := part 0 count.ge
  rw [(rest_eq 0).1] at cells
  rw [(rest_eq 0).2.1, (rest_eq 0).2.2.2.2.1] at amounts
  rw [(rest_eq 0).2.2.1] at hears
  have trace_eq : traceOf c' z' 0 = traceOf c z 0 := by
    rw [add_zero] at c_eq z_eq
    simp only [traceOf, sensedOf, c_eq, z_eq]
  rw [Nat.cast_zero, zero_mul] at cells amounts hears ⊢
  exact ⟨trace_eq ▸ ⟨cells, amounts, hears⟩, run.starts.fed, run.c_start, run.starts.most,
    fun m next => absurd next m.succ_ne_zero⟩

/-- **Runs are near until the next jump**, if they are until the last. The clock of the last may
show a time before the start or the end of the course after it. -/
private theorem IsNearUntil.next {σ σ' : ℝ} (near : IsNearUntil inRange T c z lag H G α D₁ σ)
    (lt : σ < σ') (first : start.t ≤ σ') (last : σ ≤ start.t + T) {C : NNReal}
    (steady : LipschitzOnWith C model.statement (Ioo σ σ')) :
    IsNearUntil inRange T c z lag H G α D₁ σ' := by
  have T_nonneg := T_pos.le
  have bounded := (isFit_device (opensApart_of_isSound sound) faces).isBounded
  obtain ⟨now, program, ⟨K, now_lipschitz⟩, now_eq, now_first⟩ := exists_program_between lt steady
  -- the stretch of the course between the two jumps, and a little beyond
  let θ : ℝ := max σ start.t
  let r : ℝ := θ - start.t
  let L : ℝ := min (σ' - θ) (T - r)
  have r_nonneg : 0 ≤ r := sub_nonneg.mpr (le_max_right _ _)
  have θ_le : θ ≤ σ' := max_le lt.le first
  have r_le : r ≤ T := by
    have : θ ≤ start.t + T := max_le last (by linarith)
    simp only [r]
    linarith
  have L_nonneg : 0 ≤ L := le_min (by linarith) (by linarith)
  have L_le : L ≤ T - r := min_le_right _ _
  have θ_eq : start.t + r = θ := by simp only [r]; ring
  obtain ⟨S, S_pos, c', z', stretch, same⟩ := exists_course_between sound inRange program covered
    bounded tents course r_nonneg L_nonneg (by linarith) fun t t_mem => by
      rw [θ_eq] at t_mem
      exact now_eq t ⟨(le_max_left _ _).trans_lt t_mem.1,
        t_mem.2.trans_le (by linarith [min_le_left (σ' - θ) (T - r)])⟩
  rw [θ_eq] at stretch
  have long_pos : 0 < L + S := by linarith
  obtain ⟨R₁, G₁, near⟩ := near
  -- what the steps have from before the last jump has a bound
  obtain ⟨A, A_le⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (continuousOn_sensedOf sound inRange tents isProgram_statement course T_nonneg)
  obtain ⟨B, B_nonneg, sized⟩ := Alike.exists_isSized sound bounded inRange (A + 1)
  let Y : ℝ := 1 + Fintype.card (Spot start) * (B * (B + 1) / (model.environment.viscosity : ℚ))
  let G₀ : ℝ := max (max (max G G₁) ((1 + |G₁|) * Y)) (1 + B + B * B)
  obtain ⟨R₂, G₂, after⟩ := exists_stretch_near sound covered faces inRange long_pos tents program
    now_lipschitz.continuous stretch (lag := lag) (G := G₀) (D₁ := D₁) H_pos α_pos
  refine ⟨max R₁ R₂, max G₁ G₂, fun ε ε_pos => ?_⟩
  obtain ⟨d₂, d₂_pos, after⟩ := after (ε / 2) (half_pos ε_pos)
  -- both courses change little in a short time
  let η : ℝ := min (ε / 4) (d₂ / 2)
  have η_pos : 0 < η := by positivity
  obtain ⟨ρ, ρ_pos, ρ_le, moves, moves'⟩ := exists_traces_near
    (continuousOn_traceOf sound inRange T_nonneg tents isProgram_statement course)
    (continuousOn_traceOf sound inRange long_pos.le tents program stretch) (fun t t_mem => by
      obtain ⟨c_eq, z_eq⟩ := same t t_mem
      simp only [traceOf, sensedOf, c_eq, z_eq]) r_nonneg L_nonneg (by linarith) S_pos η_pos
  obtain ⟨d₁, d₁_pos, near⟩ := near (min (min ε 1) (d₂ / 2)) (by positivity)
  let e : ℝ := min (min d₁ d₂) (min (ρ / 2) (min (d₂ / (K + 1)) 1))
  refine ⟨e, by positivity, ?_⟩
  filter_upwards [near, after, sized] with alike near after sized
  intro radii late numbers g o behind d Δt record d_le run lasts signals n n_le before
  have ⟨e₁, e₂⟩ := le_min_iff.mp (le_refl e)
  have ⟨e_d₁, e_d₂⟩ := le_min_iff.mp e₁
  have ⟨e_ρ, e_K₁⟩ := le_min_iff.mp e₂
  have ⟨e_K, e_one⟩ := le_min_iff.mp e_K₁
  have Δt_pos := run.Δt_pos
  have Δt_le : Δt ≤ e := run.Δt_le.trans d_le
  have ⟨late₁, late₂⟩ := abs_le.mp late
  have early := near radii (late.trans e_d₁) (numbers.trans e_d₁) (d_le.trans e_d₁)
    (run.mono (le_max_left _ _)) lasts fun k => (signals k).trans e_d₁
  have to_ε : min (min ε 1) (d₂ / 2) ≤ ε := (min_le_left _ _).trans (min_le_left _ _)
  have to_one : min (min ε 1) (d₂ / 2) ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
  by_cases all : ∀ m < n, alike.t + m * Δt < σ
  · obtain ⟨close, fed_le, nonneg, most, reads_le⟩ := early n n_le all
    exact ⟨⟨close.1.trans to_ε, fun k => (close.2.1 k).trans to_ε, close.2.2.trans to_ε⟩,
      fun j => (fed_le j).trans (le_max_left _ _), nonneg, fun k =>
        ⟨fun i => ((most k).1 i).trans (le_max_left _ _), fun j j_mem =>
          ((most k).2 j j_mem).trans (le_max_left _ _)⟩,
      fun m next => (reads_le m next).trans (le_max_left _ _)⟩
  obtain ⟨n₀, n₀_lt, n₀_ge, least, near_θ⟩ := exists_first_step late Δt_pos.le Δt_le all
  have ⟨near_θ₁, near_θ₂⟩ := abs_le.mp near_θ
  have time {m : ℕ} (m_le : m ≤ record.N) : (m : ℝ) * Δt ∈ Icc 0 T :=
    ⟨by positivity, (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr m_le) Δt_pos.le).trans lasts⟩
  have near_r : |(n₀ : ℝ) * Δt - r| ≤ 2 * e := by
    simp only [r]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have ⟨near_r₁, near_r₂⟩ := abs_le.mp near_r
  have h_pos := run.h_pos
  have inside : ∀ t, g.fluid t → g.tile o t ⊆ model.device.Ω := by
    obtain ⟨_, laid, _⟩ := run.laid 0 (Nat.zero_le _)
    exact laid.inside
  -- there the run is near the stretch
  obtain ⟨close, fed_le, nonneg, most, -⟩ := early n₀ (n₀_lt.le.trans n_le) least
  have begins := close.of_near h_pos inside (moves _
    (time (n₀_lt.le.trans n_le)) r ⟨r_nonneg, r_le⟩ (by linarith))
  have begins_le : min (min ε 1) (d₂ / 2) + η ≤ d₂ := by
    linarith [min_le_right (min ε 1) (d₂ / 2), min_le_right (ε / 4) (d₂ / 2)]
  have steps {m : ℕ} (m_le : n₀ + m ≤ n) : ((n₀ + m : ℕ) : ℝ) * Δt = n₀ * Δt + m * Δt := by
    push_cast
    ring
  have clock {m : ℕ} (m_lt : n₀ + m < n) : alike.t + (n₀ + m : ℕ) * Δt < σ' := before _ m_lt
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt n₀_lt
  have fits : ((m + 1 : ℕ) : ℝ) * Δt ≤ L + 2 * e := by
    have one := clock (m := m) (by omega)
    have two := (time n_le).2
    push_cast at one two ⊢
    rw [← sub_le_iff_le_add]
    exact le_min (by linarith) (by linarith)
  have states := statement_near now_lipschitz now_eq now_first (m := m + 1) Δt_pos n₀_ge near_θ e_K
    d₂_pos fun m' m'_lt => clock (by omega)
  have G₁_le : G₁ ≤ G₀ :=
    ((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _)
  have given : record.IsGiven n₀ G₀ := run.toIsRunBy.isGiven (sized radii) B_nonneg
    (d_le.trans e_one) (fun i i_lt i_le => by
      obtain ⟨⟨cells, -, hears⟩, -⟩ := early i i_le fun m m_lt => least m (m_lt.trans i_lt)
      have size := A_le _ (time i_le)
      exact ⟨by
        have := norm_le_norm_add_norm_sub' (record.Z i) (z (i * Δt))
        have := (norm_snd_le _).trans size
        change ‖z (i * Δt)‖ ≤ A at this
        change ‖record.Z i - z (i * Δt)‖ ≤ _ at cells
        linarith, by
        have := norm_le_norm_add_norm_sub' (record.hear i) (sensedOf c z (i * Δt)).1
        have := (norm_fst_le _).trans size
        change ‖record.hear i - (sensedOf c z (i * Δt)).1‖ ≤ _ at hears
        linarith⟩)
    (fun i i_le j => ((early i (i_le.trans (n₀_lt.le.trans n_le))
      fun m m_lt => least m (m_lt.trans_le i_le)).2.1 j).trans (le_abs_self _)) (abs_nonneg _)
    (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)) (le_max_right _ _)
    ((le_max_right _ _).trans (le_max_left _ _)) fun k =>
      ⟨fun i => ((most k).1 i).trans G₁_le, fun j j_mem => ((most k).2 j j_mem).trans G₁_le⟩
  obtain ⟨rest, rest_run, count, rest_eq⟩ :=
    exists_rest (run.mono (le_max_right R₁ R₂)).toIsRunBy (n := n₀) (m := m + 1) n_le given
      nonneg
  have part := after radii (record := rest) (d_le.trans e_d₂) rest_run (by rw [count]; linarith)
    (by rw [(rest_eq 0).1]; exact begins.1.trans begins_le)
    (fun k => by rw [(rest_eq 0).2.1, (rest_eq 0).2.2.2.2.1]; exact (begins.2.1 k).trans begins_le)
    (fun _ => isStated_statement _) (fun m' m'_lt => (states m' (count ▸ m'_lt)).1)
    (fun m' m'_lt => (states (m' + 1) (count ▸ m'_lt)).2 m'.succ_pos)
  obtain ⟨cells, amounts, hears, -, nonneg', most'⟩ := part (m + 1) count.ge
  obtain ⟨reads_le, fed_next⟩ := (part m (by omega)).2.2.2.1 (by omega)
  rw [(rest_eq (m + 1)).1] at cells
  rw [(rest_eq (m + 1)).2.1, (rest_eq (m + 1)).2.2.2.2.1] at amounts
  rw [(rest_eq (m + 1)).2.1] at nonneg'
  rw [(rest_eq (m + 1)).2.1, (rest_eq (m + 1)).2.2.2.2.1] at most'
  rw [(rest_eq (m + 1)).2.2.1] at hears
  rw [(rest_eq (m + 1)).2.2.2.1] at fed_next
  rw [(rest_eq m).2.2.2.2.2] at reads_le
  have there : record.IsNear o (n₀ + m + 1) (traceOf c' z' ((m + 1 : ℕ) * Δt)) (ε / 2) :=
    ⟨cells, amounts, hears⟩
  -- the stretch is near the course, since the clocks agree
  have two := there.of_near h_pos inside (moves' _ (by positivity) (by linarith) _
    (time n_le) (by
      have split := steps (m := m + 1) le_rfl
      rw [show n₀ + m + 1 = n₀ + (m + 1) by omega, split]
      exact abs_le.mpr ⟨by linarith, by linarith⟩))
  have total : ε / 2 + η ≤ ε := by linarith [min_le_left (ε / 4) (d₂ / 2)]
  refine ⟨⟨two.1.trans total, fun k => (two.2.1 k).trans total, two.2.2.trans total⟩,
    fun j => (fed_next j).trans (le_max_right _ _), nonneg', fun k =>
      ⟨fun i => ((most' k).1 i).trans (le_max_right _ _), fun j j_mem =>
        ((most' k).2 j j_mem).trans (le_max_right _ _)⟩, fun m' next => ?_⟩
  obtain rfl : m' = n₀ + m := by omega
  exact reads_le.trans (le_max_right _ _)

/-- **Runs are near the course as long as it lasts.** The times until which they are so far have no
last one, since the document states nothing that jumps just before each time and just after it. -/
private theorem exists_isNearUntil :
    ∃ σ > start.t + T, IsNearUntil inRange T c z lag H G α D₁ σ := by
  by_contra! none
  let s : Set ℝ := {σ | IsNearUntil inRange T c z lag H G α D₁ σ}
  have above : BddAbove s := ⟨start.t + T, fun σ near => not_lt.mp fun lt => none σ lt near⟩
  have early {σ : ℝ} (lt : σ < start.t) : σ ∈ s :=
    isNearUntil_first sound covered faces tents T_pos course H_pos α_pos lt
  have some : s.Nonempty := ⟨start.t - 1, early (by linarith)⟩
  have first : start.t ≤ sSup s := le_of_forall_lt fun σ lt => by
    obtain ⟨σ', gt, lt'⟩ := exists_between lt
    exact gt.trans_le (le_csSup above (early lt'))
  have last : sSup s ≤ start.t + T := csSup_le some fun σ near =>
    not_lt.mp fun lt => none σ lt near
  obtain ⟨⟨l, l_lt, C, below⟩, u, u_gt, C', beyond⟩ := exists_steady (model := model) (sSup s)
  obtain ⟨σ, near, σ_gt⟩ := exists_lt_of_lt_csSup some l_lt
  have here : IsNearUntil inRange T c z lag H G α D₁ (sSup s) := by
    rcases (le_csSup above near).eq_or_lt with eq | lt
    · exact eq ▸ near
    · exact IsNearUntil.next sound covered faces tents T_pos course H_pos α_pos near lt first
        (lt.le.trans last) (below.mono (Ioo_subset_Ioo_left σ_gt.le))
  exact (le_csSup above (IsNearUntil.next sound covered faces tents T_pos course H_pos α_pos here
    u_gt (first.trans (le_of_lt u_gt)) last beyond)).not_gt u_gt

end Jumps

/-- **The runs of a document approach its solution**, up to the corners of its device, through every
jump of what its ports and media state, and between two events. A run has a start and a clock of its
own. It may begin from cells that are a little off, in their numbers and in what stays the same
until the next event, as long as their radii are right, and its concentrations and its clock may be
a little off as well. If its grid is fine, its steps are short, and its solves are exact enough, the
numbers of its cells are within `ε` of those of the solution at every step, and so are what they
hear and each signal by amount. What it leaves has a bound that is the same for every grid. What
they make of a reading greater than `R` does not matter, since none is, and what they read has a
bound of that kind too. -/
theorem exists_run_near_signals (sound : model.isSound)
    (covered : model.isCovered) (faces : model.environment.device.facesOneWay)
    (inRange : InRange limits reach start) (T_pos : 0 < T) {motion : MotionFrom start}
    (solves : model.coupled.IsSolution T start motion)
    {lag : ℕ} {H G α D₁ : ℝ} (H_pos : 0 < H) (α_pos : 0 < α) :
    ∃ R G', ∀ ε > 0, ∃ d₀ > 0, ∀ᶠ alike in 𝓝 (Alike.self inRange),
      alike.HasRadii → |alike.t - start.t| ≤ d₀ →
        ‖(numbersOf alike.cell : Number start → ℝ) - numbersOf start.cell‖ ≤ d₀ →
        ∀ {g : FluidGrid ℝ} {o : ℝ³} {behind : g.FluidSite → Direction → Behind g.FluidSite ℕ}
          {d Δt : ℝ} {record : Record alike.state g}, d ≤ d₀ →
          IsRun record o behind lag H G R α D₁ d Δt → record.N * Δt ≤ T →
          (∀ k, g.off model.device o (record.c 0 k) (record.b 0 k) (start.c k) ≤ d₀) →
          (∀ n ≤ record.N, ‖record.Z n - numbersOf (motion.cell (n * Δt))‖ ≤ ε ∧
            (∀ k, g.off model.device o (record.c n k) (record.b n k)
              (motion.c (n * Δt) k).fst ≤ ε) ∧
            ‖record.hear n - heardOf motion (n * Δt)‖ ≤ ε) ∧ record.Leaves o d G' ∧
              ∀ n < record.N, ‖record.reads n‖ ≤ G' := by
  have bounded := (isFit_device (opensApart_of_isSound sound) faces).isBounded
  have finite := model.device.isFiniteMeasure_volume bounded
  obtain ⟨weights, tents⟩ := exists_weights bounded start
  have course := isCourse_isSolution inRange sound tents covered bounded T_pos.le solves
  obtain ⟨σ, σ_gt, R, G₁, near⟩ := exists_isNearUntil sound covered faces tents T_pos course
    (lag := lag) (G := G) (D₁ := D₁) H_pos α_pos
  -- the cells keep to a size, so what they leave does
  obtain ⟨A, A_le⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (continuousOn_sensedOf sound inRange tents isProgram_statement course T_pos.le)
  obtain ⟨B, B_nonneg, sized⟩ := Alike.exists_isSized sound bounded inRange (A + 1)
  let Y : ℝ := 1 + Fintype.card (Spot start) * (B * (B + 1) / (model.environment.viscosity : ℚ))
  let G' : ℝ := max (max (max G G₁) ((1 + |G₁|) * Y)) (1 + B + B * B)
  have G₁_le : G₁ ≤ G' := ((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _)
  refine ⟨R, G', fun ε ε_pos => ?_⟩
  obtain ⟨d₀, d₀_pos, near⟩ := near (min ε 1) (lt_min ε_pos one_pos)
  let e : ℝ := min (min d₀ 1) ((σ - (start.t + T)) / 2)
  have ⟨e_d₁, e_σ⟩ := le_min_iff.mp (le_refl e)
  have ⟨e_d, e_one⟩ := le_min_iff.mp e_d₁
  refine ⟨e, lt_min (lt_min d₀_pos one_pos) (by linarith), ?_⟩
  filter_upwards [near, sized] with alike near sized
  intro radii late numbers g o behind d Δt record d_le run lasts signals
  have time {m : ℕ} (m_le : m ≤ record.N) : (m : ℝ) * Δt ∈ Icc 0 T :=
    ⟨mul_nonneg m.cast_nonneg run.Δt_pos.le, (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr m_le)
      run.Δt_pos.le).trans lasts⟩
  have all (n : ℕ) (n_le : n ≤ record.N) := near radii (late.trans e_d) (numbers.trans e_d)
    (d_le.trans e_d) run lasts (fun k => (signals k).trans e_d) n n_le fun m m_lt => by
      linarith [(time (m_lt.le.trans n_le)).2, (abs_le.mp late).2]
  refine ⟨fun n n_le => ?_, run.toIsRunBy.leaves (sized radii) B_nonneg (d_le.trans e_one)
    (fun n n_le => ?_) (fun n n_le j => ((all n n_le).2.1 j).trans (le_abs_self _)) (abs_nonneg _)
      (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)) (le_max_right _ _)
        ((le_max_right _ _).trans (le_max_left _ _)) fun k =>
          ⟨fun i => (((all _ le_rfl).2.2.2.1 k).1 i).trans G₁_le,
            fun j j_mem => (((all _ le_rfl).2.2.2.1 k).2 j j_mem).trans G₁_le⟩,
    fun n n_lt => ((all (n + 1) n_lt).2.2.2.2 n rfl).trans G₁_le⟩
  · obtain ⟨⟨cells, amounts, hears⟩, -⟩ := all n n_le
    have to_ε := min_le_left ε 1
    exact ⟨cells.trans to_ε, fun k => (amounts k).trans to_ε,
      heardOf_eq inRange solves (time n_le) ▸ hears.trans to_ε⟩
  · obtain ⟨⟨cells, -, hears⟩, -⟩ := all n n_le
    have size := A_le _ (time n_le)
    have to_one := min_le_right ε 1
    exact ⟨(norm_le_norm_add_norm_sub' _ _).trans
        (add_le_add ((norm_snd_le _).trans size) (cells.trans to_one)),
      (norm_le_norm_add_norm_sub' _ _).trans
        (add_le_add ((norm_fst_le _).trans size) (hears.trans to_one))⟩

end MicroSimulator.Model
