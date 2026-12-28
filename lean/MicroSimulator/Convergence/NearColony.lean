module

public import MicroSimulator.Convergence.Advancing /- exists_isAdvanced_near -/
public import MicroSimulator.Convergence.Hearing /- Hearing.IsRun -/
public import MicroSimulator.Convergence.Record /- Record, IsRun -/
public import MicroSimulator.Convergence.SameRadii /- HasRadii -/
public import MicroSimulator.Transport.Scheme.Greatest /- limited_le, tank_le -/
public import MicroSimulator.WellPosedness.Continuity.NearStart /- eventually_norm_sub_le -/

/-!
# A run that begins from a near colony

The laws by which a run steps are those of the colony that it began from. Where this colony is near
that of a solution, though not the same, the run makes nearly the same of what it reads and hears.
The velocities that its cells give, the rates of their numbers, and what they release, take up, and
break down are near for all numbers and all readings that have a bound, `Model.Alike.AnswersNear`
and `Model.Alike.SoundsNear`. So by the laws of the solution it is a run as well, with errors that
are a little larger, `Model.IsRunBy.stirs` and `Model.IsRunBy.sounds`. What the ports
and the media state at the steps of the run enters through the ports alone.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open MicroSimulator.Lattice (Direction)

namespace MicroSimulator.Model

open Document MovingColony

variable {model : Model} {start : model.State} {limits : model.Limits} {reach T : ℝ}
  {g : FluidGrid ℝ} {o : ℝ³}
  {behind : g.FluidSite → Direction → Behind g.FluidSite ℕ} {lag : ℕ} {H G R α D₁ d Δt : ℝ}
  {alike : Alike limits reach start} {record : Record alike.state g} {here : ℕ → model.Statement}
  {cells : Stirring (Spot start) (Number start → ℝ)
    (start.alive → Fin model.names.signals → ℝ) model.device kernelAt T}

/-- **What the cells of a colony make of a reading is nearly what those of another make of it**, for
numbers and signals of a size of at most `M` and readings of one of at most `R`. A step advances
them at nearly the same rates, if it is no longer than `e` and errs by no more. -/
structure Alike.AnswersNear (alike : Alike limits reach start) (M R δ e : ℝ) : Prop where
  /-- they give the fluid nearly the same velocities -/
  gives : ∀ c (h : start.alive → Fin model.names.signals → ℝ) (z : Number start → ℝ) φ,
    ‖h‖ ≤ M → ‖z‖ ≤ M → ‖φ‖ ≤ R →
      ‖giveAt (start := alike.state) c z φ h - giveAt (start := start) c z φ h‖ ≤ δ
  /-- their numbers go on at nearly the rates of the others -/
  moves : ∀ (h : start.alive → Fin model.names.signals → ℝ) (z z' : Number start → ℝ) φ (d Δt : ℝ),
    ‖h‖ ≤ M → ‖z‖ ≤ M → ‖φ‖ ≤ R → 0 < Δt → Δt ≤ e → d ≤ e →
      IsAdvanced (start := alike.state) (h, z) φ d Δt z' →
        ‖z' - z - Δt • rateBy (start := start) (h, z) φ‖ ≤ Δt * δ

/-- **Near colonies do so.** -/
theorem Alike.exists_answersNear (sound : model.isSound)
    (inRange : InRange limits reach start) (M R : ℝ) {δ : ℝ} (δ_pos : 0 < δ) :
    ∃ e > 0, ∀ᶠ alike in 𝓝 (Alike.self inRange), alike.AnswersNear M R δ e := by
  have gives := eventually_all.mpr fun c : Spot start => eventually_norm_sub_le
    (locallyLipschitz_giveAt_alike sound c).continuous (Alike.self inRange) (max M R) δ_pos
  obtain ⟨e, e_pos, advances⟩ := exists_isAdvanced_near sound inRange (max M R) δ_pos
  refine ⟨e, e_pos, ?_⟩
  filter_upwards [gives, advances] with alike gives advances
  exact ⟨fun c h z φ h_le z_le φ_le => gives c ((h, z), φ) (max_le_max (max_le h_le z_le) φ_le),
    fun h z z' φ d Δt h_le z_le φ_le => advances (h, z) φ z' d Δt
      ((max_le h_le z_le).trans (le_max_left _ _)) (φ_le.trans (le_max_right _ _))⟩

/-- **The cells of a run are those that a `Stirring` asks for**, where the run begins from a near
colony of the same radii, and its clock is nearly right. -/
theorem IsRunBy.stirs (run : IsRunBy record here o behind lag H G R α D₁ d Δt)
    (same : alike.HasRadii)
    (bounded : Bornology.IsBounded model.device.Ω) (grip_eq : cells.grip = model.grip)
    (stating_eq : cells.stating = model.stating) (rod_eq : cells.rod = rodAt)
    (ζ_eq : cells.ζ = dragAt) (give_eq : cells.give = giveAt)
    (f_eq : cells.f = fun _ y φ h => rateBy (h, y) φ)
    (μ_eq : cells.μ = (model.environment.viscosity : ℚ))
    {M R₀ δ d' e : ℝ} (δ_nonneg : 0 ≤ δ) (d_le : d + δ ≤ d') (d_le_e : d ≤ e)
    (ends : record.N * Δt ≤ T)
    (begins : ‖record.Z 0 - cells.z 0‖ ≤ d')
    (near : alike.AnswersNear M R₀ δ e)
    (within : ∀ t ∈ Icc 0 T, ∀ y, ‖y - cells.z t‖ ≤ cells.r → ‖y‖ ≤ M)
    (within' : ∀ t ∈ Icc 0 T, ∀ h, ‖h - cells.heard t‖ ≤ cells.r → ‖h‖ ≤ M) (M_le : M ≤ R)
    (R₀_le : R₀ ≤ R)
    (ports : ∀ n ≤ record.N, ∃ w ∈ cells.grip.motions model.device, ‖w - cells.u (n * Δt)‖ ≤ d' ∧
      (n < record.N →
        (∀ i ∈ model.stating, model.device.entering i w.fst = broughtAt (here n).1 i) ∧
          ∀ i, |(((model.environment.viscosity : ℚ) : ℝ)⁻¹ • heldAt (here n).1) i -
            cells.P (n * Δt) i| ≤ δ)) :
    cells.IsRun model.environment.device.portAxes g o record.held record.p lag H G R₀ d' Δt record.N
      record.fed record.U record.Q record.Z record.hear := by
  have d_le' : d ≤ d' := by linarith
  have δ_le : δ ≤ d' := by linarith [run.Δt_pos, run.Δt_le]
  have time {n : ℕ} (n_le : n ≤ record.N) : (n : ℝ) * Δt ∈ Icc 0 T :=
    ⟨mul_nonneg n.cast_nonneg run.Δt_pos.le, (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr n_le)
      run.Δt_pos.le).trans ends⟩
  have fits {n : ℕ} (n_lt : n < record.N) (close : ‖record.Z n - cells.z (n * Δt)‖ ≤ cells.r)
      (hears : ‖record.hear n - cells.heard (n * Δt)‖ ≤ cells.r) : record.Fits R n :=
    ⟨(within _ (time n_lt.le) _ close).trans M_le, (within' _ (time n_lt.le) _ hears).trans M_le⟩
  have given (n : ℕ) (n_lt : n < record.N) (close : ‖record.Z n - cells.z (n * Δt)‖ ≤ cells.r)
      (hears : ‖record.hear n - cells.heard (n * Δt)‖ ≤ cells.r)
      (reads_le : ‖record.reads n‖ ≤ R₀) (c : Spot start) :
      ‖record.fed (n + 1) c -
        giveAt (start := start) c (record.Z n) (record.reads n) (record.hear n)‖ ≤ d' := by
    have own := run.gives n n_lt (fits n_lt close hears) (reads_le.trans R₀_le) c
    have other := near.gives c (record.hear n) (record.Z n) (record.reads n)
      (within' _ (time n_lt.le) _ hears) (within _ (time n_lt.le) _ close) reads_le
    exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add own other).trans d_le)
  have moved (n : ℕ) (n_lt : n < record.N) (close : ‖record.Z n - cells.z (n * Δt)‖ ≤ cells.r)
      (hears : ‖record.hear n - cells.heard (n * Δt)‖ ≤ cells.r)
      (reads_le : ‖record.reads n‖ ≤ R₀) : ‖record.Z (n + 1) - record.Z n -
        Δt • rateBy (start := start) (record.hear n, record.Z n) (record.reads n)‖ ≤ Δt * d' ∨
          n = 0 ∧ ‖record.Z (n + 1) - record.Z n‖ ≤ d' :=
    (run.moves n n_lt (fits n_lt close hears) (reads_le.trans R₀_le)).imp (fun own =>
      (near.moves (record.hear n) (record.Z n) (record.Z (n + 1)) (record.reads n) d Δt
      (within' _ (time n_lt.le) _ hears) (within _ (time n_lt.le) _ close) reads_le run.Δt_pos
        (run.Δt_le.trans d_le_e) d_le_e own).trans
          (mul_le_mul_of_nonneg_left δ_le run.Δt_pos.le)) fun ⟨first, little⟩ =>
            ⟨first, little.trans d_le'⟩
  exact {
    Δt_pos := run.Δt_pos
    Δt_le := run.Δt_le.trans d_le'
    ends := ends
    h_pos := run.h_pos
    h_le := run.h_le.trans d_le'
    laid := fun n n_le => by
      obtain ⟨P', laid, driven⟩ := run.laid n n_le
      obtain ⟨w, w_mem, w_near, states⟩ := ports n n_le
      refine ⟨P', laid, w, w_mem, w_near, fun n_lt => ⟨fun i i_notMem => ?_, fun i i_mem => ?_⟩⟩
      · rw [stating_eq] at i_notMem
        exact (abs_sub_le _ _ _).trans
          ((add_le_add ((driven n_lt).holds i i_notMem) ((states n_lt).2 i)).trans d_le)
      · rw [stating_eq] at i_mem
        rw [(states n_lt).1 i i_mem]
        exact ((driven n_lt).brings i i_mem).trans d_le'
    sheltered := grip_eq ▸ run.sheltered
    begins := begins
    weighs := fun n n_le _ c => by
      rw [rod_eq, ← same.kernelAt_eq _ bounded c]
      exact (run.weighs n n_le c).mono run.h_pos d_le'
    p_nonneg := run.p_nonneg
    p_sum_le := run.p_sum_le
    starts := run.starts.fed
    gives := by
      rw [give_eq]
      exact given
    idle := run.idle
    balance := fun n n_lt => by
      have drags (r : ℕ) : (fun c => cells.ζ c (record.Z r)) =
          fun c => dragAt (start := alike.state) c (record.Z r) := by
        rw [ζ_eq]
        exact funext fun c => (same.dragAt_eq _ c).symm
      refine ⟨record.drag n, record.push n, grip_eq ▸ (run.balance n n_lt).mono d_le', ?_⟩
      have late := run.tookLate n n_lt
      rcases lt_or_ge (record.took n) 0 with before | since
      · exact .inr ⟨by omega, run.starts.kept n n_lt (by exact_mod_cast before)⟩
      obtain ⟨r, took⟩ := Int.eq_ofNat_of_zero_le since
      obtain ⟨drag_eq, push_eq⟩ := run.resists n n_lt r took
      refine .inl ⟨r, by omega, by omega, ?_, ?_⟩
      · rw [drag_eq, drags, μ_eq]
        rfl
      · rw [push_eq, drags, μ_eq]
        rfl
    leaks := fun n n_le => (run.leaks n n_le).trans d_le'
    moves := by
      rw [f_eq]
      exact moved }

/-- **The cells of a colony make of the signals nearly what those of another make of them**, for
numbers and signals of a size of at most `M`. -/
structure Alike.SoundsNear (alike : Alike limits reach start) (M δ : ℝ) : Prop where
  /-- they release nearly as much at each place -/
  releases : ∀ k (h : start.alive → Fin model.names.signals → ℝ) (z : Number start → ℝ), ‖h‖ ≤ M →
    ‖z‖ ≤ M → ∀ x ∈ model.device.Ω,
      |releasesAt (start := alike.state) k z h x - releasesAt (start := start) k z h x| ≤ δ
  /-- they break down nearly as much -/
  loses : ∀ k (h : start.alive → Fin model.names.signals → ℝ) (z : Number start → ℝ), ‖h‖ ≤ M →
    ‖z‖ ≤ M → ∀ x ∈ model.device.Ω,
      |losesAt (start := alike.state) k z h x - losesAt (start := start) k z h x| ≤ δ
  /-- each takes up nearly as much -/
  takes : ∀ k (h : start.alive → Fin model.names.signals → ℝ) (z : Number start → ℝ), ‖h‖ ≤ M →
    ‖z‖ ≤ M → ∀ i : start.alive,
      |takesAt (start := alike.state) k z h i - takesAt (start := start) k z h i| ≤ δ

/-- Sums of products with bounded weights are near where the other factors are. -/
private theorem abs_sum_sub_le {ι : Type*} [Fintype ι] {a b w : ι → ℝ} {δ W : ℝ}
    (δ_nonneg : 0 ≤ δ) (near : ∀ i, |a i - b i| ≤ δ) (w_le : ∀ i, |w i| ≤ W) :
    |∑ i, a i * w i - ∑ i, b i * w i| ≤ Fintype.card ι * (δ * W) := by
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ (δ * W)
    fun i _ => ?_).trans_eq (by rw [nsmul_eq_mul, Finset.card_univ]))
  rw [← sub_mul, abs_mul]
  exact mul_le_mul (near i) (w_le i) (abs_nonneg _) δ_nonneg

/-- One entry of a difference is no greater than its norm. -/
private theorem abs_entry_sub_le {ι κ : Type*} [Fintype ι] [Fintype κ] {a b : ι → κ → ℝ} {η : ℝ}
    (le : ‖a - b‖ ≤ η) (i : ι) (k : κ) : |a i k - b i k| ≤ η :=
  ((norm_le_pi_norm ((a - b) i) k).trans (norm_le_pi_norm (a - b) i)).trans le

/-- **Near colonies of the same radii do so.** -/
theorem Alike.eventually_soundsNear (sound : model.isSound)
    (bounded : Bornology.IsBounded model.device.Ω) (inRange : InRange limits reach start) (M : ℝ)
    {δ : ℝ} (δ_pos : 0 < δ) :
    ∀ᶠ alike in 𝓝 (Alike.self inRange), alike.HasRadii → alike.SoundsNear M δ := by
  obtain ⟨W, W_nonneg, nears⟩ := FollowsOn.exists_forall fun i : start.alive =>
    (nearAt_follows (R := M) bounded i).2
  obtain ⟨V, V_nonneg, arounds⟩ := FollowsOn.exists_forall fun i : start.alive =>
    (aroundAt_follows (R := M) bounded i).2
  let n : ℝ := Fintype.card start.alive
  have n_nonneg : 0 ≤ n := Nat.cast_nonneg _
  let η : ℝ := δ / (n * (W + V) + 1)
  have η_pos : 0 < η := by positivity
  have whole : η * (n * (W + V) + 1) = δ := div_mul_cancel₀ _ (by positivity)
  have η_le : η ≤ δ := by
    have : 0 ≤ η * (n * (W + V)) := by positivity
    linarith
  have W_le : n * (η * W) ≤ δ := by
    have : 0 ≤ η * (n * V) := by positivity
    linarith
  have V_le : n * (η * V) ≤ δ := by
    have : 0 ≤ η * (n * W) := by positivity
    linarith
  filter_upwards [eventually_norm_sub_le (locallyLipschitz_givesOf sound).continuous
    (Alike.self inRange) M η_pos, eventually_norm_sub_le
      (locallyLipschitz_breaksOf sound).continuous (Alike.self inRange) M η_pos]
    with alike gives breaks same
  have give (h : start.alive → Fin model.names.signals → ℝ) (z : Number start → ℝ) (h_le : ‖h‖ ≤ M)
      (z_le : ‖z‖ ≤ M) (i : start.alive) (k : Fin model.names.signals) :
      |givesOf (start := alike.state) (h, z) i k - givesOf (start := start) (h, z) i k| ≤ η :=
    abs_entry_sub_le (gives (h, z) (max_le h_le z_le)) i k
  have lose (h : start.alive → Fin model.names.signals → ℝ) (z : Number start → ℝ) (h_le : ‖h‖ ≤ M)
      (z_le : ‖z‖ ≤ M) (i : start.alive) (k : Fin model.names.signals) :
      |breaksOf (start := alike.state) (h, z) i k - breaksOf (start := start) (h, z) i k| ≤ η :=
    abs_entry_sub_le (breaks (h, z) (max_le h_le z_le)) i k
  refine ⟨fun k h z h_le z_le x x_mem => ?_, fun k h z h_le z_le x x_mem => ?_,
    fun k h z h_le z_le i => ?_⟩
  · have weights (i : start.alive) : nearAt (start := alike.state) i z x = nearAt i z x :=
      congrFun (same.nearAt_eq z i) x
    have left : releasesAt (start := alike.state) k z h x = ∑ i : start.alive,
        max (givesOf (start := alike.state) (h, z) i k) 0 * nearAt (start := start) i z x :=
      Finset.sum_congr rfl fun i _ => congrArg (_ * ·) (weights i)
    rw [left]
    exact (abs_sum_sub_le η_pos.le (fun i => (abs_max_sub_max_le_abs _ _ _).trans
      (give h z h_le z_le i k)) fun i => (nears i x (subset_closure x_mem) z z z_le z_le).1).trans
        W_le
  · exact (abs_sum_sub_le η_pos.le (fun i => lose h z h_le z_le i k)
      fun i => (arounds i x (subset_closure x_mem) z z z_le z_le).1).trans V_le
  · refine (abs_max_sub_max_le_abs _ _ _).trans (le_trans (le_of_eq ?_)
      ((give h z h_le z_le i k).trans η_le))
    rw [neg_sub_neg, abs_sub_comm]

/-- **What the cells of a colony give, and how much space they fill, is of a size of at most `B`**,
for numbers and signals of a size of at most `M`. -/
structure Alike.IsSized (alike : Alike limits reach start) (M B : ℝ) : Prop where
  /-- so is all that they release -/
  gives : ∀ k (h : start.alive → Fin model.names.signals → ℝ) (z : Number start → ℝ), ‖h‖ ≤ M →
    ‖z‖ ≤ M → ∑ i, |max (givesOf (start := alike.state) (h, z) i k) 0| ≤ B
  /-- how fast they break down -/
  breaks : ∀ k (h : start.alive → Fin model.names.signals → ℝ) (z : Number start → ℝ), ‖h‖ ≤ M →
    ‖z‖ ≤ M → ∑ i, |breaksOf (start := alike.state) (h, z) i k| ≤ B
  /-- and by how much they slow what diffuses -/
  fills : ∀ (k : Fin model.names.signals) (z : Number start → ℝ), ‖z‖ ≤ M →
    model.coupled.D k * (6 * ∑ i, |(cellOf (start := alike.state) z i).pressed.capsuleVolume|) ≤ B
  /-- each takes up at most so much of what it hears -/
  takes : ∀ k (h : start.alive → Fin model.names.signals → ℝ) (z : Number start → ℝ), ‖h‖ ≤ M →
    ‖z‖ ≤ M → ∀ i, 0 ≤ h i k → takesAt (start := alike.state) k z h i ≤ B * h i k
  /-- and hears by weights that are no greater -/
  nears : ∀ (i : start.alive) (z : Number start → ℝ), ‖z‖ ≤ M → ∀ x ∈ closure model.device.Ω,
    |nearAt (start := alike.state) i z x| ≤ B
  /-- nor are those by which it acts on the space around it -/
  arounds : ∀ (i : start.alive) (z : Number start → ℝ), ‖z‖ ≤ M → ∀ x ∈ closure model.device.Ω,
    |aroundAt (start := alike.state) i z x| ≤ B
  /-- they drag on the fluid by no more -/
  drags : ∀ (c : Spot start) (z : Number start → ℝ), ‖z‖ ≤ M →
    dragAt (start := alike.state) c z ∈ Icc 0 B
  /-- and by weights that are no greater -/
  weights : ∀ (c : Spot start) (z : Number start → ℝ) x,
    |(kernelAt (start := alike.state) c).w (rodAt (start := alike.state) c z) x| ≤ B

/-- **The colonies near a given one have such a bound in common.** -/
theorem Alike.exists_isSized (sound : model.isSound)
    (bounded : Bornology.IsBounded model.device.Ω) (inRange : InRange limits reach start)
    (M : ℝ) :
    ∃ B ≥ 0, ∀ᶠ alike in 𝓝 (Alike.self inRange), alike.HasRadii → alike.IsSized M B := by
  obtain ⟨A₁, A₁_nonneg, gives_le⟩ : ∃ A, 0 ≤ A ∧ ∀ s : Sensed start, ‖s‖ ≤ M → ‖givesOf s‖ ≤ A :=
    (IsLipschitzWithin.of_locallyLipschitz
      ((locallyLipschitz_givesOf sound).at_self inRange)).exists_le
  obtain ⟨A₂, A₂_nonneg, breaks_le⟩ : ∃ A, 0 ≤ A ∧ ∀ s : Sensed start, ‖s‖ ≤ M → ‖breaksOf s‖ ≤ A :=
    (IsLipschitzWithin.of_locallyLipschitz
      ((locallyLipschitz_breaksOf sound).at_self inRange)).exists_le
  obtain ⟨W, W_nonneg, nears⟩ := FollowsOn.exists_forall fun i : start.alive =>
    (nearAt_follows (R := M) bounded i).2
  obtain ⟨U, U_nonneg, arounds⟩ := FollowsOn.exists_forall fun i : start.alive =>
    (aroundAt_follows (R := M) bounded i).2
  obtain ⟨least, least_pos, drags_ge⟩ := exists_le_dragAt inRange M
  choose Y' Y'_nonneg drags_le using fun c : Spot start => (IsLipschitzWithin.of_locallyLipschitz
    (R := M) (locallyLipschitz_dragAt inRange c)).exists_le
  let Y : ℝ := ∑ c, Y' c
  have Y_nonneg : 0 ≤ Y := Finset.sum_nonneg fun c _ => Y'_nonneg c
  obtain ⟨W', W'_nonneg, weights⟩ := exists_weightAt_le (start := start) bounded
  obtain ⟨L, takes_le⟩ := Alike.exists_takes_le inRange sound
    (fun alike => Weights.none alike.state model.device.volume) M
  let V (i : start.alive) : ℝ := Real.pi * (start.cell i).rest.r ^ 2 * |M| +
    4 / 3 * Real.pi * (start.cell i).rest.r ^ 3
  have V_nonneg (i : start.alive) : 0 ≤ V i := by
    have := (start.cell i).rest.r_pos
    positivity
  let n : ℝ := Fintype.card start.alive
  let E : ℝ := ∑ k, model.coupled.D k * (6 * ∑ i, V i)
  have E_part (k) : 0 ≤ model.coupled.D k * (6 * ∑ i, V i) :=
    mul_nonneg (model.coupled.D_pos k).le
      (mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ => V_nonneg i))
  have E_nonneg : 0 ≤ E := Finset.sum_nonneg fun k _ => E_part k
  have n_nonneg : 0 ≤ n := Nat.cast_nonneg _
  have first : 0 ≤ n * (A₁ + 1) := by positivity
  have second : 0 ≤ n * (A₂ + 1) := by positivity
  have L_abs := abs_nonneg L
  refine ⟨n * (A₁ + 1) + n * (A₂ + 1) + E + (W + U + |L|) + (Y + W'), by positivity, ?_⟩
  filter_upwards [eventually_norm_sub_le (locallyLipschitz_givesOf sound).continuous
    (Alike.self inRange) M one_pos, eventually_norm_sub_le
      (locallyLipschitz_breaksOf sound).continuous (Alike.self inRange) M one_pos, takes_le]
    with alike gives breaks takes_le same
  have entry {a b : start.alive → Fin model.names.signals → ℝ} {A : ℝ} (near : ‖a - b‖ ≤ 1)
      (le : ‖b‖ ≤ A) (i) (k) : |a i k| ≤ A + 1 :=
    ((norm_le_pi_norm (a i) k).trans (norm_le_pi_norm a i)).trans
      ((norm_le_norm_add_norm_sub' a b).trans (add_le_add le near))
  have total {f : start.alive → ℝ} {A : ℝ} (le : ∀ i, |f i| ≤ A) : ∑ i, |f i| ≤ n * A :=
    (Finset.sum_le_card_nsmul _ _ A fun i _ => le i).trans_eq
      (by rw [nsmul_eq_mul, Finset.card_univ])
  refine ⟨fun k h z h_le z_le => ?_, fun k h z h_le z_le => ?_, fun k z z_le => ?_,
    fun k h z h_le z_le i hears => ?_, fun i z z_le x x_mem => ?_,
    fun i z z_le x x_mem => ?_, fun c z z_le => ?_, fun c z x => ?_⟩
  · refine (total fun i => ?_).trans (by linarith : n * (A₁ + 1) ≤ _)
    have size : |givesOf (start := alike.state) (h, z) i k| ≤ A₁ + 1 :=
      entry (gives (h, z) (max_le h_le z_le)) (gives_le (h, z) (max_le h_le z_le)) i k
    rw [abs_of_nonneg (le_max_right _ _)]
    exact max_le ((le_abs_self _).trans size) (by positivity)
  · exact (total fun i => entry (breaks (h, z) (max_le h_le z_le))
      (breaks_le (h, z) (max_le h_le z_le)) i k).trans (by linarith : n * (A₂ + 1) ≤ _)
  · have volume_le (i : start.alive) :
        |(cellOf (start := alike.state) z i).pressed.capsuleVolume| ≤ V i := by
      have r_eq : (cellOf (start := alike.state) z i).pressed.r = (start.cell i).rest.r := same i
      have l_eq : (cellOf (start := alike.state) z i).pressed.l = lengthOf z i :=
        pressed_cellOf_l (start := alike.state) z i
      have r_pos := (start.cell i).rest.r_pos
      have length_le : lengthOf z i ≤ |M| :=
        max_le ((le_abs_self _).trans ((norm_le_pi_norm z (i, .length)).trans
          (z_le.trans (le_abs_self M)))) (abs_nonneg M)
      rw [abs_of_pos (Rod.capsuleVolume_pos _)]
      unfold Rod.capsuleVolume
      rw [r_eq, l_eq]
      have := mul_le_mul_of_nonneg_left length_le
        (by positivity : 0 ≤ Real.pi * (start.cell i).rest.r ^ 2)
      simp only [V]
      linarith
    have one : model.coupled.D k * (6 * ∑ i, V i) ≤ E :=
      Finset.single_le_sum (fun k _ => E_part k) (Finset.mem_univ k)
    have two := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => volume_le i) (by norm_num : (0 : ℝ) ≤ 6))
        (model.coupled.D_pos k).le
    linarith
  · exact (takes_le (h, z) (max_le h_le z_le) i k hears).trans (mul_le_mul_of_nonneg_right
      (by linarith [le_abs_self L]) hears)
  · rw [same.nearAt_eq]
    exact ((nears i x x_mem z z z_le z_le).1).trans (by linarith)
  · exact ((arounds i x x_mem z z z_le z_le).1).trans (by linarith)
  · rw [same.dragAt_eq z c]
    refine ⟨?_, ((le_abs_self _).trans ((drags_le c z z_le).trans (Finset.single_le_sum
      (f := Y') (fun c _ => Y'_nonneg c) (Finset.mem_univ c)))).trans (by linarith)⟩
    rcases drags_ge c with none | ge
    · exact (none z).ge
    · exact least_pos.le.trans (ge z z_le)
  · rw [same.kernelAt_eq z bounded c]
    by_cases x_mem : x ∈ model.device.Ω
    · obtain ⟨eq, le, -⟩ := weights c z
      rw [eq x x_mem]
      exact (le x (subset_closure x_mem)).trans (by linarith)
    · rw [(kernelAt c).supported _ x x_mem, abs_zero]
      positivity

/-- **No concentration of a run becomes negative** in steps that are short enough, as long as the
numbers of its cells and what they hear are of a size of at most `M`. -/
theorem IsRunBy.c_nonneg (run : IsRunBy record here o behind lag H G R α D₁ d Δt) {M B : ℝ}
    (sized : alike.IsSized M B) (B_nonneg : 0 ≤ B) (d_le : d ≤ 1)
    (short : d * (Fintype.card start.alive * B * (B + 1)) ≤ 1) {n : ℕ} (n_le : n ≤ record.N)
    (sofar : ∀ i < n, ‖record.Z i‖ ≤ M ∧ ‖record.hear i‖ ≤ M) :
    ∀ k i, 0 ≤ record.c n k i := by
  induction n with
  | zero => exact run.c_start
  | succ n before =>
    have n_lt : n < record.N := n_le
    have c_nonneg := before n_lt.le fun i i_lt => sofar i (i_lt.trans n.lt_succ_self)
    obtain ⟨z_le, h_le⟩ := sofar n n.lt_succ_self
    intro k
    refine run.keeps n n_lt k (c_nonneg k) fun i => ?_
    have d_nonneg : 0 ≤ d := run.Δt_pos.le.trans run.Δt_le
    let q (j : start.alive) : ℝ := takesAt (start := alike.state) k (record.Z n) (record.hear n) j /
      record.hear n j k
    have hears (j : start.alive) : 0 ≤ record.hear n j k := by
      rw [run.hears n n_lt.le j k]
      exact Finset.sum_nonneg fun i _ => mul_nonneg (run.w_nonneg n n_lt.le j i) (c_nonneg k i)
    have q_mem (j : start.alive) : q j ∈ Icc 0 B :=
      ⟨div_nonneg (le_max_right _ _) (hears j),
        div_le_of_le_mul₀ (hears j) B_nonneg (sized.takes k _ _ h_le z_le j (hears j))⟩
    set x := g.onFace o (g.sideFace i (0, true)) FluidGrid.middle
    have x_mem : x ∈ closure (g.tile o i) := FluidGrid.onFace_sideOf_mem run.h_pos i.1 _ _
    have x_mem' : x ∈ closure model.device.Ω := by
      obtain ⟨_, laid, _⟩ := run.laid 0 (Nat.zero_le _)
      exact closure_mono (laid.inside i i.2) x_mem
    have near := FluidGrid.abs_deposit_sub_le (run.near n n_lt.le) run.h_pos
      (fun j => continuous_tentUpTo _ _ _ _) q i x_mem
    have count {f : start.alive → ℝ} {A : ℝ} (le : ∀ j, f j ≤ A) :
        ∑ j, f j ≤ Fintype.card start.alive * A :=
      (Finset.sum_le_card_nsmul _ _ A fun j _ => le j).trans_eq
        (by rw [nsmul_eq_mul, Finset.card_univ])
    have total : ∑ j, |q j| ≤ Fintype.card start.alive * B :=
      count fun j => (abs_of_nonneg (q_mem j).1).trans_le (q_mem j).2
    have felt : ∑ j, q j * nearAt (start := alike.state) j (record.Z n) x ≤
        Fintype.card start.alive * (B * B) :=
      count fun j => (mul_le_mul_of_nonneg_left ((le_abs_self _).trans
        (sized.nears j _ z_le x x_mem')) (q_mem j).1).trans
          (mul_le_mul_of_nonneg_right (q_mem j).2 B_nonneg)
    have part := mul_le_mul total d_le d_nonneg (by positivity)
    have most : record.uptake n k i ≤ Fintype.card start.alive * B * (B + 1) := by
      have := (abs_le.mp near).2
      change g.deposit (record.w n) q i ≤ _
      change g.deposit (record.w n) q i - ∑ j, q j *
        nearAt (start := alike.state) j (record.Z n) x ≤ _ at this
      linarith
    exact ((mul_le_mul_of_nonneg_left most run.Δt_pos.le).trans
      (mul_le_mul_of_nonneg_right run.Δt_le (by positivity))).trans short

/-- How fast the greatest concentration of a run may rise, where `B` bounds its cells: by what they
release, by what a step leaves of the balance at a site, and by what it leaves in a reservoir. -/
noncomputable def risesBy (model : Model) (B : ℝ) : ℝ :=
  2 + B + B * B + ∑ j ∈ model.device.reservoirs.held, (model.device.reservoirs.size j : ℝ)⁻¹

/-- It is not negative. -/
theorem risesBy_nonneg {B : ℝ} (B_nonneg : 0 ≤ B) : 0 ≤ model.risesBy B := by
  unfold risesBy
  positivity

/-- One step of a bound that grows at the rate three and by `β`. -/
private theorem grows_step {X β Δt Y : ℝ} (n : ℕ) (β_nonneg : 0 ≤ β)
    (Δt_nonneg : 0 ≤ Δt)
    (le : Y ≤ Real.exp (3 * Δt) * (Real.exp (3 * (n * Δt)) * (X + n * Δt * β) + Δt * β)) :
    Y ≤ Real.exp (3 * ((n + 1 : ℕ) * Δt)) * (X + (n + 1 : ℕ) * Δt * β) := by
  have more : Δt * β ≤ Real.exp (3 * (n * Δt)) * (Δt * β) :=
    le_mul_of_one_le_left (by positivity) (Real.one_le_exp (by positivity))
  refine (le.trans (mul_le_mul_of_nonneg_left (add_le_add_right more _)
    (Real.exp_pos _).le)).trans_eq ?_
  rw [← mul_add, ← mul_assoc, ← Real.exp_add]
  push_cast
  ring_nf

/-- What a reservoir keeps of what it has and is fed, as it runs over by the volume that enters. -/
private theorem kept_le {Δt Y net renewal feed over d : ℝ} (Δt_nonneg : 0 ≤ Δt) (Y_nonneg : 0 ≤ Y)
    (renewal_nonneg : 0 ≤ renewal) (feed_le : feed ≤ Y) (over_ge : renewal + net - d ≤ over)
    (d_le : d ≤ 1) :
    Real.exp (-(Δt * over)) * (Y * (1 + Δt * net) + Δt * (renewal * feed)) ≤
      Real.exp Δt * Y := by
  have fed := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left feed_le renewal_nonneg) Δt_nonneg
  have grown := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (Δt * (renewal + net))) Y_nonneg
  have rate := mul_le_mul_of_nonneg_left (by linarith : renewal + net - over ≤ 1) Δt_nonneg
  calc _ ≤ Real.exp (-(Δt * over)) * (Y * Real.exp (Δt * (renewal + net))) :=
        mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
    _ = Real.exp (Δt * (renewal + net - over)) * Y := by
      rw [mul_left_comm, ← Real.exp_add, mul_comm]
      ring_nf
    _ ≤ _ := mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith)) Y_nonneg

/-- At each step the concentrations of a run have a bound that grows with time. -/
private theorem IsRunBy.c_le_exp (run : IsRunBy record here o behind lag H G R α D₁ d Δt)
    {M B X : ℝ} (sized : alike.IsSized M B) (B_nonneg : 0 ≤ B) (d_le : d ≤ 1 / 2)
    (spaced : model.device.reservoirs.AreApart) (stated : ∀ n, IsStated (here n)) (G_le : G ≤ X)
    (X_ge : ∀ k, model.highest k + 1 ≤ X) {n : ℕ} (n_le : n ≤ record.N)
    (sofar : ∀ i < n, ‖record.Z i‖ ≤ M ∧ ‖record.hear i‖ ≤ M)
    (nonneg : ∀ i < n, ∀ k x, 0 ≤ record.c i k x) (k : Fin model.names.signals) :
    (∀ i, record.c n k i ≤ Real.exp (3 * (n * Δt)) * (X + n * Δt * model.risesBy B)) ∧
      ∀ j ∈ model.device.reservoirs.held,
        record.b n k j ≤ Real.exp (3 * (n * Δt)) * (X + n * Δt * model.risesBy B) := by
  have X_nonneg : 0 ≤ X := by linarith [X_ge k, model.highest_nonneg k]
  have β_nonneg := model.risesBy_nonneg B_nonneg
  have Δt_nonneg := run.Δt_pos.le
  have d_nonneg : 0 ≤ d := Δt_nonneg.trans run.Δt_le
  induction n with
  | zero =>
    simp only [Nat.cast_zero, zero_mul, mul_zero, Real.exp_zero, one_mul, add_zero]
    exact ⟨fun i => ((run.starts.most k).1 i).trans G_le,
      fun j j_mem => ((run.starts.most k).2 j j_mem).trans G_le⟩
  | succ n before =>
    have n_lt : n < record.N := n_le
    obtain ⟨c_le, b_le⟩ := before n_lt.le (fun i i_lt => sofar i (i_lt.trans n.lt_succ_self))
      fun i i_lt => nonneg i (i_lt.trans n.lt_succ_self)
    obtain ⟨z_le, h_le⟩ := sofar n n.lt_succ_self
    have c_nonneg := nonneg n n.lt_succ_self
    set A := Real.exp (3 * (n * Δt)) * (X + n * Δt * model.risesBy B) with A_eq
    have X_le : X ≤ A := by
      have := mul_nonneg (mul_nonneg (Nat.cast_nonneg n) Δt_nonneg) β_nonneg
      exact (le_add_of_nonneg_right this).trans (le_mul_of_one_le_left (by positivity)
        (Real.one_le_exp (by positivity)))
    let S : ℝ := ∑ j ∈ model.device.reservoirs.held, (model.device.reservoirs.size j : ℝ)⁻¹
    have S_nonneg : 0 ≤ S := by positivity
    have β_eq : model.risesBy B = 2 + B + B * B + S := rfl
    have V_pos : 0 < ∏ a, g.h a := Finset.prod_pos fun a _ => run.h_pos a
    have carries := run.carries n n_lt k
    -- what the cells release has a bound at each site
    have released (i : g.FluidSite) : record.m n k i ≤ 1 + B + B * B := by
      let q (j : start.alive) : ℝ :=
        max (givesOf ((record.hear n, record.Z n) : Sensed alike.state) j k) 0
      set x := g.onFace o (g.sideFace i (0, true)) FluidGrid.middle
      have x_mem : x ∈ closure (g.tile o i) := FluidGrid.onFace_sideOf_mem run.h_pos i.1 _ _
      have x_mem' : x ∈ closure model.device.Ω := by
        obtain ⟨_, laid, _⟩ := run.laid 0 (Nat.zero_le _)
        exact closure_mono (laid.inside i i.2) x_mem
      have total : ∑ j, |q j| ≤ B := sized.gives k _ _ h_le z_le
      have near := FluidGrid.abs_deposit_sub_le (run.near n n_lt.le) run.h_pos
        (fun j => continuous_tentUpTo _ _ _ _) q i x_mem
      have felt : ∑ j, q j * nearAt (start := alike.state) j (record.Z n) x ≤ B * B := by
        refine (Finset.sum_le_sum fun j _ => (le_abs_self _).trans ((abs_mul _ _).trans_le
          (mul_le_mul_of_nonneg_left (sized.nears j _ z_le x x_mem') (abs_nonneg _)))).trans ?_
        rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right total B_nonneg
      have part := mul_le_mul total (by linarith : d ≤ 1) d_nonneg B_nonneg
      have one := (abs_le.mp (run.releases n n_lt k i)).2
      have two := (abs_le.mp near).2
      change record.m n k i - g.deposit (record.w n) q i ≤ d at one
      change g.deposit (record.w n) q i - ∑ j, q j *
        nearAt (start := alike.state) j (record.Z n) x ≤ _ at two
      linarith
    -- and what they take up makes it no greater
    have made (i : g.FluidSite) : record.made n k i ≤ 1 + B + B * B := by
      have hears (j : start.alive) : 0 ≤ record.hear n j k := by
        rw [run.hears n n_lt.le j k]
        exact Finset.sum_nonneg fun i _ => mul_nonneg (run.w_nonneg n n_lt.le j i) (c_nonneg k i)
      have uptake : 0 ≤ record.uptake n k i := Finset.sum_nonneg fun j _ =>
        mul_nonneg (div_nonneg (le_max_right _ _) (hears j))
          (div_nonneg (run.w_nonneg n n_lt.le j i) V_pos.le)
      exact (sub_le_self _ (mul_nonneg uptake (c_nonneg k i))).trans (released i)
    -- so the sites keep to a bound
    let Y : ℝ := A + Δt * (2 + B + B * B)
    have Y_ge : A ≤ Y := le_add_of_nonneg_right (by positivity)
    have Y_nonneg : 0 ≤ Y := (X_nonneg.trans X_le).trans Y_ge
    have half : Δt ≤ 1 / 2 := run.Δt_le.trans d_le
    have level_le (p : ℕ) : portLevel model.device.reservoirs.behind (record.ℓ n k)
        (record.b n k) p ≤ A := by
      unfold portLevel
      rcases opens : model.device.reservoirs.behind p with _ | j
      · have near := (abs_le.mp (run.levels n n_lt k p opens)).2
        have high := model.levelBy_le_highest k (stated (n + 1)) p
          (g.inflow o model.device p (record.U n))
        exact (by linarith [X_ge k] : record.ℓ n k p ≤ X).trans X_le
      · exact b_le j (spaced.1 p j opens)
    have sites (i : g.FluidSite) : record.c (n + 1) k i ≤ (1 + 2 * Δt) * Y := by
      refine carries.laid.limited_le carries.lam_nonneg carries.conserves (run.faces n n_lt k)
        (run.peaks n n_lt k) (X_nonneg.trans X_le) level_le Y_ge (r := fun i => record.c n k i +
          Δt * record.made n k i + record.residual behind Δt n k i) (fun i => ?_) Δt_nonneg half
            (fun i => ?_) i
      · have := mul_le_mul_of_nonneg_left (made i) Δt_nonneg
        have := (abs_le.mp (run.even n n_lt k i)).2
        simp only [Y]
        linarith [c_le i]
      · unfold Record.residual
        ring
    have grown : (1 + 2 * Δt) * Y ≤ Real.exp (2 * Δt) * Y :=
      mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (2 * Δt)]) Y_nonneg
    have sum_exp : Real.exp Δt * (Real.exp (2 * Δt) * Y) = Real.exp (3 * Δt) * Y := by
      rw [← mul_assoc, ← Real.exp_add]
      ring_nf
    refine ⟨fun i => grows_step n β_nonneg Δt_nonneg ?_, fun j j_mem =>
      grows_step n β_nonneg Δt_nonneg ?_⟩
    · refine ((sites i).trans grown).trans (mul_le_mul (Real.exp_le_exp.mpr (by linarith)) ?_
        Y_nonneg (Real.exp_pos _).le)
      have := mul_nonneg Δt_nonneg S_nonneg
      simp only [Y, β_eq, A_eq]
      linarith
    · -- and the reservoirs to another
      have size_pos : (0 : ℝ) < model.device.reservoirs.size j :=
        NNReal.coe_pos.mpr (model.device.reservoirs.size_pos j j_mem)
      have Y'_nonneg : 0 ≤ Real.exp (2 * Δt) * Y := by positivity
      have Y'_ge : Y ≤ Real.exp (2 * Δt) * Y :=
        le_mul_of_one_le_left Y_nonneg (Real.one_le_exp (by positivity))
      have gives := tank_le (b := record.b n k) (j := j) (onto := model.device.reservoirs.behind)
        (size := fun j => model.device.reservoirs.size j) (w := g.sideVelocity (record.U n))
        size_pos V_pos.le Δt_nonneg run.h_pos carries.laid.D_nonneg
        (fun i => (sites i).trans grown) ((b_le j j_mem).trans (Y_ge.trans Y'_ge))
        ((run.takes n n_lt k j j_mem).trans (half_le_self size_pos.le))
      have rest : |record.tankResidual behind Δt n k j| ≤ Δt * S := by
        have all := run.steps n n_lt k
        have own := Finset.single_le_sum (f := fun j => (model.device.reservoirs.size j : ℝ) *
          |record.tankResidual behind Δt n k j|) (fun _ _ => by positivity) j_mem
        have others : 0 ≤ (∏ a, g.h a) * ∑ i, |record.residual behind Δt n k i| := by positivity
        have part : (model.device.reservoirs.size j : ℝ)⁻¹ ≤ S := Finset.single_le_sum
          (f := fun j => (model.device.reservoirs.size j : ℝ)⁻¹) (fun _ _ => by positivity) j_mem
        unfold FluidGrid.amount at all
        beta_reduce at own
        have total : (model.device.reservoirs.size j : ℝ) *
            |record.tankResidual behind Δt n k j| ≤ Δt * 1 := by
          have := mul_le_mul_of_nonneg_left (by linarith : d ≤ 1) Δt_nonneg
          linarith
        rw [mul_one, ← le_div_iff₀' size_pos, div_eq_mul_inv] at total
        exact total.trans (mul_le_mul_of_nonneg_left part Δt_nonneg)
      have over_ge := (abs_le.mp (run.spills n n_lt j j_mem).2).1
      have keeps := kept_le (net := g.passesOnto model.device.reservoirs.behind behind
        (record.U n) j / model.device.reservoirs.size j) (over := record.over n j)
        Δt_nonneg Y'_nonneg (NNReal.coe_nonneg (model.device.reservoirs.renewal j))
        ((model.feed_le_highest k j_mem).trans ((by linarith [X_ge k] :
          model.highest k ≤ X).trans (X_le.trans (Y_ge.trans Y'_ge))))
        (by linarith [le_max_left (model.device.reservoirs.renewal j + g.passesOnto
          model.device.reservoirs.behind behind (record.U n) j / model.device.reservoirs.size j) 0])
        (by linarith : d ≤ 1)
      have whole : record.b (n + 1) k j ≤ Real.exp (3 * Δt) * Y + Δt * S := by
        have split : record.b (n + 1) k j = Hearing.keptIn Δt (record.over n) j * (record.b n k j -
            Δt * g.tankTakes model.device behind (record.D n k) (record.U n) (record.c (n + 1) k)
              (record.b n k) j + Δt * (model.device.reservoirs.renewal j * model.feed k j)) +
                record.tankResidual behind Δt n k j := by
          unfold Record.tankResidual
          ring
        rw [split]
        refine add_le_add ?_ ((le_abs_self _).trans rest)
        rw [← sum_exp]
        exact (mul_le_mul_of_nonneg_left (add_le_add_left gives _) (Real.exp_pos _).le).trans keeps
      refine whole.trans ?_
      have more : Δt * S ≤ Real.exp (3 * Δt) * (Δt * S) :=
        le_mul_of_one_le_left (by positivity) (Real.one_le_exp (by positivity))
      refine (add_le_add_right more _).trans_eq ?_
      simp only [Y, β_eq, A_eq]
      ring

/-- **No concentration of a run becomes greater** than a bound that depends on how long the run
lasts, but not on its grid, as long as the numbers of its cells and what they hear are of a size of
at most `M`. Here `X` is no less than what the run has at first and than all levels that its ports
may state. -/
theorem IsRunBy.c_le (run : IsRunBy record here o behind lag H G R α D₁ d Δt) {M B X : ℝ}
    (sized : alike.IsSized M B) (B_nonneg : 0 ≤ B) (d_le : d ≤ 1 / 2)
    (short : d * (Fintype.card start.alive * B * (B + 1)) ≤ 1)
    (spaced : model.device.reservoirs.AreApart) (stated : ∀ n, IsStated (here n)) (G_le : G ≤ X)
    (X_ge : ∀ k, model.highest k + 1 ≤ X) (lasts : record.N * Δt ≤ T) {n : ℕ} (n_le : n ≤ record.N)
    (sofar : ∀ i < n, ‖record.Z i‖ ≤ M ∧ ‖record.hear i‖ ≤ M) (k : Fin model.names.signals) :
    (∀ i, record.c n k i ≤ Real.exp (3 * T) * (X + T * model.risesBy B)) ∧
      ∀ j ∈ model.device.reservoirs.held,
        record.b n k j ≤ Real.exp (3 * T) * (X + T * model.risesBy B) := by
  have X_nonneg : 0 ≤ X := by linarith [X_ge k, model.highest_nonneg k]
  have rises := model.risesBy_nonneg B_nonneg
  have t_nonneg : 0 ≤ n * Δt := mul_nonneg (Nat.cast_nonneg n) run.Δt_pos.le
  have t_le := (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr n_le) run.Δt_pos.le).trans lasts
  have le : Real.exp (3 * (n * Δt)) * (X + n * Δt * model.risesBy B) ≤
      Real.exp (3 * T) * (X + T * model.risesBy B) := by
    have := mul_le_mul_of_nonneg_right t_le rises
    exact mul_le_mul (Real.exp_le_exp.mpr (by linarith)) (by linarith)
      (add_nonneg X_nonneg (mul_nonneg t_nonneg rises)) (Real.exp_pos _).le
  have ⟨sites, tanks⟩ := run.c_le_exp sized B_nonneg d_le spaced stated G_le X_ge n_le sofar
    (fun i i_lt => run.c_nonneg sized B_nonneg (d_le.trans (by norm_num)) short (i_lt.le.trans n_le)
      fun i' i'_lt => sofar i' (i'_lt.trans i_lt)) k
  exact ⟨fun i => (sites i).trans le, fun j j_mem => (tanks j j_mem).trans le⟩

/-- **What cells break down has a bound**, as long as they keep to a size. -/
private theorem IsRunBy.breaks_le (run : IsRunBy record here o behind lag H G R α D₁ d Δt)
    {M B : ℝ} (sized : alike.IsSized M B) (B_nonneg : 0 ≤ B) (d_le : d ≤ 1)
    {h : start.alive → Fin model.names.signals → ℝ} {z : Number start → ℝ} (h_le : ‖h‖ ≤ M)
    (z_le : ‖z‖ ≤ M) {v : start.alive → g.FluidSite → ℝ}
    (around : ∀ j, g.Weighs o model.device (aroundAt (start := alike.state) j z) d (v j))
    {k : Fin model.names.signals} {lam : g.FluidSite → ℝ}
    (loses : ∀ i, |lam i - g.deposit v (fun j =>
      breaksOf ((h, z) : Sensed alike.state) j k) i| ≤ d) (t : g.FluidSite) :
    lam t ≤ 1 + B + B * B := by
  have d_nonneg : 0 ≤ d := run.Δt_pos.le.trans run.Δt_le
  set x := g.onFace o (g.sideFace t (0, true)) FluidGrid.middle
  have x_mem : x ∈ closure (g.tile o t) := FluidGrid.onFace_sideOf_mem run.h_pos t.1 _ _
  have x_mem' : x ∈ closure model.device.Ω := by
    obtain ⟨_, laid, _⟩ := run.laid 0 (Nat.zero_le _)
    exact closure_mono (laid.inside t t.2) x_mem
  let q (j : start.alive) : ℝ := breaksOf ((h, z) : Sensed alike.state) j k
  have total : ∑ j, |q j| ≤ B := sized.breaks k _ _ h_le z_le
  have near := FluidGrid.abs_deposit_sub_le around run.h_pos
    (fun j => continuous_tentUpTo _ _ _ _) q t x_mem
  have felt : ∑ j, q j * aroundAt (start := alike.state) j z x ≤ B * B := by
    refine (Finset.sum_le_sum fun j _ => (le_abs_self _).trans ((abs_mul _ _).trans_le
      (mul_le_mul_of_nonneg_left (sized.arounds j _ z_le x x_mem') (abs_nonneg _)))).trans ?_
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right total B_nonneg
  have part := mul_le_mul total d_le d_nonneg B_nonneg
  have one := (abs_le.mp (loses t)).2
  have two := (abs_le.mp near).2
  change lam t - g.deposit v q t ≤ d at one
  change g.deposit v q t - ∑ j, q j * aroundAt (start := alike.state) j z x ≤ _ at two
  linarith

/-- **So have their drag and their push**, if the velocities that they are given have one. -/
private theorem IsRunBy.resists_le (run : IsRunBy record here o behind lag H G R α D₁ d Δt)
    {M B F : ℝ} (sized : alike.IsSized M B) (B_nonneg : 0 ≤ B) (d_le : d ≤ 1)
    {z : Number start → ℝ} (z_le : ‖z‖ ≤ M) {p : Spot start → g.FluidSite → ℝ}
    (weighs : ∀ c, g.Weighs o model.device ((kernelAt (start := alike.state) c).w
      (rodAt (start := alike.state) c z)) d (p c)) (p_nonneg : ∀ c t, 0 ≤ p c t)
    {φ : Spot start → ℝ³} (φ_le : ∀ c, ‖φ c‖ ≤ F) (F_nonneg : 0 ≤ F) (t : g.shape.Sites) :
    let most := (1 + F) * (1 + Fintype.card (Spot start) *
      (B * (B + 1) / (model.environment.viscosity : ℚ)))
    g.siteDrag p (fun c => dragAt (start := alike.state) c z)
        ((∏ a, g.h a) * (model.environment.viscosity : ℚ)) t ∈ Icc 0 most ∧
      ∀ a, |g.sitePush p (fun c => dragAt (start := alike.state) c z)
        ((∏ a, g.h a) * (model.environment.viscosity : ℚ)) φ a t| ≤ most := by
  intro most
  have μ_pos := viscosity_pos model
  have V_pos : 0 < ∏ a, g.h a := Finset.prod_pos fun a _ => run.h_pos a
  have ζ_mem (c : Spot start) := sized.drags c _ z_le
  have drag_le := FluidGrid.siteDrag_le (p := p) V_pos μ_pos (by positivity : 0 ≤ B + 1)
    (fun c t => (le_abs_self _).trans ((weighs c).abs_le run.h_pos (sized.weights c _) d_le t))
      (fun c => (ζ_mem c).1) (fun c => (ζ_mem c).2) t
  have drag_nonneg := FluidGrid.siteDrag_nonneg p_nonneg (fun c => (ζ_mem c).1)
    (mul_pos V_pos μ_pos) t
  have push_le (a : Fin 3) := FluidGrid.abs_sitePush_le (mul_pos V_pos μ_pos) p_nonneg
    (fun c => (ζ_mem c).1) φ_le a t
  set drag := g.siteDrag p (fun c => dragAt (start := alike.state) c z)
    ((∏ a, g.h a) * (model.environment.viscosity : ℚ)) t
  have more := mul_le_mul_of_nonneg_left drag_le F_nonneg
  have some := mul_nonneg F_nonneg (drag_nonneg.trans drag_le)
  refine ⟨⟨drag_nonneg, ?_⟩, fun a => (push_le a).trans ?_⟩ <;>
    · simp only [most]
      linarith

/-- **What a run has from before a step has a bound**, if what it has from before it begins and what
the solves up to it are given do, as long as the cells keep to a size. -/
theorem IsRunBy.isGiven (run : IsRunBy record here o behind lag H G R α D₁ d Δt) {M B F G' : ℝ}
    (sized : alike.IsSized M B) (B_nonneg : 0 ≤ B) (d_le : d ≤ 1) {n : ℕ}
    (sofar : ∀ i < n, i ≤ record.N → ‖record.Z i‖ ≤ M ∧ ‖record.hear i‖ ≤ M)
    (fed_le : ∀ i ≤ n, ∀ c, ‖record.fed i c‖ ≤ F) (F_nonneg : 0 ≤ F)
    (le : G ≤ G') (enough : 1 + B + B * B ≤ G')
    (holds : (1 + F) * (1 + Fintype.card (Spot start) *
      (B * (B + 1) / (model.environment.viscosity : ℚ))) ≤ G')
    (most : ∀ k, (∀ i, record.c n k i ≤ G') ∧
      ∀ j ∈ model.device.reservoirs.held, record.b n k j ≤ G') :
    record.IsGiven n G' where
  most := most
  fed c := by
    have : 0 ≤ Fintype.card (Spot start) * (B * (B + 1) / (model.environment.viscosity : ℚ)) := by
      have := viscosity_pos model
      positivity
    refine (fed_le n le_rfl c).trans (le_trans ?_ holds)
    have : 0 ≤ (1 + F) * (Fintype.card (Spot start) *
      (B * (B + 1) / (model.environment.viscosity : ℚ))) := by positivity
    linarith
  kept i i_lt older t := by
    rcases lt_or_ge (record.took i) 0 with before | since
    · exact (run.starts.kept i i_lt (by exact_mod_cast before) t).imp
        (fun mem => ⟨mem.1, mem.2.trans le⟩) fun small a => (small a).trans le
    obtain ⟨r, took⟩ := Int.eq_ofNat_of_zero_le since
    have r_le : r ≤ i := by
      have := (run.tookLate i i_lt).1
      omega
    have r_lt := r_le.trans_lt i_lt
    obtain ⟨z_le, -⟩ := sofar r (by omega) r_lt.le
    obtain ⟨drag_eq, push_eq⟩ := run.resists i i_lt r took
    rw [drag_eq, push_eq]
    exact (run.resists_le sized B_nonneg d_le z_le (run.weighs r r_lt) (run.p_nonneg r r_lt)
      (fed_le r (by omega)) F_nonneg t).imp (fun mem => ⟨mem.1, mem.2.trans holds⟩)
        fun small a => (small a).trans holds
  lam i i_lt older k t := by
    rcases lt_or_ge (record.was i) 0 with before | since
    · exact (run.starts.lam i i_lt (by exact_mod_cast before) k t).trans le
    obtain ⟨r, was⟩ := Int.eq_ofNat_of_zero_le since
    have r_le : r ≤ i := by
      have := (run.taken i i_lt).1
      omega
    obtain ⟨z_le, h_le⟩ := sofar r (by omega) (r_le.trans i_lt.le)
    exact (run.breaks_le sized B_nonneg d_le h_le z_le (run.around i i_lt r was)
      (run.loses i i_lt r was k) t).trans enough

/-- **What a run leaves has a bound** as well, if its cells have kept to a size. -/
theorem IsRunBy.leaves (run : IsRunBy record here o behind lag H G R α D₁ d Δt) {M B F G' : ℝ}
    (sized : alike.IsSized M B) (B_nonneg : 0 ≤ B) (d_le : d ≤ 1)
    (sofar : ∀ i ≤ record.N, ‖record.Z i‖ ≤ M ∧ ‖record.hear i‖ ≤ M)
    (fed_le : ∀ i ≤ record.N, ∀ c, ‖record.fed i c‖ ≤ F) (F_nonneg : 0 ≤ F)
    (le : G ≤ G') (enough : 1 + B + B * B ≤ G')
    (holds : (1 + F) * (1 + Fintype.card (Spot start) *
      (B * (B + 1) / (model.environment.viscosity : ℚ))) ≤ G')
    (most : ∀ k, (∀ i, record.c record.N k i ≤ G') ∧
      ∀ j ∈ model.device.reservoirs.held, record.b record.N k j ≤ G') :
    record.Leaves o d G' where
  given := run.isGiven sized B_nonneg d_le (fun i _ => sofar i) fed_le F_nonneg le enough holds most
  breaks := fun _ around _ _ loses i => (run.breaks_le sized B_nonneg d_le
    (sofar _ le_rfl).2 (sofar _ le_rfl).1 around loses i).trans enough
  resists := fun _ weighs p_nonneg t => (run.resists_le sized B_nonneg d_le (sofar _ le_rfl).1
    weighs p_nonneg (fed_le _ le_rfl) F_nonneg t).imp (fun mem => ⟨mem.1, mem.2.trans holds⟩)
      fun small a => (small a).trans holds

/-- **The diffusivity at a side of a run is near that of the model** at the middle of the side, by
the volumes of the cells that fill its sites. -/
theorem IsRunBy.abs_spreads_sub_le (run : IsRunBy record here o behind lag H G R α D₁ d Δt)
    {n r : ℕ} (n_lt : n < record.N) (was : record.was n = r) (k : Fin model.names.signals)
    (i : g.FluidSite) (s : Direction)
    (open_side : behind i s ≠ .wall) :
    |record.spreads behind n r k i s -
      spreadsAt k (record.Z r) (g.onFace o (g.sideFace i s) FluidGrid.middle)| ≤
        model.coupled.D k * (6 * ∑ j, |(cellOf (start := alike.state) (record.Z r)
          j).pressed.capsuleVolume|) * d := by
  set x := g.onFace o (g.sideFace i s) FluidGrid.middle with x_eq
  set volume : start.alive → ℝ := fun j =>
    (cellOf (start := alike.state) (record.Z r) j).pressed.capsuleVolume
  have d_nonneg : 0 ≤ d := run.Δt_pos.le.trans run.Δt_le
  have hinders (j : start.alive) :=
    model.hindrance_inside_mem (alike.state.cell j).mark.strain
  have own : x ∈ closure (g.tile o i) := FluidGrid.onFace_sideOf_mem run.h_pos i.1 s _
  -- what fills a site is near what the cells fill at its side
  have site (t : g.FluidSite) (x_mem : x ∈ closure (g.tile o t)) :
      |g.deposit (record.v n) volume t - ∑ j, fillsAt (start := alike.state) j (record.Z r) x| ≤
          (∑ j, |volume j|) * d ∧
        |g.deposit (record.v n) (fun j => hindrance (model.inside
            (alike.state.cell j).mark.strain) * volume j) t -
          ∑ j, hindrance (model.inside (alike.state.cell j).mark.strain) *
            fillsAt (start := alike.state) j (record.Z r) x| ≤ (∑ j, |volume j|) * d := by
    have continuous (j : start.alive) :
        Continuous (aroundAt (start := alike.state) j (record.Z r)) := continuous_tentUpTo _ _ _ _
    refine ⟨FluidGrid.abs_deposit_sub_le (run.around n n_lt r was) run.h_pos continuous _ t
      x_mem, ?_⟩
    have near := FluidGrid.abs_deposit_sub_le (run.around n n_lt r was) run.h_pos continuous
      (fun j => hindrance (model.inside (alike.state.cell j).mark.strain) * volume j) t x_mem
    simp only [mul_assoc] at near
    refine near.trans (mul_le_mul_of_nonneg_right (Finset.sum_le_sum fun j _ => ?_) d_nonneg)
    rw [abs_mul, abs_of_nonneg (hinders j).1]
    exact mul_le_of_le_one_left (abs_nonneg _) (hinders j).2
  -- the hindered part of a deposit is no more than the whole
  have V_pos : 0 < ∏ a, g.h a := Finset.prod_pos fun a _ => run.h_pos a
  have part (t : g.FluidSite) : g.deposit (record.v n) (fun j => hindrance (model.inside
      (alike.state.cell j).mark.strain) * volume j) t ∈
        Icc 0 (g.deposit (record.v n) volume t) := by
    have term (j : start.alive) : 0 ≤ volume j * (record.v n j t / ∏ a, g.h a) :=
      mul_nonneg (Rod.capsuleVolume_pos _).le (div_nonneg (run.v_nonneg n n_lt j t) V_pos.le)
    unfold FluidGrid.deposit
    simp only [mul_assoc]
    exact ⟨Finset.sum_nonneg fun j _ => mul_nonneg (hinders j).1 (term j),
      Finset.sum_le_sum fun j _ => mul_le_of_le_one_left (term j) (hinders j).2⟩
  have opens (t : g.FluidSite) : 0 ≤ record.openAt n r t := by
    have := crowdedDiffusivity_mem_Icc (κ := start.alive) Finset.univ
      (d := fun j => model.inside (alike.state.cell j).mark.strain)
      (φ := fun j => volume j * (record.v n j t / ∏ a, g.h a)) (least := 0) ⟨le_rfl, zero_le_one⟩
      (fun j _ => ⟨(model.inside_mem _).1.le, (model.inside_mem _).2⟩) fun j _ =>
        mul_nonneg (Rod.capsuleVolume_pos _).le (div_nonneg (run.v_nonneg n n_lt j t) V_pos.le)
    unfold Record.openAt FluidGrid.deposit
    simp only [mul_assoc]
    exact this.1
  have both (t : g.FluidSite) (t_mem : x ∈ closure (g.tile o t)) :
      |model.coupled.D k * faceShare (record.openAt n r i) (record.openAt n r t) -
        spreadsAt k (record.Z r) x| ≤
          model.coupled.D k * (6 * ((∑ j, |volume j|) * d)) :=
    abs_faceShare_sub_spreadsAt_le (start := alike.state) k (record.Z r) x (part i) (part t)
      (site i own).1 (site t t_mem).1 (site i own).2 (site t t_mem).2 (opens i) (opens t)
  have rearranged : model.coupled.D k * (6 * ((∑ j, |volume j|) * d)) =
      model.coupled.D k * (6 * ∑ j, |volume j|) * d := by ring
  rw [rearranged] at both
  unfold Record.spreads
  rcases there : behind i s with j | p | _
  · refine both j ?_
    rw [x_eq, ← run.backs.meet i j s there]
    exact FluidGrid.onFace_sideOf_mem run.h_pos j.1 (s.1, !s.2) _
  · have := both i own
    rwa [faceShare_self (opens i)] at this
  · exact absurd there open_side

/-- What the cells take up is known by amount, whatever the weights by which they hear. -/
private theorem sum_abs_taken_le {C ι : Type*} [Fintype C] [Fintype ι] {t t' h : C → ℝ}
    {w : C → ι → ℝ} {c : ι → ℝ} {V δ : ℝ} (V_pos : 0 < V) (δ_nonneg : 0 ≤ δ)
    (near : ∀ j, |t j - t' j| ≤ δ) (w_nonneg : ∀ j i, 0 ≤ w j i) (c_nonneg : ∀ i, 0 ≤ c i)
    (h_eq : ∀ j, h j = ∑ i, w j i * c i) :
    V * ∑ i, |(∑ j, t j / h j * (w j i / V)) * c i - (∑ j, t' j / h j * (w j i / V)) * c i| ≤
      Fintype.card C * δ := by
  have h_nonneg (j : C) : 0 ≤ h j := h_eq j ▸ Finset.sum_nonneg fun i _ =>
    mul_nonneg (w_nonneg j i) (c_nonneg i)
  have each (i : ι) : |(∑ j, t j / h j * (w j i / V)) * c i -
      (∑ j, t' j / h j * (w j i / V)) * c i| ≤ ∑ j, δ / h j * (w j i * c i) / V := by
    rw [← sub_mul, ← Finset.sum_sub_distrib, abs_mul, abs_of_nonneg (c_nonneg i)]
    refine (mul_le_mul_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (c_nonneg i)).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun j _ => ?_
    have part : 0 ≤ w j i / V := div_nonneg (w_nonneg j i) V_pos.le
    rw [← sub_mul, ← sub_div, abs_mul, abs_div, abs_of_nonneg (h_nonneg j), abs_of_nonneg part]
    have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (near j) (h_nonneg j)) part) (c_nonneg i)
    refine this.trans_eq ?_
    ring
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => each i) V_pos.le).trans ?_
  rw [Finset.sum_comm, Finset.mul_sum]
  refine (Finset.sum_le_card_nsmul _ _ δ fun j _ => ?_).trans_eq
    (by rw [nsmul_eq_mul, Finset.card_univ])
  rw [← Finset.sum_div, ← Finset.mul_sum, ← h_eq j, mul_div_cancel₀ _ V_pos.ne', div_mul_eq_mul_div,
    mul_div_assoc]
  exact mul_le_of_le_one_right δ_nonneg (div_self_le_one _)

/-- **The signals of a run are those that a `Hearing` asks for**, under the same conditions, if its
levels are those that this asks for. -/
theorem IsRunBy.sounds (run : IsRunBy record here o behind lag H G R α D₁ d Δt)
    (same : alike.HasRadii)
    {hearing : Hearing (σ := ℕ) (κ := Fin model.names.signals) cells}
    (spreads_eq : hearing.spreads = spreadsAt) (near_eq : hearing.near = nearAt)
    (releases_eq : hearing.releases = releasesAt) (takes_eq : hearing.takes = takesAt)
    (loses_eq : hearing.loses = losesAt)
    (feed_eq : hearing.feed = fun k j => (model.feed k j : ℝ)) {M B δ δ₁ d' Λ θ : ℝ}
    (δ_nonneg : 0 ≤ δ)
    (B_nonneg : 0 ≤ B)
    (d_le : √d + (2 + B) * d + (Fintype.card start.alive + 1) * δ + hearing.rate * δ₁ ≤ d')
    (δ₁_nonneg : 0 ≤ δ₁) (δ₁_le : δ₁ ≤ cells.r)
    (steady : ∀ t ∈ Icc 0 T, ∀ t' ∈ Icc 0 T, |t - t'| ≤ lag * d →
      ‖cells.z t - cells.z t'‖ + ‖cells.heard t - cells.heard t'‖ ≤ δ₁)
    (Λ_ge : 2 * hearing.rate ≤ Λ) (θ_nonneg : 0 ≤ θ)
    (older : ∀ n < lag, |G| + hearing.rate + |D₁| + ∑ k, model.coupled.D k ≤ Λ * θ ^ n)
    (small : √d ≤ α / 2) (d_le_one : d ≤ 1)
    (short : d * (Fintype.card start.alive * B * (B + 1)) ≤ 1) (ends : record.N * Δt ≤ T)
    (near : alike.SoundsNear M δ)
    (sized : alike.IsSized M B)
    (within : ∀ t ∈ Icc 0 T, ∀ y, ‖y - cells.z t‖ ≤ cells.r → ‖y‖ ≤ M)
    (within' : ∀ t ∈ Icc 0 T, ∀ h, ‖h - cells.heard t‖ ≤ cells.r → ‖h‖ ≤ M)
    (begins : ∀ k,
      g.off model.device o (record.c 0 k) (record.b 0 k) (hearing.p k 0).fst ≤ d')
    (levels : ∀ n < record.N, (∀ i ≤ n, ‖record.Z i - cells.z (i * Δt)‖ ≤ cells.r ∧
      ‖record.hear i - cells.heard (i * Δt)‖ ≤ cells.r) → ∀ k p,
        model.device.reservoirs.behind p = none →
          |record.ℓ n k p - hearing.level k ((n + 1 : ℕ) * Δt) p| ≤
            d' + Λ * partialSups (fun i : ℕ => ‖record.Z i - cells.z (i * Δt)‖) n +
              Λ * (θ ^ n + if n + 1 = record.N then 1 else 0)) {top : ℝ}
    (most : ∀ n < record.N, (∀ i ≤ n, ‖record.Z i - cells.z (i * Δt)‖ ≤ cells.r ∧
      ‖record.hear i - cells.heard (i * Δt)‖ ≤ cells.r) → ∀ k i, record.c (n + 1) k i ≤ top) :
    ∃ grid D extra, hearing.IsRun g o behind (α / 2) D₁ top d' Λ θ Δt record.N record.U record.Z
      record.hear
      record.w record.m record.lam record.c grid D extra record.ℓ record.b record.over := by
  obtain ⟨grid, D, extra, upwind⟩ := run.exists_upwind small
  have more : 0 ≤ Fintype.card start.alive * δ := by positivity
  have d_nonneg : 0 ≤ d := run.Δt_pos.le.trans run.Δt_le
  have B_part : 0 ≤ B * d := mul_nonneg B_nonneg d_nonneg
  have R_nonneg := hearing.rate_nonneg
  have change_nonneg : 0 ≤ hearing.rate * δ₁ := mul_nonneg R_nonneg δ₁_nonneg
  have Λ_nonneg : 0 ≤ Λ := by linarith
  have root_nonneg := Real.sqrt_nonneg d
  have d_le' : d ≤ d' := by linarith
  have d_le₀ : √d + d + B * d + hearing.rate * δ₁ ≤ d' := by linarith
  have d_le₁ : d + B * d + δ ≤ d' := by linarith
  have d_le₃ : d + B * d + δ + hearing.rate * δ₁ ≤ d' := by linarith
  have d_le₂ : d + Fintype.card start.alive * δ ≤ d' := by linarith
  have inside : ∀ i, g.fluid i → g.tile o i ⊆ model.device.Ω := by
    obtain ⟨_, laid, _⟩ := run.laid 0 (Nat.zero_le _)
    exact laid.inside
  have time {n : ℕ} (n_le : n ≤ record.N) : (n : ℝ) * Δt ∈ Icc 0 T :=
    ⟨mul_nonneg n.cast_nonneg run.Δt_pos.le, (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr n_le)
      run.Δt_pos.le).trans ends⟩
  have V_pos : 0 < ∏ a, g.h a := Finset.prod_pos fun a _ => run.h_pos a
  -- how far off the cells and what they hear are so far, and how near those of an earlier step are
  let far (n : ℕ) : ℝ := partialSups (fun i : ℕ => ‖record.Z i - cells.z (i * Δt)‖) n
  let far' (n : ℕ) : ℝ := partialSups (fun i : ℕ => ‖record.hear i - cells.heard (i * Δt)‖) n
  have to_far {i n : ℕ} (le : i ≤ n) : ‖record.Z i - cells.z (i * Δt)‖ ≤ far n :=
    le_partialSups_of_le (fun i : ℕ => ‖record.Z i - cells.z (i * Δt)‖) le
  have to_far' {i n : ℕ} (le : i ≤ n) : ‖record.hear i - cells.heard (i * Δt)‖ ≤ far' n :=
    le_partialSups_of_le (fun i : ℕ => ‖record.hear i - cells.heard (i * Δt)‖) le
  have far_nonneg (n : ℕ) : 0 ≤ far n := (norm_nonneg _).trans (to_far le_rfl)
  have far'_nonneg (n : ℕ) : 0 ≤ far' n := (norm_nonneg _).trans (to_far' le_rfl)
  have was_le {n r : ℕ} (n_lt : n < record.N) (was : record.was n = r) : r ≤ n := by
    have := (run.taken n n_lt).1
    omega
  have moved {n r : ℕ} (n_lt : n < record.N) (was : record.was n = r) :
      ‖cells.z (r * Δt) - cells.z (n * Δt)‖ +
        ‖cells.heard (r * Δt) - cells.heard (n * Δt)‖ ≤ δ₁ := by
    have r_le := was_le n_lt was
    refine steady _ (time (r_le.trans n_lt.le)) _ (time n_lt.le) ?_
    have gap : n ≤ r + lag := by
      have := (run.taken n n_lt).2
      omega
    have gap' : (n : ℝ) ≤ r + lag := by exact_mod_cast gap
    have r_le' : (r : ℝ) ≤ n := by exact_mod_cast r_le
    rw [← sub_mul, abs_mul, abs_of_pos run.Δt_pos, abs_sub_comm, abs_of_nonneg (by linarith)]
    exact mul_le_mul (by linarith) run.Δt_le run.Δt_pos.le (Nat.cast_nonneg _)
  have early {n : ℕ} (n_lt : n < record.N) (before : record.was n < 0) :
      |G| + hearing.rate + |D₁| + ∑ k, model.coupled.D k ≤ Λ * θ ^ n := by
    refine older n ?_
    have := (run.taken n n_lt).2
    omega
  have D_le (k : Fin model.names.signals) : model.coupled.D k ≤ ∑ k, model.coupled.D k :=
    Finset.single_le_sum (fun k _ => (model.coupled.D_pos k).le) (Finset.mem_univ k)
  have D_sum : 0 ≤ ∑ k, model.coupled.D k :=
    Finset.sum_nonneg fun k _ => (model.coupled.D_pos k).le
  have onto {n : ℕ} (n_lt : n < record.N)
      (k : Fin model.names.signals) {j : ℕ} {t : g.FluidSite × Direction}
      (t_mem : t ∈ sidesOnto model.device.reservoirs.behind behind j) :
      D n k t.1 t.2 = record.D n k t.1 t.2 := by
    classical
    unfold sidesOnto at t_mem
    obtain ⟨p, there, -⟩ := (Finset.mem_filter.mp t_mem).2
    exact (upwind n n_lt k).2.2.1 _ _ p there
  have c_nonneg {n : ℕ} (n_le : n ≤ record.N) (sofar : ∀ i < n,
      ‖record.Z i - cells.z (i * Δt)‖ ≤ cells.r ∧
        ‖record.hear i - cells.heard (i * Δt)‖ ≤ cells.r) : ∀ k i, 0 ≤ record.c n k i :=
    run.c_nonneg sized B_nonneg d_le_one short n_le fun i i_lt =>
      ⟨within _ (time (i_lt.le.trans n_le)) _ (sofar i i_lt).1,
        within' _ (time (i_lt.le.trans n_le)) _ (sofar i i_lt).2⟩
  have solved (n : ℕ) (n_lt : n < record.N) (sofar : ∀ i ≤ n,
      ‖record.Z i - cells.z (i * Δt)‖ ≤ cells.r ∧
        ‖record.hear i - cells.heard (i * Δt)‖ ≤ cells.r) (k : Fin model.names.signals) :
      g.amount model.device (fun i => record.c (n + 1) k i - Δt * (grid n k).rate
        (record.c (n + 1) k) 0 i - (record.c n k i + Δt * (hearing.madeAt g k (record.Z n)
          (record.hear n) (record.m n k) (record.w n) (record.c n k) i +
            ∑ s, extra n k i s / g.h s.1 +
              ∑ s, sideFeed (D n k i) g.h (g.sideVelocity (record.U n) i)
                (portLevel model.device.reservoirs.behind (record.ℓ n k) (record.b n k))
                  (behind i) s)))
        (fun j => record.b (n + 1) k j - Hearing.keptIn Δt (record.over n) j * (record.b n k j -
          Δt * g.tankTakes model.device behind (D n k) (record.U n) (record.c (n + 1) k)
            (record.b n k) j + Δt * (model.device.reservoirs.renewal j * hearing.feed k j))) ≤
          Δt * d' := by
    obtain ⟨close, hears⟩ := sofar n le_rfl
    have h_le := within' _ (time n_lt.le) _ hears
    have z_le' := within _ (time n_lt.le) _ close
    have taken := sum_abs_taken_le (t := takesAt (start := alike.state) k (record.Z n)
      (record.hear n)) (t' := takesAt (start := start) k (record.Z n) (record.hear n))
      (h := fun j => record.hear n j k) (w := record.w n) (c := record.c n k) V_pos δ_nonneg
        (near.takes k _ _ h_le z_le') (run.w_nonneg n n_lt.le)
          (c_nonneg n_lt.le (fun i i_lt => sofar i i_lt.le) k)
          (run.hears n n_lt.le · k)
    have own := run.steps n n_lt k
    have total := add_le_add own (mul_le_mul_of_nonneg_left taken run.Δt_pos.le)
    rw [← mul_add] at total
    refine le_trans ?_ (total.trans (mul_le_mul_of_nonneg_left d_le₂ run.Δt_pos.le))
    unfold FluidGrid.amount
    rw [add_right_comm]
    refine add_le_add ?_ (Finset.sum_le_sum fun j _ => le_of_eq ?_)
    · rw [mul_left_comm Δt, ← mul_add]
      refine mul_le_mul_of_nonneg_left ?_ V_pos.le
      rw [Finset.mul_sum _ _ Δt, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [← abs_of_pos run.Δt_pos, ← abs_mul, abs_of_pos run.Δt_pos]
      refine le_trans (le_of_eq (congrArg abs ?_)) (abs_sub _ _)
      rw [(upwind n n_lt k).2.2.2.2.2 i]
      simp only [Record.made, Record.uptake, Hearing.madeAt, takes_eq]
      ring
    · have same : g.tankTakes model.device behind (D n k) (record.U n) (record.c (n + 1) k)
          (record.b n k) j = g.tankTakes model.device behind (record.D n k) (record.U n)
            (record.c (n + 1) k) (record.b n k) j := by
        unfold FluidGrid.tankTakes takenFrom
        rw [Finset.sum_congr rfl fun t t_mem => by rw [onto n_lt k t_mem]]
      beta_reduce
      rw [same, feed_eq]
      rfl
  exact ⟨grid, D, extra, {
    backs := run.backs
    begins := begins
    rest := run.rest.trans d_le'
    c_nonneg := fun n n_lt => c_nonneg n_lt.le
    weighs := fun n n_lt _ j => by
      rw [near_eq, ← same.nearAt_eq]
      exact (run.near n n_lt j).mono run.h_pos d_le'
    q_nonneg := run.w_nonneg
    hears := run.hears
    releases := fun n n_lt close hears k i x x_mem => by
      rw [releases_eq]
      have h_le := within' _ (time n_lt.le) _ hears
      have z_le := within _ (time n_lt.le) _ close
      have own := (abs_sub_le _ _ _).trans (add_le_add (run.releases n n_lt k i)
        ((FluidGrid.abs_deposit_sub_le (run.near n n_lt.le) run.h_pos
          (fun j => continuous_tentUpTo _ _ _ _) _ i (subset_closure x_mem)).trans
            (mul_le_mul_of_nonneg_right (sized.gives k _ _ h_le z_le) d_nonneg)))
      exact (abs_sub_le _ _ _).trans ((add_le_add own
        (near.releases k _ _ h_le z_le x (inside i i.2 x_mem))).trans d_le₁)
    loses := fun n n_lt sofar k i x x_mem => by
      have x_in := inside i i.2 x_mem
      have heard_nonneg {r : ℕ} (r_le : r ≤ n) : 0 ≤ record.hear r := fun j k => by
        rw [run.hears r (r_le.trans n_lt.le) j k]
        exact Finset.sum_nonneg fun i _ => mul_nonneg (run.w_nonneg r (r_le.trans n_lt.le) j i)
          (c_nonneg (r_le.trans n_lt.le) (fun i i_lt => sofar i (i_lt.le.trans r_le)) k i)
      have here := sofar n le_rfl
      have most := mul_nonneg Λ_nonneg (add_nonneg (far_nonneg n) (far'_nonneg n))
      change _ ≤ d' + Λ * (far n + far' n) + Λ * θ ^ n
      rcases lt_or_ge (record.was n) 0 with before | since
      · -- the medium is older than the run
        have size := hearing.loses_mem k _ (time n_lt.le) _ here.1 _ (heard_nonneg le_rfl) here.2
          x x_in
        have own := run.starts.lam n n_lt (by exact_mod_cast before) k i
        have own_nonneg := (run.carries n n_lt k).lam_nonneg i
        have := early n_lt before
        have := abs_nonneg D₁
        have := le_abs_self G
        rw [abs_le]
        constructor <;> linarith [size.1, size.2]
      obtain ⟨r, was⟩ := Int.eq_ofNat_of_zero_le since
      have r_le := was_le n_lt was
      obtain ⟨close, hears⟩ := sofar r r_le
      have h_le := within' _ (time (r_le.trans n_lt.le)) _ hears
      have z_le := within _ (time (r_le.trans n_lt.le)) _ close
      have own := (abs_sub_le _ _ _).trans (add_le_add (run.loses n n_lt r was k i)
        ((FluidGrid.abs_deposit_sub_le (run.around n n_lt r was) run.h_pos
          (fun j => continuous_tentUpTo _ _ _ _) _ i (subset_closure x_mem)).trans
            (mul_le_mul_of_nonneg_right (sized.breaks k _ _ h_le z_le) d_nonneg)))
      have other := (abs_sub_le _ _ _).trans (add_le_add own (near.loses k _ _ h_le z_le x x_in))
      -- the cells of the step `r` are near the course where it is now
      have gap := moved n_lt was
      have z_gap := (le_add_of_nonneg_right (norm_nonneg _)).trans gap
      have h_gap := (le_add_of_nonneg_left (norm_nonneg _)).trans gap
      have t_mem := time (r_le.trans n_lt.le)
      have one := hearing.loses_follow k _ t_mem _ close _ (heard_nonneg r_le) hears x x_in
      have two := hearing.loses_follow k _ (time n_lt.le) _ (z_gap.trans δ₁_le) _
        (hearing.heard_nonneg t_mem) (h_gap.trans δ₁_le) x x_in
      have three := hearing.loses_follow k _ (time n_lt.le) _ here.1 _ (heard_nonneg le_rfl) here.2
        x x_in
      have one := one.trans (mul_le_mul_of_nonneg_left
        (add_le_add (to_far r_le) (to_far' r_le)) R_nonneg)
      have two := two.trans (mul_le_mul_of_nonneg_left gap R_nonneg)
      have three := three.trans (mul_le_mul_of_nonneg_left
        (add_le_add (to_far le_rfl) (to_far' le_rfl)) R_nonneg)
      rw [abs_sub_comm] at three
      have four := mul_le_mul_of_nonneg_right Λ_ge (add_nonneg (far_nonneg n) (far'_nonneg n))
      have five := mul_nonneg Λ_nonneg (pow_nonneg θ_nonneg n)
      rw [loses_eq] at one two three ⊢
      have total := (abs_sub_le _ _ _).trans (add_le_add ((abs_sub_le _ _ _).trans
        (add_le_add ((abs_sub_le _ _ _).trans (add_le_add other one)) two)) three)
      linarith
    carries := fun n n_lt sofar k => by
      obtain ⟨carried, off, -⟩ := upwind n n_lt k
      refine { carried with near := fun i s open_side => ?_ }
      set x := g.onFace o (g.sideFace i s) FluidGrid.middle
      have x_in : x ∈ closure model.device.Ω :=
        closure_mono (inside i i.2) (FluidGrid.onFace_sideOf_mem run.h_pos i.1 s _)
      have most := mul_nonneg Λ_nonneg (far_nonneg n)
      change _ ≤ d' + Λ * far n + Λ * θ ^ n
      rcases lt_or_ge (record.was n) 0 with before | since
      · have size : hearing.spreads k (record.Z n) x ∈ Icc 0 (model.coupled.D k) := by
          rw [spreads_eq]
          exact spreadsAt_mem k _ x
        have least := carried.least i s
        have greatest := carried.most i s
        have := early n_lt before
        have := abs_nonneg G
        have := D_le k
        have := le_abs_self D₁
        rw [abs_le]
        constructor <;> linarith [size.1, size.2]
      obtain ⟨r, was⟩ := Int.eq_ofNat_of_zero_le since
      have r_le := was_le n_lt was
      have t_mem := time (r_le.trans n_lt.le)
      have close := sofar r r_le
      have one := off i s
      have two := run.spreads n n_lt r was k i s open_side
      have three := (run.abs_spreads_sub_le n_lt was k i s open_side).trans
        (mul_le_mul_of_nonneg_right (sized.fills k _ (within _ t_mem _ close)) d_nonneg)
      have own := (abs_sub_le _ (record.D n k i s) _).trans (add_le_add one
        ((abs_sub_le _ (record.spreads behind n r k i s) _).trans (add_le_add two three)))
      rw [same.spreadsAt_eq, ← spreads_eq] at own
      have z_gap := (le_add_of_nonneg_right (norm_nonneg _)).trans (moved n_lt was)
      have four := (hearing.spreads_follow k _ t_mem _ close x x_in).trans
        (mul_le_mul_of_nonneg_left (to_far r_le) R_nonneg)
      have five := (hearing.spreads_follow k _ (time n_lt.le) _ (z_gap.trans δ₁_le) x x_in).trans
        (mul_le_mul_of_nonneg_left z_gap R_nonneg)
      have six := (hearing.spreads_follow k _ (time n_lt.le) _ (sofar n le_rfl) x x_in).trans
        (mul_le_mul_of_nonneg_left (to_far le_rfl) R_nonneg)
      rw [abs_sub_comm] at six
      have seven := mul_le_mul_of_nonneg_right Λ_ge (far_nonneg n)
      have eight := mul_nonneg Λ_nonneg (pow_nonneg θ_nonneg n)
      have total := (abs_sub_le _ _ _).trans (add_le_add ((abs_sub_le _ _ _).trans
        (add_le_add ((abs_sub_le _ _ _).trans (add_le_add own four)) five)) six)
      linarith
    passes := fun n n_lt _ k => (upwind n n_lt k).2.2.2.1
    slight := fun n n_lt sofar k => (upwind n n_lt k).2.2.2.2.1 top fun i =>
      ⟨c_nonneg (Nat.succ_le_of_lt n_lt) (fun i i_lt => sofar i (Nat.lt_succ_iff.mp i_lt)) k i,
        most n n_lt sofar k i⟩
    levels := levels
    spills := fun n n_lt _ j j_mem => ⟨(run.spills n n_lt j j_mem).1,
      (run.spills n n_lt j j_mem).2.trans d_le'⟩
    takes := fun n n_lt _ k j j_mem => by
      rw [Finset.sum_congr rfl fun t t_mem => by rw [onto n_lt k t_mem]]
      exact run.takes n n_lt k j j_mem
    steps := solved }⟩

end MicroSimulator.Model
