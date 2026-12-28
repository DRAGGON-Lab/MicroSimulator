module

public import MicroSimulator.Convergence.Hearing /- Hearing.IsRun -/
public import MicroSimulator.Convergence.Record /- Record, IsRun -/
public import MicroSimulator.Convergence.SameRadii /- HasRadii -/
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
  {behind : g.FluidSite → Direction → Behind g.FluidSite ℕ} {H G R α D₁ d Δt : ℝ}
  {alike : Alike limits reach start} {record : Record alike.state g} {here : ℕ → model.Statement}
  {cells : Stirring (Spot start) (Number start → ℝ)
    (start.alive → Fin model.names.signals → ℝ) model.device kernelAt T}

/-- **What the cells of a colony make of a reading is nearly what those of another make of it**, for
numbers and signals of a size of at most `M` and readings of one of at most `R`. -/
structure Alike.AnswersNear (alike : Alike limits reach start) (M R δ : ℝ) : Prop where
  /-- they give the fluid nearly the same velocities -/
  gives : ∀ c (h : start.alive → Fin model.names.signals → ℝ) (z : Number start → ℝ) φ,
    ‖h‖ ≤ M → ‖z‖ ≤ M → ‖φ‖ ≤ R →
      ‖giveAt (start := alike.state) c z φ h - giveAt (start := start) c z φ h‖ ≤ δ
  /-- their numbers change nearly alike -/
  changes : ∀ (h : start.alive → Fin model.names.signals → ℝ) (z : Number start → ℝ) φ,
    ‖h‖ ≤ M → ‖z‖ ≤ M → ‖φ‖ ≤ R →
      ‖(rateBy (start := alike.state) (h, z) φ : Number start → ℝ) -
        rateBy (start := start) (h, z) φ‖ ≤ δ

/-- **Near colonies do so.** -/
theorem Alike.eventually_answersNear (sound : model.isSound)
    (inRange : InRange limits reach start) (M R : ℝ) {δ : ℝ} (δ_pos : 0 < δ) :
    ∀ᶠ alike in 𝓝 (Alike.self inRange), alike.AnswersNear M R δ := by
  have gives := eventually_all.mpr fun c : Spot start => eventually_norm_sub_le
    (locallyLipschitz_giveAt_alike sound c).continuous (Alike.self inRange) (max M R) δ_pos
  have rates := eventually_norm_sub_le (locallyLipschitz_rateBy_alike sound).continuous
    (Alike.self inRange) (max M R) δ_pos
  filter_upwards [gives, rates] with alike gives rates
  exact ⟨fun c h z φ h_le z_le φ_le => gives c ((h, z), φ) (max_le_max (max_le h_le z_le) φ_le),
    fun h z φ h_le z_le φ_le => rates ((h, z), φ) (max_le_max (max_le h_le z_le) φ_le)⟩

/-- **The cells of a run are those that a `Stirring` asks for**, where the run begins from a near
colony of the same radii, and its clock is nearly right. -/
theorem IsRunBy.stirs (run : IsRunBy record here o behind H G R α D₁ d Δt)
    (same : alike.HasRadii)
    (bounded : Bornology.IsBounded model.device.Ω) (grip_eq : cells.grip = model.grip)
    (stating_eq : cells.stating = model.stating) (rod_eq : cells.rod = rodAt)
    (ζ_eq : cells.ζ = dragAt) (give_eq : cells.give = giveAt)
    (f_eq : cells.f = fun _ y φ h => rateBy (h, y) φ)
    (μ_eq : cells.μ = (model.environment.viscosity : ℚ))
    {M R₀ δ d' : ℝ} (δ_nonneg : 0 ≤ δ) (d_le : d + δ ≤ d') (ends : record.N * Δt ≤ T)
    (begins : ‖record.Z 0 - cells.z 0‖ ≤ d')
    (near : alike.AnswersNear M R₀ δ)
    (within : ∀ t ∈ Icc 0 T, ∀ y, ‖y - cells.z t‖ ≤ cells.r → ‖y‖ ≤ M)
    (within' : ∀ t ∈ Icc 0 T, ∀ h, ‖h - cells.heard t‖ ≤ cells.r → ‖h‖ ≤ M) (M_le : M ≤ R)
    (R₀_le : R₀ ≤ R)
    (ports : ∀ n ≤ record.N, ∃ w ∈ cells.grip.motions model.device, ‖w - cells.u (n * Δt)‖ ≤ d' ∧
      (n < record.N →
        (∀ i ∈ model.stating, model.device.entering i w.fst = broughtAt (here n).1 i) ∧
          ∀ i, |(((model.environment.viscosity : ℚ) : ℝ)⁻¹ • heldAt (here n).1) i -
            cells.P (n * Δt) i| ≤ δ)) :
    cells.IsRun model.environment.device.portAxes g o record.held record.p H G R₀ d' Δt record.N
      record.fed record.U record.Q record.Z record.hear := by
  have d_le' : d ≤ d' := by linarith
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
        Δt • rateBy (start := start) (record.hear n, record.Z n) (record.reads n)‖ ≤ Δt * d' := by
    have own := run.moves n n_lt (fits n_lt close hears) (reads_le.trans R₀_le)
    have rates := near.changes (record.hear n) (record.Z n) (record.reads n)
      (within' _ (time n_lt.le) _ hears) (within _ (time n_lt.le) _ close) reads_le
    generalize rateBy (start := alike.state) (record.hear n, record.Z n) (record.reads n) = v
      at own rates
    generalize rateBy (start := start) (record.hear n, record.Z n) (record.reads n) = v' at rates ⊢
    change ‖v - v'‖ ≤ δ at rates
    have split : record.Z (n + 1) - record.Z n - Δt • v' =
        (record.Z (n + 1) - record.Z n - Δt • v) + Δt • (v - v') := by
      rw [smul_sub]
      abel
    refine (congrArg norm split).trans_le ((norm_add_le _ _).trans ?_)
    rw [norm_smul, Real.norm_of_nonneg run.Δt_pos.le]
    refine (add_le_add own (mul_le_mul_of_nonneg_left rates run.Δt_pos.le)).trans ?_
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left d_le run.Δt_pos.le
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
    starts := run.starts
    gives := by
      rw [give_eq]
      exact given
    idle := run.idle
    balance := fun n n_le => by
      have drags : (fun c => cells.ζ c (record.Z n)) =
          fun c => dragAt (start := alike.state) c (record.Z n) := by
        rw [ζ_eq]
        exact funext fun c => (same.dragAt_eq _ c).symm
      rw [drags, μ_eq, grip_eq]
      exact (run.balance n n_le).mono d_le'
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

/-- **The signals of a run are those that a `Hearing` asks for**, under the same conditions. The
levels in the last step may be off by `Λ`. -/
theorem IsRunBy.sounds (run : IsRunBy record here o behind H G R α D₁ d Δt)
    (same : alike.HasRadii)
    {hearing : Hearing (σ := ℕ) (κ := Fin model.names.signals) cells}
    (spreads_eq : hearing.spreads = spreadsAt) (near_eq : hearing.near = nearAt)
    (releases_eq : hearing.releases = releasesAt) (takes_eq : hearing.takes = takesAt)
    (loses_eq : hearing.loses = losesAt)
    (feed_eq : hearing.feed = fun k j => (model.feed k j : ℝ)) {M δ d' Λ : ℝ} (δ_nonneg : 0 ≤ δ)
    (d_le : d + (Fintype.card start.alive + 1) * δ ≤ d') (d_le₀ : 2 * d ≤ d')
    (small : d ≤ α / 2) (ends : record.N * Δt ≤ T) (near : alike.SoundsNear M δ)
    (within : ∀ t ∈ Icc 0 T, ∀ y, ‖y - cells.z t‖ ≤ cells.r → ‖y‖ ≤ M)
    (within' : ∀ t ∈ Icc 0 T, ∀ h, ‖h - cells.heard t‖ ≤ cells.r → ‖h‖ ≤ M)
    (M_le : M ≤ R)
    (begins : ∀ k,
      g.off model.device o (record.c 0 k) (record.b 0 k) (hearing.p k 0).fst ≤ d')
    (stand : ∀ n < record.N, ‖record.Z n - cells.z (n * Δt)‖ ≤ cells.r → ∀ k i,
      |portsOf alike.state k (here (n + 1)) (record.Z n) i -
        hearing.level k ((n + 1 : ℕ) * Δt) i| ≤
          δ + hearing.rate * ‖record.Z n - cells.z (n * Δt)‖ + if n + 1 = record.N then Λ else 0) :
    ∃ grid D, hearing.IsRun g o behind (α / 2) D₁ d' Λ Δt record.N record.U record.Z record.hear
      record.w record.m record.lam record.c grid D record.ℓ record.b record.over := by
  obtain ⟨grid, D, upwind⟩ := run.exists_upwind small
  have more : 0 ≤ Fintype.card start.alive * δ := by positivity
  have d_le' : d ≤ d' := by linarith
  have d_le₁ : d + δ ≤ d' := by linarith
  have d_le₂ : d + Fintype.card start.alive * δ ≤ d' := by linarith
  have inside : ∀ i, g.fluid i → g.tile o i ⊆ model.device.Ω := by
    obtain ⟨_, laid, _⟩ := run.laid 0 (Nat.zero_le _)
    exact laid.inside
  have time {n : ℕ} (n_le : n ≤ record.N) : (n : ℝ) * Δt ∈ Icc 0 T :=
    ⟨mul_nonneg n.cast_nonneg run.Δt_pos.le, (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr n_le)
      run.Δt_pos.le).trans ends⟩
  have V_pos : 0 < ∏ a, g.h a := Finset.prod_pos fun a _ => run.h_pos a
  have size {n : ℕ} (n_lt : n < record.N) (close : ‖record.Z n - cells.z (n * Δt)‖ ≤ cells.r) :
      ‖record.Z n‖ ≤ R := (within _ (time n_lt.le) _ close).trans M_le
  have fits {n : ℕ} (n_lt : n < record.N) (close : ‖record.Z n - cells.z (n * Δt)‖ ≤ cells.r)
      (hears : ‖record.hear n - cells.heard (n * Δt)‖ ≤ cells.r) : record.Fits R n :=
    ⟨size n_lt close, (within' _ (time n_lt.le) _ hears).trans M_le⟩
  have onto {n : ℕ} (n_lt : n < record.N) (z_le : ‖record.Z n‖ ≤ R)
      (k : Fin model.names.signals) {j : ℕ} {t : g.FluidSite × Direction}
      (t_mem : t ∈ sidesOnto model.device.reservoirs.behind behind j) :
      D n k t.1 t.2 = record.D n k t.1 t.2 := by
    classical
    unfold sidesOnto at t_mem
    obtain ⟨p, there, -⟩ := (Finset.mem_filter.mp t_mem).2
    exact (upwind n n_lt z_le k).2.1 _ _ p there
  have solved (n : ℕ) (n_lt : n < record.N) (close : ‖record.Z n - cells.z (n * Δt)‖ ≤ cells.r)
      (hears : ‖record.hear n - cells.heard (n * Δt)‖ ≤ cells.r) (k : Fin model.names.signals) :
      g.amount model.device (fun i => record.c (n + 1) k i - Δt * (grid n k).rate
        (record.c (n + 1) k) 0 i - (record.c n k i + Δt * (hearing.madeAt g k (record.Z n)
          (record.hear n) (record.m n k) (record.w n) (record.c n k) i +
            ∑ s, sideFeed (D n k i) g.h (g.sideVelocity (record.U n) i)
              (portLevel model.device.reservoirs.behind (record.ℓ n k) (record.b n k))
                (behind i) s)))
        (fun j => record.b (n + 1) k j - Hearing.keptIn Δt (record.over n) j * (record.b n k j -
          Δt * g.tankTakes model.device behind (D n k) (record.U n) (record.c (n + 1) k)
            (record.b n k) j + Δt * (model.device.reservoirs.renewal j * hearing.feed k j))) ≤
          Δt * d' := by
    have h_le := within' _ (time n_lt.le) _ hears
    have z_le := size n_lt close
    have z_le' := within _ (time n_lt.le) _ close
    have taken := sum_abs_taken_le (t := takesAt (start := alike.state) k (record.Z n)
      (record.hear n)) (t' := takesAt (start := start) k (record.Z n) (record.hear n))
      (h := fun j => record.hear n j k) (w := record.w n) (c := record.c n k) V_pos δ_nonneg
        (near.takes k _ _ h_le z_le') (run.w_nonneg n n_lt.le) (run.c_nonneg n n_lt.le k)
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
      rw [(upwind n n_lt z_le k).2.2 i]
      simp only [Record.made, Hearing.madeAt, takes_eq]
      ring
    · have same : g.tankTakes model.device behind (D n k) (record.U n) (record.c (n + 1) k)
          (record.b n k) j = g.tankTakes model.device behind (record.D n k) (record.U n)
            (record.c (n + 1) k) (record.b n k) j := by
        unfold FluidGrid.tankTakes takenFrom
        rw [Finset.sum_congr rfl fun t t_mem => by rw [onto n_lt z_le k t_mem]]
      beta_reduce
      rw [same, feed_eq]
      rfl
  exact ⟨grid, D, {
    backs := run.backs
    begins := begins
    rest := run.rest.trans d_le'
    c_nonneg := fun n n_lt => run.c_nonneg n n_lt.le
    weighs := fun n n_lt _ j => by
      rw [near_eq, ← same.nearAt_eq]
      exact (run.near n n_lt j).mono run.h_pos d_le'
    q_nonneg := run.w_nonneg
    hears := run.hears
    releases := fun n n_lt close hears k i x x_mem => by
      rw [releases_eq]
      exact (abs_sub_le _ _ _).trans ((add_le_add
        (run.releases n n_lt (fits n_lt close hears) k i x x_mem)
        (near.releases k _ _ (within' _ (time n_lt.le) _ hears) (within _ (time n_lt.le) _ close)
          x (inside i i.2 x_mem))).trans d_le₁)
    loses := fun n n_lt close hears k i x x_mem => by
      rw [loses_eq]
      exact (abs_sub_le _ _ _).trans ((add_le_add
        (run.loses n n_lt (fits n_lt close hears) k i x x_mem)
        (near.loses k _ _ (within' _ (time n_lt.le) _ hears) (within _ (time n_lt.le) _ close)
          x (inside i i.2 x_mem))).trans d_le₁)
    carries := fun n n_lt close k => by
      have z_le := size n_lt close
      rw [spreads_eq, ← same.spreadsAt_eq]
      have carries := (upwind n n_lt z_le k).1
      exact { carries with near := fun i s open_side => (carries.near i s open_side).trans d_le₀ }
    levels := fun n n_lt close k i none => by
      have := abs_sub_le (record.ℓ n k i) (portsOf alike.state k (here (n + 1))
        (record.Z n) i) (hearing.level k ((n + 1 : ℕ) * Δt) i)
      have own : |record.ℓ n k i - portsOf alike.state k (here (n + 1))
        (record.Z n) i| ≤ d := run.levels n n_lt (size n_lt close) k i none
      linarith [stand n n_lt close k i]
    spills := fun n n_lt _ j j_mem => ⟨(run.spills n n_lt j j_mem).1,
      (run.spills n n_lt j j_mem).2.trans d_le'⟩
    takes := fun n n_lt close k j j_mem => by
      have z_le := size n_lt close
      rw [Finset.sum_congr rfl fun t t_mem => by rw [onto n_lt z_le k t_mem]]
      exact run.takes n n_lt k j j_mem
    steps := solved }⟩

end MicroSimulator.Model
