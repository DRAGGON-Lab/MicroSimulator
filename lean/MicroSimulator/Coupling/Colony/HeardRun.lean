module

public import MicroSimulator.Coupling.Colony.Hearing /- Hearing -/
public import MicroSimulator.Coupling.Exchange.SpreadMeans /- exists_spread_siteMean_le -/

/-!
# A run of the signals beside a colony

In a step a run releases, takes up, and breaks down each signal at every site by the state of the
cells at the start of the step, `Hearing.IsRun`. What is taken up is that of the concentration at
the start as well, and what is broken down that at the end. The errors of such a step are bounded by
amount: that of what the cells hear, `Hearing.IsRun.norm_hear_sub_le`, and that of what is made of a
signal in a step, `Hearing.IsRun.made_sub_le`.
-/

@[expose] public section

open MeasureTheory Set
open MicroSimulator.Lattice (Direction)
open MicroSimulator.FluidGrid

namespace MicroSimulator

variable {J E C κ σ : Type*} [Fintype J] [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype C]
  [Fintype κ] [DecidableEq σ] {device : Device σ} {kernel : J → Kernel device} {T : ℝ}
  {cells : Stirring J E (C → κ → ℝ) device kernel T} {hearing : Hearing cells}

namespace Hearing

/-- **What a step makes of a signal** at a site: what the cells release there, less what they take
up, in proportion to the concentration at the start of the step. -/
noncomputable def madeAt (hearing : Hearing cells) (g : FluidGrid ℝ) (k : κ) (y : E)
    (h : C → κ → ℝ) (m : g.FluidSite → ℝ) (q : C → g.FluidSite → ℝ) (c : g.FluidSite → ℝ)
    (i : g.FluidSite) : ℝ :=
  m i - (∑ j, hearing.takes k y h j / h j k * (q j i / ∏ a, g.h a)) * c i

/-- **A run of the signals** over `N` steps of length `Δt`, with errors of at most `d`, beside cells
with the states `Z n`, in the velocities `U n`. The cells weigh the sites by `q n` and hear
`hear n`. The release is `m n`, the loss `lam n`, the levels at the ports
`ℓ n`, and the concentrations are `c n`. In the last step the levels may be off by `Λ` besides,
since the schedule of a port may jump there. -/
structure IsRun (hearing : Hearing cells) (g : FluidGrid ℝ) (o : ℝ³)
    (behind : g.FluidSite → Direction → Behind g.FluidSite σ) (α D₁ d Λ Δt : ℝ) (N : ℕ)
    (U : ℕ → g.shape.Face → ℝ) (Z : ℕ → E) (hear : ℕ → C → κ → ℝ) (q : ℕ → C → g.FluidSite → ℝ)
    (m lam c : ℕ → κ → g.FluidSite → ℝ) (grid : ℕ → κ → TransportGrid g.FluidSite)
    (D : ℕ → κ → g.FluidSite → Direction → ℝ) (ℓ : ℕ → κ → σ → ℝ) : Prop where
  /-- what lies behind a side is what the device has there -/
  backs : g.Backs o device behind
  /-- the signals begin near those of the model -/
  begins : ∀ k, (∏ a, g.h a) * ∑ i : g.FluidSite, |c 0 k i - g.siteMean o (hearing.p k 0).fst i| ≤ d
  /-- no concentration is negative -/
  c_nonneg : ∀ n < N, ∀ k i, 0 ≤ c n k i
  /-- the cells weigh the sites by their weights -/
  weighs : ∀ n ≤ N, ‖Z n - cells.z (n * Δt)‖ ≤ cells.r → ∀ j,
    g.Weighs o device (hearing.near j (Z n)) d (q n j)
  /-- no weight is negative -/
  q_nonneg : ∀ n ≤ N, ∀ j i, 0 ≤ q n j i
  /-- they hear by these weights -/
  hears : ∀ n ≤ N, ∀ j k, hear n j k = ∑ i, q n j i * c n k i
  /-- they release what their state and what they hear asks -/
  releases : ∀ n < N, ‖Z n - cells.z (n * Δt)‖ ≤ cells.r →
    ‖hear n - cells.heard (n * Δt)‖ ≤ cells.r → ∀ k (i : g.FluidSite), ∀ x ∈ g.tile o i,
    |m n k i - hearing.releases k (Z n) (hear n) x| ≤ d
  /-- so do they break down -/
  loses : ∀ n < N, ‖Z n - cells.z (n * Δt)‖ ≤ cells.r →
    ‖hear n - cells.heard (n * Δt)‖ ≤ cells.r → ∀ k (i : g.FluidSite), ∀ x ∈ g.tile o i,
    |lam n k i - hearing.loses k (Z n) (hear n) x| ≤ d
  /-- the flow carries each signal, which diffuses among the cells -/
  carries : ∀ n < N, ‖Z n - cells.z (n * Δt)‖ ≤ cells.r → ∀ k,
    g.IsCarrying o behind (hearing.spreads k (Z n)) α D₁ d (grid n k) (D n k) (U n) (lam n k)
  /-- the ports have nearly their levels, which may follow the cells through the flow -/
  levels : ∀ n < N, ‖Z n - cells.z (n * Δt)‖ ≤ cells.r → ∀ k p,
    |ℓ n k p - hearing.level k ((n + 1 : ℕ) * Δt) p| ≤
      d + hearing.rate * ‖Z n - cells.z (n * Δt)‖ + if n + 1 = N then Λ else 0
  /-- each step is solved but for a small amount -/
  steps : ∀ n < N, ‖Z n - cells.z (n * Δt)‖ ≤ cells.r →
    ‖hear n - cells.heard (n * Δt)‖ ≤ cells.r → ∀ k, (∏ a, g.h a) * ∑ i, |c (n + 1) k i -
    Δt * (grid n k).rate (c (n + 1) k) 0 i - (c n k i + Δt * (hearing.madeAt g k (Z n) (hear n)
      (m n k) (q n) (c n k) i + ∑ s, sideFeed (D n k i) g.h (g.sideVelocity (U n) i)
        (ℓ n k) (behind i) s))| ≤ Δt * d

namespace IsRun

variable {g : FluidGrid ℝ} {o : ℝ³} {behind : g.FluidSite → Direction → Behind g.FluidSite σ}
  {α D₁ d Λ Δt : ℝ} {N : ℕ} {U : ℕ → g.shape.Face → ℝ} {Z : ℕ → E} {hear : ℕ → C → κ → ℝ}
  {q : ℕ → C → g.FluidSite → ℝ} {m lam c : ℕ → κ → g.FluidSite → ℝ}
  {grid : ℕ → κ → TransportGrid g.FluidSite} {D : ℕ → κ → g.FluidSite → Direction → ℝ}
  {ℓ : ℕ → κ → σ → ℝ}

/-- A step carries a signal by a diffusivity near that of the model. -/
theorem carries_near (run : hearing.IsRun g o behind α D₁ d Λ Δt N U Z hear q m lam c grid D ℓ)
    (h_pos : ∀ a, 0 < g.h a) (inside : ∀ t, g.fluid t → g.tile o t ⊆ device.Ω) {n : ℕ}
    (n_lt : n < N) (t_mem : (n : ℝ) * Δt ∈ Icc 0 T)
    (near : ‖Z n - cells.z (n * Δt)‖ ≤ cells.r) (k : κ) :
    g.IsCarrying o behind (hearing.spreads k (cells.z (n * Δt))) α D₁
      (d + hearing.rate * ‖Z n - cells.z (n * Δt)‖) (grid n k) (D n k) (U n) (lam n k) where
  __ := run.carries n n_lt near k
  near i s open_side := (abs_sub_le _ (hearing.spreads k (Z n) _) _).trans
    (add_le_add ((run.carries n n_lt near k).near i s open_side)
      (hearing.spreads_follow k _ t_mem _ near _
        (closure_mono (inside i i.2) (onFace_sideOf_mem h_pos i s middle))))

/-- **How far a signal is off** at a step, by amount. -/
noncomputable def offBy (hearing : Hearing cells) (g : FluidGrid ℝ) (o : ℝ³) (t : ℝ) (k : κ)
    (c : g.FluidSite → ℝ) : ℝ :=
  ∫ x in g.filled o, |g.spread o c x - (hearing.p k t).fst x|

/-- It is no negative amount. -/
theorem offBy_nonneg (t : ℝ) (k : κ) (c : g.FluidSite → ℝ) : 0 ≤ offBy hearing g o t k c :=
  integral_nonneg fun _ => abs_nonneg _

omit [DecidableEq σ] in
/-- The weight of a site as a concentration is that of the cell. -/
private theorem abs_weight_sub_le {w : ℝ³ → ℝ} {p : g.FluidSite → ℝ}
    (weighs : g.Weighs o device w d p) (h_pos : ∀ a, 0 < g.h a) {i : g.FluidSite} {x : ℝ³}
    (x_mem : x ∈ g.tile o i) : |p i / (∏ a, g.h a) - w x| ≤ d := by
  have V_pos : 0 < ∏ a, g.h a := Finset.prod_pos fun a _ => h_pos a
  have near := weighs.near i x x_mem
  have same : p i / (∏ a, g.h a) - w x = (p i - (∏ a, g.h a) * w x) / ∏ a, g.h a := by
    field_simp
  rw [same, abs_div, abs_of_pos V_pos, div_le_iff₀ V_pos, mul_comm d]
  exact near

/-- The product of two fields that a grid holds is the field of the products. -/
private theorem spread_mul (h_pos : ∀ a, 0 < g.h a) (y y' : g.FluidSite → ℝ) {x : ℝ³}
    (x_mem : x ∈ g.filled o) :
    g.spread o y x * g.spread o y' x = g.spread o (fun i => y i * y' i) x := by
  obtain ⟨i, x_mem⟩ := mem_iUnion.mp x_mem
  rw [spread_eq h_pos x_mem, spread_eq h_pos x_mem, spread_eq h_pos x_mem]

omit [DecidableEq σ] in
/-- The mean of a field and of the product of another with one that the grid holds. -/
private theorem siteMean_add_spread_mul (h_pos : ∀ a, 0 < g.h a) {f φ : ℝ³ → ℝ}
    (f_int : IntegrableOn f (g.filled o)) (φ_int : IntegrableOn φ (g.filled o))
    (y : g.FluidSite → ℝ) (i : g.FluidSite) :
    g.siteMean o (fun x => f x + g.spread o y x * φ x) i =
      g.siteMean o f i + y i * g.siteMean o φ i := by
  have part := subset_iUnion (fun i : g.FluidSite => g.tile o i) i
  have scaled := siteMean_const_mul (g := g) (o := o) (f := φ) (y i) i.1
  have added := siteMean_add (g := g) (o := o) (f := f) (f' := fun x => y i * φ x) i.1
    (f_int.mono_set part) ((φ_int.mono_set part).const_mul _)
  rw [← scaled, ← added]
  have same : ∫ x in g.tile o i.1, (f x + g.spread o y x * φ x) =
      ∫ x in g.tile o i.1, (f x + y i * φ x) :=
    setIntegral_congr_fun isOpen_boxRegion.measurableSet fun x x_mem => by
      simp only [spread_eq h_pos x_mem]
  rw [siteMean, siteMean, setAverage_eq, setAverage_eq, same]

/-- **What the cells of a run hear** is off by as much as their state and the signals. -/
theorem norm_hear_sub_le (run : hearing.IsRun g o behind α D₁ d Λ Δt N U Z hear q m lam c grid D ℓ)
    (alone : device.reservoirs = .none device.port) (bounded : Bornology.IsBounded device.Ω)
    (h_pos : ∀ a, 0 < g.h a) (inside : ∀ t, g.fluid t → g.tile o t ⊆ device.Ω) (d_nonneg : 0 ≤ d)
    (d_le : d ≤ 1) {n : ℕ} (n_le : n ≤ N) (t_mem : (n : ℝ) * Δt ∈ Icc 0 T)
    (near : ‖Z n - cells.z (n * Δt)‖ ≤ cells.r) :
    ‖hear n - cells.heard (n * Δt)‖ ≤
      (hearing.rate + 1) * (∑ k, offBy hearing g o (n * Δt) k (c n k)) +
        (hearing.rate * ‖Z n - cells.z (n * Δt)‖ + d) * hearing.most * volume.real device.Ω +
          hearing.rate * hearing.most * d := by
  have L_nonneg := hearing.rate_nonneg
  have M_nonneg := hearing.most_nonneg
  have V_pos : 0 < ∏ a, g.h a := Finset.prod_pos fun a _ => h_pos a
  have off_nonneg (k : κ) := offBy_nonneg (hearing := hearing) (o := o) (n * Δt) k (c n k)
  have sum_nonneg : 0 ≤ ∑ k, offBy hearing g o (n * Δt) k (c n k) :=
    Finset.sum_nonneg fun k _ => off_nonneg k
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun j =>
    (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun k => ?_
  have weighs := run.weighs n n_le near j
  let w (i : g.FluidSite) : ℝ := q n j i / ∏ a, g.h a
  have product : ∀ x ∈ g.filled o, g.spread o w x * g.spread o (c n k) x =
      g.spread o (fun i => w i * c n k i) x := fun x x_mem => spread_mul h_pos _ _ x_mem
  have total : hear n j k = ∫ x in g.filled o, g.spread o w x * g.spread o (c n k) x := by
    rw [setIntegral_congr_fun measurableSet_filled product, run.hears n n_le j k,
      ← sum_eq_integral_spread h_pos (fun y => y) continuous_id, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [w]
    field_simp
  have off := hearing.abs_heard_sub_le (k := k) (i := j) (w := g.spread o w)
    (c := g.spread o (c n k)) alone bounded t_mem (measurableSet_filled (g := g) (o := o))
    (filled_subset inside) d_nonneg d_le near (fun x x_mem => by
      obtain ⟨i, x_mem⟩ := mem_iUnion.mp x_mem
      rw [spread_eq h_pos x_mem]
      exact abs_weight_sub_le weighs h_pos x_mem) (integrableOn_spread h_pos)
    ((integrableOn_spread h_pos).congr_fun (fun x x_mem => (product x x_mem).symm)
      measurableSet_filled)
  rw [← total] at off
  have one : offBy hearing g o (n * Δt) k (c n k) ≤
      ∑ k, offBy hearing g o (n * Δt) k (c n k) :=
    Finset.single_le_sum (fun k _ => off_nonneg k) (Finset.mem_univ k)
  have two := mul_le_mul_of_nonneg_left one (by positivity : 0 ≤ hearing.rate + 1)
  have three := mul_le_mul_of_nonneg_left weighs.rest
    (by positivity : 0 ≤ hearing.rate * hearing.most)
  refine off.trans ?_
  change _ * offBy hearing g o (n * Δt) k (c n k) + _ + _ * volume.real (device.Ω \ g.filled o) ≤ _
  change _ * volume.real (device.Ω \ g.filled o) ≤ _ at three
  linarith

/-- **What a step makes of a signal** is what the model makes of it over the step, where the loss
acts on a field `φ` near the signal. It is off by as much as the state, what is heard, and the
signal are, and by a small amount `ω`, by which the model may change over the step. -/
theorem made_sub_le (run : hearing.IsRun g o behind α D₁ d Λ Δt N U Z hear q m lam c grid D ℓ)
    (alone : device.reservoirs = .none device.port) (bounded : Bornology.IsBounded device.Ω)
    {K : ℝ} (made : ∀ {k : κ} {t : ℝ}, t ∈ Icc 0 T →
      ∀ {G : Set ℝ³}, MeasurableSet G → G ⊆ device.Ω → ∀ {d : ℝ}, 0 ≤ d → d ≤ 1 →
        ∀ {y : E} {h : C → κ → ℝ}, ‖y - cells.z t‖ ≤ cells.r → 0 ≤ h →
          ‖h - cells.heard t‖ ≤ cells.r → ∀ {m ℓ c φ : ℝ³ → ℝ} {w : C → ℝ³ → ℝ},
            IntegrableOn c G → IntegrableOn φ G →
            (∀ x ∈ G, |m x - hearing.releases k y h x| ≤ d ∧
              |ℓ x - hearing.loses k y h x| ≤ d ∧ 0 ≤ ℓ x ∧
                ∀ i, |w i x - hearing.near i y x| ≤ d ∧ 0 ≤ w i x) →
            ∫ x in G, |madeBy m (fun i => hearing.takes k y h i / h i k) w c ℓ φ x -
              (hearing.drive k t).fst x| ≤ K * (‖y - cells.z t‖ + ‖h - cells.heard t‖ + d +
                (∫ x in G, |c x - (hearing.p k t).fst x|) +
                  ∫ x in G, |φ x - (hearing.p k t).fst x|))
    (h_pos : ∀ a, 0 < g.h a) (inside : ∀ t, g.fluid t → g.tile o t ⊆ device.Ω) (d_nonneg : 0 ≤ d)
    (d_le : d ≤ 1) {n : ℕ} (n_lt : n < N) (t_mem : (n : ℝ) * Δt ∈ Icc 0 T)
    (near : ‖Z n - cells.z (n * Δt)‖ ≤ cells.r)
    (hears : ‖hear n - cells.heard (n * Δt)‖ ≤ cells.r) {φ : ℝ³ → ℝ} (continuous : Continuous φ)
    {whole : device.SoluteField} {ω : ℝ} (k : κ)
    (steady : ∫ x in device.Ω, |(hearing.drive k (n * Δt)).fst x - whole.fst x| ≤ ω) :
    (∏ a, g.h a) * ∑ i, |hearing.madeAt g k (Z n) (hear n) (m n k) (q n) (c n k) i -
      (g.siteMean o whole.fst i + lam n k i * g.siteMean o φ i)| ≤
        K * (‖Z n - cells.z (n * Δt)‖ + ‖hear n - cells.heard (n * Δt)‖ + d +
          offBy hearing g o (n * Δt) k (c n k) +
            ∫ x in g.filled o, |φ x - (hearing.p k (n * Δt)).fst x|) + ω := by
  have := device.isFiniteMeasure_volume bounded
  have V_pos : 0 < ∏ a, g.h a := Finset.prod_pos fun a _ => h_pos a
  have restrict : volume.restrict (g.filled o) ≤ volume.restrict device.Ω :=
    Measure.restrict_mono (filled_subset inside) le_rfl
  have field (F : device.SoluteField) : IntegrableOn F.fst device.Ω :=
    (memLp_one_iff_integrable.mp (memLp_one F.fst)).mono_measure
      (device.volume_eq_of_alone alone).ge
  have φ_int : IntegrableOn φ (g.filled o) :=
    (continuous.continuousOn.integrableOn_compact bounded.isCompact_closure).mono_set
      ((filled_subset inside).trans subset_closure)
  have carries := run.carries n n_lt near k
  have hear_nonneg : 0 ≤ hear n := fun j k => by
    rw [run.hears n n_lt.le j k]
    exact Finset.sum_nonneg fun i _ =>
      mul_nonneg (run.q_nonneg n n_lt.le j i) (run.c_nonneg n n_lt k i)
  have here := made (k := k) t_mem (measurableSet_filled (g := g) (o := o)) (filled_subset inside)
    d_nonneg d_le near hear_nonneg hears (m := g.spread o (m n k)) (ℓ := g.spread o (lam n k))
    (c := g.spread o (c n k)) (φ := φ) (w := fun j => g.spread o fun i => q n j i / ∏ a, g.h a)
    (integrableOn_spread h_pos) φ_int fun x x_mem => by
      obtain ⟨i, x_mem⟩ := mem_iUnion.mp x_mem
      simp only [spread_eq h_pos x_mem]
      exact ⟨run.releases n n_lt near hears k i x x_mem, run.loses n n_lt near hears k i x x_mem,
        carries.lam_nonneg i, fun j => ⟨abs_weight_sub_le (run.weighs n n_lt.le near j) h_pos x_mem,
          div_nonneg (run.q_nonneg n n_lt.le j i) V_pos.le⟩⟩
  set F : ℝ³ → ℝ := madeBy (g.spread o (m n k)) (fun i => hearing.takes k (Z n) (hear n) i /
    hear n i k) (fun j => g.spread o fun i => q n j i / ∏ a, g.h a) (g.spread o (c n k))
      (g.spread o (lam n k)) φ with F_eq
  set y : g.FluidSite → ℝ := hearing.madeAt g k (Z n) (hear n) (m n k) (q n) (c n k)
  let f (x : ℝ³) : ℝ := whole.fst x + g.spread o (lam n k) x * φ x
  have lost : IntegrableOn (fun x => g.spread o (lam n k) x * φ x) (g.filled o) :=
    φ_int.bdd_mul (c := ∑ i, |lam n k i|) measurable_spread.aestronglyMeasurable
      (.of_forall abs_spread_le)
  have whole_int := (field whole).mono_set (filled_subset (o := o) inside)
  have f_int : IntegrableOn f (g.filled o) := whole_int.add lost
  have means (i : g.FluidSite) :
      g.siteMean o f i = g.siteMean o whole.fst i + lam n k i * g.siteMean o φ i :=
    siteMean_add_spread_mul h_pos whole_int φ_int (lam n k) i
  have agrees : ∀ x ∈ g.filled o, g.spread o y x - f x = F x - whole.fst x := by
    intro x x_mem
    obtain ⟨i, x_mem⟩ := mem_iUnion.mp x_mem
    simp only [F, f, madeBy, spread_eq h_pos x_mem, y, madeAt]
    ring
  have F_int : IntegrableOn (fun x => F x - whole.fst x) (g.filled o) :=
    ((integrableOn_spread h_pos).sub f_int).congr_fun agrees measurableSet_filled
  have drive_int := (field (hearing.drive k (n * Δt))).mono_set (filled_subset (o := o) inside)
  have one : IntegrableOn (fun x => |F x - (hearing.drive k (n * Δt)).fst x|) (g.filled o) := by
    have : IntegrableOn (fun x => F x - (hearing.drive k (n * Δt)).fst x) (g.filled o) :=
      ((F_int.add whole_int).sub drive_int).congr_fun (fun x _ => by simp) measurableSet_filled
    exact this.abs
  have two : IntegrableOn (fun x => |(hearing.drive k (n * Δt)).fst x - whole.fst x|)
      device.Ω := ((field _).sub (field _)).abs
  have two' := two.mono_set (filled_subset (o := o) inside)
  have small : ∫ x in g.filled o, |(hearing.drive k (n * Δt)).fst x - whole.fst x| ≤ ω :=
    (integral_mono_measure restrict (.of_forall fun _ => abs_nonneg _) two).trans steady
  have sites := sum_abs_sub_siteMean_le (y := y) h_pos f_int
  simp only [means] at sites
  refine sites.trans ?_
  rw [setIntegral_congr_fun (g := fun x => |F x - whole.fst x|) measurableSet_filled
    fun x x_mem => congrArg abs (agrees x x_mem)]
  refine (integral_mono F_int.abs (one.add two') fun x => abs_sub_le _ _ _).trans ?_
  simp only [Pi.add_apply]
  rw [integral_add one two']
  exact add_le_add here small

/-- **What a step adds to the difference of two runs** by amount is what they are made by besides,
over the time of the step. -/
theorem amount_step_le (run : hearing.IsRun g o behind α D₁ d Λ Δt N U Z hear q m lam c grid D ℓ)
    (h_pos : ∀ a, 0 < g.h a) (Δt_nonneg : 0 ≤ Δt) {n : ℕ} (n_lt : n < N)
    (near : ‖Z n - cells.z (n * Δt)‖ ≤ cells.r)
    (hears : ‖hear n - cells.heard (n * Δt)‖ ≤ cells.r) (k : κ)
    {f C₀ C₁ : g.FluidSite → ℝ} (step : (grid n k).IsBackwardEuler Δt C₀ (fun i => f i +
      ∑ s, sideFeed (D n k i) g.h (g.sideVelocity (U n) i)
        (ℓ n k) (behind i) s) C₁) :
    (∏ a, g.h a) * ∑ i, |c (n + 1) k i - C₁ i| ≤ (∏ a, g.h a) * ∑ i, |c n k i - C₀ i| +
      Δt * ((∏ a, g.h a) * ∑ i, |hearing.madeAt g k (Z n) (hear n) (m n k) (q n) (c n k) i -
        f i| + d) := by
  have V_nonneg : 0 ≤ ∏ a, g.h a := Finset.prod_nonneg fun a _ => (h_pos a).le
  have linear (i : g.FluidSite) : (grid n k).rate (fun i => c (n + 1) k i - C₁ i) 0 i =
      (grid n k).rate (c (n + 1) k) 0 i - (grid n k).rate C₁ 0 i := by
    simp only [TransportGrid.rate_eq, Pi.zero_apply, mul_sub, Finset.sum_sub_distrib]
    ring
  have kept := mul_le_mul_of_nonneg_left ((grid n k).sum_abs_le_of_step
    (e := fun i => c (n + 1) k i - C₁ i) Δt_nonneg fun _ => rfl) V_nonneg
  refine kept.trans ?_
  let e (i : g.FluidSite) : ℝ := c (n + 1) k i - Δt * (grid n k).rate (c (n + 1) k) 0 i -
    (c n k i + Δt * (hearing.madeAt g k (Z n) (hear n) (m n k) (q n) (c n k) i +
      ∑ s, sideFeed (D n k i) g.h (g.sideVelocity (U n) i)
        (ℓ n k) (behind i) s))
  have each (i : g.FluidSite) : |c (n + 1) k i - C₁ i -
      Δt * (grid n k).rate (fun i => c (n + 1) k i - C₁ i) 0 i| ≤ |c n k i - C₀ i| +
        Δt * |hearing.madeAt g k (Z n) (hear n) (m n k) (q n) (c n k) i - f i| + |e i| := by
    have split : c (n + 1) k i - C₁ i - Δt * (grid n k).rate (fun i => c (n + 1) k i - C₁ i) 0 i =
        (c n k i - C₀ i) +
          Δt * (hearing.madeAt g k (Z n) (hear n) (m n k) (q n) (c n k) i - f i) + e i := by
      rw [linear i]
      simp only [e]
      linarith [step i]
    rw [split]
    refine (abs_add_three _ _ _).trans_eq ?_
    rw [abs_mul, abs_of_nonneg Δt_nonneg]
  have sums := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => each i)
    V_nonneg
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at sums
  have small : (∏ a, g.h a) * ∑ i, |e i| ≤ Δt * d := run.steps n n_lt near hears k
  linarith

/-- **How far a signal is off** by amount, where the numbers `C` are near the means of a field `φ`
in the mean square, and this field is near the signal. -/
theorem offBy_le (alone : device.reservoirs = .none device.port)
    (bounded : Bornology.IsBounded device.Ω) (h_pos : ∀ a, 0 < g.h a)
    (inside : ∀ t, g.fluid t → g.tile o t ⊆ device.Ω) {φ : ℝ³ → ℝ} (continuous : Continuous φ)
    {t ν : ℝ} (k : κ) (near : ∫ x in device.Ω, |φ x - (hearing.p k t).fst x| ≤ ν)
    (back : ∫ x in g.filled o, |g.spread o (fun i => g.siteMean o (hearing.p k t).fst i) x -
      (hearing.p k t).fst x| ≤ ν) (y C' : g.FluidSite → ℝ) :
    offBy hearing g o t k y ≤ (∏ a, g.h a) * ∑ i, |y i - C' i| + √(volume.real device.Ω) *
      √((∏ a, g.h a) * ∑ i, (C' i - g.siteMean o φ i) ^ 2) + 4 * ν := by
  have V_nonneg : 0 ≤ ∏ a, g.h a := Finset.prod_nonneg fun a _ => (h_pos a).le
  have finite : volume device.Ω ≠ ⊤ := bounded.measure_lt_top.ne
  have restrict : volume.restrict (g.filled o) ≤ volume.restrict device.Ω :=
    Measure.restrict_mono (filled_subset inside) le_rfl
  have p_int := hearing.integrable_p alone bounded t k
  have p_int' := p_int.mono_set (filled_subset (o := o) inside)
  have φ_int : IntegrableOn φ device.Ω :=
    (continuous.continuousOn.integrableOn_compact bounded.isCompact_closure).mono_set
      subset_closure
  have φ_int' := φ_int.mono_set (filled_subset (o := o) inside)
  have near' : ∫ x in g.filled o, |φ x - (hearing.p k t).fst x| ≤ ν :=
    (integral_mono_measure restrict (.of_forall fun _ => abs_nonneg _)
      (φ_int.sub p_int).abs).trans near
  let mean (i : g.FluidSite) : ℝ := g.siteMean o φ i
  have returned : ∫ x in g.filled o, |g.spread o mean x - φ x| ≤ 3 * ν := by
    have := integral_abs_spread_siteMean_sub_le h_pos φ_int' p_int'
    simp only [mean]
    linarith
  -- the numbers against the means
  have numbers : ∫ x in g.filled o, |g.spread o y x - g.spread o mean x| ≤
      (∏ a, g.h a) * ∑ i, |y i - C' i| + (∏ a, g.h a) * ∑ i, |C' i - mean i| := by
    simp only [← spread_sub]
    rw [← sum_eq_integral_spread h_pos (fun y => |y|) continuous_abs, ← mul_add,
      ← Finset.sum_add_distrib]
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => abs_sub_le _ _ _) V_nonneg
  have volume_eq : (∏ a, g.h a) * (Fintype.card g.FluidSite : ℝ) = volume.real (g.filled o) := by
    have := sum_eq_integral_spread (o := o) (y := (0 : g.FluidSite → ℝ)) h_pos (fun _ => 1)
      continuous_const
    simpa using this
  have cauchy : (∏ a, g.h a) * ∑ i, |C' i - mean i| ≤ √(volume.real device.Ω) *
      √((∏ a, g.h a) * ∑ i, (C' i - mean i) ^ 2) := by
    rw [← Real.sqrt_mul measureReal_nonneg]
    refine Real.le_sqrt_of_sq_le ?_
    have squares := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i => |C' i - mean i|)
    simp only [sq_abs, Finset.card_univ] at squares
    have less : (∏ a, g.h a) * (Fintype.card g.FluidSite : ℝ) ≤ volume.real device.Ω :=
      volume_eq.trans_le (measureReal_mono (filled_subset inside) finite)
    have sum_nonneg : 0 ≤ (∏ a, g.h a) * ∑ i, (C' i - mean i) ^ 2 :=
      mul_nonneg V_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have one := mul_le_mul_of_nonneg_left squares (sq_nonneg (∏ a, g.h a))
    have two := mul_le_mul_of_nonneg_right less sum_nonneg
    linarith
  have a_int : IntegrableOn (fun x => |g.spread o y x - g.spread o mean x|) (g.filled o) :=
    ((integrableOn_spread h_pos).sub (integrableOn_spread h_pos)).abs
  have b_int : IntegrableOn (fun x => |g.spread o mean x - φ x|) (g.filled o) :=
    ((integrableOn_spread h_pos).sub φ_int').abs
  have c_int : IntegrableOn (fun x => |φ x - (hearing.p k t).fst x|) (g.filled o) :=
    (φ_int'.sub p_int').abs
  have ab_int : IntegrableOn (fun x => |g.spread o y x - g.spread o mean x| +
      |g.spread o mean x - φ x|) (g.filled o) := a_int.add b_int
  have whole : offBy hearing g o t k y ≤ (∫ x in g.filled o,
      |g.spread o y x - g.spread o mean x|) + (∫ x in g.filled o, |g.spread o mean x - φ x|) +
        ∫ x in g.filled o, |φ x - (hearing.p k t).fst x| := by
    rw [← integral_add a_int b_int, ← integral_add ab_int c_int]
    refine integral_mono_of_nonneg (.of_forall fun _ => abs_nonneg _) (ab_int.add c_int)
      (.of_forall fun x => ?_)
    refine (abs_sub_le _ (φ x) _).trans (add_le_add_left (abs_sub_le _ _ _) _)
  linarith

end IsRun

end Hearing

end MicroSimulator
