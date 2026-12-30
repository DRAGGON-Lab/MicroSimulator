module

public import MicroSimulator.Coupling.Colony.Hearing /- Hearing -/
public import MicroSimulator.Coupling.Corners.Passing /- passesOnto -/
public import MicroSimulator.Coupling.Exchange.SpreadMeans /- exists_spread_siteMean_le -/
public import MicroSimulator.Transport.Scheme.Levels /- sum_abs_sub_le_of_exchange -/

/-!
# A run of the signals beside a colony

In a step a run releases, takes up, and breaks down each signal at every site by the state of the
cells at the start of the step, `Hearing.IsRun`. What is taken up is that of the concentration at
the start as well, and what is broken down that at the end. A reservoir gives the sites at its ports
what enters there, is fed, and runs over by what the velocities bring into it. The errors of such a
step are bounded by amount: that of what the cells hear, `Hearing.IsRun.norm_hear_sub_le`, that of
what is made of a signal at the sites, `Hearing.IsRun.made_sub_le`, and that of what a reservoir is
given and loses, `Hearing.IsRun.tanks_le`.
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

/-- The share of its level that a reservoir keeps in a step, while it runs over at the rate `x`. -/
noncomputable def keptIn (Δt : ℝ) (x : ℕ → ℝ) (j : ℕ) : ℝ := Real.exp (-(Δt * x j))

/-- **What a reservoir loses to the sites** in a step, by its volume and per time. -/
noncomputable abbrev _root_.MicroSimulator.FluidGrid.tankTakes (g : FluidGrid ℝ)
    (device : Device σ) (behind : g.FluidSite → Direction → Behind g.FluidSite σ)
    (D : g.FluidSite → Direction → ℝ) (U : g.shape.Face → ℝ) (c : g.FluidSite → ℝ) (b : ℕ → ℝ)
    (j : ℕ) : ℝ :=
  takenFrom device.reservoirs.behind behind (fun j => device.reservoirs.size j) (∏ a, g.h a) D g.h
    (g.sideVelocity U) c b j

/-- **A run of the signals** over `N` steps of length `Δt`, with errors of at most `d`, beside cells
with the states `Z n`, in the velocities `U n`. The cells weigh the sites by `q n` and hear `hear
n`. The release is `m n`, the loss `lam n`, the levels at the ports without a reservoir are `ℓ n`,
those in the reservoirs `b n`, and the concentrations are `c n`. A reservoir runs over at the rate
`over n`. The levels follow the flow among the cells, so they may be off by `Λ` times the errors
that the cells have had so far. So may what the cells break down and how they slow what diffuses,
which a run may take from a few steps before. The solves of a run find this flow only in time, and
what it takes from before may be older than its cells, so at the step `n` these may be off by `Λ θⁿ`
besides. In the last step the levels may be off by `Λ`, since
the schedule of a port may jump there. A flux `extra` may pass between the sites where the flow is
fast on the scale of the grid, no more than the flow carries of a concentration `top`. -/
structure IsRun (hearing : Hearing cells) (g : FluidGrid ℝ) (o : ℝ³)
    (behind : g.FluidSite → Direction → Behind g.FluidSite σ) (α D₁ top d Λ θ Δt : ℝ) (N : ℕ)
    (U : ℕ → g.shape.Face → ℝ) (Z : ℕ → E) (hear : ℕ → C → κ → ℝ) (q : ℕ → C → g.FluidSite → ℝ)
    (m lam c : ℕ → κ → g.FluidSite → ℝ) (grid : ℕ → κ → TransportGrid g.FluidSite)
    (D extra : ℕ → κ → g.FluidSite → Direction → ℝ) (ℓ : ℕ → κ → σ → ℝ)
    (b : ℕ → κ → ℕ → ℝ) (over : ℕ → ℕ → ℝ) : Prop where
  /-- what lies behind a side is what the device has there -/
  backs : g.Backs o device behind
  /-- the signals begin near those of the model -/
  begins : ∀ k, g.amount device (fun i => c 0 k i - g.siteMean o (hearing.p k 0).fst i)
    (fun j => b 0 k j - (hearing.p k 0).fst (device.reservoirs.mouth j)) ≤ d
  /-- the sites fill the device -/
  rest : volume.real (device.Ω \ g.filled o) ≤ d
  /-- no concentration is negative, as long as the run is near the model -/
  c_nonneg : ∀ n < N, (∀ i < n, ‖Z i - cells.z (i * Δt)‖ ≤ cells.r ∧
    ‖hear i - cells.heard (i * Δt)‖ ≤ cells.r) → ∀ k i, 0 ≤ c n k i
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
  /-- so do they break down, or as it asked a few steps before -/
  loses : ∀ n < N, (∀ i ≤ n, ‖Z i - cells.z (i * Δt)‖ ≤ cells.r ∧
    ‖hear i - cells.heard (i * Δt)‖ ≤ cells.r) → ∀ k (i : g.FluidSite), ∀ x ∈ g.tile o i,
    |lam n k i - hearing.loses k (Z n) (hear n) x| ≤
      d + Λ * (partialSups (fun i : ℕ => ‖Z i - cells.z (i * Δt)‖) n +
        partialSups (fun i : ℕ => ‖hear i - cells.heard (i * Δt)‖) n) + Λ * θ ^ n
  /-- the flow carries each signal, which diffuses among the cells as they are or were -/
  carries : ∀ n < N, (∀ i ≤ n, ‖Z i - cells.z (i * Δt)‖ ≤ cells.r) → ∀ k,
    g.IsCarrying o behind (hearing.spreads k (Z n)) α D₁
      (d + Λ * partialSups (fun i : ℕ => ‖Z i - cells.z (i * Δt)‖) n + Λ * θ ^ n) (grid n k)
        (D n k) (U n) (lam n k)
  /-- besides, a flux may pass between the sites -/
  passes : ∀ n < N, (∀ i ≤ n, ‖Z i - cells.z (i * Δt)‖ ≤ cells.r ∧
    ‖hear i - cells.heard (i * Δt)‖ ≤ cells.r) → ∀ k, IsBetween behind (extra n k)
  /-- but only where the flow is fast on the scale of the grid, and as the flow carries a
  concentration of at most `top` -/
  slight : ∀ n < N, (∀ i ≤ n, ‖Z i - cells.z (i * Δt)‖ ≤ cells.r ∧
    ‖hear i - cells.heard (i * Δt)‖ ≤ cells.r) → ∀ k i s, extra n k i s = 0 ∨
      1 ≤ g.sideVelocity (U n) i s ^ 2 * g.h s.1 ∧
        |extra n k i s| ≤ top * |g.sideVelocity (U n) i s|
  /-- the ports have nearly their levels, which may follow the cells through the flow -/
  levels : ∀ n < N, (∀ i ≤ n, ‖Z i - cells.z (i * Δt)‖ ≤ cells.r ∧
    ‖hear i - cells.heard (i * Δt)‖ ≤ cells.r) → ∀ k p, device.reservoirs.behind p = none →
      |ℓ n k p - hearing.level k ((n + 1 : ℕ) * Δt) p| ≤
        d + Λ * partialSups (fun i : ℕ => ‖Z i - cells.z (i * Δt)‖) n +
          Λ * (θ ^ n + if n + 1 = N then 1 else 0)
  /-- a reservoir runs over by what it is fed and what the velocities bring into it -/
  spills : ∀ n < N, ‖Z n - cells.z (n * Δt)‖ ≤ cells.r → ∀ j ∈ device.reservoirs.held,
    0 ≤ over n j ∧ |over n j - max (device.reservoirs.renewal j +
      g.passesOnto device.reservoirs.behind behind (U n) j / device.reservoirs.size j) 0| ≤ d
  /-- a step takes at most half of what a reservoir holds -/
  takes : ∀ n < N, ‖Z n - cells.z (n * Δt)‖ ≤ cells.r → ∀ k, ∀ j ∈ device.reservoirs.held,
    Δt * ((∏ a, g.h a) * ∑ t ∈ sidesOnto device.reservoirs.behind behind j,
      (D n k t.1 t.2 / g.h t.2.1 ^ 2 + max (-g.sideVelocity (U n) t.1 t.2) 0 / g.h t.2.1)) ≤
        device.reservoirs.size j / 2
  /-- each step is solved but for a small amount -/
  steps : ∀ n < N, (∀ i ≤ n, ‖Z i - cells.z (i * Δt)‖ ≤ cells.r ∧
    ‖hear i - cells.heard (i * Δt)‖ ≤ cells.r) → ∀ k, g.amount device (fun i => c (n + 1) k i -
      Δt * (grid n k).rate (c (n + 1) k) 0 i - (c n k i + Δt * (hearing.madeAt g k (Z n) (hear n)
        (m n k) (q n) (c n k) i + ∑ s, extra n k i s / g.h s.1 +
          ∑ s, sideFeed (D n k i) g.h (g.sideVelocity (U n) i)
            (portLevel device.reservoirs.behind (ℓ n k) (b n k)) (behind i) s)))
      (fun j => b (n + 1) k j - keptIn Δt (over n) j * (b n k j -
        Δt * g.tankTakes device behind (D n k) (U n) (c (n + 1) k) (b n k) j +
          Δt * (device.reservoirs.renewal j * hearing.feed k j))) ≤ Δt * d

namespace IsRun

variable {g : FluidGrid ℝ} {o : ℝ³} {behind : g.FluidSite → Direction → Behind g.FluidSite σ}
  {α D₁ top d Λ θ Δt : ℝ} {N : ℕ} {U : ℕ → g.shape.Face → ℝ} {Z : ℕ → E} {hear : ℕ → C → κ → ℝ}
  {q : ℕ → C → g.FluidSite → ℝ} {m lam c : ℕ → κ → g.FluidSite → ℝ}
  {grid : ℕ → κ → TransportGrid g.FluidSite} {D : ℕ → κ → g.FluidSite → Direction → ℝ}
  {extra : ℕ → κ → g.FluidSite → Direction → ℝ} {ℓ : ℕ → κ → σ → ℝ} {b : ℕ → κ → ℕ → ℝ}
  {over : ℕ → ℕ → ℝ}

/-- A step carries a signal by a diffusivity near that of the model. -/
theorem carries_near
    (run : hearing.IsRun g o behind α D₁ top d Λ θ Δt N U Z hear q m lam c grid D extra ℓ b over)
    (h_pos : ∀ a, 0 < g.h a) (inside : ∀ t, g.fluid t → g.tile o t ⊆ device.Ω) {n : ℕ}
    (n_lt : n < N) (t_mem : (n : ℝ) * Δt ∈ Icc 0 T)
    (near : ∀ i ≤ n, ‖Z i - cells.z (i * Δt)‖ ≤ cells.r) (k : κ) :
    g.IsCarrying o behind (hearing.spreads k (cells.z (n * Δt))) α D₁
      (d + (hearing.rate + Λ) * partialSups (fun i : ℕ => ‖Z i - cells.z (i * Δt)‖) n + Λ * θ ^ n)
        (grid n k) (D n k) (U n) (lam n k) where
  __ := run.carries n n_lt near k
  near i s open_side := by
    refine (abs_sub_le _ (hearing.spreads k (Z n) _) _).trans
      ((add_le_add ((run.carries n n_lt near k).near i s open_side)
        (hearing.spreads_follow k _ t_mem _ (near n le_rfl) _
          (closure_mono (inside i i.2) (onFace_sideOf_mem h_pos i s middle)))).trans ?_)
    have := mul_le_mul_of_nonneg_left
      (le_partialSups (fun i : ℕ => ‖Z i - cells.z (i * Δt)‖) n) hearing.rate_nonneg
    beta_reduce at this
    linarith

/-- **A step takes little from the reservoirs** where the velocities do not draw too fast. -/
theorem spared
    (run : hearing.IsRun g o behind α D₁ top d Λ θ Δt N U Z hear q m lam c grid D extra ℓ b over)
    (Δt_nonneg : 0 ≤ Δt) {n : ℕ} (n_lt : n < N) (near : ‖Z n - cells.z (n * Δt)‖ ≤ cells.r)
    {P₀ : ℝ} (drawn : ∀ j ∈ device.reservoirs.held,
      |g.passesOnto device.reservoirs.behind behind (U n) j| ≤ P₀ * device.reservoirs.size j)
    (k : κ) : IsSpared device.reservoirs.behind behind device.reservoirs.held
      (fun j => device.reservoirs.size j) (∏ a, g.h a) P₀ (D n k) g.h (g.sideVelocity (U n)) Δt
        (keptIn Δt (over n)) where
  size_pos j j_mem := NNReal.coe_pos.mpr (device.reservoirs.size_pos j j_mem)
  kept_mem j j_mem := ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (neg_nonpos.mpr
    (mul_nonneg Δt_nonneg (run.spills n n_lt near j j_mem).1))⟩
  takes := run.takes n n_lt near k
  drawn := drawn

/-- **How far a signal is off** at a step, by the amounts in the fluid and in the reservoirs. -/
noncomputable def offBy (hearing : Hearing cells) (g : FluidGrid ℝ) (o : ℝ³) (t : ℝ) (k : κ)
    (c : g.FluidSite → ℝ) (b : ℕ → ℝ) : ℝ :=
  (∫ x in g.filled o, |g.spread o c x - (hearing.p k t).fst x|) + ∑ j ∈ device.reservoirs.held,
    (device.reservoirs.size j : ℝ) * |b j - (hearing.p k t).fst (device.reservoirs.mouth j)|

/-- In the fluid it is off by no more than in all. -/
theorem fluid_le_offBy (t : ℝ) (k : κ) (c : g.FluidSite → ℝ) (b : ℕ → ℝ) :
    ∫ x in g.filled o, |g.spread o c x - (hearing.p k t).fst x| ≤ offBy hearing g o t k c b :=
  le_add_of_nonneg_right (by positivity)

/-- It is no negative amount. -/
theorem offBy_nonneg (t : ℝ) (k : κ) (c : g.FluidSite → ℝ) (b : ℕ → ℝ) :
    0 ≤ offBy hearing g o t k c b :=
  (integral_nonneg fun _ => abs_nonneg _).trans (fluid_le_offBy t k c b)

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
theorem norm_hear_sub_le
    (run : hearing.IsRun g o behind α D₁ top d Λ θ Δt N U Z hear q m lam c grid D extra ℓ b over)
    (bounded : Bornology.IsBounded device.Ω)
    (h_pos : ∀ a, 0 < g.h a) (inside : ∀ t, g.fluid t → g.tile o t ⊆ device.Ω) (d_nonneg : 0 ≤ d)
    (d_le : d ≤ 1) {n : ℕ} (n_le : n ≤ N) (t_mem : (n : ℝ) * Δt ∈ Icc 0 T)
    (near : ‖Z n - cells.z (n * Δt)‖ ≤ cells.r) :
    ‖hear n - cells.heard (n * Δt)‖ ≤
      (hearing.rate + 1) * (∑ k, offBy hearing g o (n * Δt) k (c n k) (b n k)) +
        (hearing.rate * ‖Z n - cells.z (n * Δt)‖ + d) * hearing.most * volume.real device.Ω +
          hearing.rate * hearing.most * d := by
  have L_nonneg := hearing.rate_nonneg
  have M_nonneg := hearing.most_nonneg
  have V_pos : 0 < ∏ a, g.h a := Finset.prod_pos fun a _ => h_pos a
  have off_nonneg (k : κ) := offBy_nonneg (hearing := hearing) (o := o) (n * Δt) k (c n k) (b n k)
  have sum_nonneg : 0 ≤ ∑ k, offBy hearing g o (n * Δt) k (c n k) (b n k) :=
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
    (c := g.spread o (c n k)) bounded t_mem (measurableSet_filled (g := g) (o := o))
    (filled_subset inside) d_nonneg d_le near (fun x x_mem => by
      obtain ⟨i, x_mem⟩ := mem_iUnion.mp x_mem
      rw [spread_eq h_pos x_mem]
      exact abs_weight_sub_le weighs h_pos x_mem) (integrableOn_spread h_pos)
    ((integrableOn_spread h_pos).congr_fun (fun x x_mem => (product x x_mem).symm)
      measurableSet_filled)
  rw [← total] at off
  have one : offBy hearing g o (n * Δt) k (c n k) (b n k) ≤
      ∑ k, offBy hearing g o (n * Δt) k (c n k) (b n k) :=
    Finset.single_le_sum (fun k _ => off_nonneg k) (Finset.mem_univ k)
  have two := mul_le_mul_of_nonneg_left one (by positivity : 0 ≤ hearing.rate + 1)
  have three := mul_le_mul_of_nonneg_left weighs.rest
    (by positivity : 0 ≤ hearing.rate * hearing.most)
  have four := mul_le_mul_of_nonneg_left (fluid_le_offBy (hearing := hearing) (o := o) (n * Δt) k
    (c n k) (b n k)) (by positivity : 0 ≤ hearing.rate + 1)
  refine off.trans ?_
  change _ * (∫ x in g.filled o, |g.spread o (c n k) x - (hearing.p k (n * Δt)).fst x|) + _ +
    _ * volume.real (device.Ω \ g.filled o) ≤ _
  change _ * volume.real (device.Ω \ g.filled o) ≤ _ at three
  linarith

/-- **What a step makes of a signal** is what the model makes of it over the step, where the loss
acts on a field `φ` near the signal. It is off by as much as the state, what is heard, and the
signal are, and by a small amount `ω`, by which the model may change over the step. -/
theorem made_sub_le
    (run : hearing.IsRun g o behind α D₁ top d Λ θ Δt N U Z hear q m lam c grid D extra ℓ b
      over)
    (bounded : Bornology.IsBounded device.Ω)
    {K D₀ : ℝ} (K_nonneg : 0 ≤ K) (made : ∀ {k : κ} {t : ℝ}, t ∈ Icc 0 T →
      ∀ {G : Set ℝ³}, MeasurableSet G → G ⊆ device.Ω → ∀ {d : ℝ}, 0 ≤ d → d ≤ D₀ →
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
    (Λ_nonneg : 0 ≤ Λ) (θ_nonneg : 0 ≤ θ) {n : ℕ} {δ : ℝ} (δ_ge : d + Λ * (partialSups
      (fun i : ℕ => ‖Z i - cells.z (i * Δt)‖) n +
        partialSups (fun i : ℕ => ‖hear i - cells.heard (i * Δt)‖) n) + Λ * θ ^ n ≤ δ)
    (δ_le : δ ≤ D₀) (n_lt : n < N) (t_mem : (n : ℝ) * Δt ∈ Icc 0 T)
    (sofar : ∀ i < n, ‖Z i - cells.z (i * Δt)‖ ≤ cells.r ∧
      ‖hear i - cells.heard (i * Δt)‖ ≤ cells.r)
    (near : ‖Z n - cells.z (n * Δt)‖ ≤ cells.r)
    (hears : ‖hear n - cells.heard (n * Δt)‖ ≤ cells.r) {φ : ℝ³ → ℝ} (continuous : Continuous φ)
    {whole : device.SoluteField} {ω : ℝ} (k : κ)
    (steady : ∫ x in device.Ω, |(hearing.drive k (n * Δt)).fst x - whole.fst x| ≤ ω) :
    (∏ a, g.h a) * ∑ i, |hearing.madeAt g k (Z n) (hear n) (m n k) (q n) (c n k) i -
      (g.siteMean o whole.fst i + lam n k i * g.siteMean o φ i)| ≤
        K * (‖Z n - cells.z (n * Δt)‖ + ‖hear n - cells.heard (n * Δt)‖ + δ +
          offBy hearing g o (n * Δt) k (c n k) (b n k) +
            ∫ x in g.filled o, |φ x - (hearing.p k (n * Δt)).fst x|) + ω := by
  have := device.isFiniteMeasure_volume bounded
  have V_pos : 0 < ∏ a, g.h a := Finset.prod_pos fun a _ => h_pos a
  have restrict : volume.restrict (g.filled o) ≤ volume.restrict device.Ω :=
    Measure.restrict_mono (filled_subset inside) le_rfl
  have field (F : device.SoluteField) : IntegrableOn F.fst device.Ω :=
    (memLp_one_iff_integrable.mp (memLp_one F.fst)).mono_measure device.restrict_le_volume
  have φ_int : IntegrableOn φ (g.filled o) :=
    (continuous.continuousOn.integrableOn_compact bounded.isCompact_closure).mono_set
      ((filled_subset inside).trans subset_closure)
  have all (i : ℕ) (i_le : i ≤ n) : ‖Z i - cells.z (i * Δt)‖ ≤ cells.r ∧
      ‖hear i - cells.heard (i * Δt)‖ ≤ cells.r :=
    i_le.lt_or_eq.elim (sofar i) fun same => same ▸ ⟨near, hears⟩
  have carries := run.carries n n_lt (fun i i_le => (all i i_le).1) k
  have d_le : d ≤ δ := by
    have one := (norm_nonneg _).trans (le_partialSups (fun i : ℕ => ‖Z i - cells.z (i * Δt)‖) n)
    have two := (norm_nonneg _).trans
      (le_partialSups (fun i : ℕ => ‖hear i - cells.heard (i * Δt)‖) n)
    linarith [mul_nonneg Λ_nonneg (add_nonneg one two), mul_nonneg Λ_nonneg (pow_nonneg θ_nonneg n)]
  have hear_nonneg : 0 ≤ hear n := fun j k => by
    rw [run.hears n n_lt.le j k]
    exact Finset.sum_nonneg fun i _ =>
      mul_nonneg (run.q_nonneg n n_lt.le j i) (run.c_nonneg n n_lt sofar k i)
  have here := made (k := k) t_mem (measurableSet_filled (g := g) (o := o)) (filled_subset inside)
    (d_nonneg.trans d_le) δ_le near hear_nonneg hears (m := g.spread o (m n k))
    (ℓ := g.spread o (lam n k)) (c := g.spread o (c n k)) (φ := φ)
    (w := fun j => g.spread o fun i => q n j i / ∏ a, g.h a)
    (integrableOn_spread h_pos) φ_int fun x x_mem => by
      obtain ⟨i, x_mem⟩ := mem_iUnion.mp x_mem
      simp only [spread_eq h_pos x_mem]
      exact ⟨(run.releases n n_lt near hears k i x x_mem).trans d_le,
        (run.loses n n_lt all k i x x_mem).trans δ_ge, carries.lam_nonneg i, fun j =>
          ⟨(abs_weight_sub_le (run.weighs n n_lt.le near j) h_pos x_mem).trans d_le,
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
  refine (add_le_add here small).trans (add_le_add_left (mul_le_mul_of_nonneg_left ?_ K_nonneg) _)
  linarith [fluid_le_offBy (hearing := hearing) (o := o) (n * Δt) k (c n k) (b n k)]

/-- **What a step adds to the difference of two runs** by amount is what they are made by besides,
over the time of the step, at the sites and in the reservoirs. -/
theorem amount_step_le
    (run : hearing.IsRun g o behind α D₁ top d Λ θ Δt N U Z hear q m lam c grid D extra ℓ b over)
    (apart : device.reservoirs.AreApart) (h_pos : ∀ a, 0 < g.h a) (Δt_nonneg : 0 ≤ Δt) {n : ℕ}
    (n_lt : n < N)
    (sofar : ∀ i < n, ‖Z i - cells.z (i * Δt)‖ ≤ cells.r ∧
      ‖hear i - cells.heard (i * Δt)‖ ≤ cells.r)
    (near : ‖Z n - cells.z (n * Δt)‖ ≤ cells.r)
    (hears : ‖hear n - cells.heard (n * Δt)‖ ≤ cells.r) {P₀ : ℝ}
    (drawn : ∀ j ∈ device.reservoirs.held,
      |g.passesOnto device.reservoirs.behind behind (U n) j| ≤ P₀ * device.reservoirs.size j)
    (k : κ) {f C₀ C₁ : g.FluidSite → ℝ} {B₀ B₁ r : ℕ → ℝ}
    (step : (grid n k).IsBackwardEuler Δt C₀ (fun i => f i + ∑ s, extra n k i s / g.h s.1 +
      ∑ s, sideFeed (D n k i) g.h (g.sideVelocity (U n) i)
        (portLevel device.reservoirs.behind (ℓ n k) B₀) (behind i) s) C₁)
    (exchange : ∀ j ∈ device.reservoirs.held, B₁ j = keptIn Δt (over n) j * (B₀ j -
      Δt * g.tankTakes device behind (D n k) (U n) C₁ B₀ j) + r j) :
    g.amount device (fun i => c (n + 1) k i - C₁ i) (fun j => b (n + 1) k j - B₁ j) ≤
      g.amount device (fun i => c n k i - C₀ i) (fun j => b n k j - B₀ j) +
        Δt * ((∏ a, g.h a) * ∑ i, |hearing.madeAt g k (Z n) (hear n) (m n k) (q n) (c n k) i -
          f i| + d) + ∑ j ∈ device.reservoirs.held, (device.reservoirs.size j : ℝ) *
            |keptIn Δt (over n) j * (Δt * (device.reservoirs.renewal j * hearing.feed k j)) -
              r j| := by
  have V_nonneg : 0 ≤ ∏ a, g.h a := Finset.prod_nonneg fun a _ => (h_pos a).le
  have carries := run.carries n n_lt (fun i i_le =>
    i_le.lt_or_eq.elim (fun i_lt => (sofar i i_lt).1) fun same => same ▸ near) k
  let e (i : g.FluidSite) : ℝ := c (n + 1) k i - Δt * (grid n k).rate (c (n + 1) k) 0 i -
    (c n k i + Δt * (hearing.madeAt g k (Z n) (hear n) (m n k) (q n) (c n k) i +
      ∑ s, extra n k i s / g.h s.1 + ∑ s, sideFeed (D n k i) g.h (g.sideVelocity (U n) i)
        (portLevel device.reservoirs.behind (ℓ n k) (b n k)) (behind i) s))
  let e' (j : ℕ) : ℝ := b (n + 1) k j - keptIn Δt (over n) j * (b n k j -
    Δt * g.tankTakes device behind (D n k) (U n) (c (n + 1) k) (b n k) j +
      Δt * (device.reservoirs.renewal j * hearing.feed k j))
  have both := carries.laid.sum_abs_sub_le_of_exchange carries.lam_nonneg apart.1
    (run.spared Δt_nonneg n_lt near drawn k) V_nonneg Δt_nonneg (ℓ := ℓ n k)
    (c := c (n + 1) k) (C := C₁) (b := b n k) (B := B₀) (b' := b (n + 1) k) (B' := B₁)
    (r := fun i => c n k i + Δt * (hearing.madeAt g k (Z n) (hear n) (m n k) (q n) (c n k) i +
      ∑ s, extra n k i s / g.h s.1) + e i)
    (R := fun i => C₀ i + Δt * (f i + ∑ s, extra n k i s / g.h s.1))
    (x := fun j => keptIn Δt (over n) j * (Δt * (device.reservoirs.renewal j *
      hearing.feed k j)) + e' j) (X := r)
    (fun i => by simp only [e]; ring) (fun i => by linarith [step i])
    (fun j _ => by simp only [e']; ring) exchange
  have sites := mul_le_mul_of_nonneg_left (Finset.sum_le_sum
    fun (i : g.FluidSite) (_ : i ∈ Finset.univ) => (by
      have split : c n k i + Δt * (hearing.madeAt g k (Z n) (hear n) (m n k) (q n) (c n k) i +
          ∑ s, extra n k i s / g.h s.1) + e i -
            (C₀ i + Δt * (f i + ∑ s, extra n k i s / g.h s.1)) = (c n k i - C₀ i) +
            Δt * (hearing.madeAt g k (Z n) (hear n) (m n k) (q n) (c n k) i - f i) + e i := by
        ring
      rw [split]
      refine (abs_add_three _ _ _).trans_eq ?_
      rw [abs_mul, abs_of_nonneg Δt_nonneg] :
      |c n k i + Δt * (hearing.madeAt g k (Z n) (hear n) (m n k) (q n) (c n k) i +
        ∑ s, extra n k i s / g.h s.1) + e i - (C₀ i + Δt * (f i +
          ∑ s, extra n k i s / g.h s.1))| ≤ |c n k i - C₀ i| +
            Δt * |hearing.madeAt g k (Z n) (hear n) (m n k) (q n) (c n k) i - f i| + |e i|))
              V_nonneg
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at sites
  have tanks := Finset.sum_le_sum fun j (_ : j ∈ device.reservoirs.held) =>
    mul_le_mul_of_nonneg_left (add_le_add_right ((congrArg abs (add_sub_right_comm
      (keptIn Δt (over n) j * (Δt * (device.reservoirs.renewal j * hearing.feed k j))) (e' j)
        (r j))).trans_le (abs_add_le _ _)) |b n k j - B₀ j|)
          (NNReal.coe_nonneg (device.reservoirs.size j))
  simp only [mul_add, Finset.sum_add_distrib] at tanks
  have small : (∏ a, g.h a) * ∑ i, |e i| + ∑ j ∈ device.reservoirs.held,
    (device.reservoirs.size j : ℝ) * |e' j| ≤ Δt * d := run.steps n n_lt (fun i i_le =>
        i_le.lt_or_eq.elim (sofar i) fun same => same ▸ ⟨near, hears⟩) k
  unfold amount
  simp only [mul_add, Finset.sum_add_distrib] at both sites ⊢
  linarith

/-- What a reservoir is given and loses in a step, against the same of the companion. -/
private theorem tank_le {Δt x o F p φ w M Oₘ : ℝ} (Δt_nonneg : 0 ≤ Δt) (x_nonneg : 0 ≤ x)
    (o_nonneg : 0 ≤ o) (φ_le : |φ| ≤ M) (x_le : x ≤ Oₘ) :
    |Real.exp (-(Δt * x)) * (Δt * F) -
      (Real.exp (-(Δt * x)) * (Δt * w) + (1 - Real.exp (-(Δt * x))) * φ)| ≤
        Δt * (|F - o * p - w| + o * |φ - p| + M * (|x - o| + Δt * Oₘ ^ 2)) := by
  set κ := Real.exp (-(Δt * x)) with κ_eq
  have y_nonneg : 0 ≤ Δt * x := mul_nonneg Δt_nonneg x_nonneg
  have κ_nonneg : 0 ≤ κ := (Real.exp_pos _).le
  have κ_le : κ ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr y_nonneg)
  have M_nonneg : 0 ≤ M := (abs_nonneg _).trans φ_le
  have low : 1 - κ ≤ Δt * x := by linarith [Real.add_one_le_exp (-(Δt * x))]
  have high : κ * (Δt * x) ≤ 1 - κ := by
    have := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (Δt * x)) κ_nonneg
    rw [κ_eq, ← Real.exp_add, neg_add_cancel, Real.exp_zero, ← κ_eq] at this
    linarith
  have square : (Δt * x) ^ 2 ≤ Δt * (Δt * Oₘ ^ 2) := by
    have := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ x_nonneg x_le 2) (sq_nonneg Δt)
    linarith
  have kept : |κ * (Δt * x) - (1 - κ)| ≤ Δt * (Δt * Oₘ ^ 2) := by
    rw [abs_of_nonpos (by linarith)]
    have := mul_le_mul_of_nonneg_right (by linarith : 1 - κ ≤ Δt * x) y_nonneg
    linarith
  have split : κ * (Δt * F) - (κ * (Δt * w) + (1 - κ) * φ) = κ * (Δt * (F - o * p - w)) +
      κ * (Δt * (o * (p - φ))) + φ * (κ * (Δt * (o - x)) + (κ * (Δt * x) - (1 - κ))) := by
    ring
  have share {y : ℝ} : |κ * (Δt * y)| ≤ Δt * |y| := by
    rw [abs_mul, abs_mul, abs_of_nonneg κ_nonneg, abs_of_nonneg Δt_nonneg]
    exact mul_le_of_le_one_left (by positivity) κ_le
  rw [split]
  refine (abs_add_three _ _ _).trans ?_
  have three : |φ * (κ * (Δt * (o - x)) + (κ * (Δt * x) - (1 - κ)))| ≤
      M * (Δt * |x - o| + Δt * (Δt * Oₘ ^ 2)) := by
    rw [abs_mul, abs_sub_comm x o]
    exact mul_le_mul φ_le ((abs_add_le _ _).trans (add_le_add share kept)) (abs_nonneg _) M_nonneg
  have two := share (y := o * (p - φ))
  rw [abs_mul o, abs_of_nonneg o_nonneg, abs_sub_comm p φ] at two
  linarith [share (y := F - o * p - w)]

/-- **What the reservoirs are given and lose in a step** is what those of a companion do, which is
given the mean of the drive and keeps the values `φ` of a field near the signal. It is off by as
much as they run over at other rates, and by a small amount. -/
theorem tanks_le
    (run : hearing.IsRun g o behind α D₁ top d Λ θ Δt N U Z hear q m lam c grid D extra ℓ b over)
    (Δt_nonneg : 0 ≤ Δt) {n : ℕ} (n_lt : n < N) (t_mem : (n : ℝ) * Δt ∈ Icc 0 T)
    (near : ‖Z n - cells.z (n * Δt)‖ ≤ cells.r) (k : κ) {whole : device.SoluteField}
    {φ : ℝ³ → ℝ} {ω ω' M Oₘ x : ℝ} (φ_le : ∀ y, |φ y| ≤ M)
    (over_le : ∀ j ∈ device.reservoirs.held, Device.overflowFrom (cells.u (n * Δt)).fst j ≤ Oₘ)
    (x_le : x + d ≤ Oₘ) (off : ∀ j ∈ device.reservoirs.held, |device.reservoirs.renewal j +
      g.passesOnto device.reservoirs.behind behind (U n) j / device.reservoirs.size j -
        Device.overflowFrom (cells.u (n * Δt)).fst j| ≤ x)
    (steady : ∑ j ∈ device.reservoirs.held, (device.reservoirs.size j : ℝ) *
      |(hearing.drive k (n * Δt)).fst (device.reservoirs.mouth j) -
        whole.fst (device.reservoirs.mouth j)| ≤ ω)
    (close : ∑ j ∈ device.reservoirs.held, (device.reservoirs.size j : ℝ) *
      |φ (device.reservoirs.mouth j) -
        (hearing.p k (n * Δt)).fst (device.reservoirs.mouth j)| ≤ ω') (Oₘ_nonneg : 0 ≤ Oₘ) :
    ∑ j ∈ device.reservoirs.held, (device.reservoirs.size j : ℝ) *
      |keptIn Δt (over n) j * (Δt * (device.reservoirs.renewal j * hearing.feed k j)) -
        (keptIn Δt (over n) j * (Δt * whole.fst (device.reservoirs.mouth j)) +
          (1 - keptIn Δt (over n) j) * φ (device.reservoirs.mouth j))| ≤
      Δt * (ω + Oₘ * ω' + (∑ j ∈ device.reservoirs.held, (device.reservoirs.size j : ℝ)) *
        (M * (x + d + Δt * (2 * Oₘ) ^ 2))) := by
  have M_nonneg : 0 ≤ M := (abs_nonneg _).trans (φ_le 0)
  have each (j) (j_mem : j ∈ device.reservoirs.held) : (device.reservoirs.size j : ℝ) *
      |keptIn Δt (over n) j * (Δt * (device.reservoirs.renewal j * hearing.feed k j)) -
        (keptIn Δt (over n) j * (Δt * whole.fst (device.reservoirs.mouth j)) +
          (1 - keptIn Δt (over n) j) * φ (device.reservoirs.mouth j))| ≤
      Δt * ((device.reservoirs.size j : ℝ) *
        |(hearing.drive k (n * Δt)).fst (device.reservoirs.mouth j) -
          whole.fst (device.reservoirs.mouth j)| + Oₘ * ((device.reservoirs.size j : ℝ) *
            |φ (device.reservoirs.mouth j) -
              (hearing.p k (n * Δt)).fst (device.reservoirs.mouth j)|) +
                device.reservoirs.size j * (M * (x + d + Δt * (2 * Oₘ) ^ 2))) := by
    obtain ⟨runs_nonneg, runs⟩ := run.spills n n_lt near j j_mem
    have o_nonneg := hearing.overflow_nonneg _ t_mem j j_mem
    have o_le := over_le j j_mem
    have positive := abs_max_sub_max_le_abs (device.reservoirs.renewal j +
      g.passesOnto device.reservoirs.behind behind (U n) j / device.reservoirs.size j)
        (Device.overflowFrom (cells.u (n * Δt)).fst j) 0
    rw [max_eq_left o_nonneg] at positive
    have rate : |over n j - Device.overflowFrom (cells.u (n * Δt)).fst j| ≤ x + d := by
      refine (abs_sub_le _ _ _).trans ((add_le_add runs (positive.trans (off j j_mem))).trans_eq ?_)
      ring
    have here := tank_le (F := device.reservoirs.renewal j * hearing.feed k j)
      (p := (hearing.p k (n * Δt)).fst (device.reservoirs.mouth j))
      (w := whole.fst (device.reservoirs.mouth j)) Δt_nonneg runs_nonneg o_nonneg
      (φ_le (device.reservoirs.mouth j)) (by linarith [(abs_le.mp rate).2] : over n j ≤ 2 * Oₘ)
    rw [← hearing.fed k _ t_mem j j_mem] at here
    have size_nonneg := NNReal.coe_nonneg (device.reservoirs.size j)
    refine (mul_le_mul_of_nonneg_left (here.trans (mul_le_mul_of_nonneg_left (add_le_add
      (add_le_add_right (mul_le_mul_of_nonneg_right o_le (abs_nonneg _)) _)
        (mul_le_mul_of_nonneg_left (add_le_add_left rate _) M_nonneg)) Δt_nonneg))
          size_nonneg).trans_eq ?_
    ring
  refine (Finset.sum_le_sum each).trans ?_
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.sum_mul]
  have := mul_le_mul_of_nonneg_left close Oₘ_nonneg
  exact mul_le_mul_of_nonneg_left (by linarith) Δt_nonneg

/-- The square of a sum of two amounts, each by its volume. -/
private theorem sq_add_le_of_sq_le {x y V S A B : ℝ} (V_nonneg : 0 ≤ V) (S_nonneg : 0 ≤ S)
    (A_nonneg : 0 ≤ A) (B_nonneg : 0 ≤ B) (hx : x ^ 2 ≤ V * A) (hy : y ^ 2 ≤ S * B) :
    (x + y) ^ 2 ≤ (V + S) * (A + B) := by
  have cross : 2 * (x * y) ≤ V * B + S * A := by
    have square : (2 * (x * y)) ^ 2 ≤ (V * B + S * A) ^ 2 := by
      have := mul_le_mul hx hy (sq_nonneg y) (mul_nonneg V_nonneg A_nonneg)
      nlinarith [sq_nonneg (V * B - S * A)]
    exact (abs_le_of_sq_le_sq square (by positivity)).trans' (le_abs_self _)
  nlinarith

/-- **How far a signal is off** by amount, where the numbers `C` are near the means of a field `φ`
in the mean square, and this field is near the signal. -/
theorem offBy_le (bounded : Bornology.IsBounded device.Ω) (h_pos : ∀ a, 0 < g.h a)
    (inside : ∀ t, g.fluid t → g.tile o t ⊆ device.Ω) {φ : ℝ³ → ℝ} (continuous : Continuous φ)
    {t ν : ℝ} (k : κ) (near : ∫ x, |φ x - (hearing.p k t).fst x| ∂device.volume ≤ ν)
    (back : ∫ x in g.filled o, |g.spread o (fun i => g.siteMean o (hearing.p k t).fst i) x -
      (hearing.p k t).fst x| ≤ ν) (y C' : g.FluidSite → ℝ) (x B' : ℕ → ℝ) :
    offBy hearing g o t k y x ≤ g.amount device (fun i => y i - C' i) (fun j => x j - B' j) +
      √(volume.real device.Ω + ∑ j ∈ device.reservoirs.held, (device.reservoirs.size j : ℝ)) *
        √(g.sqError o device φ C' B') + 5 * ν := by
  have V_nonneg : 0 ≤ ∏ a, g.h a := Finset.prod_nonneg fun a _ => (h_pos a).le
  have finite : volume device.Ω ≠ ⊤ := bounded.measure_lt_top.ne
  have restrict : volume.restrict (g.filled o) ≤ volume.restrict device.Ω :=
    Measure.restrict_mono (filled_subset inside) le_rfl
  have p_int := hearing.integrable_p bounded t k
  have p_int' := p_int.mono_set (filled_subset (o := o) inside)
  have φ_int : IntegrableOn φ device.Ω :=
    (continuous.continuousOn.integrableOn_compact bounded.isCompact_closure).mono_set
      subset_closure
  have φ_int' := φ_int.mono_set (filled_subset (o := o) inside)
  obtain ⟨near, near_tanks⟩ := device.parts_le_of_volume (φ_int.sub p_int) near
  simp only [Pi.sub_apply] at near near_tanks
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
  let A : ℝ := (∏ a, g.h a) * ∑ i, (C' i - mean i) ^ 2
  let B : ℝ := ∑ j ∈ device.reservoirs.held,
    (device.reservoirs.size j : ℝ) * (B' j - φ (device.reservoirs.mouth j)) ^ 2
  have A_nonneg : 0 ≤ A := mul_nonneg V_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have B_nonneg : 0 ≤ B := by positivity
  have fluid_sq : ((∏ a, g.h a) * ∑ i, |C' i - mean i|) ^ 2 ≤ volume.real device.Ω * A := by
    have squares := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i => |C' i - mean i|)
    simp only [sq_abs, Finset.card_univ] at squares
    have less : (∏ a, g.h a) * (Fintype.card g.FluidSite : ℝ) ≤ volume.real device.Ω :=
      volume_eq.trans_le (measureReal_mono (filled_subset inside) finite)
    have one := mul_le_mul_of_nonneg_left squares (sq_nonneg (∏ a, g.h a))
    have two := mul_le_mul_of_nonneg_right less A_nonneg
    simp only [A] at two ⊢
    linarith
  have tanks_sq : (∑ j ∈ device.reservoirs.held, (device.reservoirs.size j : ℝ) *
      |B' j - φ (device.reservoirs.mouth j)|) ^ 2 ≤
        (∑ j ∈ device.reservoirs.held, (device.reservoirs.size j : ℝ)) * B :=
    Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun _ _ => NNReal.coe_nonneg _)
      (fun _ _ => by positivity) fun j _ => by
        rw [mul_pow, sq_abs]
        exact le_of_eq (by ring)
  have cauchy : (∏ a, g.h a) * ∑ i, |C' i - mean i| + ∑ j ∈ device.reservoirs.held,
      (device.reservoirs.size j : ℝ) * |B' j - φ (device.reservoirs.mouth j)| ≤
        √(volume.real device.Ω + ∑ j ∈ device.reservoirs.held, (device.reservoirs.size j : ℝ)) *
          √(g.sqError o device φ C' B') := by
    have S_nonneg : 0 ≤ ∑ j ∈ device.reservoirs.held, (device.reservoirs.size j : ℝ) := by
      positivity
    rw [← Real.sqrt_mul (add_nonneg measureReal_nonneg S_nonneg)]
    refine Real.le_sqrt_of_sq_le ?_
    have same : g.sqError o device φ C' B' = A + B := rfl
    rw [same]
    exact sq_add_le_of_sq_le measureReal_nonneg S_nonneg A_nonneg B_nonneg fluid_sq tanks_sq
  have a_int : IntegrableOn (fun x => |g.spread o y x - g.spread o mean x|) (g.filled o) :=
    ((integrableOn_spread h_pos).sub (integrableOn_spread h_pos)).abs
  have b_int : IntegrableOn (fun x => |g.spread o mean x - φ x|) (g.filled o) :=
    ((integrableOn_spread h_pos).sub φ_int').abs
  have c_int : IntegrableOn (fun x => |φ x - (hearing.p k t).fst x|) (g.filled o) :=
    (φ_int'.sub p_int').abs
  have ab_int : IntegrableOn (fun x => |g.spread o y x - g.spread o mean x| +
      |g.spread o mean x - φ x|) (g.filled o) := a_int.add b_int
  have whole : (∫ x in g.filled o, |g.spread o y x - (hearing.p k t).fst x|) ≤ (∫ x in g.filled o,
      |g.spread o y x - g.spread o mean x|) + (∫ x in g.filled o, |g.spread o mean x - φ x|) +
        ∫ x in g.filled o, |φ x - (hearing.p k t).fst x| := by
    rw [← integral_add a_int b_int, ← integral_add ab_int c_int]
    refine integral_mono_of_nonneg (.of_forall fun _ => abs_nonneg _) (ab_int.add c_int)
      (.of_forall fun x => ?_)
    refine (abs_sub_le _ (φ x) _).trans (add_le_add_left (abs_sub_le _ _ _) _)
  have tanks := Finset.sum_le_sum fun j (_ : j ∈ device.reservoirs.held) =>
    mul_le_mul_of_nonneg_left ((abs_sub_le (x j) (B' j) ((hearing.p k t).fst
      (device.reservoirs.mouth j))).trans (add_le_add_right (abs_sub_le _
        (φ (device.reservoirs.mouth j)) _) _)) (NNReal.coe_nonneg (device.reservoirs.size j))
  simp only [mul_add, Finset.sum_add_distrib] at tanks
  unfold offBy amount
  linarith

end IsRun

/-- **How fast the reservoirs of a run run over** is near how fast they do in the model, by the
errors of the run and by how far its velocities are from the flow. -/
theorem exists_runs_near (hearing : Hearing cells) (apart : device.reservoirs.AreApart)
    (few : {i | (device.port i).Nonempty}.Finite) (closed : ∀ i, IsCompact (device.port i))
    (bounded : Bornology.IsBounded device.Ω) : ∃ P ≥ 0, ∃ ρ > 0, ∀ {axis : σ → Fin 3}
      {g : FluidGrid ℝ} {o : ℝ³} {held : ℕ → g.shape.Face → ℝ} {p : ℕ → J → g.FluidSite → ℝ}
      {behind : g.FluidSite → Direction → Behind g.FluidSite σ} {lag : ℕ}
      {H G R₀ α D₁ top d Λ θ Δt : ℝ} {N : ℕ}
      {fed : ℕ → J → ℝ³} {U : ℕ → g.shape.Face → ℝ} {Q : ℕ → g.shape.Sites → ℝ} {Z : ℕ → E}
      {hear : ℕ → C → κ → ℝ} {w : ℕ → C → g.FluidSite → ℝ} {m lam c : ℕ → κ → g.FluidSite → ℝ}
      {grid : ℕ → κ → TransportGrid g.FluidSite} {D : ℕ → κ → g.FluidSite → Direction → ℝ}
      {extra : ℕ → κ → g.FluidSite → Direction → ℝ} {ℓ : ℕ → κ → σ → ℝ} {b : ℕ → κ → ℕ → ℝ}
      {over : ℕ → ℕ → ℝ},
        cells.IsRun axis g o held p lag H G R₀ d Δt N fed U Q Z hear →
          hearing.IsRun g o behind α D₁ top d Λ θ Δt N U Z hear w m lam c grid D extra ℓ b over →
            d ≤ ρ → κ → ∀ n < N, (∀ i ≤ n, ‖Z i - cells.z (i * Δt)‖ ≤ cells.r) → ∀ {ψ : ℝ³ → ℝ³}
            (test : device.IsTestVelocity ψ), g.IsStillBeside device ψ → ∀ {A Y : ℝ},
            (∀ x, ‖ψ x‖ ≤ A) →
            (∏ a, g.h a) * ∑ x, (U n x - g.faceMean o (fun a x => ψ x a) x) ^ 2 ≤ Y →
            ∀ j ∈ device.reservoirs.held, |device.reservoirs.renewal j +
              g.passesOnto device.reservoirs.behind behind (U n) j / device.reservoirs.size j -
                Device.overflowFrom (cells.u (n * Δt)).fst j| ≤
              P * (d + √Y + A * d + ‖test.toMotion.fst -
                device.inFluid (cells.u (n * Δt)).fst‖) := by
  obtain ⟨P, P_nonneg, ρ, ρ_pos, spill⟩ :=
    Device.exists_overflow_near apart few closed bounded
  refine ⟨P, P_nonneg, ρ, ρ_pos, fun {axis g o held p behind lag H G R₀ α D₁ top d Λ θ Δt N fed U Q
    Z hear w m lam c grid D extra ℓ b over} run sound d_le k n n_lt near {ψ} test still {A Y}
      pace_le pace j j_mem => ?_⟩
  obtain ⟨P', laid, -⟩ := run.laid n n_lt.le
  refine (spill run.h_pos (run.h_le.trans d_le) laid sound.backs
    (sound.carries n n_lt near k).laid.back (run.idle n n_lt) test still pace_le pace
      (cells.u (n * Δt)).fst j j_mem).trans (mul_le_mul_of_nonneg_left ?_ P_nonneg)
  have leaks : (∏ a, g.h a) * ∑ i : g.FluidSite, |g.D.mulVec (U n) i| ≤ d := by
    refine (mul_le_mul_of_nonneg_left ?_ (Finset.prod_nonneg fun a _ => (run.h_pos a).le)).trans
      (run.leaks n n_lt)
    refine ((Finset.sum_map Finset.univ (Function.Embedding.subtype _)
      fun i => |g.D.mulVec (U n) i|).symm.trans_le (Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.subset_univ _) fun _ _ _ => abs_nonneg _)).trans (Finset.sum_le_sum fun i _ => ?_)
    exact le_mul_of_one_le_right (abs_nonneg _) (le_add_of_nonneg_right (abs_nonneg _))
  have rest := mul_le_mul_of_nonneg_left sound.rest ((norm_nonneg _).trans (pace_le 0))
  linarith

end Hearing

end MicroSimulator
