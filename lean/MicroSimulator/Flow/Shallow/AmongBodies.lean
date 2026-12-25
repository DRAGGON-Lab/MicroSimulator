module

public import MicroSimulator.Cells.Reading /- Kernel.read, continuous_read -/
public import MicroSimulator.Flow.Law /- FlowLaw, Body -/
public import MicroSimulator.Flow.Shallow.Crowded /- Obstruction, existsUnique_among -/

/-!
# The law of a gap among bodies

`FlowLaw` says what a cell does to the fluid by a drag density `ζ w`, which resists the velocity at
each place, and a force density `F w`, for the kernel `w` through which it acts. In a gap the floor
and the ceiling resist the fluid as well, by `R`, and the ports drive it by a force `f`. So the
velocity `u` satisfies

  `∫ ⟪R u, φ⟫ = ∫ ⟪f, φ⟫ - Σ_k (ζ_k ∫ w_k ⟪u, φ⟫ - ⟪F_k, ∫ w_k φ⟫)`

for each velocity `φ` that the fluid is free to add, `FlowLaw.gap`. Those are all that go through
the device, and where a port states a speed only those that carry nothing through it.

The force `F` that a cell returns depends on the velocity `U = ∫ w u` that it reads. It is `ζ U`
less what the fluid does to the cell, and this is of the form `Z U + P`: the cell resists `U` by
`Z`, which takes energy from the fluid or none, and pushes by `P` whatever the velocity is. So the
cell is an `Obstruction` and a push, and the law is the balance that `Resisted` states,
`FlowLaw.solves_gap_iff`. By `existsUnique_among` it has one solution.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal RealInnerProductSpace

namespace MicroSimulator

open Device

variable {σ : Type*} {device : Device σ}

/-- **The flow of a gap among bodies.** The floor and the ceiling resist by `R`, the ports drive the
fluid by the force `f` and state the flow `v`, and `K` holds the flows that are free. -/
def FlowLaw.gap (R : Device.Resistance device) (K : Submodule ℝ (Lp ℝ³ 2 device.volume))
    (v f : ℝ → Lp ℝ³ 2 device.volume) (kernel : Kernel device) : FlowLaw device where
  Solves t _ _ body u := u - v t ∈ K ∧ ∀ φ ∈ K, ⟪R.op u, φ⟫ = ⟪f t, φ⟫ -
    ∑ k, ((body k).ζ * (∫ x in device.Ω, kernel.w (body k).rod x * ⟪u x, φ x⟫) -
      ⟪(body k).F, kernel.read (body k).rod φ⟫)

/-! ### A cell as an obstruction -/

/-- **The weights of a rod** at almost every place, for a kernel that weighs no place by more than
`W`. -/
noncomputable def Kernel.weights (kernel : Kernel device) {rod : Rod} {W : ℝ}
    (le : ∀ x, kernel.w rod x ≤ W) : Lp ℝ ∞ device.volume :=
  (memLp_top_of_bound (kernel.aestronglyMeasurable rod) W
    (.of_forall fun x => (Real.norm_of_nonneg (kernel.nonneg rod x)).trans_le (le x))).toLp

/-- They are those of the kernel. -/
theorem Kernel.coeFn_weights (kernel : Kernel device) {rod : Rod} {W : ℝ}
    (le : ∀ x, kernel.w rod x ≤ W) : kernel.weights le =ᵐ[device.volume] kernel.w rod :=
  MemLp.coeFn_toLp _

/-- None is above the greatest. -/
theorem Kernel.norm_weights_le [IsFiniteMeasure device.volume] (kernel : Kernel device) {rod : Rod}
    {W : ℝ} (le : ∀ x, kernel.w rod x ≤ W) : ‖kernel.weights le‖ ≤ W := by
  have bound := Lp.norm_le_of_ae_bound (f := kernel.weights le)
    ((kernel.nonneg rod 0).trans (le 0)) ?_
  · simpa using bound
  filter_upwards [kernel.coeFn_weights le] with x same
  rw [same, Real.norm_of_nonneg (kernel.nonneg rod x)]
  exact le x

/-- Weights that differ by at most `δ` at each place do so together. -/
theorem Kernel.norm_weights_sub_le [IsFiniteMeasure device.volume] (kernel : Kernel device)
    {rod rod' : Rod} {W W' δ : ℝ}
    (le : ∀ x, kernel.w rod x ≤ W) (le' : ∀ x, kernel.w rod' x ≤ W')
    (near : ∀ x, |kernel.w rod x - kernel.w rod' x| ≤ δ) :
    ‖kernel.weights le - kernel.weights le'‖ ≤ δ := by
  have bound := Lp.norm_le_of_ae_bound (f := kernel.weights le - kernel.weights le')
    ((abs_nonneg _).trans (near 0)) ?_
  · simpa using bound
  filter_upwards [Lp.coeFn_sub (kernel.weights le) (kernel.weights le'), kernel.coeFn_weights le,
    kernel.coeFn_weights le'] with x split same same'
  rw [split, Pi.sub_apply, same, same']
  exact near x

namespace Obstruction

variable [IsFiniteMeasure device.volume] (cell : Obstruction device) {kernel : Kernel device}
  {rod : Rod} {W : ℝ} {le : ∀ x, kernel.w rod x ≤ W}

/-- **What a cell feels is what it reads** through its kernel. -/
theorem feel_eq_read (weighs : cell.w = kernel.weights le) (u : Lp ℝ³ 2 device.volume) :
    cell.feel u = kernel.read rod u := by
  refine ext_inner_left ℝ fun e => ?_
  have same : ⟪e, cell.feel u⟫ = ⟪weigh cell.w (Lp.constL 2 device.volume ℝ e), u⟫ :=
    ContinuousLinearMap.adjoint_inner_right cell.spread e u
  have summable : Integrable (fun x => kernel.w rod x • u x) device.volume :=
    ((Lp.memLp u).integrable one_le_two).bdd_smul W
      (kernel.aestronglyMeasurable rod)
        (.of_forall fun x => (Real.norm_of_nonneg (kernel.nonneg rod x)).trans_le (le x))
  rw [same, inner_weigh, kernel.read_eq, ← integral_inner summable, weighs]
  refine integral_congr_ae ?_
  filter_upwards [kernel.coeFn_weights le, Lp.coeFn_const (p := 2) (μ := device.volume) e]
    with x weight value
  change _ * ⟪(Lp.const 2 device.volume e) x, _⟫ = _
  rw [weight, value, Function.const_apply, real_inner_smul_right]

/-- What a cell spreads works on a flow as it does on what the cell reads. -/
theorem inner_spread (weighs : cell.w = kernel.weights le) (e : ℝ³)
    (φ : Lp ℝ³ 2 device.volume) : ⟪cell.spread e, φ⟫ = ⟪e, kernel.read rod φ⟫ := by
  rw [← cell.feel_eq_read weighs]
  exact (ContinuousLinearMap.adjoint_inner_right cell.spread e φ).symm

/-- **How a cell resists a flow**: by its drag at each place, less its drag on the mean, and by what
it resists of the mean. -/
theorem inner_resistance (weighs : cell.w = kernel.weights le) (u φ : Lp ℝ³ 2 device.volume) :
    ⟪cell.resistance u, φ⟫ =
      cell.ζ * (∫ x in device.Ω, kernel.w rod x * ⟪u x, φ x⟫) -
        ⟪cell.ζ • kernel.read rod u - cell.R (kernel.read rod u), kernel.read rod φ⟫ := by
  have weighed : ⟪weigh cell.w u, φ⟫ = ∫ x in device.Ω, kernel.w rod x * ⟪u x, φ x⟫ := by
    rw [inner_weigh, weighs, ← device.integral_volume fun x outside => by
      rw [kernel.supported rod x outside, zero_mul]]
    refine integral_congr_ae ?_
    filter_upwards [kernel.coeFn_weights le] with x weight
    rw [weight]
  change ⟪cell.ζ • (weigh cell.w u - cell.spread (cell.feel u)) +
    cell.spread (cell.R (cell.feel u)), φ⟫ = _
  rw [inner_add_left, real_inner_smul_left, inner_sub_left, cell.inner_spread weighs,
    cell.inner_spread weighs, weighed, cell.feel_eq_read weighs, inner_sub_left,
    real_inner_smul_left]
  ring

end Obstruction

/-- **The law of a gap is a balance against its obstructions.** Where each body is a cell that
resists what it reads by `R` and pushes by `P` besides, a velocity solves the law if it is the one
that balances the ports and the pushes against the gap and the cells. -/
theorem FlowLaw.solves_gap_iff [IsFiniteMeasure device.volume] {R : Device.Resistance device}
    {K : Submodule ℝ (Lp ℝ³ 2 device.volume)} {v f : ℝ → Lp ℝ³ 2 device.volume}
    {kernel : Kernel device} {t : ℝ} {ι : Type} [Fintype ι] {body : ι → Body}
    {u : Lp ℝ³ 2 device.volume} {W : ι → ℝ} (le : ∀ k x, kernel.w (body k).rod x ≤ W k)
    (cells : ι → Obstruction device) (P : ι → ℝ³)
    (weighs : ∀ k, (cells k).w = kernel.weights (le k))
    (drags : ∀ k, (body k).ζ = (cells k).ζ)
    (returns : ∀ k, (body k).F = (cells k).ζ • kernel.read (body k).rod u -
      ((cells k).R (kernel.read (body k).rod u) + P k)) :
    (gap R K v f kernel).Solves t body u ↔
      Resisted (R.among cells).op K (v t) (f t - ∑ k, (cells k).spread (P k)) u := by
  have same (φ : Lp ℝ³ 2 device.volume) :
      ⟪R.op u, φ⟫ = ⟪f t, φ⟫ - ∑ k, ((body k).ζ *
        (∫ x in device.Ω, kernel.w (body k).rod x * ⟪u x, φ x⟫) -
          ⟪(body k).F, kernel.read (body k).rod φ⟫) ↔
      ⟪(R.among cells).op u, φ⟫ = ⟪f t - ∑ k, (cells k).spread (P k), φ⟫ := by
    have whole : ⟪(R.among cells).op u, φ⟫ = ⟪R.op u, φ⟫ + ∑ k, ⟪(cells k).resistance u, φ⟫ := by
      simp [Resistance.among, inner_add_left, sum_inner]
    have each (k : ι) : (body k).ζ * (∫ x in device.Ω, kernel.w (body k).rod x * ⟪u x, φ x⟫) -
        ⟪(body k).F, kernel.read (body k).rod φ⟫ =
          ⟪(cells k).resistance u, φ⟫ + ⟪(cells k).spread (P k), φ⟫ := by
      rw [(cells k).inner_resistance (weighs k), (cells k).inner_spread (weighs k), drags, returns,
        ← sub_sub, inner_sub_left _ (P k)]
      ring
    rw [whole, inner_sub_left, sum_inner, Finset.sum_congr rfl fun k _ => each k,
      Finset.sum_add_distrib]
    constructor <;> intro balance <;> linarith
  exact ⟨fun ⟨free, balance⟩ => ⟨free, fun φ φ_mem => (same φ).mp (balance φ φ_mem)⟩,
    fun ⟨free, balance⟩ => ⟨free, fun φ φ_mem => (same φ).mpr (balance φ φ_mem)⟩⟩

end MicroSimulator
