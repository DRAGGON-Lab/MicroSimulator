module

public import MicroSimulator.Flow.Ports.Pressures /- inflow_faceMean, relevel -/
public import MicroSimulator.Flow.Resolved.WeightedContinuity /- existsUnique_velocity -/
public import Mathlib.Data.Matrix.ColumnRowPartitioned /- fromRows -/

/-!
# Every solve has an answer

A solve looks for velocities on the faces and pressures in the sites such that the forces balance
and no volume is lost. Some ports hold a pressure, and others have to bring in a stated volume and
take whatever pressure this needs. This module proves that there always is such a flow, on every
fine grid that is laid over a device, whatever the cells do to the fluid.

A pressure at a port is to the volume that enters there what the pressure in a site is to the volume
that gathers in it. So the stated volumes are more rows of the condition that no volume is lost, and
the unknown pressures of their ports are more pressures. Let `M` be the matrix by which the walls,
the viscosity, and the cells resist the fluid. It is positive definite, and so the balance `M U + G
Q = f` has an answer under any such conditions, if there is one velocity at all that meets them.
Smooth velocities of the device give one, `exists_brings`. They are nothing near the walls, so on a
fine grid their means over the faces lose no volume and bring in exactly what the velocities do,
`Fills.inflow_faceMean`.
-/

@[expose] public section

open MeasureTheory Set Matrix

namespace MicroSimulator

/-- **Forces balance under conditions that some velocity meets**: with a resistance `M` that is
positive definite there are a velocity that loses nothing by `D` and brings in by `R` what `u₀`
does, and pressures for both. -/
theorem exists_balance {φ ι J : Type*} [Fintype φ] [Fintype ι] [Fintype J] {M : Matrix φ φ ℝ}
    (posDef : M.PosDef) (D : Matrix ι φ ℝ) (R : Matrix J φ ℝ) (f u₀ : φ → ℝ)
    (kept : D *ᵥ u₀ = 0) : ∃ U Q p, M *ᵥ U - Dᵀ *ᵥ Q - Rᵀ *ᵥ p = f ∧ D *ᵥ U = 0 ∧
      R *ᵥ U = R *ᵥ u₀ := by
  obtain ⟨v, ⟨q, flow⟩, -⟩ := StaggeredGrid.existsUnique_velocity
    (grid := { A := M, D := fromRows D R, posDef_A := posDef }) (f - M *ᵥ u₀)
  have momentum := flow.momentum
  have conserves := flow.incompressible
  simp only [StaggeredGrid.G, transpose_fromRows, neg_mulVec] at momentum
  rw [← Sum.elim_comp_inl_inr q, fromCols_mulVec_sumElim] at momentum
  simp only [fromRows_mulVec] at conserves
  have first : D *ᵥ v = 0 := funext fun i => congrFun conserves (.inl i)
  have second : R *ᵥ v = 0 := funext fun i => congrFun conserves (.inr i)
  refine ⟨u₀ + v, q ∘ Sum.inl, q ∘ Sum.inr, ?_, ?_, ?_⟩
  · rw [mulVec_add]
    linear_combination momentum
  · rw [mulVec_add, kept, first, add_zero]
  · rw [mulVec_add, second, add_zero]

namespace FluidGrid

variable {σ : Type*} [DecidableEq σ] {g : FluidGrid ℝ} {o : ℝ³} {device : Device σ} {T F : Finset σ}
  {P : σ → ℝ} {held : g.shape.Face → ℝ}

/-- **Some velocity on the faces of every fine grid brings in what is asked** and loses no volume,
if the device has flows that enter through each port of `T` alone, of those in `T`. -/
theorem exists_brings (none : ∀ i ∉ F, device.port i = ∅) (closed : ∀ i, IsCompact (device.port i))
    (apart : ∀ i k, i ≠ k → Disjoint (device.port i) (device.port k))
    (through : ∀ i ∈ T, ∃ v ∈ device.testFlows.topologicalClosure,
      ∀ k ∈ T, device.entering k v = (Pi.single i 1 : σ → ℝ) k) :
    ∃ δ > 0, ∀ {g : FluidGrid ℝ} {o : ℝ³} {P : σ → ℝ} {held : g.shape.Face → ℝ},
      g.Fills o device P held → (∀ a, 0 < g.h a) → ∑ a, g.h a ≤ δ → ∀ asked : σ → ℝ,
        ∃ u : g.shape.Face → ℝ, g.D *ᵥ u = 0 ∧ ∀ k ∈ T, g.inflow o device k u = asked k := by
  have stands (i : σ) : ∃ χ, device.untied.IsTestSolute (Pi.single i 1) χ :=
    (device.untied.exists_isTestSolute F none (fun _ => subset_rfl) closed
      (fun i _ k _ ne => apart i k ne) (Pi.single i 1)).imp fun _ found => found.1
  obtain ⟨n, w, tests, _, _, shared⟩ := device.exists_shares T
  obtain ⟨δ, δ_pos, stills⟩ := exists_isStillBeside (device := device)
    (fun j => (tests j).compact) fun j => (tests j).no_slip
  refine ⟨δ, δ_pos, fun {g o P held} fills h_pos h_le asked => ?_⟩
  have still := stills g h_le
  let W (j : Fin n) : g.shape.Face → ℝ := g.faceMean o fun a x => w j x a
  have kept (j : Fin n) : g.D *ᵥ W j = 0 := fills.D_mulVec_faceMean h_pos (tests j) (still j)
  have enters (j : Fin n) (k : σ) :
      g.inflow o device k (W j) = device.entering k (tests j).toMotion.fst := by
    obtain ⟨χ, one⟩ := stands k
    rw [fills.inflow_faceMean h_pos one (tests j) (still j), (tests j).entering_toMotion one]
  have sums {ι : Type} (S : Finset ι) (k : σ) (a : ι → ℝ) (u : ι → g.shape.Face → ℝ) :
      g.inflow o device k (∑ j ∈ S, a j • u j) = ∑ j ∈ S, a j * g.inflow o device k (u j) := by
    classical
    induction S using Finset.induction_on with
    | empty => simp [inflow]
    | insert j S j_notMem before =>
      rw [Finset.sum_insert j_notMem, Finset.sum_insert j_notMem, inflow_add, inflow_smul, before]
  have loses {ι : Type} (S : Finset ι) (a : ι → ℝ) (u : ι → g.shape.Face → ℝ)
      (kept : ∀ j, g.D *ᵥ u j = 0) : g.D *ᵥ ∑ j ∈ S, a j • u j = 0 := by
    rw [mulVec_sum]
    exact Finset.sum_eq_zero fun j _ => by rw [mulVec_smul, kept, smul_zero]
  have each (i : σ) : ∃ u : g.shape.Face → ℝ, g.D *ᵥ u = 0 ∧
      (i ∈ T → ∀ k ∈ T, g.inflow o device k u = (Pi.single i 1 : σ → ℝ) k) := by
    by_cases i_mem : i ∈ T
    · obtain ⟨v, v_mem, brings⟩ := through i i_mem
      obtain ⟨a, -, same⟩ := shared v v_mem
      refine ⟨∑ j, a j • W j, loses _ a W kept, fun _ k k_mem => ?_⟩
      rw [sums, ← brings k k_mem, same k k_mem]
      exact Finset.sum_congr rfl fun j _ => by rw [enters]
    · exact ⟨0, mulVec_zero _, fun mem => absurd mem i_mem⟩
  choose u kept brings using each
  have sums' (k : σ) (S : Finset σ) : g.inflow o device k (∑ i ∈ S, asked i • u i) =
      ∑ i ∈ S, asked i * g.inflow o device k (u i) := by
    induction S using Finset.induction_on with
    | empty => simp [inflow]
    | insert j S j_notMem before =>
      rw [Finset.sum_insert j_notMem, Finset.sum_insert j_notMem, inflow_add, inflow_smul, before]
  refine ⟨∑ i ∈ T, asked i • u i, ?_, fun k k_mem => ?_⟩
  · rw [mulVec_sum]
    exact Finset.sum_eq_zero fun j _ => by rw [mulVec_smul, kept, smul_zero]
  · rw [sums', Finset.sum_eq_single k (fun i i_mem ne => by
      rw [brings i i_mem k k_mem, Pi.single_eq_of_ne ne.symm, mul_zero])
        fun k_notMem => absurd k_mem k_notMem, brings k k_mem k k_mem, Pi.single_eq_same, mul_one]

omit [DecidableEq σ] in
/-- **There is a flow that meets all that is stated**, if some velocities bring in what is asked and
lose no volume. The ports outside of `T` hold the pressures
`stated`, those of `T` bring in what is `asked` at some pressure, no volume is lost, and the forces
balance, where `M` resists the fluid and `f` pushes it. -/
theorem Fills.exists_flow (fills : g.Fills o device P held) (h_pos : ∀ a, 0 < g.h a)
    (none : ∀ i ∉ F, device.port i = ∅)
    (apart : ∀ i k, i ≠ k → Disjoint (device.port i) (device.port k)) (subset : T ⊆ F)
    {M : Matrix g.shape.Face g.shape.Face ℝ} (posDef : M.PosDef)
    (idle : ∀ x, g.carries x = false → ∀ u, (M *ᵥ u) x = u x) (stated : σ → ℝ) {asked : σ → ℝ}
    (some : ∃ u : g.shape.Face → ℝ, g.D *ᵥ u = 0 ∧ ∀ i ∈ T, g.inflow o device i u = asked i)
    (f : g.shape.Face → ℝ) : ∃ P' held' U Q, g.Fills o device P' held' ∧
      (∀ i ∉ T, P' i = stated i) ∧ (∀ x, g.carries x = false → U x = 0) ∧
        (∀ x, g.carries x → (M *ᵥ U + g.G *ᵥ Q) x = g.force 0 held' 0 x + f x) ∧
          g.D *ᵥ U = 0 ∧ ∀ i ∈ T, g.inflow o device i U = asked i := by
  classical
  have V_pos : 0 < ∏ a, g.h a := Finset.prod_pos fun a _ => h_pos a
  obtain ⟨u₀, kept, brings⟩ := some
  obtain ⟨held₀, fills₀, -⟩ := fills.relevel apart none stated
  let R : Matrix T g.shape.Face ℝ := fun i x => g.force 0 (g.atPort o device i) 0 x
  have enters (i : T) (u : g.shape.Face → ℝ) :
      g.inflow o device i u = (∏ a, g.h a) * (R *ᵥ u) i := by
    simp only [inflow, R, mulVec, dotProduct]
    exact congrArg _ (Finset.sum_congr rfl fun x _ => mul_comm _ _)
  obtain ⟨U, Q, p, balance, conserves, same⟩ := exists_balance posDef g.D R
    (fun x => if g.carries x then g.force 0 held₀ 0 x + f x else 0) u₀ kept
  let P' (i : σ) : ℝ := if mem : i ∈ T then stated i + p ⟨i, mem⟩ else stated i
  obtain ⟨held', fills', work⟩ := fills₀.relevel apart none P'
  -- what the pressures of the ports of `T` push
  have pushes (x : g.shape.Face) : g.force 0 held' 0 x = g.force 0 held₀ 0 x + (Rᵀ *ᵥ p) x := by
    have one := work (Pi.single x 1)
    simp only [Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true, inflow] at one
    have sum : ∑ i ∈ F, (stated i - P' i) * ((∏ a, g.h a) * g.force 0 (g.atPort o device i) 0 x) =
        -((∏ a, g.h a) * (Rᵀ *ᵥ p) x) := by
      rw [← Finset.sum_subset subset fun i _ i_notMem => by simp [P', i_notMem],
        ← Finset.sum_coe_sort T, mulVec, dotProduct, Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      have here : P' i = stated i + p i := dite_eq_left i.2
      rw [here]
      change _ = -((∏ a, g.h a) * (g.force 0 (g.atPort o device i) 0 x * p i))
      ring
    rw [sum] at one
    have := mul_left_cancel₀ V_pos.ne' (one.trans (mul_neg _ _).symm)
    linarith
  have row (x : g.shape.Face) := congrFun balance x
  simp only [Pi.sub_apply] at row
  have gradient (x : g.shape.Face) : (g.G *ᵥ Q) x = -(g.Dᵀ *ᵥ Q) x := by
    rw [G, neg_mulVec, Pi.neg_apply]
  refine ⟨P', held', U, Q, fills', fun i i_notMem => dite_eq_right i_notMem, fun x closed => ?_,
    fun x carries => ?_, conserves, fun i i_mem => ?_⟩
  · have here := row x
    have flat : (g.Dᵀ *ᵥ Q) x = 0 := Finset.sum_eq_zero fun t _ => by simp [D, closed]
    have still : (Rᵀ *ᵥ p) x = 0 := Finset.sum_eq_zero fun i _ => by
      have nothing : R i x = 0 := ite_eq_right (by simp [closed])
      change R i x * p i = 0
      rw [nothing, zero_mul]
    rw [idle x closed, flat, still, ite_eq_right (by simp [closed]), sub_zero, sub_zero] at here
    exact here
  · have here := row x
    rw [ite_eq_left carries] at here
    rw [Pi.add_apply, gradient, pushes]
    linarith
  · rw [← brings i i_mem, enters ⟨i, i_mem⟩, enters ⟨i, i_mem⟩, same]

/-- **Viscosity and the walls resist every velocity** between walls that shelter the fluid. -/
theorem IsSheltered.posDef_A {a : Fin 3} (sheltered : g.IsSheltered a) (h_pos : ∀ a, 0 < g.h a)
    {drag : g.shape.Face → ℝ} (drag_nonneg : ∀ x, 0 ≤ drag x) : (g.A drag).PosDef := by
  have symm : (g.A drag)ᵀ = g.A drag := by
    simp only [A, transpose_add, diagonal_transpose, WeightedGraph.transpose_laplacian w_symm]
  have dragOn_nonneg (x : g.shape.Face) : 0 ≤ g.dragOn drag x := by
    unfold dragOn
    split_ifs
    exacts [drag_nonneg x, le_rfl]
  refine PosDef.of_dotProduct_mulVec_pos (by simpa [IsHermitian] using symm) fun u u_ne => ?_
  rw [star_trivial]
  by_contra! le
  refine u_ne ?_
  have still : g.dragOn 0 = 0 := by
    funext x
    simp [dragOn]
  have viscous : 0 ≤ 1 / 2 * ∑ x, ∑ y, g.w x y * (u x - u y) ^ 2 :=
    mul_nonneg (by norm_num) (Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ =>
      mul_nonneg (w_nonneg x y) (sq_nonneg _))
  have own (x : g.shape.Face) : 0 ≤ (g.hold x + g.dragOn drag x) * u x ^ 2 :=
    mul_nonneg (add_nonneg (hold_nonneg x) (dragOn_nonneg x)) (sq_nonneg _)
  have less : u ⬝ᵥ g.A 0 *ᵥ u ≤ u ⬝ᵥ g.A drag *ᵥ u := by
    rw [dotProduct_A, dotProduct_A, still]
    refine add_le_add_right (Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_right ?_
      (sq_nonneg _)) _
    simpa using dragOn_nonneg x
  have idle (x : g.shape.Face) (closed : g.carries x = false) : u x = 0 := by
    rw [dotProduct_A] at le
    have one := Finset.single_le_sum (fun x _ => own x) (Finset.mem_univ x)
    have held : g.hold x + g.dragOn drag x = 1 := by simp [hold, dragOn, closed]
    rw [held, one_mul] at one
    exact pow_eq_zero_iff two_ne_zero |>.mp (le_antisymm (by linarith) (sq_nonneg _))
  have squares := sum_sq_le_of_sheltered ⟨a, sheltered, le_rfl⟩ h_pos idle
  have none := squares.trans (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (less.trans le))
  funext x
  have one := Finset.single_le_sum (fun x _ => sq_nonneg (u x)) (Finset.mem_univ x)
  exact pow_eq_zero_iff two_ne_zero |>.mp (le_antisymm (one.trans none) (sq_nonneg _))

end FluidGrid

end MicroSimulator
