module

public import MicroSimulator.Flow.Kernels.Resolved.PressureOperator.Spec
public import MicroSimulator.Flow.Scheme.Resolved.Stencil /- PressureGrid.stencil -/
public import Mathlib.Algebra.BigOperators.Option /- Fintype.sum_option -/
public import Mathlib.Data.Fintype.Option /- Fintype (Option α) -/
public import Mathlib.Data.List.ProdSigma /- List.pair_mem_product, List.Nodup.product -/

/-!
# The pressure operator of the specification is a pressure grid

`Flow.Kernels.pressureOperator` specifies the seven-point operator of the finest level of the
pressure hierarchy, as the kernels evaluate it: at a site whose diagonal is positive, the
diagonal times the site's value less, over the directions whose weight is positive, the weight
times the neighbor's value. `PressureGrid` states over `ℝ` the outflow
`(L p)_i = Σ_j w_ij (p_i - p_j)` of a symmetric grid of conductances, and proves that the
pressure of a grid with no outflow away from its ports has its extremes at a port.

This module joins the two. The *weight the operator applies* in a direction is the weight where
it and the site's diagonal are positive, and zero otherwise, and the weight between two sites is
the sum of those applied in the directions in which the first reaches the second. What the
diagonal holds beyond the weights it applies is the site's *boundary* coefficient, the weight of
its open exterior faces. Inputs that meet the operator's conditions, `IsPressureInput`, give a
`PressureGrid` of the sites, and over `ℝ`

  `pressureOperator x = L x + diag(b) x`,

the stencil of that grid with the boundary coefficients on the diagonal.

The boundary is also a face. Joined to one more column, the *exterior*, through a face whose
conductance is each site's boundary coefficient, and held there at zero, the sites form a grid
whose outflow at every site is the operator itself. So the theorems of `PressureGrid` hold of the
specification:

* the dot, `Σ_i (L x)_i x_i`, is the energy of that grid and is never negative, which is what the
  conjugate-gradient step the kernel serves requires of its curvature;
* where the operator vanishes at every site joined to the exterior outside a set of ports, the
  greatest value over those sites is at a port or is the exterior's zero, and so is the least: a
  pressure solve has no extreme inside the fluid that its ports and its open faces do not set.

The maximum principle is stated over the sites joined to the exterior through faces that
conduct, since a site that is not part of the level, or a pocket of fluid that no open face
reaches, is not held by anything, and on those sites the grid is connected, as
`PressureGrid.exists_port_max` requires.

The conditions are what the engine's assembly, `make_pressure_levels` in
`cpp/core/flow_multigrid.hpp`, builds: the weight between two sites is computed once, from the
face they share, and given to both; an open exterior face adds its weight to the diagonal alone;
and the diagonal is the sum of the site's weights. Each is computed in binary64 and rounded to
binary32, so the last holds exactly of the specification's inputs and of the engine's only to
within that rounding.
-/

@[expose] public section

namespace MicroSimulator

namespace Flow.Kernels

open Engine

open Matrix Flow.Kernels Engine _root_.MicroSimulator.Lattice

variable {s : Shape}

/-- **The weight the operator applies** in a direction: the weight where it and the site's
diagonal are positive, and zero otherwise. -/
noncomputable def appliedWeight (diagonal : s.Sites → ℝ) (weight : s.Sites → Direction → ℝ)
    (i : s.Sites) (d : Direction) : ℝ :=
  if 0 < diagonal i then (if 0 < weight i d then weight i d else 0) else 0

/-- **The conditions of the pressure operator** on the diagonal and the weights it is handed. The
engine's assembly meets the first two exactly. It meets the last of the sums it takes in binary64,
and the binary32 diagonal it hands the operator may fall short of the weights by a rounding. -/
structure IsPressureInput (diagonal : s.Sites → ℝ) (weight : s.Sites → Direction → ℝ) :
    Prop where
  /-- a site of the level has no positive weight toward an end of the lattice -/
  end_closed : ∀ i d, shift i d.1 d.2 = none → 0 < diagonal i → ¬0 < weight i d
  /-- the weight applied toward a site is the weight that site applies back -/
  applied_reverse : ∀ i d j, shift i d.1 d.2 = some j →
    appliedWeight diagonal weight j (reverse d) = appliedWeight diagonal weight i d
  /-- the diagonal of a site of the level holds at least the weights it applies -/
  sum_le_diagonal : ∀ i, 0 < diagonal i → ∑ d, appliedWeight diagonal weight i d ≤ diagonal i

/-- **The weight between two sites**: over the directions in which the first reaches the
second, the weight the operator applies. -/
noncomputable def pressureWeight (diagonal : s.Sites → ℝ) (weight : s.Sites → Direction → ℝ)
    (i j : s.Sites) : ℝ :=
  ∑ d : Direction, if shift i d.1 d.2 = some j then appliedWeight diagonal weight i d else 0

/-- **The boundary coefficient** of a site: what its diagonal holds beyond the weights the
operator applies, and zero at a site that is not part of the level. -/
noncomputable def pressureBoundary (diagonal : s.Sites → ℝ) (weight : s.Sites → Direction → ℝ)
    (i : s.Sites) : ℝ :=
  if 0 < diagonal i then diagonal i - ∑ d, appliedWeight diagonal weight i d else 0

variable {diagonal : s.Sites → ℝ} {weight : s.Sites → Direction → ℝ}

/-- The weight the operator applies is not negative. -/
theorem appliedWeight_nonneg (i : s.Sites) (d : Direction) :
    0 ≤ appliedWeight diagonal weight i d := by
  unfold appliedWeight
  split_ifs with part reaches
  · exact reaches.le
  · exact le_rfl
  · exact le_rfl

/-- **The weight is symmetric**: each direction in which `i` reaches `j` is the reverse of one in
which `j` reaches `i`, with the same applied weight. -/
theorem pressureWeight_symm (valid : IsPressureInput diagonal weight) (i j : s.Sites) :
    pressureWeight diagonal weight i j = pressureWeight diagonal weight j i := by
  have involutive : Function.Involutive reverse := reverse_reverse
  have term : ∀ d : Direction,
      (if shift i d.1 d.2 = some j then appliedWeight diagonal weight i d else 0) =
        if shift j (reverse d).1 (reverse d).2 = some i then
          appliedWeight diagonal weight j (reverse d)
        else 0 := by
    intro d
    have retraced : shift i d.1 d.2 = some j ↔ shift j (reverse d).1 (reverse d).2 = some i :=
      shift_symm
    by_cases reached : shift i d.1 d.2 = some j
    · simp only [reached, retraced.mp reached, ↓reduceIte, valid.applied_reverse i d j reached]
    · simp only [reached, (not_congr retraced).mp reached, ↓reduceIte]
  unfold pressureWeight
  rw [Finset.sum_congr rfl fun d _ => term d]
  exact Equiv.sum_comp involutive.toPerm
    (fun d => if shift j d.1 d.2 = some i then appliedWeight diagonal weight j d else 0)

/-- **The weight is not negative.** -/
theorem pressureWeight_nonneg (i j : s.Sites) : 0 ≤ pressureWeight diagonal weight i j :=
  Finset.sum_nonneg fun d _ => by
    split_ifs
    · exact appliedWeight_nonneg i d
    · exact le_rfl

/-- **The boundary coefficient is not negative.** -/
theorem pressureBoundary_nonneg (valid : IsPressureInput diagonal weight) (i : s.Sites) :
    0 ≤ pressureBoundary diagonal weight i := by
  unfold pressureBoundary
  split_ifs with part
  · linarith [valid.sum_le_diagonal i part]
  · exact le_rfl

/-- **The sites of a level as a pressure grid**, from inputs that meet the operator's
conditions. -/
noncomputable def pressureGrid (valid : IsPressureInput diagonal weight) :
    PressureGrid s.Sites where
  w := pressureWeight diagonal weight
  w_symm := pressureWeight_symm valid
  w_nonneg := pressureWeight_nonneg

variable (valid : IsPressureInput diagonal weight)

include valid in
/-- **What a direction takes away**, over `ℝ`, at a site of the level: the weight it applies
toward each site, times that site's value. -/
private theorem pressureStep_eq (input : s.Sites → ℝ) (i : s.Sites) (part : 0 < diagonal i)
    (value : ℝ) (d : Direction) :
    pressureStep s input weight i value d =
      value - ∑ j, (if shift i d.1 d.2 = some j then appliedWeight diagonal weight i d else 0) *
        input j := by
  unfold pressureStep
  by_cases reaches : 0 < weight i d
  · cases next : shift i d.1 d.2 with
    | none => exact absurd reaches (valid.end_closed i d next part)
    | some k =>
      simp only [reaches, ↓reduceIte, Option.some.injEq, ite_mul, zero_mul, Finset.sum_ite_eq,
        Finset.mem_univ, appliedWeight, part]
  · simp only [reaches, ↓reduceIte, appliedWeight, part, ite_self, zero_mul,
      Finset.sum_const_zero, sub_zero]

include valid in
/-- At a site of the level, the weights the operator applies toward the sites in a direction sum
to the weight it applies in that direction. -/
private theorem sum_reach (i : s.Sites) (part : 0 < diagonal i) (d : Direction) :
    ∑ j, (if shift i d.1 d.2 = some j then appliedWeight diagonal weight i d else 0) =
      appliedWeight diagonal weight i d := by
  cases next : shift i d.1 d.2 with
  | none =>
    have closed := valid.end_closed i d next part
    simp only [reduceCtorEq, ↓reduceIte, Finset.sum_const_zero, appliedWeight, part, closed]
  | some k => simp only [Option.some.injEq, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

include valid in
/-- **The specification is the outflow plus the boundary term.** Over `ℝ`, at every site, the
pressure operator the kernels are tested against is the outflow of the pressure grid of the
sites, plus the boundary coefficient times the site's value. -/
theorem pressureOperator_eq_outflow (input : s.Sites → ℝ) (i : s.Sites) :
    pressureOperator s input diagonal weight i =
      (pressureGrid valid).outflow input i + pressureBoundary diagonal weight i * input i := by
  by_cases part : 0 < diagonal i
  · have direction : ∀ d : Direction,
        ∑ j, (if shift i d.1 d.2 = some j then appliedWeight diagonal weight i d else 0) *
            (input i - input j) =
          appliedWeight diagonal weight i d * input i -
            ∑ j, (if shift i d.1 d.2 = some j then appliedWeight diagonal weight i d else 0) *
              input j := by
      intro d
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, sum_reach valid i part d]
    have outflow : (pressureGrid valid).outflow input i =
        ∑ d : Direction, (appliedWeight diagonal weight i d * input i -
          ∑ j, (if shift i d.1 d.2 = some j then appliedWeight diagonal weight i d else 0) *
            input j) := by
      unfold PressureGrid.outflow
      simp only [pressureGrid, pressureWeight, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun d _ => direction d
    rw [outflow]
    simp only [pressureOperator, part, ↓reduceIte, directions, List.foldl_cons, List.foldl_nil,
      pressureStep_eq valid input i part, pressureBoundary, Fintype.sum_prod_type,
      Fin.sum_univ_three, Fintype.sum_bool]
    ring
  · have none_applied : ∀ d, appliedWeight diagonal weight i d = 0 := fun d => by
      simp only [appliedWeight, part, ↓reduceIte]
    have outflow : (pressureGrid valid).outflow input i = 0 := by
      unfold PressureGrid.outflow
      simp only [pressureGrid, pressureWeight, none_applied, ite_self, Finset.sum_const_zero,
        zero_mul]
    simp only [pressureOperator, part, ↓reduceIte, outflow, pressureBoundary, zero_mul, add_zero]

include valid in
/-- **The specification is the stencil.** Over `ℝ` the pressure operator is the stencil
`L + diag(b)` of the pressure grid of the sites, with the boundary coefficients on the
diagonal. -/
theorem pressureOperator_eq_stencil (input : s.Sites → ℝ) (i : s.Sites) :
    pressureOperator s input diagonal weight i =
      ((pressureGrid valid).stencil (pressureBoundary diagonal weight) *ᵥ input) i := by
  rw [pressureOperator_eq_outflow valid, PressureGrid.stencil, Matrix.add_mulVec, Pi.add_apply,
    PressureGrid.laplacian_mulVec, Matrix.mulVec_diagonal]

/-! ## The exterior -/

/-- **The weight between two columns of the sites and the exterior**: between two sites their
weight, between a site and the exterior its boundary coefficient, and none from the exterior to
itself. -/
noncomputable def exteriorWeight (diagonal : s.Sites → ℝ) (weight : s.Sites → Direction → ℝ) :
    Option s.Sites → Option s.Sites → ℝ
  | some i, some j => pressureWeight diagonal weight i j
  | some i, none => pressureBoundary diagonal weight i
  | none, some j => pressureBoundary diagonal weight j
  | none, none => 0

/-- **The sites and the exterior as a pressure grid**, the boundary coefficient of each site the
conductance of its face to the exterior. -/
noncomputable def exteriorGrid : PressureGrid (Option s.Sites) where
  w := exteriorWeight diagonal weight
  w_symm a b := by
    cases a <;> cases b <;> simp only [exteriorWeight, pressureWeight_symm valid]
  w_nonneg a b := by
    cases a <;> cases b <;>
      simp only [exteriorWeight, le_refl, pressureWeight_nonneg, pressureBoundary_nonneg valid]

/-- **A vector with the exterior held at zero.** -/
def withExterior (input : s.Sites → ℝ) : Option s.Sites → ℝ
  | some i => input i
  | none => 0

/-- **The operator is the outflow at a site of the grid with its exterior**, the exterior held at
zero. -/
theorem pressureOperator_eq_exterior_outflow (input : s.Sites → ℝ) (i : s.Sites) :
    pressureOperator s input diagonal weight i =
      (exteriorGrid valid).outflow (withExterior input) (some i) := by
  rw [pressureOperator_eq_outflow valid]
  unfold PressureGrid.outflow
  rw [Fintype.sum_option]
  simp only [exteriorGrid, exteriorWeight, withExterior, pressureGrid, sub_zero]
  ring

/-- **A sum in the order of the flat index is the sum over the sites.** -/
private theorem foldl_siteList (f : s.Sites → ℝ) :
    (siteList s).foldl (fun total i => total + f i) 0 = ∑ i, f i := by
  have folded : ∀ (l : List s.Sites) (a : ℝ),
      l.foldl (fun total i => total + f i) a = a + (l.map f).sum := by
    intro l
    induction l with
    | nil => intro a; simp
    | cons head tail step =>
      intro a
      rw [List.foldl_cons, step, List.map_cons, List.sum_cons, add_assoc]
  have nodup : (siteList s).Nodup :=
    (List.nodup_finRange _).product ((List.nodup_finRange _).product (List.nodup_finRange _))
  have every : (siteList s).toFinset = Finset.univ := by
    refine Finset.eq_univ_of_forall fun i => List.mem_toFinset.mpr ?_
    obtain ⟨x, y, z⟩ := i
    exact List.pair_mem_product.mpr ⟨List.mem_finRange x,
      List.pair_mem_product.mpr ⟨List.mem_finRange y, List.mem_finRange z⟩⟩
  rw [folded, zero_add, ← List.sum_toFinset f nodup, every]

include valid in
/-- **The dot is the energy of the grid with its exterior**: `Σ_i (L x)_i x_i` is the work of the
vector, with the exterior held at zero, against its own outflow. -/
theorem pressureDot_eq_energy (input : s.Sites → ℝ) :
    pressureDot s input diagonal weight =
      ∑ a, withExterior input a * (exteriorGrid valid).outflow (withExterior input) a := by
  unfold pressureDot
  rw [foldl_siteList, Fintype.sum_option]
  simp only [withExterior, zero_mul, zero_add]
  exact Finset.sum_congr rfl fun i _ => by
    rw [pressureOperator_eq_exterior_outflow valid, mul_comm]

include valid in
/-- **The dot is not negative**: the curvature a conjugate-gradient step divides by is never
below zero for inputs that meet the operator's conditions. -/
theorem pressureDot_nonneg (input : s.Sites → ℝ) : 0 ≤ pressureDot s input diagonal weight := by
  rw [pressureDot_eq_energy valid]
  exact (exteriorGrid valid).sum_mul_outflow_nonneg

/-! ## The maximum principle -/

/-- **A site joined to the exterior**, through faces that conduct. -/
def IsJoined (i : s.Sites) : Prop :=
  Relation.ReflTransGen (fun a b => 0 < (exteriorGrid valid).w a b) (some i) none

/-- A chain of faces that conduct can be walked back. -/
private theorem chain_reverse {α : Type*} {r : α → α → Prop} (symm : ∀ a b, r a b → r b a)
    {a b : α} (chain : Relation.ReflTransGen r a b) : Relation.ReflTransGen r b a := by
  induction chain with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ step previous => exact Relation.ReflTransGen.head (symm _ _ step) previous

/-- **The columns joined to the exterior as a pressure grid of their own.** -/
private noncomputable def joinedGrid [Fintype {a : Option s.Sites //
    Relation.ReflTransGen (fun a b => 0 < (exteriorGrid valid).w a b) a none}] :
    PressureGrid {a : Option s.Sites //
      Relation.ReflTransGen (fun a b => 0 < (exteriorGrid valid).w a b) a none} where
  w a b := (exteriorGrid valid).w a.1 b.1
  w_symm a b := (exteriorGrid valid).w_symm a.1 b.1
  w_nonneg a b := (exteriorGrid valid).w_nonneg a.1 b.1

include valid in
/-- **The greatest value is at a port or is the exterior's zero.** If the operator vanishes at
every site joined to the exterior outside a set of ports, then either no such site is above
zero, or a port joined to the exterior holds the greatest value of them all. -/
theorem pressureOperator_max_principle (input : s.Sites → ℝ) {ports : Set s.Sites}
    (balanced : ∀ i, i ∉ ports → IsJoined valid i →
      pressureOperator s input diagonal weight i = 0) :
    (∀ i, IsJoined valid i → input i ≤ 0) ∨
      ∃ p ∈ ports, IsJoined valid p ∧ ∀ i, IsJoined valid i → input i ≤ input p := by
  classical
  let r : Option s.Sites → Option s.Sites → Prop := fun a b => 0 < (exteriorGrid valid).w a b
  let joined := {a : Option s.Sites // Relation.ReflTransGen r a none}
  let grid := joinedGrid valid
  let exterior : joined := ⟨none, Relation.ReflTransGen.refl⟩
  let p : joined → ℝ := fun a => withExterior input a.1
  have symm : ∀ a b, r a b → r b a := fun a b conducts => by
    simpa only [r, (exteriorGrid valid).w_symm b a] using conducts
  -- every joined column reaches the exterior within the joined columns
  have reaches : ∀ a : joined,
      Relation.ReflTransGen (fun a b : joined => 0 < grid.w a b) a exterior := by
    rintro ⟨a, chain⟩
    induction chain using Relation.ReflTransGen.head_induction_on with
    | refl => exact Relation.ReflTransGen.refl
    | head step rest previous =>
      exact Relation.ReflTransGen.head (b := ⟨_, rest⟩)
        (show 0 < grid.w ⟨_, Relation.ReflTransGen.head step rest⟩ ⟨_, rest⟩ from step) previous
  have connected : grid.IsConnected := fun a b =>
    (reaches a).trans (chain_reverse (fun a b conducts => by
      simpa only [grid, joinedGrid, (exteriorGrid valid).w_symm b.1 a.1] using conducts)
      (reaches b))
  -- the outflow of the joined grid is that of the whole grid with its exterior
  have same_outflow : ∀ a : joined,
      grid.outflow p a = (exteriorGrid valid).outflow (withExterior input) a.1 := by
    intro a
    unfold PressureGrid.outflow
    have restricted := Finset.sum_subtype (p := fun b => Relation.ReflTransGen r b none)
      (F := inferInstance)
      (Finset.univ.filter fun b => Relation.ReflTransGen r b none)
      (by simp) fun b => (exteriorGrid valid).w a.1 b *
        (withExterior input a.1 - withExterior input b)
    rw [Finset.sum_filter_of_ne] at restricted
    · exact restricted.symm
    · intro b _ nonzero
      have conducts : r a.1 b := by
        rcases (exteriorGrid valid).w_nonneg a.1 b |>.lt_or_eq with positive | zero
        · exact positive
        · exact absurd (by rw [← zero, zero_mul]) nonzero
      exact Relation.ReflTransGen.head (symm _ _ conducts) a.2
  let marked : Set joined := {a | a.1 = none ∨ ∃ i ∈ ports, a.1 = some i}
  have no_outflow : ∀ a ∉ marked, grid.outflow p a = 0 := by
    rintro ⟨a, chain⟩ unmarked
    cases a with
    | none => exact absurd (Or.inl rfl) unmarked
    | some i =>
      have outside : i ∉ ports := fun inside => unmarked (Or.inr ⟨i, inside, rfl⟩)
      rw [same_outflow, ← pressureOperator_eq_exterior_outflow valid]
      exact balanced i outside chain
  obtain ⟨top, top_marked, greatest⟩ :=
    grid.exists_port_max connected ⟨exterior, Or.inl rfl⟩ no_outflow
  rcases top_marked with at_exterior | ⟨q, q_port, at_q⟩
  · left
    intro i joined_i
    have bound := greatest ⟨some i, joined_i⟩
    simpa only [p, withExterior, at_exterior] using bound
  · right
    have q_joined : IsJoined valid q := by
      have chain := top.2
      rw [at_q] at chain
      exact chain
    refine ⟨q, q_port, q_joined, fun i joined_i => ?_⟩
    have bound := greatest ⟨some i, joined_i⟩
    simpa only [p, withExterior, at_q] using bound

include valid in
/-- **The least value is at a port or is the exterior's zero.** If the operator vanishes at every
site joined to the exterior outside a set of ports, then either no such site is below zero, or a
port joined to the exterior holds the least value of them all. -/
theorem pressureOperator_min_principle (input : s.Sites → ℝ) {ports : Set s.Sites}
    (balanced : ∀ i, i ∉ ports → IsJoined valid i →
      pressureOperator s input diagonal weight i = 0) :
    (∀ i, IsJoined valid i → 0 ≤ input i) ∨
      ∃ p ∈ ports, IsJoined valid p ∧ ∀ i, IsJoined valid i → input p ≤ input i := by
  have negated : ∀ i, i ∉ ports → IsJoined valid i →
      pressureOperator s (fun j => -input j) diagonal weight i = 0 := by
    intro i outside joined_i
    rw [pressureOperator_eq_outflow valid, PressureGrid.outflow_neg]
    have balance := balanced i outside joined_i
    rw [pressureOperator_eq_outflow valid] at balance
    linarith
  rcases pressureOperator_max_principle valid (fun j => -input j) negated with
    below | ⟨q, q_port, q_joined, greatest⟩
  · exact Or.inl fun i joined_i => neg_nonpos.mp (below i joined_i)
  · exact Or.inr ⟨q, q_port, q_joined, fun i joined_i => neg_le_neg_iff.mp (greatest i joined_i)⟩

end Flow.Kernels

end MicroSimulator
