module

public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity /- continuousAt_rpow -/
public import MicroSimulator.Document.Format.Expression /- Expression, Scope -/

/-!
# Values that follow the levels of a cell

A cell has *levels*: of the signals around it, of its species and properties, its place, biomass,
length, and radius. Between events each of these changes gradually, or stays. So does what is made
of them without a jump, such as a product, or a Hill function of a signal.

`Expression.isGradual` recognizes such expressions from how they are written. A quotient and a
logarithm need something positive, which `Expression.isPositive` recognizes. An expression of this
kind has a value for given levels, `Expression.valueAt`, which has no jump,
`Expression.continuousOn_valueAt`. So the value changes little where the levels do. Among levels up
to a size `R` there is a distance within which any two sets of levels have values that differ by
less than a given number, `AreLevels.exists_near`.
-/

@[expose] public section

open Set

namespace MicroSimulator

namespace Document

/-- **The levels that a cell has by itself**, for species indexed by `ξ` and properties by `π`. -/
inductive Own (ξ π : Type*) where
  /-- the level of a species -/
  | species (s : ξ)
  /-- the value of a property -/
  | property (p : π)
  /-- a coordinate of the center -/
  | center (j : Fin 3)
  /-- the biomass -/
  | biomass
  /-- the length of the centerline under the load -/
  | length
  /-- the radius -/
  | radius
  deriving DecidableEq, Fintype

variable {κ ξ π : Type*}

/-- **Levels in order**: only a property and a coordinate of the center may be negative. -/
structure AreLevels (v : κ ⊕ Own ξ π → ℝ) : Prop where
  /-- no concentration is negative -/
  signal_nonneg : ∀ k, 0 ≤ v (.inl k)
  /-- no species is -/
  species_nonneg : ∀ s, 0 ≤ v (.inr (.species s))
  /-- nor the biomass -/
  biomass_nonneg : 0 ≤ v (.inr .biomass)
  /-- nor the length -/
  length_nonneg : 0 ≤ v (.inr .length)
  /-- nor the radius -/
  radius_nonneg : 0 ≤ v (.inr .radius)

/-- Levels that are in order have limits that are. -/
theorem isClosed_areLevels : IsClosed {v : κ ⊕ Own ξ π → ℝ | AreLevels v} := by
  have same : {v : κ ⊕ Own ξ π → ℝ | AreLevels v} = (⋂ k, {v | 0 ≤ v (.inl k)}) ∩
      (⋂ s, {v | 0 ≤ v (.inr (.species s))}) ∩ {v | 0 ≤ v (.inr .biomass)} ∩
        {v | 0 ≤ v (.inr .length)} ∩ {v | 0 ≤ v (.inr .radius)} := by
    ext v
    simp only [mem_inter_iff, mem_iInter, mem_ofPred_eq]
    exact ⟨fun h => ⟨⟨⟨⟨h.1, h.2⟩, h.3⟩, h.4⟩, h.5⟩, fun ⟨⟨⟨⟨a, b⟩, c⟩, d⟩, e⟩ => ⟨a, b, c, d, e⟩⟩
  have nonneg (i : κ ⊕ Own ξ π) : IsClosed {v : κ ⊕ Own ξ π → ℝ | 0 ≤ v i} :=
    isClosed_le continuous_const (continuous_apply i)
  rw [same]
  exact ((((isClosed_iInter fun _ => nonneg _).inter (isClosed_iInter fun _ => nonneg _)).inter
    (nonneg _)).inter (nonneg _)).inter (nonneg _)

/-- **What has no jump changes little where the levels do**: among levels up to a size `R`, it takes
levels some distance apart for values that differ by `ε`. -/
theorem AreLevels.exists_near [Finite κ] [Finite ξ] [Finite π] {f : (κ ⊕ Own ξ π → ℝ) → ℝ}
    (continuous : ContinuousOn f {v | AreLevels v}) (R : ℝ) {ε : ℝ} (ε_pos : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ v w, AreLevels v → AreLevels w → (∀ i, |v i| ≤ R) → (∀ i, |w i| ≤ R) →
      (∀ i, |v i - w i| < δ) → |f v - f w| < ε := by
  have := Fintype.ofFinite κ
  have := Fintype.ofFinite ξ
  have := Fintype.ofFinite π
  have compact : IsCompact ({v : κ ⊕ Own ξ π → ℝ | AreLevels v} ∩ univ.pi fun _ => Icc (-R) R) :=
    (isCompact_univ_pi fun _ => isCompact_Icc).inter_left isClosed_areLevels
  obtain ⟨δ, δ_pos, near⟩ := Metric.uniformContinuousOn_iff.mp
    (compact.uniformContinuousOn_of_continuous (continuous.mono inter_subset_left)) ε ε_pos
  refine ⟨δ, δ_pos, fun v w levels levels' small small' close => ?_⟩
  exact near v ⟨levels, fun i _ => abs_le.mp (small i)⟩ w ⟨levels', fun i _ => abs_le.mp (small' i)⟩
    ((dist_pi_lt_iff δ_pos).mpr close)

end Document

open Document

variable {κ ξ π : Type*}

/-- **The levels that a rule reads**, as a scope has them. -/
def Scope.levels (scope : Scope κ ξ π) : κ ⊕ Own ξ π → ℝ :=
  Sum.elim scope.signal fun
    | .species s => scope.species s
    | .property p => scope.property p
    | .center 0 => scope.cell .x
    | .center 1 => scope.cell .y
    | .center 2 => scope.cell .z
    | .biomass => scope.cell .volume
    | .length => scope.cell .length
    | .radius => scope.cell .radius

/-- The surface of a rod of the length `l` and the radius `r`. -/
noncomputable def surfaceOf (l r : ℝ) : ℝ :=
  2 * Real.pi * r * (l + 2 * r)

/-- **What a rule reads of given levels.** What is no level and is not made of levels is zero. -/
noncomputable def Scope.ofLevels (v : κ ⊕ Own ξ π → ℝ) : Scope κ ξ π where
  signal k := v (.inl k)
  species s := v (.inr (.species s))
  property p := v (.inr (.property p))
  cell
    | .x => v (.inr (.center 0))
    | .y => v (.inr (.center 1))
    | .z => v (.inr (.center 2))
    | .volume => v (.inr .biomass)
    | .length => v (.inr .length)
    | .radius => v (.inr .radius)
    | .surfaceArea => surfaceOf (v (.inr .length)) (v (.inr .radius))
    | _ => 0

namespace Expression

/-- **What cannot be negative**, for levels in order. -/
def isNonneg : Expression κ ξ π → Bool
  | constant c => 0 ≤ c
  | signal _ | species _ | unary .exponential _ => true
  | cell .volume | cell .length | cell .radius | cell .surfaceArea => true
  | binary .power a (constant p) => a.isNonneg || (p.den = 1 && p.num % 2 = 0)
  | binary .power a _ => a.isNonneg
  | binary .add a b | binary .multiply a b | binary .divide a b | binary .minimum a b =>
    a.isNonneg && b.isNonneg
  | binary .maximum a b => a.isNonneg || b.isNonneg
  | _ => false

/-- **What is positive**, for levels in order. -/
def isPositive : Expression κ ξ π → Bool
  | constant c => 0 < c
  | unary .exponential _ => true
  | binary .power a _ => a.isPositive
  | binary .add a b => (a.isPositive && b.isNonneg) || (a.isNonneg && b.isPositive)
  | binary .multiply a b | binary .divide a b | binary .minimum a b => a.isPositive && b.isPositive
  | binary .maximum a b => a.isPositive || b.isPositive
  | _ => false

/-- **Gradual expressions** follow the levels of a cell without a jump. -/
def isGradual : Expression κ ξ π → Bool
  | constant _ | signal _ | species _ | property _ => true
  | cell .x | cell .y | cell .z | cell .volume | cell .length | cell .radius | cell .surfaceArea =>
    true
  | unary .logarithm a => a.isGradual && a.isPositive
  | unary _ a => a.isGradual
  | binary .add a b | binary .subtract a b | binary .multiply a b | binary .minimum a b
  | binary .maximum a b => a.isGradual && b.isGradual
  | binary .divide a b => a.isGradual && b.isGradual && b.isPositive
  | binary .power a (constant p) => a.isGradual && (0 ≤ p || a.isPositive)
  | binary .power a b => a.isGradual && b.isGradual && a.isPositive
  | _ => false

/-- **The value of an expression at given levels.** -/
noncomputable def valueAt (e : Expression κ ξ π) (v : κ ⊕ Own ξ π → ℝ) : ℝ :=
  e.value (.ofLevels v)

/-- **A gradual expression reads levels alone.** -/
theorem valueAt_levels {scope : Scope κ ξ π} {e : Expression κ ξ π} (gradual : e.isGradual)
    (surface : scope.cell .surfaceArea = surfaceOf (scope.cell .length) (scope.cell .radius)) :
    e.valueAt scope.levels = e.value scope := by
  unfold valueAt
  fun_induction isGradual e <;>
    simp_all [value, Scope.ofLevels, Scope.levels]

variable {v : κ ⊕ Own ξ π → ℝ}

/-- What cannot be negative is not. -/
theorem valueAt_nonneg (levels : AreLevels v) {e : Expression κ ξ π} (sign : e.isNonneg) :
    0 ≤ e.valueAt v := by
  unfold valueAt
  fun_induction isNonneg e with
  | case1 c => exact Rat.cast_nonneg.mpr (of_decide_eq_true sign)
  | case2 k => exact levels.signal_nonneg k
  | case3 s => exact levels.species_nonneg s
  | case4 => exact (Real.exp_pos _).le
  | case5 => exact levels.biomass_nonneg
  | case6 => exact levels.length_nonneg
  | case7 => exact levels.radius_nonneg
  | case8 =>
    have := levels.length_nonneg
    have := levels.radius_nonneg
    change 0 ≤ surfaceOf _ _
    unfold surfaceOf
    positivity
  | case9 a p step =>
    change 0 ≤ a.value _ ^ (p : ℝ)
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at sign
    rcases sign with sign | ⟨whole, even⟩
    · exact Real.rpow_nonneg (step sign) _
    · have p_eq : (p : ℝ) = (p.num : ℤ) := by
        exact_mod_cast (Rat.den_eq_one_iff p).mp whole |>.symm
      rw [p_eq, Real.rpow_intCast]
      exact (Int.even_iff.mpr even).zpow_nonneg _
  | case10 a b _ step => exact Real.rpow_nonneg (step sign) _
  | case11 a b first second =>
    exact add_nonneg (first (Bool.and_eq_true_iff.mp sign).1)
      (second (Bool.and_eq_true_iff.mp sign).2)
  | case12 a b first second =>
    exact mul_nonneg (first (Bool.and_eq_true_iff.mp sign).1)
      (second (Bool.and_eq_true_iff.mp sign).2)
  | case13 a b first second =>
    exact div_nonneg (first (Bool.and_eq_true_iff.mp sign).1)
      (second (Bool.and_eq_true_iff.mp sign).2)
  | case14 a b first second =>
    exact le_min (first (Bool.and_eq_true_iff.mp sign).1)
      (second (Bool.and_eq_true_iff.mp sign).2)
  | case15 a b first second =>
    exact le_max_iff.mpr ((Bool.or_eq_true_iff.mp sign).imp first second)
  | case16 => exact absurd sign (by simp)

/-- What is positive is. -/
theorem valueAt_pos (levels : AreLevels v) {e : Expression κ ξ π} (sign : e.isPositive) :
    0 < e.valueAt v := by
  unfold valueAt
  fun_induction isPositive e with
  | case1 c => exact Rat.cast_pos.mpr (of_decide_eq_true sign)
  | case2 => exact Real.exp_pos _
  | case3 a b step => exact Real.rpow_pos_of_pos (step sign) _
  | case4 a b first second =>
    simp only [Bool.or_eq_true, Bool.and_eq_true] at sign
    rcases sign with ⟨pos, nonneg⟩ | ⟨nonneg, pos⟩
    · exact add_pos_of_pos_of_nonneg (first pos) (valueAt_nonneg levels nonneg)
    · exact add_pos_of_nonneg_of_pos (valueAt_nonneg levels nonneg) (second pos)
  | case5 a b first second =>
    exact mul_pos (first (Bool.and_eq_true_iff.mp sign).1) (second (Bool.and_eq_true_iff.mp sign).2)
  | case6 a b first second =>
    exact div_pos (first (Bool.and_eq_true_iff.mp sign).1) (second (Bool.and_eq_true_iff.mp sign).2)
  | case7 a b first second =>
    exact lt_min (first (Bool.and_eq_true_iff.mp sign).1) (second (Bool.and_eq_true_iff.mp sign).2)
  | case8 a b first second =>
    exact lt_max_iff.mpr ((Bool.or_eq_true_iff.mp sign).imp first second)
  | case9 => exact absurd sign (by simp)

/-- **A gradual expression has no jump** among levels in order. -/
theorem continuousOn_valueAt {e : Expression κ ξ π} (gradual : e.isGradual) :
    ContinuousOn e.valueAt {v | AreLevels v} := by
  have pos {a : Expression κ ξ π} (sign : a.isPositive) (v) (mem : v ∈ {v | AreLevels v}) :
      a.valueAt v ≠ 0 := (valueAt_pos mem sign).ne'
  have level (i : κ ⊕ Own ξ π) : ContinuousOn (fun v : κ ⊕ Own ξ π → ℝ => v i) {v | AreLevels v} :=
    (continuous_apply i).continuousOn
  fun_induction isGradual e with
  | case1 => exact continuousOn_const
  | case2 | case3 | case4 | case5 | case6 | case7 | case8 | case9 | case10 => exact level _
  | case11 =>
    exact (continuousOn_const.mul (level (.inr .radius))).mul
      ((level (.inr .length)).add (continuousOn_const.mul (level (.inr .radius))))
  | case12 a step =>
    simp only [Bool.and_eq_true] at gradual
    exact (step gradual.1).log (pos gradual.2)
  | case13 op a ne step =>
    cases op with
    | negate => exact (step gradual).neg
    | exponential => exact (step gradual).rexp
    | logarithm => exact absurd rfl ne
  | case14 a b first second =>
    simp only [Bool.and_eq_true] at gradual
    exact (first gradual.1).add (second gradual.2)
  | case15 a b first second =>
    simp only [Bool.and_eq_true] at gradual
    exact (first gradual.1).sub (second gradual.2)
  | case16 a b first second =>
    simp only [Bool.and_eq_true] at gradual
    exact (first gradual.1).mul (second gradual.2)
  | case17 a b first second =>
    simp only [Bool.and_eq_true] at gradual
    exact (first gradual.1).inf (second gradual.2)
  | case18 a b first second =>
    simp only [Bool.and_eq_true] at gradual
    exact (first gradual.1).sup (second gradual.2)
  | case19 a b first second =>
    simp only [Bool.and_eq_true] at gradual
    exact (first gradual.1.1).div (second gradual.1.2) (pos gradual.2)
  | case20 a p step =>
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at gradual
    exact ContinuousOn.rpow_const (step gradual.1) fun v mem =>
      gradual.2.symm.imp (fun sign => pos sign v mem) Rat.cast_nonneg.mpr
  | case21 a b _ first second =>
    simp only [Bool.and_eq_true] at gradual
    exact ContinuousOn.rpow (first gradual.1.1) (second gradual.1.2) fun v mem =>
      .inl (pos gradual.2 v mem)
  | case22 => exact absurd gradual (by simp)

end Expression

end MicroSimulator
