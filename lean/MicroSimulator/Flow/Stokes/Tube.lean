module

public import Mathlib.Analysis.SpecialFunctions.SmoothTransition /- smoothTransition -/
public import Mathlib.MeasureTheory.Integral.Pi /- integrals of products -/
public import MicroSimulator.Device.Channel /- contDiff_coordinate -/
public import MicroSimulator.Flow.Stokes.Sheltered /- integral_inner_gradient -/

/-!
# A smooth flow along a way

A fluid that clings to the walls gets from one place to another if it has room for a tube. This
module builds the flow in the tube. It has to be smooth, to vanish at the walls, and to be neither
drawn from nowhere nor lost anywhere on the way.

Smear a point source over a small cube around the place `p`, `source r p`, so that it brings in one
unit in all, `integral_source`. Between two places that differ along one axis goes the *jet*
`jet r i p q` along that axis. It is as wide as the cube, and it takes up at `p` what the source
there brings in, and leaves it at `q`: its divergence is the source at `p` less that at `q`,
`div_jet`. It stays in the *sleeve* of the two places, the cubes around the places between them.

Jets join. What one leaves at a place the next takes up there, so a way that turns corners carries a
flow as well, whose divergence is the source at its start less that at its end. `Tube r W p q` says
that there is such a flow within the set `W`. Where both ends lie outside of a device its flow makes
no fluid inside. What it carries from port to port is then one unit, because a field that is one
around `q` and zero around `p` rises by one along it, `integral_inner_gradient_of_div`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ContDiff Gradient RealInnerProductSpace

namespace MicroSimulator

variable {r : ℝ}

/-! ### Along one line -/

/-- **A smooth rise** from zero to one, between `-r` and `r`. -/
noncomputable def rise (r t : ℝ) : ℝ := Real.smoothTransition ((t / r + 1) / 2)

/-- **How steep it is.** -/
noncomputable def pulse (r : ℝ) : ℝ → ℝ := deriv (rise r)

/-- The rise is smooth. -/
theorem contDiff_rise : ContDiff ℝ ∞ (rise r) :=
  Real.smoothTransition.contDiff.comp
    (((contDiff_id.div_const r).add contDiff_const).div_const 2)

/-- So is its slope. -/
theorem contDiff_pulse : ContDiff ℝ ∞ (pulse r) := contDiff_infty_iff_deriv.mp contDiff_rise |>.2

/-- The slope is the slope. -/
theorem hasDerivAt_rise (t : ℝ) : HasDerivAt (rise r) (pulse r t) t :=
  (contDiff_rise.differentiable (by simp) t).hasDerivAt

/-- Before `-r` it has not begun. -/
theorem rise_of_le (r_pos : 0 < r) {t : ℝ} (le : t ≤ -r) : rise r t = 0 := by
  refine Real.smoothTransition.zero_of_nonpos ?_
  have : t / r ≤ -1 := by rwa [div_le_iff₀ r_pos, neg_one_mul]
  linarith

/-- After `r` it is over. -/
theorem rise_of_ge (r_pos : 0 < r) {t : ℝ} (ge : r ≤ t) : rise r t = 1 := by
  refine Real.smoothTransition.one_of_one_le ?_
  have : 1 ≤ t / r := by rwa [le_div_iff₀ r_pos, one_mul]
  linarith

/-- Farther away than `r` nothing changes. -/
theorem pulse_eq_zero (r_pos : 0 < r) {t : ℝ} (far : r < |t|) : pulse r t = 0 := by
  rcases lt_abs.mp far with after | before
  · have same : rise r =ᶠ[𝓝 t] fun _ => 1 := by
      filter_upwards [Ioi_mem_nhds after] with s s_mem using rise_of_ge r_pos (le_of_lt s_mem)
    rw [pulse, same.deriv_eq, deriv_const]
  · have same : rise r =ᶠ[𝓝 t] fun _ => 0 := by
      filter_upwards [Iio_mem_nhds (lt_neg.mp before)] with s s_mem
      exact rise_of_le r_pos (le_of_lt s_mem)
    rw [pulse, same.deriv_eq, deriv_const]

/-- **The slope adds up to one.** -/
theorem integral_pulse (r_pos : 0 < r) : ∫ t, pulse r t = 1 := by
  have support : Function.support (pulse r) ⊆ Ioc (-(2 * r)) (2 * r) := fun t t_mem => by
    have near : |t| ≤ r := not_lt.mp fun far => t_mem (pulse_eq_zero r_pos far)
    obtain ⟨low, high⟩ := abs_le.mp near
    exact ⟨by linarith, by linarith⟩
  rw [← intervalIntegral.integral_eq_integral_of_support_subset support,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hasDerivAt_rise t)
      (contDiff_pulse.continuous.intervalIntegrable _ _),
    rise_of_ge r_pos (by linarith), rise_of_le r_pos (by linarith), sub_zero]

/-! ### Sources and jets -/

/-- **A source around a place** that brings in one unit, smeared over a cube of the half width
`r`. -/
noncomputable def source (r : ℝ) (p x : ℝ³) : ℝ := ∏ i, pulse r (x i - p i)

/-- **A jet along the axis `i`** from the place `p` to the place `q`. -/
noncomputable def jet (r : ℝ) (i : Fin 3) (p q x : ℝ³) : ℝ³ :=
  ((rise r (x i - p i) - rise r (x i - q i)) *
    ∏ j, pulse r (x (i.succAbove j) - p (i.succAbove j))) • EuclideanSpace.single i 1

/-- **The sleeve of two places**: the box around the cubes of the half width `r` about both. -/
def sleeve (r : ℝ) (p q : ℝ³) : Set ℝ³ :=
  {x | ∀ i, min (p i) (q i) - r ≤ x i ∧ x i ≤ max (p i) (q i) + r}

/-- A sleeve is compact. -/
theorem isCompact_sleeve (r : ℝ) (p q : ℝ³) : IsCompact (sleeve r p q) := by
  have same : sleeve r p q = toCoordinates ⁻¹'
      Icc (fun i => min (p i) (q i) - r) (fun i => max (p i) (q i) + r) := by
    ext x
    exact forall_and
  rw [same]
  exact toCoordinates.toHomeomorph.isCompact_preimage.mpr isCompact_Icc

/-- The cube about one end lies in the sleeve. -/
theorem sleeve_self_subset (r : ℝ) (p q : ℝ³) : sleeve r p p ⊆ sleeve r p q := fun x x_mem i => by
  obtain ⟨low, high⟩ := x_mem i
  rw [min_self] at low
  rw [max_self] at high
  exact ⟨(sub_le_sub_right (min_le_left _ _) r).trans low,
    high.trans (add_le_add_left (le_max_left _ _) r)⟩

/-- A sleeve has no first end. -/
theorem sleeve_comm (r : ℝ) (p q : ℝ³) : sleeve r p q = sleeve r q p := by
  simp only [sleeve, min_comm, max_comm]

/-- A source is nothing outside its cube. -/
theorem source_eq_zero (r_pos : 0 < r) {p x : ℝ³} (x_notMem : x ∉ sleeve r p p) :
    source r p x = 0 := by
  by_contra some
  refine x_notMem fun i => ?_
  have near : |x i - p i| ≤ r := not_lt.mp fun far =>
    some (Finset.prod_eq_zero (Finset.mem_univ i) (pulse_eq_zero r_pos far))
  obtain ⟨low, high⟩ := abs_le.mp near
  rw [min_self, max_self]
  exact ⟨by linarith, by linarith⟩

/-- A source is smooth. -/
theorem contDiff_source (p : ℝ³) : ContDiff ℝ ∞ (source r p) :=
  contDiff_prod fun i _ => contDiff_pulse.comp ((contDiff_coordinate i).sub contDiff_const)

/-- **A source brings in one unit.** -/
theorem integral_source (r_pos : 0 < r) (p : ℝ³) : ∫ x, source r p x = 1 := by
  have coordinates := (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp
    (Fin 3)).integral_comp' (g := fun y : Fin 3 → ℝ => ∏ i, pulse r (y i - p i))
  refine coordinates.trans ?_
  rw [integral_fintype_prod_volume_eq_prod fun i t => pulse r (t - p i)]
  refine Finset.prod_eq_one fun i _ => ?_
  rw [integral_sub_right_eq_self (pulse r), integral_pulse r_pos]

/-- A jet stays in its sleeve. -/
theorem jet_eq_zero (r_pos : 0 < r) {i : Fin 3} {p q x : ℝ³}
    (along : ∀ j, j ≠ i → q j = p j) (x_notMem : x ∉ sleeve r p q) : jet r i p q x = 0 := by
  by_contra some
  refine x_notMem fun k => ?_
  have some := (smul_ne_zero_iff.mp some).1
  obtain ⟨moves, wide⟩ := mul_ne_zero_iff.mp some
  by_cases k_eq : k = i
  · subst k_eq
    refine ⟨not_lt.mp fun before => moves ?_, not_lt.mp fun after => moves ?_⟩
    · have := min_le_left (p k) (q k)
      have := min_le_right (p k) (q k)
      rw [rise_of_le r_pos (by linarith), rise_of_le r_pos (by linarith), sub_zero]
    · have := le_max_left (p k) (q k)
      have := le_max_right (p k) (q k)
      rw [rise_of_ge r_pos (by linarith), rise_of_ge r_pos (by linarith), sub_self]
  · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq k_eq
    have near : |x (i.succAbove j) - p (i.succAbove j)| ≤ r := not_lt.mp fun far =>
      wide (Finset.prod_eq_zero (Finset.mem_univ j) (pulse_eq_zero r_pos far))
    obtain ⟨low, high⟩ := abs_le.mp near
    rw [along _ k_eq, min_self, max_self]
    exact ⟨by linarith, by linarith⟩

/-- A jet is smooth. -/
theorem contDiff_jet (i : Fin 3) (p q : ℝ³) : ContDiff ℝ ∞ (jet r i p q) := by
  have shifted (k : Fin 3) (c : ℝ) : ContDiff ℝ ∞ fun x : ℝ³ => x k - c :=
    (contDiff_coordinate k).sub contDiff_const
  exact (((contDiff_rise.comp (shifted i _)).sub (contDiff_rise.comp (shifted i _))).mul
    (contDiff_prod fun j _ => contDiff_pulse.comp (shifted _ _))).smul contDiff_const

/-- **A jet takes up the source at its start** and leaves it at its end. -/
theorem div_jet {i : Fin 3} {p q : ℝ³} (along : ∀ j, j ≠ i → q j = p j) (x : ℝ³) :
    div (jet r i p q) x = source r p x - source r q x := by
  let amount (x : ℝ³) : ℝ := (rise r (x i - p i) - rise r (x i - q i)) *
    ∏ j, pulse r (x (i.succAbove j) - p (i.succAbove j))
  have smooth : ContDiff ℝ ∞ amount := by
    have shifted (k : Fin 3) (c : ℝ) : ContDiff ℝ ∞ fun x : ℝ³ => x k - c :=
      (contDiff_coordinate k).sub contDiff_const
    exact ((contDiff_rise.comp (shifted i _)).sub (contDiff_rise.comp (shifted i _))).mul
      (contDiff_prod fun j _ => contDiff_pulse.comp (shifted _ _))
  have differentiable := smooth.differentiable (by simp) x
  have whole : HasFDerivAt (jet r i p q)
      ((fderiv ℝ amount x).smulRight (EuclideanSpace.single i (1 : ℝ))) x :=
    differentiable.hasFDerivAt.smul_const _
  -- only the change along the axis of the jet counts
  have single : div (jet r i p q) x = fderiv ℝ amount x (EuclideanSpace.single i 1) := by
    unfold div
    rw [whole.fderiv, Finset.sum_eq_single_of_mem i (Finset.mem_univ i) fun k _ ne => by simp [ne]]
    simp
  have line : HasLineDerivAt ℝ amount ((pulse r (x i - p i) - pulse r (x i - q i)) *
      ∏ j, pulse r (x (i.succAbove j) - p (i.succAbove j))) x (EuclideanSpace.single i 1) := by
    have others (t : ℝ) : ∏ j, pulse r ((x + t • EuclideanSpace.single i (1 : ℝ) : ℝ³)
        (i.succAbove j) - p (i.succAbove j)) =
          ∏ j, pulse r (x (i.succAbove j) - p (i.succAbove j)) :=
      Finset.prod_congr rfl fun j _ => by simp
    have rising (c : ℝ) : HasDerivAt (fun t : ℝ => rise r
        ((x + t • EuclideanSpace.single i (1 : ℝ) : ℝ³) i - c)) (pulse r (x i - c)) 0 := by
      have moving : HasDerivAt (fun t : ℝ => x i + t - c) 1 0 :=
        ((hasDerivAt_id (0 : ℝ)).const_add (x i)).sub_const c
      have value : HasDerivAt (rise r) (pulse r (x i - c)) (x i + 0 - c) := by
        simpa using hasDerivAt_rise (r := r) (x i - c)
      simpa [Function.comp_def] using value.comp 0 moving
    unfold HasLineDerivAt
    simp only [amount, others]
    exact ((rising _).sub (rising _)).mul_const _
  have product (c : ℝ³) (same : ∀ j, j ≠ i → c j = p j) : source r c x =
      pulse r (x i - c i) * ∏ j, pulse r (x (i.succAbove j) - p (i.succAbove j)) := by
    rw [source, Fin.prod_univ_succAbove _ i]
    refine congrArg _ (Finset.prod_congr rfl fun j _ => ?_)
    rw [same _ (Fin.succAbove_ne i j)]
  rw [single, ← differentiable.lineDeriv_eq_fderiv, line.lineDeriv, product p fun _ _ => rfl,
    product q along, sub_mul]

/-! ### Tubes -/

/-- **A smooth flow along a way** within a set, from the place `p` to the place `q`. -/
def Tube (r : ℝ) (W : Set ℝ³) (p q : ℝ³) : Prop :=
  ∃ φ : ℝ³ → ℝ³, ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ W ∧
    ∀ x, div φ x = source r p x - source r q x

namespace Tube

variable {W : Set ℝ³} {p q q' : ℝ³}

/-- Nothing has to flow to stay. -/
theorem refl (r : ℝ) (W : Set ℝ³) (p : ℝ³) : Tube r W p p :=
  ⟨0, contDiff_const, .zero, by simp, fun x => by simp [div]⟩

/-- **Ways join.** -/
theorem trans (way : Tube r W p q) (way' : Tube r W q q') : Tube r W p q' := by
  obtain ⟨φ, smooth, compact, inside, turns⟩ := way
  obtain ⟨φ', smooth', compact', inside', turns'⟩ := way'
  refine ⟨φ + φ', smooth.add smooth', compact.add compact',
    (tsupport_add φ φ').trans (union_subset inside inside'), fun x => ?_⟩
  refine (div_add (smooth.differentiable (by simp) x) (smooth'.differentiable (by simp) x)).trans ?_
  rw [turns, turns']
  ring

/-- **A jet is a way.** -/
theorem straight (r_pos : 0 < r) {i : Fin 3} (along : ∀ j, j ≠ i → q j = p j)
    (inside : sleeve r p q ⊆ W) : Tube r W p q := by
  have support : Function.support (jet r i p q) ⊆ sleeve r p q := fun x some => by
    by_contra x_notMem
    exact some (jet_eq_zero r_pos along x_notMem)
  have compact := isCompact_sleeve r p q
  exact ⟨jet r i p q, contDiff_jet i p q, .of_support_subset_isCompact compact support,
    (closure_minimal support compact.isClosed).trans inside, div_jet along⟩

end Tube

/-- **What a flow does to the slope of a field**: it carries as much as its sources bring in, from
the level of the field at the one to that at the other. -/
theorem integral_inner_gradient_of_div (r_pos : 0 < r) {φ : ℝ³ → ℝ³} (smooth : ContDiff ℝ ∞ φ)
    (compact : HasCompactSupport φ) {p q : ℝ³}
    (turns : ∀ x, div φ x = source r p x - source r q x) {ψ : ℝ³ → ℝ} (smooth' : ContDiff ℝ ∞ ψ)
    {a b : ℝ} (first : ∀ x ∈ sleeve r p p, ψ x = a) (last : ∀ x ∈ sleeve r q q, ψ x = b) :
    ∫ x, ⟪φ x, ∇ ψ x⟫ = b - a := by
  have component (i : Fin 3) (x : ℝ³) : HasFDerivAt (fun y => φ y i)
      ((EuclideanSpace.proj i : ℝ³ →L[ℝ] ℝ).comp (fderiv ℝ φ x)) x :=
    (EuclideanSpace.proj i : ℝ³ →L[ℝ] ℝ).hasFDerivAt.comp x
      (smooth.differentiable (by simp) x).hasFDerivAt
  have component_smooth (i : Fin 3) : ContDiff ℝ ∞ fun x => φ x i :=
    (contDiff_coordinate i).comp smooth
  have component_compact (i : Fin 3) : HasCompactSupport fun x => φ x i :=
    compact.comp_left (g := fun y : ℝ³ => y i) rfl
  have slope_continuous {f : ℝ³ → ℝ} (f_smooth : ContDiff ℝ ∞ f) (i : Fin 3) :
      Continuous fun x => fderiv ℝ f x (EuclideanSpace.single i 1) :=
    (f_smooth.continuous_fderiv (by simp)).clm_apply continuous_const
  have slope_compact (i : Fin 3) : HasCompactSupport fun x =>
      fderiv ℝ (fun y => φ y i) x (EuclideanSpace.single i 1) :=
    ((component_compact i).fderiv (𝕜 := ℝ)).comp_left
      (g := fun L : ℝ³ →L[ℝ] ℝ => L (EuclideanSpace.single i 1)) (by simp)
  have first_integrable (i : Fin 3) : Integrable fun x =>
      φ x i * fderiv ℝ ψ x (EuclideanSpace.single i 1) :=
    ((component_smooth i).continuous.mul
      (slope_continuous smooth' i)).integrable_of_hasCompactSupport (component_compact i).mul_right
  have second_integrable (i : Fin 3) : Integrable fun x =>
      fderiv ℝ (fun y => φ y i) x (EuclideanSpace.single i 1) * ψ x :=
    ((slope_continuous (component_smooth i) i).mul
      smooth'.continuous).integrable_of_hasCompactSupport (slope_compact i).mul_right
  have parts (i : Fin 3) := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (second_integrable i) (first_integrable i)
    (((component_smooth i).continuous.mul smooth'.continuous).integrable_of_hasCompactSupport
      (component_compact i).mul_right)
    (fun x _ => (component_smooth i).differentiable (by simp) x)
    (fun x _ => smooth'.differentiable (by simp) x)
  have moved : ∫ x, ⟪φ x, ∇ ψ x⟫ = -∫ x, div φ x * ψ x := by
    have left (x : ℝ³) : ⟪φ x, ∇ ψ x⟫ =
        ∑ i, φ x i * fderiv ℝ ψ x (EuclideanSpace.single i 1) := by
      rw [PiLp.inner_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [gradient_apply]
      simp [mul_comm]
    have right (x : ℝ³) : div φ x * ψ x =
        ∑ i, fderiv ℝ (fun y => φ y i) x (EuclideanSpace.single i 1) * ψ x := by
      rw [div, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [(component i x).fderiv]
      rfl
    simp only [left, right]
    rw [integral_finsetSum _ fun i _ => first_integrable i,
      integral_finsetSum _ fun i _ => second_integrable i, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => parts i
  have amount {c : ℝ³} {v : ℝ} (near : ∀ x ∈ sleeve r c c, ψ x = v) :
      (fun x => source r c x * ψ x) = fun x => source r c x * v := funext fun x => by
    by_cases x_mem : x ∈ sleeve r c c
    · rw [near x x_mem]
    · rw [source_eq_zero r_pos x_mem, zero_mul, zero_mul]
  have source_integrable (c : ℝ³) (v : ℝ) : Integrable fun x => source r c x * v :=
    ((contDiff_source c).continuous.integrable_of_hasCompactSupport
      (.of_support_subset_isCompact (isCompact_sleeve r c c) fun x some => by
        by_contra x_notMem
        exact some (source_eq_zero r_pos x_notMem))).mul_const v
  rw [moved]
  simp only [turns, sub_mul]
  have each (x : ℝ³) : source r p x * ψ x - source r q x * ψ x =
      source r p x * a - source r q x * b :=
    congrArg₂ (· - ·) (congrFun (amount first) x) (congrFun (amount last) x)
  simp only [each]
  rw [integral_sub (source_integrable p a) (source_integrable q b),
    integral_mul_const, integral_mul_const, integral_source r_pos, integral_source r_pos]
  ring

end MicroSimulator
