module

public import MicroSimulator.Cells.TentBound /- exists_inv_tentMass_le, abs_tent_sub_le -/
public import MicroSimulator.Coupling.Exchange.VolumeFraction /- crowding -/
public import MicroSimulator.Mechanics.Contact.Force.ColonyForce /- coloniesWithin -/

/-!
# How crowded a cell is

The volume of each cell is spread over the space around it with the weights of a tent of one radius
`R`. Together the cells fill at the point `x` the fraction

  `ϕ(x) = ∑ₖ Vₖ e(yₖ) tent(x - yₖ) / m(yₖ)`

of space, where `yₖ` is the place of the cell `k`, `Vₖ` its volume, `m` the mass of its tent in the
device, and `e` how much it is in touch with the fluid. The crowding of a cell is that of the
fraction at its own place, which counts its own volume with that of the others, up to a cap.

The fraction varies with the places and the shapes of the cells without a jump
(`isSteady_fractionAround`), and with it the crowding (`isSteady_crowdAround`). So the drag that a
crowd adds to a cell has none either.
-/

@[expose] public section

open MeasureTheory Real

namespace MicroSimulator

/-- **The weight of a tent about `y`, over its height**: how much its cell is in touch with the
fluid, over the mass of the tent in the device. -/
noncomputable def tentScale {σ : Type*} (device : Device σ) (R : ℝ) (y : ℝ³) : ℝ :=
  exposure device R y * (tentMass device R y)⁻¹

/-- **The fraction of space that cells fill** around the cell `i`, for tents of the radius `R`,
where `seat` gives the place at which a cell is taken to be. -/
noncomputable def fractionAround {σ : Type*} (device : Device σ) (seat : ℝ³ → ℝ³) (R : ℝ)
    {ι : Type*} [Fintype ι] (x : ι → RodPlace ℝ³) (i : ι) : ℝ :=
  ∑ k, (π * (x k).2.2.2 ^ 2 * (x k).2.2.1 + 4 / 3 * π * (x k).2.2.2 ^ 3) *
    (tentScale device R (seat (x k).1) * tent R (seat (x k).1) (seat (x i).1))

/-- **How crowded a cell is**, for the hindrance `k` and the greatest fraction `cap`. The places are
any, also those of no rod, and a fraction below zero crowds as none does. -/
noncomputable def crowdAround {σ : Type*} (device : Device σ) (seat : ℝ³ → ℝ³) (R k cap : ℝ)
    {ι : Type*} [Fintype ι] (x : ι → RodPlace ℝ³) (i : ι) : ℝ :=
  crowding k (min (max 0 (fractionAround device seat R x i)) cap)

variable {σ : Type*} {device : Device σ} {seat : ℝ³ → ℝ³} {R k cap : ℝ}

/-- A cell is never crowded by less than nothing. -/
theorem crowdAround_nonneg (k_nonneg : 0 ≤ k) (cap_pos : 0 < cap) (cap_lt_one : cap < 1)
    {ι : Type*} [Fintype ι] (x : ι → RodPlace ℝ³) (i : ι) :
    0 ≤ crowdAround device seat R k cap x i :=
  crowding_nonneg k_nonneg (le_min (le_max_left _ _) cap_pos.le)
    ((min_le_right _ _).trans_lt cap_lt_one)

/-- Nor by more than the greatest fraction does. -/
theorem crowdAround_le (k_nonneg : 0 ≤ k) (cap_pos : 0 < cap) (cap_lt_one : cap < 1)
    {ι : Type*} [Fintype ι] (x : ι → RodPlace ℝ³) (i : ι) :
    crowdAround device seat R k cap x i ≤ crowding k cap :=
  crowding_mono k_nonneg (le_min (le_max_left _ _) cap_pos.le) (min_le_right _ _) cap_lt_one

/-- **The scale of a tent varies with its place without a jump**, wherever the place is. -/
theorem isSteady_tentScale (bounded : Bornology.IsBounded device.Ω) (R_pos : 0 < R) :
    IsSteady Set.univ (tentScale device R) := by
  rcases device.Ω.eq_empty_or_nonempty with empty | part
  · have none : tentScale device R = fun _ => 0 := by
      funext y
      simp [tentScale, tentMass, empty]
    exact none ▸ .const 0
  have finite : volume device.Ω ≠ ⊤ := bounded.measure_lt_top.ne
  obtain ⟨W, W_nonneg, W_le⟩ :=
    exists_inv_tentMass_le device bounded (greatest := R) R_pos
  set V := (volume.restrict device.Ω).real Set.univ
  have mass_nonneg (y) : 0 ≤ tentMass device R y := integral_nonneg (tent_nonneg _ _)
  have masses (y y' : ℝ³) :
      |tentMass device R y - tentMass device R y'| ≤ 3 / R * V * dist y y' := by
    unfold tentMass
    rw [← integral_sub (integrable_tent R_pos y).integrableOn
      (integrable_tent R_pos y').integrableOn, ← Real.norm_eq_abs]
    refine (norm_setIntegral_le_of_norm_le_const (C := 3 / R * dist y y') finite.lt_top
      fun x _ => ?_).trans_eq ?_
    · refine (Real.norm_eq_abs _).trans_le
        ((abs_tent_sub_le R_pos le_rfl le_rfl le_rfl).trans_eq ?_)
      rw [sub_self, abs_zero]
      ring
    · simp only [V, measureReal_def, Measure.restrict_apply_univ]
      ring
  have touches (y y' : ℝ³) :
      |exposure device R y - exposure device R y'| ≤ 5 / 2 / R * dist y y' := by
    unfold exposure
    refine (abs_max_sub_max_le_max _ _ _ _).trans ?_
    rw [sub_self, abs_zero, max_eq_right (abs_nonneg _), sub_sub_sub_cancel_left, ← sub_div,
      abs_div, abs_of_pos (by positivity : 0 < 2 / 5 * R), abs_sub_comm,
      div_le_iff₀ (by positivity)]
    refine ((Metric.lipschitz_infDist_pt device.Ω).dist_le_mul y y').trans_eq ?_
    rw [NNReal.coe_one]
    field_simp
  have small {y : ℝ³} (touch : exposure device R y ≠ 0) : (tentMass device R y)⁻¹ ≤ W :=
    W_le R y le_rfl le_rfl (by linarith [infDist_lt_of_exposure device R_pos touch])
  have scale_nonneg (y) : 0 ≤ tentScale device R y :=
    mul_nonneg (exposure_nonneg _ _ _) (inv_nonneg.mpr (mass_nonneg y))
  let K := 5 / 2 / R * W + W * (3 / R * V) * W
  have K_nonneg : 0 ≤ K := by positivity
  -- the second of the two places may be taken to touch the fluid
  have half (y y' : ℝ³) (touch' : exposure device R y' ≠ 0) :
      |tentScale device R y - tentScale device R y'| ≤ K * dist y y' := by
    have near := touches y y'
    unfold tentScale
    by_cases touch : exposure device R y = 0
    · rw [touch, zero_sub, abs_neg, abs_of_nonneg (exposure_nonneg _ _ _)] at near
      rw [touch, zero_mul, zero_sub, abs_neg,
        abs_of_nonneg (mul_nonneg (exposure_nonneg _ _ _) (inv_nonneg.mpr (mass_nonneg y')))]
      calc exposure device R y' * (tentMass device R y')⁻¹ ≤ 5 / 2 / R * dist y y' * W :=
            mul_le_mul near (small touch') (inv_nonneg.mpr (mass_nonneg y')) (by positivity)
        _ ≤ K * dist y y' := by
            have : 0 ≤ W * (3 / R * V) * W * dist y y' := by positivity
            simp only [K]
            linarith
    · have pos {y : ℝ³} (touch : exposure device R y ≠ 0) : 0 < tentMass device R y :=
        tentMass_pos device R_pos part
          (by linarith [infDist_lt_of_exposure device R_pos touch])
      have m_pos := pos touch
      have m'_pos := pos touch'
      have low := small touch
      have low' := small touch'
      have one := exposure_le_one device R_pos y'
      have e'_nonneg := exposure_nonneg device R y'
      have apart := masses y' y
      set e := exposure device R y
      set e' := exposure device R y'
      set m := tentMass device R y
      set m' := tentMass device R y'
      have split : e * m⁻¹ - e' * m'⁻¹ = (e - e') * m⁻¹ + e' * (m⁻¹ * (m' - m) * m'⁻¹) := by
        field_simp
        ring
      rw [split]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul e', abs_mul, abs_mul m⁻¹, abs_of_nonneg e'_nonneg,
        abs_of_pos (inv_pos.mpr m_pos), abs_of_pos (inv_pos.mpr m'_pos)]
      calc |e - e'| * m⁻¹ + e' * (m⁻¹ * |m' - m| * m'⁻¹)
          ≤ 5 / 2 / R * dist y y' * W + 1 * (W * (3 / R * V * dist y y') * W) := by
            rw [dist_comm y' y] at apart
            gcongr
        _ = K * dist y y' := by simp only [K]; ring
  refine ⟨⟨W, fun y _ => ?_⟩, K, fun y _ y' _ => ?_⟩
  · rw [Real.norm_of_nonneg (scale_nonneg y)]
    unfold tentScale
    by_cases touch : exposure device R y = 0
    · rwa [touch, zero_mul]
    · exact (mul_le_of_le_one_left (inv_nonneg.mpr (mass_nonneg y))
        (exposure_le_one device R_pos y)).trans (small touch)
  · by_cases touch' : exposure device R y' = 0
    · by_cases touch : exposure device R y = 0
      · unfold tentScale
        rw [touch, touch', zero_mul, zero_mul, sub_self, norm_zero]
        positivity
      · rw [norm_sub_rev, dist_comm]
        exact half y' y touch
    · exact half y y' touch'

/-- A tent of one radius varies with its place, and with the point at which it is taken, without a
jump. -/
theorem isSteady_tent (R_pos : 0 < R) :
    IsSteady (Set.univ : Set (ℝ³ × ℝ³)) fun p => tent R p.1 p.2 := by
  have swap (y x : ℝ³) : tent R y x = tent R x y := by
    unfold tent
    simp only [abs_sub_comm]
  have one (y y' x : ℝ³) : |tent R y x - tent R y' x| ≤ 3 / R * dist y y' := by
    refine (abs_tent_sub_le R_pos le_rfl le_rfl le_rfl).trans_eq ?_
    rw [sub_self, abs_zero]
    ring
  refine ⟨⟨1, fun p _ => ?_⟩, 3 / R + 3 / R, fun p _ q _ => ?_⟩
  · rw [Real.norm_of_nonneg (tent_nonneg _ _ _)]
    exact tent_le_one R_pos _ _
  · have second := one p.2 q.2 q.1
    rw [swap p.2, swap q.2] at second
    refine (abs_sub_le _ (tent R q.1 p.2) _).trans ?_
    rw [add_mul]
    refine add_le_add ((one _ _ _).trans ?_) (second.trans ?_)
    · gcongr
      exact le_max_left _ _
    · gcongr
      exact le_max_right _ _

/-- **At a place in the fluid the cells fill what their tents weigh there**, each times its
volume. -/
theorem fractionAround_eq (seat_mem : ∀ x ∈ device.Ω, seat x ∈ closure device.Ω) (R_pos : 0 < R)
    {ι : Type*} [Fintype ι] (rod : ι → Rod) (i : ι) (inside : seat (rod i).x ∈ device.Ω) :
    fractionAround device seat R (fun j => (rod j).place) i =
      ∑ k, (rod k).capsuleVolume * (Kernel.tent device seat seat_mem (fun _ => R)
        (fun _ => R_pos) (fun _ => 0) (norm_zero_le_tent fun _ => R_pos)).w (rod k)
          (seat (rod i).x) := by
  refine Finset.sum_congr rfl fun k _ => congrArg₂ (· * ·) rfl ?_
  simp only [Kernel.tent, Set.indicator_of_mem inside, add_zero, tentScale, Rod.place]
  ring

variable {ι : Type} [Fintype ι] {thin thick B : ℝ}

/-- **The fraction of space filled around a cell has no jump** as the cells move and grow. -/
theorem isSteady_fractionAround (bounded : Bornology.IsBounded device.Ω)
    (moves : LipschitzWith 1 seat) (R_pos : 0 < R) (thin_pos : 0 < thin) (i : ι) :
    IsSteady (coloniesWithin ι thin thick B) fun x => fractionAround device seat R x i := by
  have seats (j : ι) (x y : ι → RodPlace ℝ³) :
      dist (seat (x j).1) (seat (y j).1) ≤ dist x y := by
    refine ((moves.dist_le_mul _ _).trans_eq (one_mul _)).trans ?_
    exact (le_max_left _ _).trans (dist_le_pi_dist x y j)
  refine .sum _ fun k _ => .mul ?_ (.mul ?_ ?_)
  · have r := (isSteady_radius (E := ℝ³) thin_pos (thick := thick) (R := B)).ofCell k
    have l := (isSteady_length (E := ℝ³) (thin := thin) (thick := thick) (R := B)).ofCell k
    simp only [pow_succ, pow_zero, one_mul]
    exact (((IsSteady.const π).mul (r.mul r)).mul l).add
      ((IsSteady.const (4 / 3 * π)).mul ((r.mul r).mul r))
  · exact (isSteady_tentScale bounded R_pos).along (g := fun x : ι → RodPlace ℝ³ => seat (x k).1)
      (fun _ _ => trivial) (seats k)
  · exact (isSteady_tent R_pos).along
      (g := fun x : ι → RodPlace ℝ³ => (seat (x k).1, seat (x i).1)) (fun _ _ => trivial)
      fun x y => max_le (seats k x y) (seats i x y)

/-- **How crowded a cell is has no jump** as the cells move and grow. -/
theorem isSteady_crowdAround (bounded : Bornology.IsBounded device.Ω)
    (moves : LipschitzWith 1 seat) (R_pos : 0 < R) (cap_lt_one : cap < 1) (thin_pos : 0 < thin)
    (i : ι) :
    IsSteady (coloniesWithin ι thin thick B) fun x => crowdAround device seat R k cap x i := by
  have fraction := ((IsSteady.const 0).max (isSteady_fractionAround (thick := thick) (B := B)
    bounded moves R_pos thin_pos i)).min (.const cap)
  have free := (IsSteady.const 1).sub fraction
  unfold crowdAround crowding
  simp only [div_eq_mul_inv, pow_succ, pow_zero, one_mul]
  have cube : 0 < (1 - cap) * (1 - cap) * (1 - cap) := by
    have := sub_pos.mpr cap_lt_one
    positivity
  refine ((IsSteady.const k).mul fraction).mul
    (((free.mul free).mul free).inv cube fun x _ => ?_)
  have := sub_pos.mpr cap_lt_one
  have least : 1 - cap ≤ 1 - min (max 0 (fractionAround device seat R x i)) cap :=
    sub_le_sub_left (min_le_right _ _) 1
  have free_nonneg := this.le.trans least
  gcongr

end MicroSimulator
