module

public import MicroSimulator.Cells.TentBound /- exists_inv_tentMass_le, tent_le_one -/
public import MicroSimulator.Coupling.Exchange.Deposition /- axisWeight -/
public import MicroSimulator.Coupling.Exchange.FlowReading /- FluidGrid.Weighs -/

/-!
# The weights of the sites around a cell

A run gives each fluid site the integral of the cell's tent over the site, `FluidGrid.tentWeight`,
which the cumulative integral of the tent gives exactly. It then divides the weights by their sum
and multiplies them by how much the cell is in touch with the fluid, `shares`. The kernel of the
model is the tent over its mass in the device, times the same touch. The sum of the weights is
nearly that mass, since the sites fill the device but for a little.

So the weights of a run are those of the model's kernel up to any `δ`, on every grid that is fine
enough, for all cells at once, `FluidGrid.exists_tentWeight_weighs`. This is what
`FluidGrid.reads_converge` asks of them.
-/

@[expose] public section

open MeasureTheory Set

namespace MicroSimulator

/-- **Weights over their sum**, times how much a cell is in touch with the fluid. -/
noncomputable def shares {ι : Type*} [Fintype ι] (touch : ℝ) (q : ι → ℝ) (t : ι) : ℝ :=
  touch * (q t / ∑ s, q s)

/-- One factor does not change the shares. -/
theorem shares_mul {ι : Type*} [Fintype ι] {c : ℝ} (c_ne : c ≠ 0) (touch : ℝ) (q : ι → ℝ) :
    shares touch (fun t => c * q t) = shares touch q := by
  funext t
  rw [shares, shares, ← Finset.mul_sum, mul_div_mul_left _ _ c_ne]

namespace FluidGrid

variable {σ : Type*} {device : Device σ} {g : FluidGrid ℝ} {o y : ℝ³} {R δ : ℝ}

/-- **Shares of near weights are near.** Weights `p` that are those of a tent up to `δ` have shares
that are those of the tent over its mass, up to a multiple of `δ`. -/
private theorem abs_shares_sub_le (h_pos : ∀ a, 0 < g.h a) (bounded : Bornology.IsBounded device.Ω)
    (inside : ∀ t, g.fluid t → g.tile o t ⊆ device.Ω) (R_pos : 0 < R) (δ_nonneg : 0 ≤ δ)
    {p : g.FluidSite → ℝ} (weighs : g.Weighs o device (tent R y) δ p) {W : ℝ} (W_nonneg : 0 ≤ W)
    (mass_pos : 0 < tentMass device R y) (mass_le : (tentMass device R y)⁻¹ ≤ W)
    (small : W * ((volume.real device.Ω + 1) * δ) ≤ 1 / 2) {e : ℝ} (e_nonneg : 0 ≤ e)
    (e_le : e ≤ 1) (t : g.FluidSite) {x : ℝ³} (x_mem : x ∈ g.tile o t) :
    |shares e p t - (∏ a, g.h a) * (e * (tent R y x / tentMass device R y))| ≤
      (∏ a, g.h a) * (2 * W * (1 + W * (volume.real device.Ω + 1)) * δ) := by
  set V := ∏ a, g.h a
  have V_pos : 0 < V := Finset.prod_pos fun a _ => h_pos a
  set m := tentMass device R y with m_eq
  set S := ∑ s, p s with S_eq
  set v := volume.real device.Ω
  have v_nonneg : 0 ≤ v := measureReal_nonneg
  have sum_near : |S - m| ≤ (v + 1) * δ := by
    have := abs_sum_sub_integral_le (f := fun _ => 1) (m := fun _ => 1) (A := 1) (η := 0) (W := 1)
      h_pos bounded inside continuous_const (continuous_tent R y).aestronglyMeasurable zero_le_one
      (fun x => (abs_of_nonneg (tent_nonneg R y x)).trans_le (tent_le_one R_pos y x)) δ_nonneg
      weighs (fun _ => by simp) le_rfl (fun _ => by simp) fun _ _ _ => by simp
    simp only [mul_one, mul_zero, add_zero] at this
    exact this.trans_eq (by ring)
  have half : (v + 1) * δ ≤ m / 2 := by
    have one_le : 1 ≤ W * m := by
      have := mul_le_mul_of_nonneg_right mass_le mass_pos.le
      rwa [inv_mul_cancel₀ mass_pos.ne'] at this
    by_contra far
    have large := mul_lt_mul_of_pos_left (not_le.mp far) ((inv_pos.mpr mass_pos).trans_le mass_le)
    linarith
  have S_ge : m / 2 ≤ S := by linarith [(abs_le.mp sum_near).1]
  have S_pos : 0 < S := (half_pos mass_pos).trans_le S_ge
  have S_inv : S⁻¹ ≤ 2 * W := by
    refine (inv_anti₀ (half_pos mass_pos) S_ge).trans ?_
    rw [inv_div, div_eq_mul_inv]
    linarith
  have T_nonneg := tent_nonneg R y x
  have T_le := tent_le_one R_pos y x
  have split : shares e p t - V * (e * (tent R y x / m)) =
      e * ((p t - V * tent R y x) * S⁻¹ + V * tent R y x * (m⁻¹ * ((m - S) * S⁻¹))) := by
    rw [shares, ← S_eq]
    field_simp
    ring
  have first : |(p t - V * tent R y x) * S⁻¹| ≤ V * δ * (2 * W) := by
    rw [abs_mul, abs_of_pos (inv_pos.mpr S_pos)]
    exact mul_le_mul (weighs.near t x x_mem) S_inv (inv_pos.mpr S_pos).le (by positivity)
  have second : |V * tent R y x * (m⁻¹ * ((m - S) * S⁻¹))| ≤
      V * 1 * (W * ((v + 1) * δ * (2 * W))) := by
    rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos V_pos, abs_of_nonneg T_nonneg,
      abs_of_pos (inv_pos.mpr mass_pos), abs_of_pos (inv_pos.mpr S_pos), abs_sub_comm]
    gcongr
  rw [split, abs_mul, abs_of_nonneg e_nonneg]
  refine (mul_le_of_le_one_left (abs_nonneg _) e_le).trans ((abs_add_le _ _).trans
    ((add_le_add first second).trans (le_of_eq ?_)))
  ring

/-- **The shares of a run are the weights of the model's kernel.** For every `δ` there is an `η`
such that, for every cell whose tent has a radius between two positive numbers, weights that are
those of its tent up to `η`, but for one factor `c`, have shares that are the weights of its kernel
up to `δ`. -/
theorem exists_shares_weigh (bounded : Bornology.IsBounded device.Ω) (seat : ℝ³ → ℝ³)
    (seat_mem : ∀ x ∈ device.Ω, seat x ∈ closure device.Ω) (R : Rod → ℝ)
    (R_pos : ∀ rod, 0 < R rod) (shift : Rod → ℝ³) (near : ∀ rod, ‖shift rod‖ ≤ 2 / 5 * R rod)
    {least greatest : ℝ} (least_pos : 0 < least) {δ : ℝ} (δ_pos : 0 < δ) :
    ∃ η > 0, ∀ {g : FluidGrid ℝ} {o : ℝ³}, (∀ a, 0 < g.h a) →
      (∀ t, g.fluid t → g.tile o t ⊆ device.Ω) → ∀ rod, least ≤ R rod → R rod ≤ greatest →
        ∀ {c : ℝ} {q : g.FluidSite → ℝ}, c ≠ 0 →
          g.Weighs o device (tent (R rod) (seat rod.x + shift rod)) η (fun t => c * q t) →
            g.Weighs o device ((Kernel.tent device seat seat_mem R R_pos shift near).w rod) δ
              (shares (exposure device (R rod) (seat rod.x)) q) := by
  obtain ⟨W, W_nonneg, W_le⟩ :=
    exists_inv_tentMass_le device bounded (greatest := greatest) least_pos
  set v := volume.real device.Ω
  have v_nonneg : 0 ≤ v := measureReal_nonneg
  let C : ℝ := 2 * W * (1 + W * (v + 1))
  have C_nonneg : 0 ≤ C := by positivity
  let η : ℝ := min δ (min (δ / (C + 1)) (1 / (2 * (W * (v + 1) + 1))))
  have η_pos : 0 < η := by positivity
  have η_small : C * η ≤ δ := by
    refine (mul_le_mul (by linarith : C ≤ C + 1) ((min_le_right _ _).trans (min_le_left _ _))
      η_pos.le (by positivity)).trans_eq ?_
    field_simp
  have η_half : W * ((v + 1) * η) ≤ 1 / 2 := by
    rw [← mul_assoc]
    refine (mul_le_mul (by linarith : W * (v + 1) ≤ W * (v + 1) + 1)
      ((min_le_right _ _).trans (min_le_right _ _)) η_pos.le (by positivity)).trans_eq ?_
    field_simp
  refine ⟨η, η_pos, fun {g o} h_pos inside rod low high {c q} c_ne weighs =>
    ⟨fun t x x_mem => ?_, weighs.rest.trans (min_le_left _ _)⟩⟩
  have V_pos : 0 < ∏ a, g.h a := Finset.prod_pos fun a _ => h_pos a
  have x_in : x ∈ device.Ω := inside t t.2 x_mem
  simp only [Kernel.tent, indicator_of_mem x_in]
  by_cases touches : exposure device (R rod) (seat rod.x) = 0
  · simp only [touches, shares, zero_mul, mul_zero, sub_self, abs_zero]
    positivity
  have close : Metric.infDist (seat rod.x + shift rod) device.Ω ≤ 4 / 5 * R rod :=
    (infDist_add_le device _ _).trans
      (by linarith [infDist_lt_of_exposure device (R_pos rod) touches, near rod])
  have mass_pos := tentMass_pos device (R_pos rod) ⟨x, x_in⟩
    (close.trans_lt (by linarith [R_pos rod]))
  rw [← shares_mul c_ne]
  exact (abs_shares_sub_le h_pos bounded inside (R_pos rod) η_pos.le weighs W_nonneg mass_pos
    (W_le _ _ low high close) η_half (exposure_nonneg _ _ _) (exposure_le_one device (R_pos rod) _)
    t x_mem).trans (mul_le_mul_of_nonneg_left η_small V_pos.le)

/-- **The integral of a cell's tent over a site**, in units of its radius `R`, for a cell at `y`. -/
noncomputable def tentWeight (g : FluidGrid ℝ) (o y : ℝ³) (R : ℝ) (t : g.FluidSite) : ℝ :=
  ∏ a, axisWeight ((o a + Lattice.coordinate t.1 a * g.h a - y a) / R)
    ((o a + (Lattice.coordinate t.1 a + 1) * g.h a - y a) / R)

/-- **The integral of a tent over a small site** is near what the tent is at any place in it. -/
theorem abs_tentWeight_sub_le (h_pos : ∀ a, 0 < g.h a) (R_pos : 0 < R) (t : g.FluidSite) {x : ℝ³}
    (x_mem : x ∈ g.tile o t) :
    |R ^ 3 * g.tentWeight o y R t - (∏ a, g.h a) * tent R y x| ≤
      (∏ a, g.h a) * ((∑ a, g.h a) / R) := by
  set V := ∏ a, g.h a with V_eq
  have V_pos : 0 < V := Finset.prod_pos fun a _ => h_pos a
  let low (a : Fin 3) : ℝ := (o a + Lattice.coordinate t.1 a * g.h a - y a) / R
  let high (a : Fin 3) : ℝ := (o a + (Lattice.coordinate t.1 a + 1) * g.h a - y a) / R
  let r (a : Fin 3) : ℝ := R / g.h a * axisWeight (low a) (high a)
  let T (a : Fin 3) : ℝ := max 0 (1 - |x a - y a| / R)
  have width (a : Fin 3) : high a - low a = g.h a / R := by
    simp only [high, low]
    ring
  have ordered (a : Fin 3) : low a ≤ high a := by
    have := div_pos (h_pos a) R_pos
    linarith [width a]
  have r_nonneg (a : Fin 3) : 0 ≤ r a :=
    mul_nonneg (div_pos R_pos (h_pos a)).le (axisWeight_nonneg (ordered a))
  have one (a : Fin 3) : R / g.h a * (g.h a / R) = 1 := by
    have := (h_pos a).ne'
    field_simp
  have r_le (a : Fin 3) : r a ≤ 1 := by
    rw [← one a, ← width a]
    exact mul_le_mul_of_nonneg_left (axisWeight_le (ordered a)) (div_pos R_pos (h_pos a)).le
  have T_nonneg (a : Fin 3) : 0 ≤ T a := le_max_left _ _
  have T_le (a : Fin 3) : T a ≤ 1 := max_le zero_le_one (sub_le_self _ (by positivity))
  have part (a : Fin 3) : |r a - T a| ≤ g.h a / R := by
    have place := x_mem a
    have between := abs_axisWeight_sub_le (lower := low a) (upper := high a)
      (z := (x a - y a) / R) (div_le_div_of_nonneg_right (by linarith [place.1]) R_pos.le)
      (div_le_div_of_nonneg_right (by linarith [place.2]) R_pos.le)
    rw [width a, abs_div, abs_of_pos R_pos] at between
    have scaled := mul_le_mul_of_nonneg_left between (div_pos R_pos (h_pos a)).le
    rw [← abs_of_pos (div_pos R_pos (h_pos a)), ← abs_mul, abs_of_pos (div_pos R_pos (h_pos a)),
      mul_sub, ← mul_assoc, one a, one_mul, sq, ← mul_assoc, one a, one_mul] at scaled
    exact scaled
  have whole : R ^ 3 * g.tentWeight o y R t = V * (r 0 * r 1 * r 2) := by
    have := (h_pos 0).ne'
    have := (h_pos 1).ne'
    have := (h_pos 2).ne'
    simp only [tentWeight, V_eq, Fin.prod_univ_three, r, low, high]
    field_simp
  have tents : tent R y x = T 0 * T 1 * T 2 := Fin.prod_univ_three _
  have small {s u v : ℝ} (u_nonneg : 0 ≤ u) (u_le : u ≤ 1) (v_nonneg : 0 ≤ v) (v_le : v ≤ 1) :
      |s * (u * v)| ≤ |s| := by
    rw [abs_mul, abs_of_nonneg (mul_nonneg u_nonneg v_nonneg)]
    exact mul_le_of_le_one_right (abs_nonneg _) ((mul_le_of_le_one_left v_nonneg u_le).trans v_le)
  have split : V * (r 0 * r 1 * r 2) - V * (T 0 * T 1 * T 2) = V *
      ((r 0 - T 0) * (r 1 * r 2) + (r 1 - T 1) * (T 0 * r 2) + (r 2 - T 2) * (T 0 * T 1)) := by
    ring
  rw [whole, tents, split, abs_mul, abs_of_pos V_pos, Fin.sum_univ_three, add_div, add_div]
  refine mul_le_mul_of_nonneg_left ((abs_add_three _ _ _).trans ?_) V_pos.le
  linarith [part 0, part 1, part 2,
    small (s := r 0 - T 0) (r_nonneg 1) (r_le 1) (r_nonneg 2) (r_le 2),
    small (s := r 1 - T 1) (T_nonneg 0) (T_le 0) (r_nonneg 2) (r_le 2),
    small (s := r 2 - T 2) (T_nonneg 0) (T_le 0) (T_nonneg 1) (T_le 1)]

/-- No share of a tent is negative. -/
theorem shares_tentWeight_nonneg {g : FluidGrid ℝ} {o : ℝ³} (h_pos : ∀ a, 0 < g.h a) {touch : ℝ}
    (touch_nonneg : 0 ≤ touch) (y : ℝ³) {R : ℝ} (R_pos : 0 < R) (t : g.FluidSite) :
    0 ≤ shares touch (g.tentWeight o y R) t := by
  have each (t : g.FluidSite) : 0 ≤ g.tentWeight o y R t :=
    Finset.prod_nonneg fun a _ => axisWeight_nonneg (by
      have := h_pos a
      gcongr
      linarith)
  exact mul_nonneg touch_nonneg (div_nonneg (each t) (Finset.sum_nonneg fun t _ => each t))

/-- **The weights of a run are those of the model**, on every grid that is fine enough and whose
sites fill the device but for little, for all cells whose tents have radii between two positive
numbers. -/
theorem exists_tentWeight_weighs (bounded : Bornology.IsBounded device.Ω) (seat : ℝ³ → ℝ³)
    (seat_mem : ∀ x ∈ device.Ω, seat x ∈ closure device.Ω) (R : Rod → ℝ)
    (R_pos : ∀ rod, 0 < R rod) (shift : Rod → ℝ³) (near : ∀ rod, ‖shift rod‖ ≤ 2 / 5 * R rod)
    {least greatest : ℝ} (least_pos : 0 < least) {δ : ℝ} (δ_pos : 0 < δ) :
    ∃ η > 0, ∀ {g : FluidGrid ℝ} {o : ℝ³}, (∀ a, 0 < g.h a) →
      (∀ t, g.fluid t → g.tile o t ⊆ device.Ω) → ∑ a, g.h a ≤ η →
        volume.real (device.Ω \ ⋃ t : g.FluidSite, g.tile o t) ≤ η →
          ∀ rod, least ≤ R rod → R rod ≤ greatest →
            g.Weighs o device ((Kernel.tent device seat seat_mem R R_pos shift near).w rod) δ
              (shares (exposure device (R rod) (seat rod.x))
                (g.tentWeight o (seat rod.x + shift rod) (R rod))) := by
  obtain ⟨η, η_pos, weigh⟩ := exists_shares_weigh bounded seat seat_mem R R_pos shift near
    (greatest := greatest) least_pos δ_pos
  refine ⟨min η (η * least), by positivity, fun {g o} h_pos inside fine rest rod low high =>
    weigh h_pos inside rod low high (pow_pos (R_pos rod) 3).ne'
      ⟨fun t x x_mem => (abs_tentWeight_sub_le h_pos (R_pos rod) t x_mem).trans ?_,
        rest.trans (min_le_left _ _)⟩⟩
  refine mul_le_mul_of_nonneg_left ?_ (Finset.prod_nonneg fun a _ => (h_pos a).le)
  rw [div_le_iff₀ (R_pos rod)]
  exact (fine.trans (min_le_right _ _)).trans (mul_le_mul_of_nonneg_left low η_pos.le)

end FluidGrid

end MicroSimulator
