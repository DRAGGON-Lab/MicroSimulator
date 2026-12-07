module

public import MicroSimulator.Notation /- ℝ³ -/
public import Mathlib.Algebra.BigOperators.Field /- Finset.sum_div -/
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset /- sums of terms that are not negative -/
public import Mathlib.Analysis.InnerProductSpace.Basic /- ⟪x, y⟫, norm_sub_sq_real -/
public import Mathlib.Data.Fintype.BigOperators /- the number of samples, Fintype.card_pi -/
public import Mathlib.Data.Set.Card /- Set.ncard, the number of occupied samples -/
public import Mathlib.Order.WithBot /- WithTop, the label of a closed site -/
public import Mathlib.Tactic.FieldSimp /- field_simp -/
public import Mathlib.Tactic.FinCases /- fin_cases -/
public import Mathlib.Tactic.Linarith /- nlinarith -/

/-!
# Cell-occupied volume

Transport in a model stores a concentration per whole voxel: cells do not displace the medium
they sit in. For studies where that exclusion matters the engine has a standalone solver, the
*occupancy* solver, whose kernels are stated here. It is not part of a model step, and the
volume fraction that crowding and the flow's drag take comes from the deposited biomass of
`Deposition`, not from these kernels.

The solver works with the *porosity* `ε` of a voxel, the fraction of it that no cell covers. It
is one less the volume fraction of the cells, and it is estimated by midpoint quadrature: the
voxel is cut into `m³` boxes, and `ε` is the fraction of their midpoints that lie in no cell,

  `ε = (m³ - occupied) / m³`.

A midpoint lies in a cell when it is within the radius `r` of the cell's centerline, the segment
of length `l` along its axis. The kernel counts a midpoint once however many cells cover it, so
`ε` is the fraction left by the union of the cells and is never negative. A wall voxel has
`ε = 0`, and a porosity below a *cutoff* counts as zero: the voxel is *closed*. There is no cap,
and nothing is conserved by this kernel: a cell's samples do not sum to its volume over a
voxel's, they only approximate it as `m` grows.

From the porosity the solver takes

* the *accessible volume* `W = ε V` of a voxel of volume `V`, zero where it is closed;
* the *concentration* `c = N / W` of an amount `N`, zero where there is no volume;
* the *aperture* of the face between two voxels, the harmonic mean
  `2 ε₁ ε₂ / (ε₁ + ε₂)` of their porosities, zero where either is closed, from which a face has
  the conductance `D a A / d` and carries the volume flux `a A u`;
* the *exchange weights* of a cell over its voxels, `k_i W_i / Σ_j k_j W_j`, which sum to one.

When cells move, a voxel may close while it holds solute. The solver labels the connected
regions of voxels that are open before or after the move, by repeating a pass in which every
site takes the least label among itself and its neighbors until nothing changes; a pass never
raises a label, and at a fixed point two adjacent open sites carry the same one. In each region
the amount held by the sites that closed is *expelled* and shared among the sites that remain
in proportion to their volume, the *capacity* of the region being the sum of those volumes.
What a region holds is unchanged by this, provided a region that expels anything has some
capacity, which the host checks.

Transport advances the amounts by backward Euler. Site `i`, with concentration `c`, loses to
each of its faces the amount per unit of time

  `g (c - c') + q (c if q ≥ 0, else c')`

for the conductance `g` and outward volume flux `q` of the face and the concentration `c'`
beyond it, which is a neighbor's or a reservoir's. The *residual* of a site is its amount
equation written in this flux form,

  `W c - N + Δt (λ W c - s) + Δt Σ_faces (g (c - c') + q (c or c'))`,

and the solver drives it to zero by Jacobi iteration, `c ← c - residual / diagonal`. The module
proves that the flux form is the matrix form the diagonal and the right-hand side are assembled
from, that the diagonal is positive, that the iteration rests exactly where the residual
vanishes, and that the residual is the site's ledger: what the site holds afterwards, less what
it held, its source, its reaction and its boundary amounts, plus what it sent to its neighbors.
What one site sends across a face its neighbor receives.

The kernels sum in a fixed order with compensation (Kahan 1965), so that a result does not
depend on the order in which a device runs its threads. Compensation is a statement about
rounding, which the library does not model: every sum here is the exact one.

The definitions are the kernels' for a cell of positive radius and a direction that is not
zero, which the solver requires of its input. For a radius of zero or a zero direction a kernel
divides by zero and its cell covers nothing, where these definitions, in which a division by
zero is zero, say otherwise; the theorems about a cell assume a positive radius and a direction.

The engine computes these in the kernels named `occupancy_…` of
`cpp/metal/kernels/occupancy.metal` and `cpp/cuda/kernels/occupancy.cu`, which the host
`cpp/core/occupancy.cpp` drives. There is no CPU backend: the host refuses one.
-/

@[expose] public section

open scoped RealInnerProductSpace

namespace MicroSimulator

namespace Occupancy

/-! ### Geometry -/

/-- **A cell as the geometry kernel reads it**: eight numbers of the `cells` buffer of
`occupancy_geometry`, packed by `geometric_porosity` of `cpp/core/occupancy.cpp`. -/
structure Capsule where
  /-- the center -/
  center : ℝ³
  /-- a vector along the axis, of any length but zero -/
  direction : ℝ³
  /-- `l`, the length of the centerline -/
  length : ℝ
  /-- `r`, the radius -/
  radius : ℝ

/-- **The unit axis** of a direction, as `occupancy_geometry` normalizes it: the direction is
divided by its greatest component in size, and the result by its own length. It is in
`cpp/metal/kernels/occupancy.metal` and `cpp/cuda/kernels/occupancy.cu`; there is no CPU
kernel. -/
noncomputable def axis (direction : ℝ³) : ℝ³ :=
  let scaled := (max |direction 0| (max |direction 1| |direction 2|))⁻¹ • direction
  (√⟪scaled, scaled⟫)⁻¹ • scaled

/-- **The axial coordinate** of an offset from a cell's center: its component along the axis,
held to the centerline `[-l/2, l/2]`. It is `axial` in `occupancy_geometry`. -/
noncomputable def axial (delta axis : ℝ³) (l : ℝ) : ℝ :=
  min (1 / 2 * l) (max (-1 / 2 * l) ⟪delta, axis⟫)

namespace Capsule

variable (cell : Capsule)

/-- **The offset of a point from the centerline**: from the nearest point of the centerline to
the point. It is `distance` in `occupancy_geometry`, before the division by the radius. -/
noncomputable def offset (point : ℝ³) : ℝ³ :=
  (point - cell.center) -
    axial (point - cell.center) (axis cell.direction) cell.length • axis cell.direction

/-- **A cell covers a point** when the offset from its centerline, in units of its radius, has
a square of at most one. It is the test `dot(distance, distance) <= 1` of
`occupancy_geometry`. -/
def Covers (point : ℝ³) : Prop :=
  ⟪cell.radius⁻¹ • cell.offset point, cell.radius⁻¹ • cell.offset point⟫ ≤ 1

end Capsule

/-- **A sample's coordinate along one axis**: the midpoint of box `index` of the `m` that divide
a voxel of width `h` about `center`. It is `sample` in `occupancy_geometry`. -/
noncomputable def sampleCoordinate (center h : ℝ) (m index : ℕ) : ℝ :=
  center + (index + 1 / 2) / m * h - 1 / 2 * h

/-- **A sample of a voxel**: the midpoint of one of the `m³` boxes that divide it. -/
noncomputable def sample (center h : ℝ³) (m : ℕ) (index : Fin 3 → Fin m) : ℝ³ :=
  WithLp.toLp 2 fun a => sampleCoordinate (center a) (h a) m (index a)

/-- **The occupied samples of a voxel**: how many of its `m³` samples some cell covers. A sample
that several cells cover is counted once, as the `break` of `occupancy_geometry` has it. -/
noncomputable def occupied (center h : ℝ³) (m : ℕ) (cells : List Capsule) : ℕ :=
  {index : Fin 3 → Fin m | ∃ cell ∈ cells, cell.Covers (sample center h m index)}.ncard

/-- **The porosity from a count of samples**: zero for a wall, and otherwise the fraction of the
samples that are not occupied, or zero where that is below the cutoff. It is the end of
`occupancy_geometry`. -/
noncomputable def porosity (wall : Prop) [Decidable wall] (cutoff : ℝ) (samples occupied : ℕ) :
    ℝ :=
  if wall then 0
  else if ((samples - occupied : ℕ) : ℝ) / samples < cutoff then 0
  else ((samples - occupied : ℕ) : ℝ) / samples

/-- **The porosity of a voxel**, by midpoint quadrature over `m³` samples. It is
`occupancy_geometry` of `cpp/metal/kernels/occupancy.metal` and `cpp/cuda/kernels/occupancy.cu`;
there is no CPU kernel. -/
noncomputable def geometry (wall : Prop) [Decidable wall] (cutoff : ℝ) (center h : ℝ³) (m : ℕ)
    (cells : List Capsule) : ℝ :=
  porosity wall cutoff (m * m * m) (occupied center h m cells)

/-- The greatest component of a direction that is not zero is positive. -/
private theorem maxAbs_pos {direction : ℝ³} (nonzero : direction ≠ 0) :
    0 < max |direction 0| (max |direction 1| |direction 2|) := by
  by_contra not_pos
  have nonpos := not_lt.mp not_pos
  have zero₀ : direction 0 = 0 := abs_nonpos_iff.mp ((le_max_left _ _).trans nonpos)
  have zero₁ : direction 1 = 0 :=
    abs_nonpos_iff.mp (((le_max_left _ _).trans (le_max_right _ _)).trans nonpos)
  have zero₂ : direction 2 = 0 :=
    abs_nonpos_iff.mp (((le_max_right _ _).trans (le_max_right _ _)).trans nonpos)
  apply nonzero
  ext a
  fin_cases a
  · exact zero₀
  · exact zero₁
  · exact zero₂

/-- **The kernel's axis is the direction over its length.** Scaling first changes nothing in
exact arithmetic; it is there so that the square of a component neither overflows nor
underflows. -/
theorem axis_eq {direction : ℝ³} (nonzero : direction ≠ 0) :
    axis direction = ‖direction‖⁻¹ • direction := by
  have greatest_pos := maxAbs_pos nonzero
  have length_pos : 0 < ‖direction‖ := norm_pos_iff.mpr nonzero
  have length_of_inner : ∀ v : ℝ³, √⟪v, v⟫ = ‖v‖ := by
    intro v
    rw [real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg v)]
  unfold axis
  simp only [length_of_inner]
  rw [norm_smul, norm_inv, Real.norm_of_nonneg greatest_pos.le, smul_smul]
  congr 1
  field_simp

/-- **The kernel's axis is a unit vector.** -/
theorem norm_axis {direction : ℝ³} (nonzero : direction ≠ 0) : ‖axis direction‖ = 1 := by
  have length_pos : 0 < ‖direction‖ := norm_pos_iff.mpr nonzero
  rw [axis_eq nonzero, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ length_pos.ne']

/-- **The axial coordinate lies on the centerline.** -/
theorem axial_mem (delta axis : ℝ³) {l : ℝ} (l_nonneg : 0 ≤ l) :
    -(l / 2) ≤ axial delta axis l ∧ axial delta axis l ≤ l / 2 := by
  unfold axial
  constructor
  · exact le_min (by linarith) ((le_of_eq (by ring)).trans (le_max_left _ _))
  · exact (min_le_left _ _).trans (le_of_eq (by ring))

/-- No point of a segment along a unit vector is nearer than the one at the held coordinate. -/
private theorem norm_sub_clamp_le {delta a : ℝ³} {lower upper t : ℝ} (unit_a : ‖a‖ = 1)
    (ordered : lower ≤ upper) (above : lower ≤ t) (below : t ≤ upper) :
    ‖delta - min upper (max lower ⟪delta, a⟫) • a‖ ≤ ‖delta - t • a‖ := by
  have expand : ∀ u : ℝ, ‖delta - u • a‖ ^ 2 = ‖delta‖ ^ 2 - 2 * u * ⟪delta, a⟫ + u ^ 2 := by
    intro u
    rw [norm_sub_sq_real, inner_smul_right, norm_smul, unit_a, mul_one, Real.norm_eq_abs, sq_abs]
    ring
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [expand, expand]
  rcases le_total ⟪delta, a⟫ lower with before | after
  · rw [max_eq_left before, min_eq_right ordered]
    nlinarith [mul_nonneg (sub_nonneg.mpr above)
      (show 0 ≤ t + lower - 2 * ⟪delta, a⟫ by linarith)]
  · rw [max_eq_right after]
    rcases le_total ⟪delta, a⟫ upper with within | beyond
    · rw [min_eq_right within]
      nlinarith [sq_nonneg (t - ⟪delta, a⟫)]
    · rw [min_eq_left beyond]
      nlinarith [mul_nonneg (sub_nonneg.mpr below)
        (show 0 ≤ 2 * ⟪delta, a⟫ - upper - t by linarith)]

namespace Capsule

variable {cell : Capsule} {point : ℝ³}

/-- **A cell covers a point exactly when the point is within the radius of the centerline's
nearest point.** -/
theorem covers_iff (radius_pos : 0 < cell.radius) :
    cell.Covers point ↔ ‖cell.offset point‖ ≤ cell.radius := by
  unfold Covers
  rw [real_inner_self_eq_norm_sq, sq_le_one_iff₀ (norm_nonneg _), norm_smul, norm_inv,
    Real.norm_of_nonneg radius_pos.le, inv_mul_le_iff₀ radius_pos, mul_one]

/-- **A cell covers a point exactly when some point of its centerline is within the radius.**
The covered points are those of the capsule: the centerline, thickened by the radius. -/
theorem covers_iff_exists (nonzero : cell.direction ≠ 0) (length_nonneg : 0 ≤ cell.length)
    (radius_pos : 0 < cell.radius) :
    cell.Covers point ↔ ∃ t : ℝ, -(cell.length / 2) ≤ t ∧ t ≤ cell.length / 2 ∧
      ‖point - (cell.center + t • axis cell.direction)‖ ≤ cell.radius := by
  rw [covers_iff radius_pos]
  have from_center : ∀ t : ℝ, point - (cell.center + t • axis cell.direction) =
      (point - cell.center) - t • axis cell.direction := by
    intro t
    abel
  constructor
  · intro within
    have on_centerline := axial_mem (point - cell.center) (axis cell.direction) length_nonneg
    refine ⟨axial (point - cell.center) (axis cell.direction) cell.length, on_centerline.1,
      on_centerline.2, ?_⟩
    rw [from_center]
    exact within
  · rintro ⟨t, above, below, within⟩
    rw [from_center] at within
    have nearest := norm_sub_clamp_le (delta := point - cell.center) (t := t)
      (lower := -1 / 2 * cell.length) (upper := 1 / 2 * cell.length) (norm_axis nonzero)
      (by linarith) (by linarith) (by linarith)
    exact nearest.trans within

end Capsule

/-- **A sample lies strictly inside its voxel**, along each axis. -/
theorem sampleCoordinate_mem {center h : ℝ} {m index : ℕ} (h_pos : 0 < h)
    (index_lt_m : index < m) :
    center - h / 2 < sampleCoordinate center h m index ∧
      sampleCoordinate center h m index < center + h / 2 := by
  have m_pos : (0 : ℝ) < m := by exact_mod_cast (Nat.zero_lt_of_lt index_lt_m)
  have index_lt : (index : ℝ) + 1 ≤ m := by exact_mod_cast index_lt_m
  have fraction_pos : 0 < ((index : ℝ) + 1 / 2) / m := by positivity
  have fraction_lt_one : ((index : ℝ) + 1 / 2) / m < 1 := by
    rw [div_lt_one m_pos]
    linarith
  unfold sampleCoordinate
  constructor <;> nlinarith

/-- **The samples are evenly spaced**, a voxel's width over `m` apart. -/
theorem sampleCoordinate_succ (center h : ℝ) {m : ℕ} (index : ℕ) (m_pos : 0 < m) :
    sampleCoordinate center h m (index + 1) = sampleCoordinate center h m index + h / m := by
  have m_ne_zero : (m : ℝ) ≠ 0 := by exact_mod_cast m_pos.ne'
  unfold sampleCoordinate
  push_cast
  field_simp
  ring

/-- No more samples are occupied than there are. -/
theorem occupied_le (center h : ℝ³) (m : ℕ) (cells : List Capsule) :
    occupied center h m cells ≤ m * m * m := by
  unfold occupied
  refine (Set.ncard_le_card _).trans (le_of_eq ?_)
  rw [Nat.card_eq_fintype_card]
  simp only [Fintype.card_pi, Fintype.card_fin, Finset.prod_const, Finset.card_univ]
  ring

section Porosity

variable {wall : Prop} [Decidable wall] {cutoff : ℝ} {samples count : ℕ}

/-- **The porosity is not negative**, however the cells overlap. -/
theorem porosity_nonneg : 0 ≤ porosity wall cutoff samples count := by
  unfold porosity
  split_ifs <;> positivity

/-- **The porosity is at most one.** -/
theorem porosity_le_one : porosity wall cutoff samples count ≤ 1 := by
  have free_le : ((samples - count : ℕ) : ℝ) ≤ samples := by exact_mod_cast Nat.sub_le _ _
  have fraction_le : ((samples - count : ℕ) : ℝ) / samples ≤ 1 :=
    div_le_one_of_le₀ free_le (by positivity)
  unfold porosity
  split_ifs <;> linarith

/-- **A wall has no porosity.** -/
theorem porosity_of_wall (is_wall : wall) : porosity wall cutoff samples count = 0 := by
  simp [porosity, is_wall]

/-- **The cutoff is respected**: a porosity is zero or at least the cutoff. -/
theorem porosity_eq_zero_or_cutoff_le :
    porosity wall cutoff samples count = 0 ∨ cutoff ≤ porosity wall cutoff samples count := by
  unfold porosity
  split_ifs with is_wall closed
  · exact Or.inl rfl
  · exact Or.inl rfl
  · exact Or.inr (not_lt.mp closed)

/-- **An open voxel's porosity is one less the fraction of its samples that cells cover.** -/
theorem porosity_eq_one_sub (not_wall : ¬ wall) (samples_pos : 0 < samples)
    (count_le : count ≤ samples) (open_enough : cutoff ≤ 1 - (count : ℝ) / samples) :
    porosity wall cutoff samples count = 1 - (count : ℝ) / samples := by
  have samples_ne_zero : (samples : ℝ) ≠ 0 := by exact_mod_cast samples_pos.ne'
  have fraction : ((samples - count : ℕ) : ℝ) / samples = 1 - (count : ℝ) / samples := by
    rw [Nat.cast_sub count_le, sub_div, div_self samples_ne_zero]
  unfold porosity
  rw [ite_eq_right not_wall, fraction, ite_eq_right (not_lt.mpr open_enough)]

/-- **More occupied samples never raise the porosity.** -/
theorem porosity_antitone {fewer more : ℕ} (cutoff_nonneg : 0 ≤ cutoff) (fewer_le : fewer ≤ more) :
    porosity wall cutoff samples more ≤ porosity wall cutoff samples fewer := by
  have free_le : ((samples - more : ℕ) : ℝ) ≤ ((samples - fewer : ℕ) : ℝ) := by
    exact_mod_cast Nat.sub_le_sub_left fewer_le samples
  have fraction_le : ((samples - more : ℕ) : ℝ) / samples ≤
      ((samples - fewer : ℕ) : ℝ) / samples :=
    div_le_div_of_nonneg_right free_le (by positivity)
  unfold porosity
  split_ifs <;> linarith

end Porosity

/-- **A voxel with no cells is all fluid.** -/
theorem geometry_nil {wall : Prop} [Decidable wall] {cutoff : ℝ} (center h : ℝ³) {m : ℕ}
    (not_wall : ¬ wall) (m_pos : 0 < m) (cutoff_le_one : cutoff ≤ 1) :
    geometry wall cutoff center h m [] = 1 := by
  have none : occupied center h m [] = 0 := by
    simp [occupied]
  have samples_pos : 0 < m * m * m := Nat.mul_pos (Nat.mul_pos m_pos m_pos) m_pos
  unfold geometry
  rw [none, porosity_eq_one_sub not_wall samples_pos (Nat.zero_le _) (by simpa using cutoff_le_one)]
  simp

/-! ### Storage and faces -/

/-- **The accessible volume** `ε V` of a voxel, zero where it is closed. It is
`occupancy_volumes` of `cpp/metal/kernels/occupancy.metal` and
`cpp/cuda/kernels/occupancy.cu`; there is no CPU kernel. -/
noncomputable def volumes (ε cutoff V : ℝ) : ℝ :=
  if ε < cutoff then 0 else ε * V

/-- **The concentration** of an amount in a volume, zero where there is no volume. It is
`occupancy_concentration` of `cpp/metal/kernels/occupancy.metal` and
`cpp/cuda/kernels/occupancy.cu`; there is no CPU kernel. -/
noncomputable def concentration (amount volume : ℝ) : ℝ :=
  if 0 < volume then amount / volume else 0

/-- **The aperture of a face**: the harmonic mean of the porosities on its two sides, zero where
either is below the cutoff. It is `aperture` in `occupancy_face` of
`cpp/metal/kernels/occupancy.metal` and `cpp/cuda/kernels/occupancy.cu`; there is no CPU
kernel. -/
noncomputable def aperture (ε₁ ε₂ cutoff : ℝ) : ℝ :=
  if min ε₁ ε₂ < cutoff then 0 else 2 * ε₁ * ε₂ / (ε₁ + ε₂)

/-- **The conductance of a face**, `D a A / d` for the diffusivity `D`, aperture `a`, area `A`,
and distance `d` between the sites. It is the first output of `occupancy_face`. -/
noncomputable def faceConductance (D a A d : ℝ) : ℝ :=
  D * a * A / d

/-- **The volume flux of a face**, `a A u` for the velocity `u`. It is the second output of
`occupancy_face`. -/
def faceVolumeFlux (a A u : ℝ) : ℝ :=
  a * A * u

section Storage

variable {ε ε₁ ε₂ cutoff V amount volume : ℝ}

/-- **An accessible volume is not negative.** -/
theorem volumes_nonneg (ε_nonneg : 0 ≤ ε) (V_nonneg : 0 ≤ V) : 0 ≤ volumes ε cutoff V := by
  unfold volumes
  split_ifs
  · exact le_rfl
  · exact mul_nonneg ε_nonneg V_nonneg

/-- **An accessible volume is at most the voxel's.** -/
theorem volumes_le (ε_le_one : ε ≤ 1) (V_nonneg : 0 ≤ V) :
    volumes ε cutoff V ≤ V := by
  unfold volumes
  split_ifs
  · exact V_nonneg
  · nlinarith

/-- **An open voxel has volume.** -/
theorem volumes_pos (cutoff_pos : 0 < cutoff) (is_open : cutoff ≤ ε) (V_pos : 0 < V) :
    0 < volumes ε cutoff V := by
  unfold volumes
  rw [ite_eq_right (not_lt.mpr is_open)]
  exact mul_pos (cutoff_pos.trans_le is_open) V_pos

/-- **The amount is the volume times the concentration**, where there is volume. -/
theorem volume_mul_concentration (volume_pos : 0 < volume) :
    volume * concentration amount volume = amount := by
  unfold concentration
  rw [ite_eq_left volume_pos, mul_div_cancel₀ amount volume_pos.ne']

/-- **A concentration is not negative.** -/
theorem concentration_nonneg (amount_nonneg : 0 ≤ amount) :
    0 ≤ concentration amount volume := by
  unfold concentration
  split_ifs with volume_pos
  · exact div_nonneg amount_nonneg volume_pos.le
  · exact le_rfl

/-- **The aperture is the same from either side.** -/
theorem aperture_comm (ε₁ ε₂ cutoff : ℝ) : aperture ε₁ ε₂ cutoff = aperture ε₂ ε₁ cutoff := by
  unfold aperture
  rw [min_comm, add_comm, mul_right_comm]

/-- **A face onto a closed voxel is closed.** -/
theorem aperture_of_closed (closed : ε₁ < cutoff) : aperture ε₁ ε₂ cutoff = 0 := by
  unfold aperture
  rw [ite_eq_left (lt_of_le_of_lt (min_le_left _ _) closed)]

/-- **An open face's aperture lies between the two porosities.** -/
theorem aperture_mem (cutoff_pos : 0 < cutoff) (open₁ : cutoff ≤ ε₁) (open₂ : cutoff ≤ ε₂) :
    min ε₁ ε₂ ≤ aperture ε₁ ε₂ cutoff ∧ aperture ε₁ ε₂ cutoff ≤ max ε₁ ε₂ := by
  have pos₁ : 0 < ε₁ := cutoff_pos.trans_le open₁
  have pos₂ : 0 < ε₂ := cutoff_pos.trans_le open₂
  have sum_pos : 0 < ε₁ + ε₂ := add_pos pos₁ pos₂
  have is_open : ¬ min ε₁ ε₂ < cutoff := not_lt.mpr (le_min open₁ open₂)
  unfold aperture
  rw [ite_eq_right is_open, le_div_iff₀ sum_pos, div_le_iff₀ sum_pos]
  rcases le_total ε₁ ε₂ with first | second
  · rw [min_eq_left first, max_eq_right first]
    constructor <;> nlinarith
  · rw [min_eq_right second, max_eq_left second]
    constructor <;> nlinarith

/-- **The aperture is not negative.** -/
theorem aperture_nonneg (cutoff_pos : 0 < cutoff) : 0 ≤ aperture ε₁ ε₂ cutoff := by
  unfold aperture
  split_ifs with closed
  · exact le_rfl
  · have both := le_min_iff.mp (not_lt.mp closed)
    have pos₁ : 0 < ε₁ := cutoff_pos.trans_le both.1
    have pos₂ : 0 < ε₂ := cutoff_pos.trans_le both.2
    positivity

end Storage

/-! ### Exchange weights -/

section Exchange

variable {ι : Type*} [Fintype ι]

/-- **The sum of a buffer**, or of the sizes of its entries. It is `occupancy_sum` of
`cpp/metal/kernels/occupancy.metal` and `cpp/cuda/kernels/occupancy.cu`, which adds in the order
of the sites with compensation; there is no CPU kernel. -/
def sum (absolute : Bool) (input : ι → ℝ) : ℝ :=
  ∑ j, if absolute then |input j| else input j

/-- **The exchange weight of a voxel**: the cell's kernel there times the voxel's accessible
volume, over the sum of those products. It is `occupancy_product`, `occupancy_sum`, and
`occupancy_normalize`, as `exchange_weights` of `cpp/core/occupancy.cpp` applies them. -/
noncomputable def exchangeWeight (kernel volume : ι → ℝ) (i : ι) : ℝ :=
  kernel i * volume i / sum false fun j => kernel j * volume j

variable {kernel volume input : ι → ℝ}

/-- The sum of the sizes is not negative. -/
theorem sum_absolute_nonneg (input : ι → ℝ) : 0 ≤ sum true input := by
  unfold sum
  exact Finset.sum_nonneg fun j _ => by simp

/-- **The exchange weights sum to one**, where the cell reaches some accessible volume. -/
theorem sum_exchangeWeight (supported : (sum false fun j => kernel j * volume j) ≠ 0) :
    ∑ i, exchangeWeight kernel volume i = 1 := by
  unfold exchangeWeight
  rw [← Finset.sum_div]
  exact div_self supported

/-- **An exchange weight is not negative.** -/
theorem exchangeWeight_nonneg (kernel_nonneg : ∀ i, 0 ≤ kernel i)
    (volume_nonneg : ∀ i, 0 ≤ volume i) (i : ι) : 0 ≤ exchangeWeight kernel volume i := by
  have total_nonneg : 0 ≤ sum false fun j => kernel j * volume j := by
    unfold sum
    exact Finset.sum_nonneg fun j _ => by
      simpa using mul_nonneg (kernel_nonneg j) (volume_nonneg j)
  exact div_nonneg (mul_nonneg (kernel_nonneg i) (volume_nonneg i)) total_nonneg

end Exchange

/-! ### Regions and the remap -/

section Labels

variable {ι : Type*} [LinearOrder ι] {neighbors : ι → Finset ι} {labels : ι → WithTop ι}
  {i j : ι}

/-- **The first labels**: a site that has volume before or after the move is labeled with
itself, and any other is closed, `⊤` here and `0xffffffff` in the kernel. It is
`occupancy_labels_init` of `cpp/metal/kernels/occupancy.metal` and
`cpp/cuda/kernels/occupancy.cu`; there is no CPU kernel. -/
noncomputable def labelsInit (old next : ι → ℝ) (i : ι) : WithTop ι :=
  if 0 < old i ∨ 0 < next i then (i : WithTop ι) else ⊤

/-- **One pass of labeling**: an open site takes the least label among its own and its
neighbors', and a closed site stays closed. It is `occupancy_labels_step` of
`cpp/metal/kernels/occupancy.metal` and `cpp/cuda/kernels/occupancy.cu`; there is no CPU
kernel. -/
def labelsStep (neighbors : ι → Finset ι) (labels : ι → WithTop ι) (i : ι) : WithTop ι :=
  if labels i ≠ ⊤ then labels i ⊓ (neighbors i).inf labels else labels i

/-- **A pass never raises a label.** -/
theorem labelsStep_le (neighbors : ι → Finset ι) (labels : ι → WithTop ι) (i : ι) :
    labelsStep neighbors labels i ≤ labels i := by
  unfold labelsStep
  split_ifs
  · exact inf_le_left
  · exact le_rfl

/-- **A pass closes no site and opens none.** -/
theorem labelsStep_eq_top_iff (neighbors : ι → Finset ι) (labels : ι → WithTop ι) (i : ι) :
    labelsStep neighbors labels i = ⊤ ↔ labels i = ⊤ := by
  constructor
  · intro closed
    by_contra is_open
    have below := labelsStep_le neighbors labels i
    rw [closed, top_le_iff] at below
    exact is_open below
  · intro closed
    simp [labelsStep, closed]

/-- **Where the labels have settled, an open site's label is at most each neighbor's.** -/
theorem label_le_of_fixed (settled : labelsStep neighbors labels i = labels i)
    (is_open : labels i ≠ ⊤) (adjacent : j ∈ neighbors i) : labels i ≤ labels j := by
  unfold labelsStep at settled
  rw [ite_eq_left is_open] at settled
  exact (inf_eq_left.mp settled).trans (Finset.inf_le adjacent)

/-- **Where the labels have settled, adjacent open sites carry the same label.** -/
theorem label_eq_of_fixed (settled : ∀ k, labelsStep neighbors labels k = labels k)
    (open_i : labels i ≠ ⊤) (open_j : labels j ≠ ⊤) (adjacent : j ∈ neighbors i)
    (symmetric : i ∈ neighbors j) : labels i = labels j :=
  le_antisymm (label_le_of_fixed (settled i) open_i adjacent)
    (label_le_of_fixed (settled j) open_j symmetric)

end Labels

section Remap

variable {ι : Type*} {members : Finset ι} {amount volume : ι → ℝ}

/-- **What a region expels**: the amounts of its sites that have no volume left. It is the first
output of `occupancy_component_sums` of `cpp/metal/kernels/occupancy.metal` and
`cpp/cuda/kernels/occupancy.cu`; there is no CPU kernel. -/
noncomputable def expelled (members : Finset ι) (amount volume : ι → ℝ) : ℝ :=
  ∑ j ∈ members, if volume j = 0 then amount j else 0

/-- **A region's capacity**: the volume of its sites that have some. It is the second output of
`occupancy_component_sums`. -/
noncomputable def capacity (members : Finset ι) (volume : ι → ℝ) : ℝ :=
  ∑ j ∈ members, if volume j = 0 then 0 else volume j

/-- **The amount of a site after a move**: nothing where no volume is left, and otherwise what
it held and its share by volume of what its region expelled. It is `occupancy_remap` of
`cpp/metal/kernels/occupancy.metal` and `cpp/cuda/kernels/occupancy.cu`; there is no CPU
kernel. -/
noncomputable def remap (amount volume expelled capacity : ℝ) : ℝ :=
  if volume = 0 then 0 else amount + expelled * (volume / capacity)

/-- **A move leaves what a region holds unchanged**, provided a region that expels anything has
somewhere to put it. -/
theorem sum_remap (recipient : expelled members amount volume = 0 ∨ capacity members volume ≠ 0) :
    ∑ i ∈ members, remap (amount i) (volume i) (expelled members amount volume)
      (capacity members volume) = ∑ i ∈ members, amount i := by
  have kept_and_shared : ∀ i, remap (amount i) (volume i) (expelled members amount volume)
      (capacity members volume) = (if volume i = 0 then 0 else amount i) +
        expelled members amount volume *
          ((if volume i = 0 then 0 else volume i) / capacity members volume) := by
    intro i
    unfold remap
    split_ifs <;> simp
  have held : ∑ i ∈ members, amount i =
      (∑ i ∈ members, if volume i = 0 then 0 else amount i) + expelled members amount volume := by
    unfold expelled
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    split_ifs <;> simp
  have shares : ∑ i ∈ members, (if volume i = 0 then 0 else volume i) / capacity members volume =
      capacity members volume / capacity members volume := by
    rw [← Finset.sum_div]
    rfl
  simp only [kept_and_shared]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, shares, held]
  rcases recipient with nothing | room
  · rw [nothing, zero_mul]
  · rw [div_self room, mul_one]

/-- **A site's amount after a move is not negative.** -/
theorem remap_nonneg {amount volume expelled capacity : ℝ} (amount_nonneg : 0 ≤ amount)
    (volume_nonneg : 0 ≤ volume) (expelled_nonneg : 0 ≤ expelled)
    (capacity_nonneg : 0 ≤ capacity) : 0 ≤ remap amount volume expelled capacity := by
  unfold remap
  split_ifs
  · exact le_rfl
  · exact add_nonneg amount_nonneg
      (mul_nonneg expelled_nonneg (div_nonneg volume_nonneg capacity_nonneg))

end Remap

/-! ### Transport -/

/-- **An entry of a site's row**: a face to a neighbor or to a reservoir, three numbers of the
`edges` buffer and one of `indices`, packed by `backward_euler` of `cpp/core/occupancy.cpp`. -/
structure Edge (ι : Type*) where
  /-- the site beyond the face, or `none` for a reservoir, `0xffffffff` in the kernel -/
  neighbor : Option ι
  /-- `g`, the conductance of the face -/
  g : ℝ
  /-- `q`, the volume flux through the face, positive outward -/
  q : ℝ
  /-- the concentration of the reservoir, read only where there is no neighbor -/
  reservoir : ℝ

namespace Edge

variable {ι : Type*}

/-- **The concentration beyond a face**: the neighbor's, or the reservoir's. It is `neighbor` in
`occupancy_residual`. -/
def beyond (edge : Edge ι) (current : ι → ℝ) : ℝ :=
  edge.neighbor.elim edge.reservoir current

end Edge

/-- **What a site loses through a face** per unit of time: diffusion down the difference, and
advection of the upwind concentration. It is the summand of `occupancy_residual`. -/
noncomputable def outflow (g q c beyond : ℝ) : ℝ :=
  g * (c - beyond) + q * (if 0 ≤ q then c else beyond)

section Transport

variable {ι κ : Type*} {Δt volume amount source loss c : ℝ} {current : ι → ℝ} {row : Finset κ}
  {edge : κ → Edge ι}

/-- **The diagonal of a site's equation**, one where the site has no volume. It is the first
output of `occupancy_assemble` of `cpp/metal/kernels/occupancy.metal` and
`cpp/cuda/kernels/occupancy.cu`; there is no CPU kernel. -/
noncomputable def diagonal (Δt volume loss : ℝ) (row : Finset κ) (edge : κ → Edge ι) : ℝ :=
  if 0 < volume then
    volume * (1 + Δt * loss) + ∑ e ∈ row, Δt * ((edge e).g + max (edge e).q 0)
  else 1

/-- **The right-hand side of a site's equation**: what it holds, its source, and what its
reservoirs send. It is the second output of `occupancy_assemble`. -/
noncomputable def rhs (Δt amount source : ℝ) (row : Finset κ) (edge : κ → Edge ι) : ℝ :=
  amount + Δt * source + ∑ e ∈ row,
    if (edge e).neighbor.isNone then Δt * ((edge e).g + max (-(edge e).q) 0) * (edge e).reservoir
    else 0

/-- **The residual of a site's equation**, in flux form, at the concentration `c` of the site
and the concentrations `current` of its neighbors. It is `occupancy_residual` of
`cpp/metal/kernels/occupancy.metal` and `cpp/cuda/kernels/occupancy.cu`; there is no CPU
kernel. -/
noncomputable def residual (Δt volume amount source loss c : ℝ) (current : ι → ℝ)
    (row : Finset κ) (edge : κ → Edge ι) : ℝ :=
  volume * c - amount + Δt * (loss * volume * c - source) +
    ∑ e ∈ row, Δt * outflow (edge e).g (edge e).q c ((edge e).beyond current)

/-- **A Jacobi update** of a site's concentration. It is `occupancy_jacobi` of
`cpp/metal/kernels/occupancy.metal` and `cpp/cuda/kernels/occupancy.cu`; there is no CPU
kernel. -/
noncomputable def jacobi (diagonal current residual : ℝ) : ℝ :=
  current - residual / diagonal

/-- **The amount a site holds after the step.** It is the first output of `occupancy_finish` of
`cpp/metal/kernels/occupancy.metal` and `cpp/cuda/kernels/occupancy.cu`; there is no CPU
kernel. -/
def finishAmount (volume c : ℝ) : ℝ :=
  volume * c

/-- **The amount a site's reaction added over the step**, which a loss makes negative. It is the
second output of `occupancy_finish`. -/
def finishReaction (Δt loss amount : ℝ) : ℝ :=
  -Δt * loss * amount

/-- **The amount a site's reservoirs added over the step.** It is the third output of
`occupancy_finish`. -/
noncomputable def finishBoundary (Δt c : ℝ) (row : Finset κ) (edge : κ → Edge ι) : ℝ :=
  ∑ e ∈ row,
    if (edge e).neighbor.isNone then
      Δt * ((edge e).g * ((edge e).reservoir - c) -
        (edge e).q * (if 0 ≤ (edge e).q then c else (edge e).reservoir))
    else 0

/-- **What one site loses through a face the other gains**: seen from the other side, the flux
has the opposite sign and the two concentrations change places. -/
theorem outflow_add_reverse (g q c beyond : ℝ) :
    outflow g q c beyond + outflow g (-q) beyond c = 0 := by
  unfold outflow
  rcases lt_trichotomy q 0 with inward | still | outward
  · have not_outward : ¬ 0 ≤ q := not_le.mpr inward
    have reverse_outward : 0 ≤ -q := by linarith
    rw [ite_eq_right not_outward, ite_eq_left reverse_outward]
    ring
  · subst still
    simp
    ring
  · have reverse_inward : ¬ 0 ≤ -q := by linarith
    rw [ite_eq_left outward.le, ite_eq_right reverse_inward]
    ring

/-- The outflow through a face, as its entries of the matrix. -/
theorem outflow_eq (g q c beyond : ℝ) :
    outflow g q c beyond = (g + max q 0) * c - (g + max (-q) 0) * beyond := by
  unfold outflow
  by_cases outward : 0 ≤ q
  · rw [ite_eq_left outward, max_eq_left outward, max_eq_right (by linarith)]
    ring
  · have inward : q ≤ 0 := (not_le.mp outward).le
    rw [ite_eq_right outward, max_eq_right inward, max_eq_left (by linarith)]
    ring

/-- **The diagonal is positive.** -/
theorem diagonal_pos (Δt_nonneg : 0 ≤ Δt) (loss_nonneg : 0 ≤ loss)
    (g_nonneg : ∀ e ∈ row, 0 ≤ (edge e).g) : 0 < diagonal Δt volume loss row edge := by
  unfold diagonal
  split_ifs with volume_pos
  · have faces_nonneg : 0 ≤ ∑ e ∈ row, Δt * ((edge e).g + max (edge e).q 0) :=
      Finset.sum_nonneg fun e e_in_row =>
        mul_nonneg Δt_nonneg (add_nonneg (g_nonneg e e_in_row) (le_max_right _ _))
    have storage_pos : 0 < volume * (1 + Δt * loss) :=
      mul_pos volume_pos (by positivity)
    linarith
  · exact one_pos

/-- **The flux form is the matrix form.** A site's residual is its diagonal times its
concentration, less its right-hand side, less what its neighbors send it. -/
theorem residual_eq_diagonal_mul_sub_rhs (volume_pos : 0 < volume) :
    residual Δt volume amount source loss c current row edge =
      diagonal Δt volume loss row edge * c - rhs Δt amount source row edge -
        ∑ e ∈ row, if (edge e).neighbor.isNone then 0
          else Δt * ((edge e).g + max (-(edge e).q) 0) * (edge e).beyond current := by
  have by_face : ∀ e, Δt * outflow (edge e).g (edge e).q c ((edge e).beyond current) =
      Δt * ((edge e).g + max (edge e).q 0) * c -
        (if (edge e).neighbor.isNone then
          Δt * ((edge e).g + max (-(edge e).q) 0) * (edge e).reservoir else 0) -
        (if (edge e).neighbor.isNone then 0
          else Δt * ((edge e).g + max (-(edge e).q) 0) * (edge e).beyond current) := by
    intro e
    rw [outflow_eq]
    cases face : (edge e).neighbor with
    | none =>
      simp only [Edge.beyond, face, Option.elim_none, Option.isNone_none, ↓reduceIte]
      ring
    | some site =>
      simp only [Edge.beyond, face, Option.elim_some, Option.isNone_some, Bool.false_eq_true,
        ↓reduceIte]
      ring
  unfold residual diagonal rhs
  simp only [by_face]
  rw [ite_eq_left volume_pos, Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul]
  ring

/-- **The iteration rests exactly where the residual vanishes.** -/
theorem jacobi_eq_self_iff {diagonal current residual : ℝ} (diagonal_ne_zero : diagonal ≠ 0) :
    jacobi diagonal current residual = current ↔ residual = 0 := by
  unfold jacobi
  rw [sub_eq_self, div_eq_zero_iff]
  exact ⟨fun vanishes => vanishes.resolve_right diagonal_ne_zero, Or.inl⟩

/-- **The residual is the site's ledger.** It is what the site holds after the step, less what
it held, its source, its reaction, and what its reservoirs added, plus what it sent to its
neighbors. -/
theorem residual_eq_ledger (Δt volume amount source loss c : ℝ) (current : ι → ℝ)
    (row : Finset κ) (edge : κ → Edge ι) :
    residual Δt volume amount source loss c current row edge =
      finishAmount volume c - amount - Δt * source -
        finishReaction Δt loss (finishAmount volume c) - finishBoundary Δt c row edge +
        ∑ e ∈ row, if (edge e).neighbor.isNone then 0
          else Δt * outflow (edge e).g (edge e).q c ((edge e).beyond current) := by
  have by_face : ∀ e, Δt * outflow (edge e).g (edge e).q c ((edge e).beyond current) =
      (if (edge e).neighbor.isNone then 0
        else Δt * outflow (edge e).g (edge e).q c ((edge e).beyond current)) -
      (if (edge e).neighbor.isNone then
        Δt * ((edge e).g * ((edge e).reservoir - c) -
          (edge e).q * (if 0 ≤ (edge e).q then c else (edge e).reservoir))
        else 0) := by
    intro e
    cases face : (edge e).neighbor with
    | none =>
      simp only [Edge.beyond, face, Option.elim_none, Option.isNone_none, ↓reduceIte, outflow]
      ring
    | some site =>
      simp only [Edge.beyond, face, Option.elim_some, Option.isNone_some, Bool.false_eq_true,
        ↓reduceIte, sub_zero]
  unfold residual finishAmount finishReaction finishBoundary
  rw [Finset.sum_congr rfl fun e _ => by_face e, Finset.sum_sub_distrib]
  ring

end Transport

end Occupancy

end MicroSimulator
