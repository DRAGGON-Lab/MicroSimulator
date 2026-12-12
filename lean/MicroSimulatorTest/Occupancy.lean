import MicroSimulator.Transport.Scheme.Occupancy

/-!
# Cell-occupied volume

The kernels of the occupancy solver, used from outside the library.
-/

open MicroSimulator Numerics Occupancy

/-- The kernel's axis is the direction over its length. -/
example (direction : ℝ³) (nonzero : direction ≠ 0) :
    axis direction = ‖direction‖⁻¹ • direction :=
  axis_eq nonzero

/-- The kernel's axis is a unit vector. -/
example (direction : ℝ³) (nonzero : direction ≠ 0) : ‖axis direction‖ = 1 :=
  norm_axis nonzero

/-- The axial coordinate of any offset lies on a centerline of length two. -/
example (delta a : ℝ³) : -(2 / 2 : ℝ) ≤ axial delta a 2 ∧ axial delta a 2 ≤ 2 / 2 :=
  axial_mem delta a (by norm_num)

/-- A cell covers a point when the point's offset from the centerline is within the radius. -/
example (cell : Capsule) (point : ℝ³) (radius_pos : 0 < cell.radius) :
    cell.Covers point ↔ ‖cell.offset point‖ ≤ cell.radius :=
  Capsule.covers_iff radius_pos

/-- The points a cell covers are those within its radius of its centerline. -/
example (cell : Capsule) (point : ℝ³) (nonzero : cell.direction ≠ 0)
    (length_nonneg : 0 ≤ cell.length) (radius_pos : 0 < cell.radius) :
    cell.Covers point ↔ ∃ t : ℝ, -(cell.length / 2) ≤ t ∧ t ≤ cell.length / 2 ∧
      ‖point - (cell.center + t • axis cell.direction)‖ ≤ cell.radius :=
  Capsule.covers_iff_exists nonzero length_nonneg radius_pos

/-- A cell covers its own center. -/
example (cell : Capsule) (nonzero : cell.direction ≠ 0) (length_nonneg : 0 ≤ cell.length)
    (radius_pos : 0 < cell.radius) : cell.Covers cell.center :=
  (Capsule.covers_iff_exists nonzero length_nonneg radius_pos).mpr
    ⟨0, by linarith, by linarith, by simpa using radius_pos.le⟩

/-- The samples of a voxel lie strictly inside it. -/
example (center h : ℝ) (h_pos : 0 < h) :
    center - h / 2 < sampleCoordinate center h 8 7 ∧
      sampleCoordinate center h 8 7 < center + h / 2 :=
  sampleCoordinate_mem h_pos (by norm_num)

/-- With two samples across a unit voxel at the origin, the first is a quarter below center. -/
example : sampleCoordinate 0 1 2 0 = -1 / 4 := by
  norm_num [sampleCoordinate]

/-- Eight samples across a voxel are an eighth of its width apart. -/
example (center h : ℝ) (index : ℕ) :
    sampleCoordinate center h 8 (index + 1) = sampleCoordinate center h 8 index + h / (8 : ℕ) :=
  sampleCoordinate_succ center h index (by norm_num)

/-- No more samples are occupied than the voxel has. -/
example (center h : ℝ³) (cells : List Capsule) : occupied center h 8 cells ≤ 8 * 8 * 8 :=
  occupied_le center h 8 cells

/-- A porosity is not negative, however many samples are counted as occupied. -/
example (cutoff : ℝ) (samples count : ℕ) : 0 ≤ porosity False cutoff samples count :=
  porosity_nonneg

/-- A porosity is at most one. -/
example (cutoff : ℝ) (samples count : ℕ) : porosity False cutoff samples count ≤ 1 :=
  porosity_le_one

/-- A wall has no porosity, whatever its samples. -/
example (cutoff : ℝ) (samples count : ℕ) : porosity True cutoff samples count = 0 :=
  porosity_of_wall trivial

/-- A porosity is zero or at least the cutoff. -/
example (cutoff : ℝ) (samples count : ℕ) :
    porosity False cutoff samples count = 0 ∨ cutoff ≤ porosity False cutoff samples count :=
  porosity_eq_zero_or_cutoff_le

/-- A voxel with a quarter of its 512 samples occupied has the porosity three quarters. -/
example : porosity False 1e-8 512 128 = 3 / 4 := by
  rw [porosity_eq_one_sub not_false (by norm_num) (by norm_num) (by norm_num)]
  norm_num

/-- More occupied samples never raise a porosity. -/
example (samples : ℕ) : porosity False 1e-8 samples 5 ≤ porosity False 1e-8 samples 3 :=
  porosity_antitone (by norm_num) (by norm_num)

/-- A voxel with no cells is all fluid. -/
example (center h : ℝ³) : geometry False 1e-8 center h 8 [] = 1 :=
  geometry_nil center h not_false (by norm_num) (by norm_num)

/-- An accessible volume is not negative. -/
example (ε cutoff V : ℝ) (ε_nonneg : 0 ≤ ε) (V_nonneg : 0 ≤ V) : 0 ≤ volumes ε cutoff V :=
  volumes_nonneg ε_nonneg V_nonneg

/-- An accessible volume is at most the voxel's. -/
example (ε cutoff V : ℝ) (ε_le_one : ε ≤ 1) (V_nonneg : 0 ≤ V) : volumes ε cutoff V ≤ V :=
  volumes_le ε_le_one V_nonneg

/-- A voxel at the cutoff has volume. -/
example (V : ℝ) (V_pos : 0 < V) : 0 < volumes 1e-8 1e-8 V :=
  volumes_pos (by norm_num) le_rfl V_pos

/-- A quarter of a voxel of volume two is accessible. -/
example : volumes (1 / 4) 1e-8 2 = 1 / 2 := by
  norm_num [volumes]

/-- The amount in a voxel is its volume times its concentration. -/
example (amount volume : ℝ) (volume_pos : 0 < volume) :
    volume * concentration amount volume = amount :=
  volume_mul_concentration volume_pos

/-- A concentration is not negative. -/
example (amount volume : ℝ) (amount_nonneg : 0 ≤ amount) : 0 ≤ concentration amount volume :=
  concentration_nonneg amount_nonneg

/-- A face's aperture is the same from either side. -/
example (ε₁ ε₂ cutoff : ℝ) : aperture ε₁ ε₂ cutoff = aperture ε₂ ε₁ cutoff :=
  aperture_comm ε₁ ε₂ cutoff

/-- A face onto a closed voxel is closed. -/
example (ε₂ : ℝ) : aperture 0 ε₂ 1e-8 = 0 :=
  aperture_of_closed (by norm_num)

/-- An open face's aperture lies between the porosities of its two sides. -/
example (ε₁ ε₂ : ℝ) (open₁ : 1e-8 ≤ ε₁) (open₂ : 1e-8 ≤ ε₂) :
    min ε₁ ε₂ ≤ aperture ε₁ ε₂ 1e-8 ∧ aperture ε₁ ε₂ 1e-8 ≤ max ε₁ ε₂ :=
  aperture_mem (by norm_num) open₁ open₂

/-- An aperture is not negative. -/
example (ε₁ ε₂ : ℝ) : 0 ≤ aperture ε₁ ε₂ 1e-8 :=
  aperture_nonneg (by norm_num)

/-- Porosities of a quarter and three quarters give the aperture three eighths. -/
example : aperture (1 / 4) (3 / 4) 1e-8 = 3 / 8 := by
  norm_num [aperture]

/-- A face of that aperture, with unit diffusivity, area, and distance, conducts three
eighths. -/
example : faceConductance 1 (3 / 8) 1 1 = 3 / 8 ∧ faceVolumeFlux (3 / 8) 1 2 = 3 / 4 := by
  norm_num [faceConductance, faceVolumeFlux]

/-- The sum of the sizes of a buffer is not negative. -/
example (input : Fin 4 → ℝ) : 0 ≤ Occupancy.sum true input :=
  sum_absolute_nonneg input

/-- A cell's exchange weights sum to one. -/
example (kernel volume : Fin 8 → ℝ)
    (supported : (Occupancy.sum false fun j => kernel j * volume j) ≠ 0) :
    ∑ i, exchangeWeight kernel volume i = 1 :=
  sum_exchangeWeight supported

/-- An exchange weight is not negative. -/
example (kernel volume : Fin 8 → ℝ) (kernel_nonneg : ∀ i, 0 ≤ kernel i)
    (volume_nonneg : ∀ i, 0 ≤ volume i) (i : Fin 8) : 0 ≤ exchangeWeight kernel volume i :=
  exchangeWeight_nonneg kernel_nonneg volume_nonneg i

/-- A pass of labeling never raises a label. -/
example (neighbors : Fin 5 → Finset (Fin 5)) (labels : Fin 5 → WithTop (Fin 5)) (i : Fin 5) :
    labelsStep neighbors labels i ≤ labels i :=
  labelsStep_le neighbors labels i

/-- A pass of labeling leaves a closed site closed and an open site open. -/
example (neighbors : Fin 5 → Finset (Fin 5)) (labels : Fin 5 → WithTop (Fin 5)) (i : Fin 5) :
    labelsStep neighbors labels i = ⊤ ↔ labels i = ⊤ :=
  labelsStep_eq_top_iff neighbors labels i

/-- Where the labels have settled, an open site's label is at most a neighbor's. -/
example (neighbors : Fin 5 → Finset (Fin 5)) (labels : Fin 5 → WithTop (Fin 5)) (i j : Fin 5)
    (settled : labelsStep neighbors labels i = labels i) (is_open : labels i ≠ ⊤)
    (adjacent : j ∈ neighbors i) : labels i ≤ labels j :=
  label_le_of_fixed settled is_open adjacent

/-- Where the labels have settled, adjacent open sites are in the same region. -/
example (neighbors : Fin 5 → Finset (Fin 5)) (labels : Fin 5 → WithTop (Fin 5)) (i j : Fin 5)
    (settled : ∀ k, labelsStep neighbors labels k = labels k) (open_i : labels i ≠ ⊤)
    (open_j : labels j ≠ ⊤) (adjacent : j ∈ neighbors i) (symmetric : i ∈ neighbors j) :
    labels i = labels j :=
  label_eq_of_fixed settled open_i open_j adjacent symmetric

/-- A site that had volume is first labeled with itself. -/
example (next : Fin 5 → ℝ) : labelsInit (fun _ => 1) next 3 = ((3 : Fin 5) : WithTop (Fin 5)) := by
  simp [labelsInit]

/-- A move leaves the amount a region holds unchanged. -/
example (members : Finset (Fin 6)) (amount volume : Fin 6 → ℝ)
    (recipient : expelled members amount volume = 0 ∨ capacity members volume ≠ 0) :
    ∑ i ∈ members, remap (amount i) (volume i) (expelled members amount volume)
      (capacity members volume) = ∑ i ∈ members, amount i :=
  sum_remap recipient

/-- A site's amount after a move is not negative. -/
example (amount volume expelled capacity : ℝ) (amount_nonneg : 0 ≤ amount)
    (volume_nonneg : 0 ≤ volume) (expelled_nonneg : 0 ≤ expelled)
    (capacity_nonneg : 0 ≤ capacity) : 0 ≤ remap amount volume expelled capacity :=
  remap_nonneg amount_nonneg volume_nonneg expelled_nonneg capacity_nonneg

/-- A site with a quarter of its region's capacity takes a quarter of what the region expels. -/
example : remap 1 2 4 8 = 2 := by
  norm_num [remap]

/-- What one site loses through a face its neighbor gains. -/
example (g q c beyond : ℝ) : outflow g q c beyond + outflow g (-q) beyond c = 0 :=
  outflow_add_reverse g q c beyond

/-- The outflow through a face is its diagonal entry times the site's concentration, less its
off-diagonal entry times the concentration beyond. -/
example (g q c beyond : ℝ) :
    outflow g q c beyond = (g + max q 0) * c - (g + max (-q) 0) * beyond :=
  outflow_eq g q c beyond

/-- The diagonal of a site's equation is positive. -/
example (Δt volume loss : ℝ) (row : Finset (Fin 6)) (edge : Fin 6 → Edge (Fin 4))
    (Δt_nonneg : 0 ≤ Δt) (loss_nonneg : 0 ≤ loss) (g_nonneg : ∀ e ∈ row, 0 ≤ (edge e).g) :
    0 < diagonal Δt volume loss row edge :=
  diagonal_pos Δt_nonneg loss_nonneg g_nonneg

/-- The residual in flux form is the residual of the assembled matrix. -/
example (Δt volume amount source loss c : ℝ) (current : Fin 4 → ℝ) (row : Finset (Fin 6))
    (edge : Fin 6 → Edge (Fin 4)) (volume_pos : 0 < volume) :
    residual Δt volume amount source loss c current row edge =
      diagonal Δt volume loss row edge * c - rhs Δt amount source row edge -
        ∑ e ∈ row, if (edge e).neighbor.isNone then 0
          else Δt * ((edge e).g + max (-(edge e).q) 0) * (edge e).beyond current :=
  residual_eq_diagonal_mul_sub_rhs volume_pos

/-- A Jacobi update leaves a concentration alone exactly where the residual vanishes. -/
example (current residual : ℝ) : jacobi 2 current residual = current ↔ residual = 0 :=
  jacobi_eq_self_iff (by norm_num)

/-- A site with no faces, where the residual vanishes, holds what it held and its source and
reaction. -/
example (Δt volume amount source loss c : ℝ) (current : Fin 4 → ℝ) (edge : Fin 6 → Edge (Fin 4))
    (solved : residual Δt volume amount source loss c current ∅ edge = 0) :
    finishAmount volume c =
      amount + Δt * source + finishReaction Δt loss (finishAmount volume c) := by
  have ledger := residual_eq_ledger Δt volume amount source loss c current ∅ edge
  rw [solved] at ledger
  simp only [finishBoundary, Finset.sum_empty] at ledger
  linarith
