import MicroSimulator.Coupling.Scheme.PressureRise

/-!
# The rise in pressure across a colony

The momentum balance of a slab of a channel, in the resolved solver, in the exact Brinkman
channel and in the shallow solver, used from outside the library.
-/

open MicroSimulator Numerics Matrix Real

/-- The momentum operator summed over a set of faces is its own coefficients and its exchange. -/
example {φ : Type*} [Fintype φ] [DecidableEq φ] (faces : PressureGrid φ) (e x : φ → ℝ)
    (S : Finset φ) :
    ∑ i ∈ S, (faces.stencil e *ᵥ x) i = ∑ i ∈ S, e i * x i + faces.exchange S x :=
  PressureGrid.sum_stencil_mulVec

/-- A set of faces exchanges nothing where the joined faces outside hold the same values. -/
example {φ : Type*} [Fintype φ] [DecidableEq φ] (faces : PressureGrid φ) (x : φ → ℝ)
    (S : Finset φ) (same : ∀ i ∈ S, ∀ j ∉ S, faces.w i j ≠ 0 → x i = x j) :
    faces.exchange S x = 0 :=
  PressureGrid.exchange_eq_zero same

/-- The gradient kernel summed over a slab is the difference of the pressures at its ends. -/
example {n : ℕ} {R : Type*} (h : ℝ) (fluid : Fin n × R → Prop) [DecidablePred fluid]
    (active : Fin (n + 1) × R → Prop) [DecidablePred active] (p : Fin n × R → ℝ) (a b : Fin n)
    (a_le_b : a ≤ b) (T : Finset R) (carries : ∀ j ∈ slabFaces a b, ∀ r ∈ T, active (j, r)) :
    ∑ f ∈ slabFaces a b ×ˢ T, axisGradient h fluid active p f =
      (∑ r ∈ T, (maskedPressure fluid p (b, r) - maskedPressure fluid p (a, r))) / h :=
  sum_axisGradient_slab a_le_b T carries

/-- The kernel is linear in the drag it is handed. -/
example {nx ny nz : ℕ} (faces : FaceLattice nx ny nz) (c x : Lattice nx ny nz → ℝ)
    (c_nonneg : ∀ i, 0 ≤ c i) (i : Lattice nx ny nz) (active_i : faces.active i) :
    (faces.addDrag c c_nonneg).momentumValue x i = faces.momentumValue x i + c i * x i :=
  FaceLattice.momentumValue_addDrag c c_nonneg active_i

/-- The momentum kernel summed over a set of faces is its wall shear and its exchange. -/
example {nx ny nz : ℕ} (faces : FaceLattice nx ny nz) (x : Lattice nx ny nz → ℝ)
    (vanishes : ∀ j, ¬ faces.active j → x j = 0) (S : Finset (Lattice nx ny nz)) :
    ∑ i ∈ S, faces.momentumValue x i =
      ∑ i ∈ S, faces.e i * x i + faces.pressureGrid.exchange S x :=
  FaceLattice.sum_momentumValue vanishes S

/-- The momentum balance of a slab of the resolved solver. -/
example {n ny nz : ℕ} (faces : FaceLattice (n + 1) ny nz)
    (fluid : Fin n × (Fin ny × Fin nz) → Prop) [DecidablePred fluid]
    (u c s : Lattice (n + 1) ny nz → ℝ) (p : Fin n × (Fin ny × Fin nz) → ℝ) (a b : Fin n)
    (T : Finset (Fin ny × Fin nz)) (a_le_b : a ≤ b)
    (vanishes : ∀ j, ¬ faces.active j → u j = 0)
    (carries : ∀ j ∈ slabFaces a b, ∀ r ∈ T, faces.active (j, r))
    (momentum : ∀ i ∈ slabFaces a b ×ˢ T,
      faces.momentumValue u i + c i * u i + axisGradient (faces.h 0) fluid faces.active p i
        = s i) :
    (∑ r ∈ T, (maskedPressure fluid p (a, r) - maskedPressure fluid p (b, r))) / faces.h 0 =
      fluidForce c s u (slabFaces a b ×ˢ T)
        + ∑ i ∈ slabFaces a b ×ˢ T, faces.e i * u i
        + faces.pressureGrid.exchange (slabFaces a b ×ˢ T) u :=
  slab_balance a_le_b vanishes carries momentum

/-- The rise in pressure across a colony is the force on it, the added wall shear, and the added
exchange. -/
example {n ny nz : ℕ} (faces : FaceLattice (n + 1) ny nz)
    (fluid : Fin n × (Fin ny × Fin nz) → Prop) [DecidablePred fluid]
    (u u₀ c s : Lattice (n + 1) ny nz → ℝ) (p p₀ : Fin n × (Fin ny × Fin nz) → ℝ) (a b : Fin n)
    (T : Finset (Fin ny × Fin nz)) (a_le_b : a ≤ b)
    (vanishes : ∀ j, ¬ faces.active j → u j = 0) (vanishes₀ : ∀ j, ¬ faces.active j → u₀ j = 0)
    (carries : ∀ j ∈ slabFaces a b, ∀ r ∈ T, faces.active (j, r))
    (momentum : ∀ i ∈ slabFaces a b ×ˢ T,
      faces.momentumValue u i + c i * u i + axisGradient (faces.h 0) fluid faces.active p i
        = s i)
    (momentum₀ : ∀ i ∈ slabFaces a b ×ˢ T,
      faces.momentumValue u₀ i + axisGradient (faces.h 0) fluid faces.active p₀ i = 0) :
    (∑ r ∈ T, ((maskedPressure fluid p (a, r) - maskedPressure fluid p (b, r))
        - (maskedPressure fluid p₀ (a, r) - maskedPressure fluid p₀ (b, r)))) / faces.h 0 =
      fluidForce c s u (slabFaces a b ×ˢ T)
        + ∑ i ∈ slabFaces a b ×ˢ T, faces.e i * (u i - u₀ i)
        + (faces.pressureGrid.exchange (slabFaces a b ×ˢ T) u
          - faces.pressureGrid.exchange (slabFaces a b ×ˢ T) u₀) :=
  slab_pressure_rise a_le_b vanishes vanishes₀ carries momentum momentum₀

/-- The rise in pressure is the force on the cells where wall shear and exchange are unchanged. -/
example {n ny nz : ℕ} (faces : FaceLattice (n + 1) ny nz)
    (fluid : Fin n × (Fin ny × Fin nz) → Prop) [DecidablePred fluid]
    (u u₀ c s : Lattice (n + 1) ny nz → ℝ) (p p₀ : Fin n × (Fin ny × Fin nz) → ℝ) (a b : Fin n)
    (T : Finset (Fin ny × Fin nz)) (a_le_b : a ≤ b)
    (vanishes : ∀ j, ¬ faces.active j → u j = 0) (vanishes₀ : ∀ j, ¬ faces.active j → u₀ j = 0)
    (carries : ∀ j ∈ slabFaces a b, ∀ r ∈ T, faces.active (j, r))
    (momentum : ∀ i ∈ slabFaces a b ×ˢ T,
      faces.momentumValue u i + c i * u i + axisGradient (faces.h 0) fluid faces.active p i
        = s i)
    (momentum₀ : ∀ i ∈ slabFaces a b ×ˢ T,
      faces.momentumValue u₀ i + axisGradient (faces.h 0) fluid faces.active p₀ i = 0)
    (same_wall_shear : ∑ i ∈ slabFaces a b ×ˢ T, faces.e i * u i =
      ∑ i ∈ slabFaces a b ×ˢ T, faces.e i * u₀ i)
    (same_exchange : faces.pressureGrid.exchange (slabFaces a b ×ˢ T) u =
      faces.pressureGrid.exchange (slabFaces a b ×ˢ T) u₀) :
    (∑ r ∈ T, ((maskedPressure fluid p (a, r) - maskedPressure fluid p (b, r))
        - (maskedPressure fluid p₀ (a, r) - maskedPressure fluid p₀ (b, r)))) / faces.h 0 =
      fluidForce c s u (slabFaces a b ×ˢ T) :=
  slab_pressure_rise_eq_fluidForce a_le_b vanishes vanishes₀ carries momentum momentum₀
    same_wall_shear same_exchange

/-- Between two plates, the pressure gradient times the gap is the drag of the bed and the shear
on the two plates. -/
example (G μ k H : ℝ) (μ_ne_zero : μ ≠ 0) (k_ne_zero : k ≠ 0) :
    G * H = μ * k ^ 2 * (∫ y in (0 : ℝ)..H, brinkmanChannel G μ k H y)
      + 2 * brinkmanWallShear G k H :=
  brinkmanChannel_balance μ_ne_zero k_ne_zero

/-- A bed shears the plates harder than the empty gap of the same flux. -/
example (G μ k H : ℝ) (G_nonneg : 0 ≤ G) (μ_pos : 0 < μ) (k_pos : 0 < k) (H_pos : 0 < H) :
    6 * μ * (∫ y in (0 : ℝ)..H, brinkmanChannel G μ k H y) / H ^ 2 ≤ brinkmanWallShear G k H :=
  planePoiseuille_wallShear_le_brinkmanWallShear G_nonneg μ_pos k_pos H_pos

/-- The rise in the pressure gradient across a bed, times the gap, is its drag and twice the
added shear. -/
example (G μ k H : ℝ) (μ_ne_zero : μ ≠ 0) (k_ne_zero : k ≠ 0) (H_ne_zero : H ≠ 0) :
    (G - 12 * μ * (∫ y in (0 : ℝ)..H, brinkmanChannel G μ k H y) / H ^ 3) * H =
      μ * k ^ 2 * (∫ y in (0 : ℝ)..H, brinkmanChannel G μ k H y)
        + 2 * (brinkmanWallShear G k H
          - 6 * μ * (∫ y in (0 : ℝ)..H, brinkmanChannel G μ k H y) / H ^ 2) :=
  brinkmanChannel_rise μ_ne_zero k_ne_zero H_ne_zero

/-- The rise in pressure across a bed between plates is at least its drag. -/
example (G μ k H : ℝ) (G_nonneg : 0 ≤ G) (μ_pos : 0 < μ) (k_pos : 0 < k) (H_pos : 0 < H) :
    μ * k ^ 2 * (∫ y in (0 : ℝ)..H, brinkmanChannel G μ k H y) ≤
      (G - 12 * μ * (∫ y in (0 : ℝ)..H, brinkmanChannel G μ k H y) / H ^ 3) * H :=
  brinkmanChannel_drag_le_rise G_nonneg μ_pos k_pos H_pos

/-- The fall of the pressure across a face of the shallow solver, from its flux. -/
example (h cl cu pl pu fl fu : ℝ) (h_ne_zero : h ≠ 0) (cl_pos : 0 < cl) (cu_pos : 0 < cu) :
    pl - pu = h * (shallowFaceFlux h cl cu pl pu fl fu * ((1 / cl + 1 / cu) / 2)
      - (fl + fu) / 2) :=
  sub_eq_of_shallowFaceFlux h_ne_zero cl_pos cu_pos

/-- The momentum balance of a run of columns of the shallow solver. -/
example {R : Type*} [Fintype R] (h : ℝ) (c p f : ℕ → R → ℝ) (a b : ℕ) (h_ne_zero : h ≠ 0)
    (a_le_b : a ≤ b) (conducts : ∀ i ∈ Finset.Icc a b, ∀ r, 0 < c i r) :
    ∑ r, (p a r - p b r) =
      h * ∑ i ∈ Finset.Ico a b, ∑ r,
        (shallowRunFlux h c p f i r * ((1 / c i r + 1 / c (i + 1) r) / 2)
          - (f i r + f (i + 1) r) / 2) :=
  sum_shallow_drop h_ne_zero a_le_b conducts

/-- In the shallow solver over one gap, the rise in pressure is the cells' part alone. -/
example {R : Type*} [Fintype R] (h c₀ H : ℝ) (p p₀ f d : ℕ → R → ℝ) (a b : ℕ)
    (h_ne_zero : h ≠ 0) (c₀_pos : 0 < c₀) (a_le_b : a ≤ b) (d_nonneg : ∀ i r, 0 ≤ d i r)
    (same_flux : ∀ i ∈ Finset.Ico a b,
      ∑ r, shallowRunFlux h (fun i r => shallowConductance c₀ H (d i r)) p f i r =
        ∑ r, shallowRunFlux h (fun _ _ => c₀) p₀ (fun _ _ => 0) i r) :
    ∑ r, ((p a r - p b r) - (p₀ a r - p₀ b r)) =
      h * ∑ i ∈ Finset.Ico a b, ∑ r,
        (shallowRunFlux h (fun i r => shallowConductance c₀ H (d i r)) p f i r
            * (H ^ 2 / (12 * c₀) * ((d i r + d (i + 1) r) / 2))
          - (f i r + f (i + 1) r) / 2) :=
  shallow_pressure_rise h_ne_zero c₀_pos a_le_b d_nonneg same_flux
