import MicroSimulator

/-!
# Flow and transport

The flow structures, the motion of a rod in a flow, and the van Leer scheme, used from outside
the library.
-/

open MicroSimulator

/-- A flow of a device has a velocity with no divergence in the fluid. -/
example {σ : Type*} {device : Device σ} (flow : StokesBrinkmanFlow device)
    (x : EuclideanSpace ℝ (Fin 3)) (x_in_Ω : x ∈ device.Ω) : MicroSimulator.div flow.u x = 0 :=
  flow.incompressible x x_in_Ω

/-- A cell that nothing holds and nothing rubs moves with the fluid. -/
example (balance : DragBalance) (no_force : balance.F = 0) (no_friction : balance.s = 0) :
    balance.v = balance.u :=
  balance.v_eq_u_of_free no_force no_friction

/-- Twice the gap carries eight times the flow. -/
example (μ H : ℝ) (μ_pos : 0 < μ) :
    2 * H * shallowMobility μ (2 * H) 0 = 8 * (H * shallowMobility μ H 0) := by
  rw [conductance_cubic, conductance_cubic]
  field_simp
  ring

/-- On a linear profile the van Leer face value is the average of its two sites. -/
example : vanLeerFaceValue 2 3 1 = 5 / 2 := by
  norm_num [vanLeerFaceValue, vanLeerIncrement]

/-- At a peak the van Leer face keeps its upwind value. -/
example : vanLeerFaceValue 3 1 2 = 3 := by
  norm_num [vanLeerFaceValue, vanLeerIncrement]

/-- Between plates one unit apart, with unit viscosity and pressure gradient, the flux is
`1/12`. -/
example : ∫ y in (0 : ℝ)..1, planePoiseuille 1 1 1 y = 1 / 12 := by
  rw [integral_planePoiseuille]
  norm_num

/-- A pipe of twice the radius carries sixteen times the flow. -/
example (G μ R : ℝ) :
    ∫ r in (0 : ℝ)..(2 * R), pipePoiseuille G μ (2 * R) r * (2 * Real.pi * r) =
      16 * ∫ r in (0 : ℝ)..R, pipePoiseuille G μ R r * (2 * Real.pi * r) := by
  rw [integral_pipePoiseuille, integral_pipePoiseuille]
  ring

/-- The Brinkman profile vanishes at both plates. -/
example (G μ k H : ℝ) : brinkmanChannel G μ k H 0 = 0 ∧ brinkmanChannel G μ k H H = 0 :=
  ⟨brinkmanChannel_zero, brinkmanChannel_height⟩

/-- Plane Poiseuille flow, as a field in space, solves the Stokes equations. -/
example (G μ H : ℝ) (μ_ne_zero : μ ≠ 0) :
    IsStokesBrinkman Set.univ μ (fun _ => 0) 0 (channelField (planePoiseuille G μ H))
      (channelPressure G) :=
  planePoiseuille_isStokes μ_ne_zero Set.univ

/-- A passage of twice the gap carries eight ninths of the flux of the pair. -/
example : (2 : ℝ) ^ 3 * 1 / (2 ^ 3 * 1 + 1 ^ 3 * 1) = 8 / 9 := by
  norm_num
