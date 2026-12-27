module

public import MicroSimulator.Flow.Resolved.PressureOperator /- P -/
public import MicroSimulator.Flow.Resolved.SolveError /- exists_lift -/
public import MicroSimulator.Flow.Shallow.FaceFlux /- shallowVelocity -/
public import MicroSimulator.Foundations.WeightedGraph /- exists_source_max -/

/-!
# The pressure of a shallow device

The shallow velocity of `FaceFlux` is the mobility `m` of each face times the force on it, and the
force is that of the ports and the cells less the gradient of the pressure. What enters a column has
to leave it, `D u = 0`, and this is an equation for the pressure alone,

  `P p = -D u₀`,

with the operator `P = D diag(m) Dᵀ` of `PressureOperator` and the velocity `u₀` at no pressure,
`conserves_iff`. The equation is symmetric, and the solver meets it by conjugate gradients.

Read the other way, the velocity of a face times the resistance of the two half sites beside it is
the force on the face, `halvesBeside_inv_mul_shallowVelocity`. That is the law of the gap itself.

Between ports the pressure has no extremes, `exists_port_max`: no column inside the device is at a
higher pressure than every port.
-/

@[expose] public section

open Matrix Relation

namespace MicroSimulator

namespace FluidGrid

variable {g : FluidGrid ℝ} {m p : g.shape.Sites → ℝ} {held : g.shape.Face → ℝ}
  {pushes : Fin 3 → g.shape.Sites → ℝ}

/-- **The shallow velocity is that at no pressure and what the gradient adds.** -/
theorem shallowVelocity_eq (clear : ∀ x, g.carries x → g.isClear x) :
    g.shallowVelocity m p held pushes =
      g.shallowVelocity m 0 held pushes + g.faceMobility m * (g.Dᵀ *ᵥ p) := by
  funext x
  by_cases carries : g.carries x
  · simp only [shallowVelocity, ite_eq_left carries, Pi.add_apply, Pi.mul_apply]
    rw [force_eq g p held 0 carries (clear x carries), G, neg_mulVec, Pi.neg_apply]
    ring
  · have idle : (g.Dᵀ *ᵥ p) x = 0 :=
      Finset.sum_eq_zero fun t _ => by simp [transpose_apply, D, carries]
    simp [shallowVelocity, carries, idle]

/-- **What resists a face is the force on it**: the velocity times half of the resistance of each
site beside the face, where every fluid site has a mobility. -/
theorem halvesBeside_inv_mul_shallowVelocity (m_pos : ∀ t, g.fluid t → 0 < m t) {x : g.shape.Face}
    (carries : g.carries x) (clear : g.isClear x) :
    g.halvesBeside (fun t => (m t)⁻¹) x * g.shallowVelocity m p held pushes x =
      g.force p held 0 x + g.halvesBeside (pushes x.1) x := by
  rw [shallowVelocity, ite_eq_left carries, ← mul_assoc]
  unfold isClear at clear
  have edge : g.shape.lowerSite x.1 x.2 = none → g.shape.upperSite x.1 x.2 = none →
      g.force p held 0 x + g.halvesBeside (pushes x.1) x = 0 := by
    intro below above
    simp [force, halvesBeside, meanBeside, below, above]
  suffices same : (g.shape.lowerSite x.1 x.2 = none ∧ g.shape.upperSite x.1 x.2 = none) ∨
      g.halvesBeside (fun t => (m t)⁻¹) x * g.faceMobility m x = 1 by
    rcases same with ⟨below, above⟩ | one
    · rw [edge below above, mul_zero]
    · rw [one, one_mul]
  unfold halvesBeside faceMobility harmonicMean
  cases below : g.shape.lowerSite x.1 x.2 <;> cases above : g.shape.upperSite x.1 x.2 <;>
    simp only [below, above, Option.all_none, Option.all_some, Bool.and_eq_true, Bool.and_true,
      Bool.true_and] at clear
  · exact .inl ⟨rfl, rfl⟩
  · have := m_pos _ clear
    refine .inr ?_
    simp [Option.filter, clear]
    field_simp
  · have := m_pos _ clear
    refine .inr ?_
    simp [Option.filter, clear]
    field_simp
  · have first := m_pos _ clear.1
    have second := m_pos _ clear.2
    refine .inr ?_
    simp [Option.filter, clear, add_pos first second]
    field_simp
    ring

/-- **The velocity conserves volume exactly when the pressure solves the pressure equation.** -/
theorem conserves_iff (clear : ∀ x, g.carries x → g.isClear x) :
    g.D *ᵥ g.shallowVelocity m p held pushes = 0 ↔
      g.P (g.faceMobility m) *ᵥ p = -(g.D *ᵥ g.shallowVelocity m 0 held pushes) := by
  have applied : g.P (g.faceMobility m) *ᵥ p = g.D *ᵥ (g.faceMobility m * (g.Dᵀ *ᵥ p)) := by
    rw [P_eq, Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec]
    congr 1
    funext x
    rw [mulVec_diagonal, Pi.mul_apply]
  rw [shallowVelocity_eq clear, mulVec_add, applied, add_comm, add_eq_zero_iff_eq_neg]

end FluidGrid

/-- **The greatest pressure is at a port.** Between columns joined by the conductances `w`, each
giving up what it takes in unless it is at a port, no column is at a higher pressure than every
port. -/
theorem exists_port_max {ι : Type*} [Fintype ι] [Nonempty ι] {w : ι → ι → ℝ} {p : ι → ℝ}
    (nonneg : ∀ i j, 0 ≤ w i j) {ports : Set ι}
    (joined : ∀ i, ∃ s ∈ ports, ReflTransGen (fun a b => 0 < w a b) i s)
    (conserves : ∀ i ∉ ports, ∑ j, w i j * (p i - p j) = 0) : ∃ s ∈ ports, ∀ i, p i ≤ p s := by
  classical
  exact WeightedGraph.exists_source_max nonneg joined fun i inside => by
    rw [WeightedGraph.laplacian_mulVec, conserves i inside]

namespace FluidGrid

section Examples

variable (g : FluidGrid ℚ)

/-- **The shallow velocity**, worked out on a grid, with the mobility of each edge face given with
the sign of the flow into the grid. Neighboring pressures may differ in their last digits alone, so
those of this example have thirty binary digits after the point. -/
def shallowVelocityOf (name : String) : Example :=
  let m (t : g.shape.Sites) : ℚ := if g.fluid t then scatter 13 6 t / 8 + 1 / 4 else 0
  let p (t : g.shape.Sites) : ℚ :=
    (if t.1.val < 2 then 1 else g.pressure t) + scatter 31 8 t / 2 ^ 30
  let held (x : g.shape.Face) : ℚ := scatter 37 x.1 x.2 / 8 - 2
  let inward (x : g.shape.Face) : ℚ :=
    if g.carries x then
      match g.shape.lowerSite x.1 x.2, g.shape.upperSite x.1 x.2 with
      | none, some t => 2 * m t / g.h x.1
      | some t, none => -(2 * m t / g.h x.1)
      | _, _ => 0
    else 0
  g.worked name [("mobility", .sites m), ("inward conductance of the edge", .faces inward),
      ("held pressure", .faces held), ("pressure", .sites p)]
    [("velocity", .ofFaces (g.rounded.shallowVelocity (m ·) (p ·) (held ·) 0))]

/-- **The worked examples of the shallow velocity**, on grids whose spacing along `x` is a power of
two, so that the conductance of the edge has few digits. -/
def shallowVelocityExamples : List Example :=
  ([("a channel one site deep", oneSiteDeep), ("an open cube", openCube),
      ("a corner", smallCorner),
      ("a channel with posts", { channelWithPosts with h := ![1 / 2, 5 / 4, 3 / 4] })] :
      List (String × FluidGrid ℚ)).map fun (name, g) => g.shallowVelocityOf name

end Examples

end FluidGrid

end MicroSimulator
