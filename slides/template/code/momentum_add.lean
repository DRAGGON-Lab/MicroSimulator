/-- Flows superpose. -/
theorem momentum_add (a b : StokesBrinkmanFlow device)
    (same_μ : a.μ = b.μ) (same_d : a.d = b.d) :
    ∀ x ∈ device.Ω,
      a.μ • (Δ (a.u + b.u) x - a.d x • (a.u + b.u) x
        + (a.s + b.s) x) - ∇ (a.p + b.p) x = 0 := by
  intro x x_in_Ω
  have near_x : device.Ω ∈ nhds x := device.open_Ω.mem_nhds x_in_Ω
