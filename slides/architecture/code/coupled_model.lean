structure CoupledModel (device : Device σ) (κ ι : Type*) where
  flow : ℝ → StokesBrinkmanFlow device
  transport : Transport device
  rod : κ → ℝ → Rod
  carries : ∀ t, transport.u t = (flow t).u
  uptake : ∀ t x, transport.s t x =
    -∑ i, w i t x * (deriv (fun τ => (rod i τ).B) t / Y)
  drags : ∀ t x, (flow t).d x =
    ∑ i, (balance i t).meanDrag * w i t x / (flow t).μ
