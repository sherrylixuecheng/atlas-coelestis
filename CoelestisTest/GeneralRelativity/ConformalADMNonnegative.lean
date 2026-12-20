import Coelestis.GeneralRelativity.ConformalADMNonnegative
example (u : (Fin 3 → ℝ) → ℝ)
    (hDiff : ∀ i, Differentiable ℝ (conformalPartial u i))
    (hInt : Integrable (conformalLaplacian u))
    (hSuperharmonic : ∀ x, conformalLaplacian u x ≤ 0) :
    0 ≤ -(∫ x, conformalLaplacian u x) / (2 * Real.pi) :=
  conformal_linearized_mass_nonnegative u hDiff hInt hSuperharmonic
