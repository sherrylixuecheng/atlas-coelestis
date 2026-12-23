import CoelestisStatements.SoftMatter.MaierSaupeStationarity

/-!
# Equal stationary branches in a two-node Maier–Saupe quadrature (PS-14)

Use the two extrema of P₂ with weights chosen to give zero isotropic mean.
At coupling (8/3) log 2, the zero and positive order parameters 0 and 1/2
are stationary and have the same free energy. The positive branch exchanges
the two normalized weights. The exact equality in this finite quadrature
does not assert global optimality or continuum coexistence.
-/

set_option autoImplicit false

namespace Coelestis.SoftMatter

/-- Weights for the two angular nodes with zero isotropic order. -/
noncomputable def maierSaupeTwoWeights (i : Fin 2) : ℝ :=
  if i = 0 then 1 / 3 else 2 / 3

/-- P₂ evaluated at the poles and the equator. -/
noncomputable def maierSaupeTwoNodes (i : Fin 2) : ℝ :=
  if i = 0 then 1 else -(1 / 2)

/-- Two distinct stationary order parameters with the same free energy. -/
theorem maierSaupe_twoNode_equal_stationary_energy :
    let a : ℝ := 8 * Real.log 2 / 3
    let F := maierSaupeEnergy maierSaupeTwoWeights maierSaupeTwoNodes a
    deriv F 0 = 0 ∧ deriv F (1 / 2) = 0 ∧ F 0 = F (1 / 2) := by
  sorry

end Coelestis.SoftMatter
