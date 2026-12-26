import Coelestis.Correlation.TruncatedCCNonvariational

/-! Draft author: Claude Opus 5.6. Unbuilt. -/

/-! # CR-08: the omitted double-excitation residual is nonzero, and a sample expectation value. -/

set_option autoImplicit false

namespace CoelestisTest.Correlation

open Coelestis.Correlation Matrix FQChem.VariationalMethods

example : transformed truncCCHamiltonian truncCCCluster 3 0 = 7 / 4 := by
  rw [truncCC_transformed]
  simp

/-- On `(4, -3, -4, 1)`, of squared norm 42, the expectation value is `-24`, above `-42`. -/
example : (![4, -3, -4, 1] : Fin 4 → ℝ) ⬝ᵥ (truncCCReal *ᵥ ![4, -3, -4, 1]) = -24 := by
  norm_num [truncCCReal, Matrix.mulVec, dotProduct, Fin.sum_univ_four]

example : -((![4, -3, -4, 1] : Fin 4 → ℝ) ⬝ᵥ ![4, -3, -4, 1]) <
    ![4, -3, -4, 1] ⬝ᵥ (truncCCReal *ᵥ ![4, -3, -4, 1]) :=
  truncCC_energy_below_expectation _ fun h => by
    have h0 := congrFun h 0
    norm_num at h0

end CoelestisTest.Correlation
