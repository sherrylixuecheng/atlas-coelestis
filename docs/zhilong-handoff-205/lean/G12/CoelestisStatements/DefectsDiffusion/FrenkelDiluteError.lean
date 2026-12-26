import CoelestisStatements.DefectsDiffusion.FrenkelSchottky

import Mathlib.Tactic.Linarith

/-!
# DD-04 · Error of the dilute Frenkel formula

Theory: ideal Frenkel pairs with `N` lattice sites and `N'` interstitial sites. The exact
stationary count `n*` satisfies `n*² = e^{-E/kT} (N - n*)(N' - n*)`, and the textbook value is
`n_d = √(N N') e^{-E/2kT}`.

Results. (1) `n*² ≥ n_d² (1 - n* (1/N + 1/N'))`. (2) The relative error is at most
`n_d (1/N + 1/N')`, so the small parameter is the site occupation of both sublattices and not
`E/kT` alone. (3) For `N = N'` the exact value is `N s/(1+s)` with `s = e^{-E/2kT}`, hence the
dilute formula is never exact.

Proof idea: expand `(N - n)(N' - n) ≥ N N' - n (N + N')` and use `0 < n*/n_d < 1`.
Catalogue id: DD-04. Draft author: Claude Opus 5.6. Unbuilt.
-/

set_option autoImplicit false

namespace Coelestis.DefectsDiffusion

/-- Textbook dilute Frenkel count `√(N N') e^{-E/2kT}`. -/
noncomputable def frenkelDilute (N N' kT E : ℝ) : ℝ :=
  Real.sqrt (N * N') * Real.exp (-E / (2 * kT))

/-- The dilute count squared is `N N' e^{-E/kT}`. -/
theorem frenkelDilute_sq {N N' kT E : ℝ} (hN : 0 < N) (hN' : 0 < N') :
    frenkelDilute N N' kT E ^ 2 = N * N' * Real.exp (-E / kT) := by
  sorry

/-- Exact lower bound for the squared stationary count. -/
theorem frenkelPairs_sq_ge {N N' kT E : ℝ} (hN : 0 < N) (hN' : 0 < N') :
    frenkelDilute N N' kT E ^ 2 * (1 - frenkelPairs N N' kT E * (1 / N + 1 / N')) ≤
      frenkelPairs N N' kT E ^ 2 := by
  sorry

/-- The exact count is below the dilute one, and the relative error is at most
`n_d (1/N + 1/N')`. -/
theorem frenkelPairs_dilute_error {N N' kT E : ℝ} (hN : 0 < N) (hN' : 0 < N') :
    1 - frenkelDilute N N' kT E * (1 / N + 1 / N') ≤
        frenkelPairs N N' kT E / frenkelDilute N N' kT E ∧
      frenkelPairs N N' kT E / frenkelDilute N N' kT E < 1 := by
  sorry

/-- Equal sublattices: the exact count is `N s/(1+s)` with `s = e^{-E/2kT}`. -/
theorem frenkelPairs_equal_sites {N kT E : ℝ} (hN : 0 < N) :
    frenkelPairs N N kT E =
      N * Real.exp (-E / (2 * kT)) / (1 + Real.exp (-E / (2 * kT))) := by
  sorry

end Coelestis.DefectsDiffusion
