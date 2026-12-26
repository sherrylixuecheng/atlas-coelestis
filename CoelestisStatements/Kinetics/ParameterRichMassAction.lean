import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic

/-!
# KN-20 (extension draft) · The parameter-rich counterexample network is stable under mass action

**Theory and setting.** The four-species five-reaction network of KN-20
(`DUnstableCores.parameterRichCounterexampleSource`), restated here by its reactant matrix `Y` and
net stoichiometric matrix `N`. Under mass action with reactant coefficients as exponents, the
Jacobian at a positive state `x` with reaction fluxes `v` is `Σ_r N i r · v r · Y j r / x j`.

**Result.** At every positive steady state (`N v = 0`, `v > 0`, `x > 0`), for all rate constants,
every eigenvalue of this Jacobian has negative real part. The instability of KN-20 therefore needs
reactivities that are tuned independently of the fluxes; mass action cannot realize it.

**Proof sketch.** The flux cone is the single ray `(2, 3, 2, 2, 2)`. Hence the Jacobian is `a M D`
with
`a > 0`, `D = diag(1/x)` and a fixed integer matrix `M`. The quadratic form of `−(M + Mᵀ)` is
`4(p − 2r + s)² + 96(q + r/2 − s/4)² + 48(r − s/3)² + (50/3) s²`, which is positive definite.
Pairing
the eigenvector equation with `D w` gives the sign of the real part.

**Not covered.** Mass action with exponents different from the reactant coefficients.

Catalogue id: KN-20. Draft author: Claude Opus 5.6. Unbuilt.
-/

set_option autoImplicit false

namespace Coelestis.Kinetics

/-- Reactant coefficients (species by reaction). -/
def richReactant : Matrix (Fin 4) (Fin 5) ℝ :=
  !![1, 0, 0, 0, 0; 0, 4, 0, 0, 0; 0, 2, 4, 0, 0; 2, 0, 0, 2, 0]

/-- Net stoichiometric coefficients (species by reaction). -/
def richStoich : Matrix (Fin 4) (Fin 5) ℝ :=
  !![-1, 0, 0, 1, 0; 0, -4, 0, 6, 0; 4, -2, -4, 1, 2; -2, 0, 2, -2, 2]

/-- Mass-action Jacobian at concentrations `x` with reaction fluxes `v`. -/
noncomputable def richMassActionJacobian (v : Fin 5 → ℝ) (x : Fin 4 → ℝ) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  fun i j => ∑ r, richStoich i r * v r * richReactant j r / x j

/-- Every steady flux vector is a multiple of `(2, 3, 2, 2, 2)`. -/
theorem rich_flux_ray (v : Fin 5 → ℝ) (hSteady : ∀ i, ∑ r, richStoich i r * v r = 0) :
    v 1 = 3 / 2 * v 0 ∧ v 2 = v 0 ∧ v 3 = v 0 ∧ v 4 = v 0 := by
  sorry

/-- At every positive mass-action steady state of the network, every eigenvalue of the Jacobian
has negative real part. -/
theorem rich_massAction_stable (v : Fin 5 → ℝ) (x : Fin 4 → ℝ) (hFlux : ∀ r, 0 < v r)
    (hState : ∀ i, 0 < x i) (hSteady : ∀ i, ∑ r, richStoich i r * v r = 0)
    (eigenvalue : ℂ) (w : Fin 4 → ℂ) (hNonzero : w ≠ 0)
    (hEigen : ∀ i, ∑ j, ((richMassActionJacobian v x i j : ℝ) : ℂ) * w j = eigenvalue * w i) :
    eigenvalue.re < 0 := by
  sorry

end Coelestis.Kinetics
