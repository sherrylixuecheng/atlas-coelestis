import Mathlib
import CoelestisStatements.Elasticity.EshelbyEllipsoidBulkEquilibrium
set_option autoImplicit false
namespace Coelestis.Elasticity

noncomputable def ellipsoidNormalNumerator (a b c : ℝ) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![2 * x 0 / a ^ 2, 2 * x 1 / b ^ 2, 2 * x 2 / c ^ 2]

def tractionFromStress (σ : Fin 3 → Fin 3 → ℝ) (n : Fin 3 → ℝ) (i : Fin 3) : ℝ :=
  ∑ j, σ i j * n j
 theorem affineEllipsoid_traction_eq_of_stress_eq_statement
    (lam μ : ℝ) (M σext : Fin 3 → Fin 3 → ℝ)
    (a b c : ℝ) (x : Fin 3 → ℝ) (i : Fin 3)
    (hσ : ∀ p q, σext p q = affineEllipsoidStress lam μ M p q) :
    tractionFromStress σext (ellipsoidNormalNumerator a b c x) i =
      tractionFromStress (affineEllipsoidStress lam μ M)
        (ellipsoidNormalNumerator a b c x) i := by sorry
end Coelestis.Elasticity
