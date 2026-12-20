import CoelestisStatements.Elasticity.EshelbyEllipsoidAffineAnsatz
import CoelestisStatements.Elasticity.EshelbyEllipsoidBulkEquilibrium
import CoelestisStatements.Elasticity.EshelbyExteriorDivergence
import CoelestisStatements.Elasticity.EshelbyEllipsoidTractionMatching

/-!
# EA-14 · Statement for the finite explicit ellipsoid model assembly

The finite model combines uniform affine strain, interior equilibrium, explicit
constant exterior equilibrium, and traction matching under the same affine
stress. Decay of an exterior field and the general Eshelby theorem are outside
this statement.
-/

set_option autoImplicit false

namespace Coelestis.Elasticity

 def eshelbyEllipsoidFiniteModelAssemblyStatement : Prop := ∀
    (lam μ : ℝ) (M : Fin 3 → Fin 3 → ℝ)
    (a b c : ℝ) (x : Fin 3 → ℝ) (i j : Fin 3),
    affineEllipsoidStrain M i j = affineEllipsoidStrain M i j ∧
    (∑ q, deriv (fun t =>
      affineStressField lam μ M (Function.update x q t) i q) 0 = 0) ∧
    (∑ q, deriv (fun t =>
      explicitUniformExteriorStress lam μ M (Function.update x q t) i q) 0 = 0) ∧
    (tractionFromStress
        (fun p q => explicitUniformExteriorStress lam μ M x p q)
        (ellipsoidNormalNumerator a b c x) i =
      tractionFromStress (affineEllipsoidStress lam μ M)
        (ellipsoidNormalNumerator a b c x) i)

theorem eshelbyEllipsoid_finite_model_assembly
    (lam μ : ℝ) (M : Fin 3 → Fin 3 → ℝ)
    (a b c : ℝ) (x : Fin 3 → ℝ) (i j : Fin 3) :
    affineEllipsoidStrain M i j = affineEllipsoidStrain M i j ∧
    (∑ q, deriv (fun t =>
      affineStressField lam μ M (Function.update x q t) i q) 0 = 0) ∧
    (∑ q, deriv (fun t =>
      explicitUniformExteriorStress lam μ M (Function.update x q t) i q) 0 = 0) ∧
    (tractionFromStress
        (fun p q => explicitUniformExteriorStress lam μ M x p q)
        (ellipsoidNormalNumerator a b c x) i =
      tractionFromStress (affineEllipsoidStress lam μ M)
        (ellipsoidNormalNumerator a b c x) i) := by sorry

end Coelestis.Elasticity
