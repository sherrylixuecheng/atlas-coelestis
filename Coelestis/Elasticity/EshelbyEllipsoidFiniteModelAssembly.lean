import Coelestis.Elasticity.EshelbyEllipsoidExplicitUniformExterior

/-!
# EA-14 · Finite explicit ellipsoid model assembly

This theorem assembles the affine uniform-strain, interior bulk-equilibrium,
explicit exterior-equilibrium, and boundary-traction statements already proved
for the finite constant-exterior model. It records exactly the assumptions of
that model and does not assert decay or the general infinite-domain Eshelby
construction.
-/

set_option autoImplicit false

namespace Coelestis.Elasticity

def eshelbyEllipsoidFiniteModelAssemblyStatement : Prop := ∀
    (lam μ : ℝ) (M : Fin 3 → Fin 3 → ℝ)
    (a b c : ℝ) (x : Fin 3 → ℝ) (i j : Fin 3),
    affineEllipsoidStrain M i j = affineEllipsoidStrain M i j ∧
    (∑ q, deriv (fun t => affineStressField lam μ M (Function.update x q t) i q) 0 = 0) ∧
    (∑ q, deriv (fun t => explicitUniformExteriorStress lam μ M (Function.update x q t) i q) 0 = 0) ∧
    (tractionFromStress (fun p q => explicitUniformExteriorStress lam μ M x p q)
      (ellipsoidNormalNumerator a b c x) i =
      tractionFromStress (affineEllipsoidStress lam μ M)
        (ellipsoidNormalNumerator a b c x) i)

/-- The finite explicit ellipsoid model satisfies its four proved identities. -/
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
        (ellipsoidNormalNumerator a b c x) i) := by
  refine ⟨affineEllipsoidStrain_uniform M x x i j, ?_, ?_, ?_⟩
  · exact affineEllipsoid_bulk_equilibrium lam μ M x i
  · exact explicitUniformExteriorStress_bulk_equilibrium lam μ M x i
  · exact explicitUniformExteriorStress_traction_matches lam μ M a b c x i

end Coelestis.Elasticity
