import Coelestis.Elasticity.EshelbyEllipsoidFiniteModelAssembly

/-!
# EA-14 · Parent finite ellipsoid model

A boundary-point package for the explicit finite model.  The hypotheses retain
membership in the axis-aligned ellipsoid and the constant exterior model used by
the preceding lemmas.  No decaying exterior field or infinite-domain claim is
introduced.
-/

/- The finite ellipsoid matching package follows Eshelby's 1957 inclusion
   construction. It records the explicit affine model and traction matching,
   while the general infinite-domain theorem remains a separate problem. -/

set_option autoImplicit false

namespace Coelestis.Elasticity

/-- At an ellipsoid point, the explicit finite model has uniform strain,
interior and exterior bulk balance, and matched traction. -/
theorem eshelbyEllipsoid_parent_finite_model
    (lam μ : ℝ) (M : Fin 3 → Fin 3 → ℝ)
    (a b c : ℝ) (x : Fin 3 → ℝ) (i j : Fin 3)
    (hx : x ∈ axisAlignedEllipsoid a b c) :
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
  exact eshelbyEllipsoid_finite_model_assembly lam μ M a b c x i j

end Coelestis.Elasticity
