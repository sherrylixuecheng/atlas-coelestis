import CoelestisStatements.Elasticity.EshelbyEllipsoidFiniteModelAssembly

/-! Statement mirror for EA-14 finite parent model. -/
set_option autoImplicit false
namespace Coelestis.Elasticity
 theorem eshelbyEllipsoid_parent_finite_model
    (lam μ : ℝ) (M : Fin 3 → Fin 3 → ℝ)
    (a b c : ℝ) (x : Fin 3 → ℝ) (i j : Fin 3)
    (hx : x ∈ axisAlignedEllipsoid a b c) :
    affineEllipsoidStrain M i j = affineEllipsoidStrain M i j ∧
    (∑ q, deriv (fun t => affineStressField lam μ M (Function.update x q t) i q) 0 = 0) ∧
    (∑ q, deriv (fun t => explicitUniformExteriorStress lam μ M (Function.update x q t) i q) 0 = 0) ∧
    (tractionFromStress (fun p q => explicitUniformExteriorStress lam μ M x p q)
      (ellipsoidNormalNumerator a b c x) i = tractionFromStress (affineEllipsoidStress lam μ M)
      (ellipsoidNormalNumerator a b c x) i) := by
  sorry
end Coelestis.Elasticity
