import CoelestisStatements.Elasticity.EshelbyExteriorDivergence

/-!
# EA-14 · The Cartesian Navier operator on the spherical shear ansatz

For a symmetric trace-free eigenstrain, differentiate the radial shear
ansatz along Cartesian coordinate lines. The vector Laplacian and gradient
of divergence reduce to two scalar coefficients. The calculation gives the exterior differential reduction for smooth
radial profiles. Substitution of the inverse-power profiles, global
weak transmission and general ellipsoids are separate.
-/

set_option autoImplicit false
open Filter
open scoped Topology

namespace Coelestis.Elasticity

/-- Actual Cartesian Laplacian of the exterior spherical shear field. -/
theorem eshelby_exterior_shear_laplacian
    (E : Fin 3 → Fin 3 → ℝ) (F G : ℝ → ℝ) (x : Fin 3 → ℝ) (i : Fin 3)
    (hSym : ∀ i j, E i j = E j i) (hTr : ∑ j, E j j = 0)
    (hF : Differentiable ℝ F) (hG : Differentiable ℝ G)
    (hFF : DifferentiableAt ℝ (deriv F) (eshelbyShearRadiusSq x))
    (hGG : DifferentiableAt ℝ (deriv G) (eshelbyShearRadiusSq x)) :
    let s := eshelbyShearRadiusSq x
    (∑ j, deriv (fun t => deriv (fun z => eshelbyShearDisplacement E F G
      (eshelbyShearCoordinateLine (eshelbyShearCoordinateLine x j t) j z) i) 0) 0) =
      (4 * s * deriv (deriv F) s + 10 * deriv F s + 4 * G s) * eshelbyShearLinear E x i +
        (4 * s * deriv (deriv G) s + 18 * deriv G s) * eshelbyShearQuadratic E x * x i := by
  sorry

/-- If the two scalar radial equations hold, the actual exterior Navier
operator vanishes. -/
theorem eshelby_exterior_shear_navier
    (E : Fin 3 → Fin 3 → ℝ) (F G : ℝ → ℝ) (x : Fin 3 → ℝ) (i : Fin 3)
    (lam μ h' : ℝ) (hSym : ∀ i j, E i j = E j i) (hTr : ∑ j, E j j = 0)
    (hF : Differentiable ℝ F) (hG : Differentiable ℝ G)
    (hFF : DifferentiableAt ℝ (deriv F) (eshelbyShearRadiusSq x))
    (hGG : DifferentiableAt ℝ (deriv G) (eshelbyShearRadiusSq x))
    (hH : HasDerivAt (eshelbyShearDivergenceFactor F G) h' (eshelbyShearRadiusSq x))
    (hLinear : let s := eshelbyShearRadiusSq x
      μ * (4 * s * deriv (deriv F) s + 10 * deriv F s + 4 * G s) +
        2 * (lam + μ) * eshelbyShearDivergenceFactor F G s = 0)
    (hQuad : let s := eshelbyShearRadiusSq x
      μ * (4 * s * deriv (deriv G) s + 18 * deriv G s) + 2 * (lam + μ) * h' = 0) :
    μ * (∑ j, deriv (fun t => deriv (fun z => eshelbyShearDisplacement E F G
      (eshelbyShearCoordinateLine (eshelbyShearCoordinateLine x j t) j z) i) 0) 0) +
      (lam + μ) * deriv (fun t => ∑ j, deriv (fun z => eshelbyShearDisplacement E F G
        (eshelbyShearCoordinateLine (eshelbyShearCoordinateLine x i t) j z) j) 0) 0 = 0 := by
  sorry

end Coelestis.Elasticity
