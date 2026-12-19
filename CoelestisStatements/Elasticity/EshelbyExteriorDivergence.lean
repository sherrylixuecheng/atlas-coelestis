import CoelestisStatements.Elasticity.EshelbyShearCartesianGradient
import Mathlib

/-!
# EA-14 · Exterior divergence and its gradient for the spherical shear ansatz

Take the Cartesian shear displacement F(s) E x + G(s)(xᵀ E x)x
with s=xᵀx and trace-free symmetric eigenstrain E. Coordinate derivatives
give div u = H(s)(xᵀ E x), where H=2F′+2sG′+5G. Differentiating that
expression recovers the gradient-of-divergence term of the exterior
Navier operator. The Laplacian, weak transmission, arbitrary-field
uniqueness, and nonspherical ellipsoids remain separate.
-/

set_option autoImplicit false
namespace Coelestis.Elasticity

open scoped BigOperators

/-- Scalar factor in the spherical shear divergence. -/
noncomputable def eshelbyShearDivergenceFactor (F G : ℝ → ℝ) (s : ℝ) : ℝ :=
  2 * deriv F s + 2 * s * deriv G s + 5 * G s

/-- The Cartesian divergence of the general exterior shear displacement. -/
theorem eshelby_exterior_shear_divergence (E : Fin 3 → Fin 3 → ℝ)
    (hSym : ∀ i j, E i j = E j i) (hTr : ∑ i, E i i = 0)
    (F G : ℝ → ℝ) (x : Fin 3 → ℝ)
    (hF : DifferentiableAt ℝ F (eshelbyShearRadiusSq x))
    (hG : DifferentiableAt ℝ G (eshelbyShearRadiusSq x)) :
    (∑ i, deriv (fun t => eshelbyShearDisplacement E F G
      (eshelbyShearCoordinateLine x i t) i) 0) =
      eshelbyShearDivergenceFactor F G (eshelbyShearRadiusSq x) * eshelbyShearQuadratic E x := by
  sorry

/-- The gradient of the divergence factor times the trace-free quadratic form. -/
theorem eshelby_exterior_shear_gradient_divergence
    (E : Fin 3 → Fin 3 → ℝ) (hSym : ∀ i j, E i j = E j i) (hTr : ∑ i, E i i = 0)
    (F G : ℝ → ℝ) (hF : Differentiable ℝ F) (hG : Differentiable ℝ G)
    (x : Fin 3 → ℝ) (j : Fin 3) (h' : ℝ)
    (hH : HasDerivAt (eshelbyShearDivergenceFactor F G) h' (eshelbyShearRadiusSq x)) :
    HasDerivAt (fun t =>
      ∑ i, deriv (fun z => eshelbyShearDisplacement E F G
        (eshelbyShearCoordinateLine (eshelbyShearCoordinateLine x j t) i z) i) 0)
      (2 * eshelbyShearDivergenceFactor F G (eshelbyShearRadiusSq x) * eshelbyShearLinear E x j +
        2 * x j * h' * eshelbyShearQuadratic E x) 0 := by
  sorry

end Coelestis.Elasticity
