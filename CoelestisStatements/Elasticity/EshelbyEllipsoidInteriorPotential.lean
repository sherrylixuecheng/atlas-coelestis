import CoelestisStatements.Elasticity.EshelbyEllipsoidShapeFactors

/-!
# EA-14 · Interior confocal potential of a triaxial ellipsoid

In principal-axis coordinates and for positive semiaxes, use the
three-dimensional interior confocal integral with lower cutoff zero.
Its integrand is the confocal weight times
`1 - Σᵢ xᵢ² / (aᵢ² + s)` and the normalization is `1/4`.
The weight and the first confocal kernels are absolutely integrable.
Splitting their integrals yields a quadratic function whose Hessian is
the negative diagonal matrix of the EA-69 shape factors. The
normalization of those factors gives Hessian trace `-1`.

The theorem computes the interior expression, with its polynomial
continuation used for derivatives. It does not identify this integral
with the Newtonian volume potential of the ellipsoid or construct the
elastic transmission solution. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open MeasureTheory Set

namespace Coelestis.Elasticity

/-- Normalized interior confocal expression with lower cutoff zero.
Outside the ellipsoid this same expression is used only as an algebraic
continuation of the interior formula. -/
noncomputable def eshelbyInteriorConfocalPotential (a x : Fin 3 → ℝ) : ℝ :=
  (1 / 4 : ℝ) * ∫ s in Ioi (0 : ℝ),
    eshelbyConfocalWeight a s * (1 - ∑ i, x i ^ 2 / (a i ^ 2 + s))

/-- The interior confocal integrand is absolutely integrable, and the
integral is a quadratic polynomial with the EA-69 coefficients. -/
theorem eshelby_interior_confocal_quadratic (a : Fin 3 → ℝ) (ha : ∀ i, 0 < a i)
    (x : Fin 3 → ℝ) :
    IntegrableOn
      (fun s => eshelbyConfocalWeight a s * (1 - ∑ i, x i ^ 2 / (a i ^ 2 + s)))
      (Ioi (0 : ℝ)) ∧
    eshelbyInteriorConfocalPotential a x =
      (1 / 4 : ℝ) * (∫ s in Ioi (0 : ℝ), eshelbyConfocalWeight a s) -
        (1 / 2 : ℝ) * ∑ i, eshelbyEllipsoidShape a i * x i ^ 2 := by
  sorry

/-- The actual iterated Fréchet derivative of the interior expression
is the negative diagonal form of the normalized shape factors. -/
theorem eshelby_interior_confocal_hessian (a : Fin 3 → ℝ) (ha : ∀ i, 0 < a i)
    (x v w : Fin 3 → ℝ) :
    fderiv ℝ (fderiv ℝ (eshelbyInteriorConfocalPotential a)) x v w =
      -∑ i, eshelbyEllipsoidShape a i * v i * w i := by
  sorry

/-- The Cartesian Hessian trace of the normalized expression is minus one. -/
theorem eshelby_interior_confocal_hessian_trace (a : Fin 3 → ℝ) (ha : ∀ i, 0 < a i)
    (x : Fin 3 → ℝ) :
    (∑ i : Fin 3, fderiv ℝ (fderiv ℝ (eshelbyInteriorConfocalPotential a)) x
      (Pi.single i 1) (Pi.single i 1)) = -1 := by
  sorry

end Coelestis.Elasticity
