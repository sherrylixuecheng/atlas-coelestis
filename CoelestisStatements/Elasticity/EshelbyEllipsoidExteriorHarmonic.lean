import CoelestisStatements.Elasticity.EshelbyEllipsoidPotentialGradient

/-!
# EA-77 · Exterior Hessian and harmonicity of the confocal ellipsoid integral

For positive semiaxes and an exterior point, the confocal parameter is
strictly positive. Differentiating the actual EA-76 gradient yields a
negative diagonal term formed by the three first confocal tails and a
rank-one term from the moving lower limit. For the Cartesian trace, the
trace of the rank-one term is the confocal weight, while the sum of the
tails is exactly that weight by EA-69. The classical exterior Laplacian
therefore vanishes.

The result concerns the displayed integral on the exterior. It does not
assert second-derivative matching at the boundary, identify the volume
potential, or construct the elastic transmission solution.
Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Filter MeasureTheory Set
open scoped Topology

namespace Coelestis.Elasticity

/-- The actual second Fréchet derivative on the exterior, evaluated on
two Cartesian directions. -/
theorem eshelby_exterior_confocal_hessian (a x v w : Fin 3 → ℝ)
    (ha : ∀ i, 0 < a i) (hx : 1 < eshelbyConfocalLevel a x 0) :
    let t := eshelbyExteriorConfocalParameter a x
    let u := fun i => x i / (a i ^ 2 + t)
    fderiv ℝ (fderiv ℝ (eshelbyEllipsoidConfocalPotential a)) x v w =
      -(∑ i, (∫ s in Ioi t, eshelbyConfocalKernel a i s) * v i * w i) +
        (eshelbyConfocalWeight a t / ∑ i, u i ^ 2) *
          (∑ i, u i * v i) * (∑ i, u i * w i) := by
  sorry

/-- At every exterior point, the first derivative is differentiable and
the classical Cartesian Laplacian of the confocal integral vanishes. -/
theorem eshelby_exterior_confocal_harmonic (a x : Fin 3 → ℝ)
    (ha : ∀ i, 0 < a i) (hx : 1 < eshelbyConfocalLevel a x 0) :
    DifferentiableAt ℝ (fderiv ℝ (eshelbyEllipsoidConfocalPotential a)) x ∧
      (∑ i : Fin 3, fderiv ℝ (fderiv ℝ (eshelbyEllipsoidConfocalPotential a)) x
        (Pi.single i 1) (Pi.single i 1)) = 0 := by
  sorry

end Coelestis.Elasticity
