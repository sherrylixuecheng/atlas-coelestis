import CoelestisStatements.Elasticity.EshelbyEllipsoidExteriorCoordinate
import CoelestisStatements.Elasticity.EshelbyEllipsoidShapeFactors

/-!
# EA-14 · Differential identity of weighted ellipsoidal confocal kernels

For three positive semiaxes, the Cartesian Laplacian of the power
`m + 1` of the confocal level deficit, multiplied by the confocal
weight, is `4 (m + 1)` times the confocal-parameter derivative of the
weighted power `m`. Both differentiations are classical at every
nonnegative parameter. The weighted confocal integrands are those of
Bollimpalli (2022), §2, Eq. (6), DOI 10.1093/mnras/stac2153, with the
Newtonian normalization used here. The theorem concerns the local
integrand; integration and weighted volume identification are separate.
Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

namespace Coelestis.Elasticity

/-- The deficit from the unit level of a confocal ellipsoid. -/
noncomputable def eshelbyConfocalDeficit (a x : Fin 3 → ℝ) (s : ℝ) : ℝ :=
  1 - eshelbyConfocalLevel a x s

/-- The derivative in the confocal parameter of the weighted deficit power. -/
theorem eshelby_weighted_confocal_parameter_derivative (a x : Fin 3 → ℝ)
    (ha : ∀ i, 0 < a i) (m : ℕ) (s : ℝ) (hs : 0 ≤ s) :
    let d := fun i => a i ^ 2 + s
    let f := eshelbyConfocalDeficit a x s
    HasDerivAt (fun t => eshelbyConfocalWeight a t * eshelbyConfocalDeficit a x t ^ m)
      (-(eshelbyConfocalWeight a s / 2) * (∑ i, (d i)⁻¹) * f ^ m +
        eshelbyConfocalWeight a s * (m : ℝ) * f ^ (m - 1) * (∑ i, x i ^ 2 / d i ^ 2)) s := by
  sorry

/-- The Cartesian Laplacian raises the parameter derivative to the next weighted density power. -/
theorem eshelby_weighted_confocal_kernel_laplacian (a x : Fin 3 → ℝ)
    (ha : ∀ i, 0 < a i) (m : ℕ) (s : ℝ) (hs : 0 ≤ s) :
    let F := fun y => eshelbyConfocalWeight a s * eshelbyConfocalDeficit a y s ^ (m + 1)
    (∑ i : Fin 3, fderiv ℝ (fderiv ℝ F) x (Pi.single i 1) (Pi.single i 1)) =
      (4 * ((m : ℝ) + 1)) * deriv (fun t => eshelbyConfocalWeight a t * eshelbyConfocalDeficit a x t ^ m) s := by
  sorry

end Coelestis.Elasticity
