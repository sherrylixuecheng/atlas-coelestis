import CoelestisStatements.Elasticity.EshelbyEllipsoidBiPotential
import CoelestisStatements.Elasticity.EshelbyEllipsoidDensityMoments

/-!
# EA-14 · Interior radius potential from fixed-cutoff polynomials

For positive semiaxes and an interior field point, the actual radius
volume potential is expressed by the fixed-cutoff polynomials of the
homogeneous and first two weighted Newtonian potentials and their
coordinate derivatives.
-/

set_option autoImplicit false

open LiebThirring WithLp

namespace Coelestis.Elasticity

/-- The radius volume potential expressed in terms of fixed-cutoff derivatives in the interior. -/
noncomputable def eshelbyEllipsoidInteriorBiPotential (a : Fin 3 → ℝ) (x : Position) : ℝ :=
  let Q := fun m (y : Position) => eshelbyFixedWeightedConfocalPotential a (ofLp y) m 0
  let b := fun i : Fin 3 => (toLp 2 (Pi.single i (1 : ℝ)) : Position)
  let C := -(1 / 2 : ℝ)
  C * (‖x‖ ^ 2 * Q 0 x +
    ∑ i : Fin 3, (a i ^ 2 * ofLp x i * deriv (fun t : ℝ => Q 1 (x + t • b i)) 0 +
      (a i ^ 4 / 8) * deriv (deriv (fun t : ℝ => Q 2 (x + t • b i))) 0 +
      (a i ^ 2 / 2) * Q 1 x))

/-- The actual radius volume potential equals the interior fixed-cutoff expression. -/
theorem eshelby_ellipsoid_bipotential_interior_fixed (a : Fin 3 → ℝ) (ha : ∀ i, 0 < a i)
    (x : Position) (hx : eshelbyConfocalLevel a (ofLp x) 0 < 1) :
    eshelbyEllipsoidBiPotential a x = eshelbyEllipsoidInteriorBiPotential a x := by
  sorry

end Coelestis.Elasticity
