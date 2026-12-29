import CoelestisStatements.Elasticity.EshelbyEllipsoidDensityMoments
import CoelestisStatements.Elasticity.EshelbyEllipsoidBiPotential

/-! # EA-14 · Global confocal representation of the ellipsoid radius potential -/

set_option autoImplicit false

open LiebThirring WithLp

namespace Coelestis.Elasticity

/-- The radius volume potential expressed in terms of derivatives of the actual weighted confocal potentials. -/
noncomputable def eshelbyEllipsoidConfocalBiPotential (a : Fin 3 → ℝ) (x : Position) : ℝ :=
  let Q := fun m (y : Position) => eshelbyWeightedConfocalPotential a (ofLp y) m
  let b := fun i : Fin 3 => (toLp 2 (Pi.single i (1 : ℝ)) : Position)
  let C := -(1 / 2 : ℝ)
  C * (‖x‖ ^ 2 * Q 0 x +
    ∑ i : Fin 3, (a i ^ 2 * ofLp x i * deriv (fun t : ℝ => Q 1 (x + t • b i)) 0 +
      (a i ^ 4 / 8) * deriv (deriv (fun t : ℝ => Q 2 (x + t • b i))) 0 +
      (a i ^ 2 / 2) * Q 1 x))

/-- At every field point the actual radius volume potential equals its moving-cutoff confocal expression. -/
theorem eshelby_ellipsoid_bipotential_eq_confocal (a : Fin 3 → ℝ) (ha : ∀ i, 0 < a i)
    (x : Position) :
    eshelbyEllipsoidBiPotential a x = eshelbyEllipsoidConfocalBiPotential a x := by
  sorry

end Coelestis.Elasticity
