import Coelestis.Elasticity.EshelbyEllipsoidShapeFactors
import Coelestis.Elasticity.EshelbySphericalDilatation

open Coelestis.Elasticity

/-- For the triaxial semiaxes 1, 2 and 3, the long-axis factor is strictly
smaller than the short-axis factor, and the three sum to one. -/
example :
    eshelbyEllipsoidShape ![1, 2, 3] 2 < eshelbyEllipsoidShape ![1, 2, 3] 0 ∧
      (∑ i, eshelbyEllipsoidShape ![1, 2, 3] i) = 1 := by
  have hAxes (i : Fin 3) : 0 < (![1, 2, 3] : Fin 3 → ℝ) i := by
    fin_cases i <;> norm_num
  exact ⟨eshelby_ellipsoid_shape_lt _ hAxes (i := 0) (j := 2) (by norm_num),
    eshelby_ellipsoid_shape_sum _ hAxes⟩

/-- The geometric factor of a radius-two sphere apportions the volumetric
strain equally. With K = G = e = 1, the previously proved radial model
gives the principal strain 3/7. -/
example :
    3 * eshelbyDilatationFactor 1 1 1 * eshelbyEllipsoidShape (fun _ => 2) 0 = 3 / 7 := by
  rw [eshelby_ellipsoid_shape_sphere 2 (by norm_num) 0]
  norm_num [eshelbyDilatationFactor]
