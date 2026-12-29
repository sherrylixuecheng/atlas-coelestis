import Coelestis.Elasticity.EshelbyEllipsoidInteriorPotential

open Coelestis.Elasticity

/-- For distinct semiaxes this computed Cartesian Hessian still has trace
minus one, expressed as the sum of the three actual directional entries. -/
example (x : Fin 3 → ℝ) :
    (∑ i : Fin 3, fderiv ℝ (fderiv ℝ (eshelbyInteriorConfocalPotential ![1, 2, 3])) x
      (Pi.single i 1) (Pi.single i 1)) = -1 :=
  eshelby_interior_confocal_hessian_trace _ (fun i => by fin_cases i <;> norm_num) x

/-- In a unit sphere the potential drops by one twenty-fourth from the
center to the interior point with first coordinate one half. -/
example :
    eshelbyInteriorConfocalPotential (fun _ => 1) ![1 / 2, 0, 0] -
      eshelbyInteriorConfocalPotential (fun _ => 1) 0 = -(1 / 24 : ℝ) := by
  rw [(eshelby_interior_confocal_quadratic (fun _ => 1) (fun _ => by norm_num) _).2,
    (eshelby_interior_confocal_quadratic (fun _ => 1) (fun _ => by norm_num) _).2]
  simp_rw [eshelby_ellipsoid_shape_sphere 1 (by norm_num)]
  norm_num [Fin.sum_univ_three]

/-- Equal semiaxes give the known diagonal Hessian entry `-1/3`. -/
example :
    fderiv ℝ (fderiv ℝ (eshelbyInteriorConfocalPotential (fun _ => 1))) 0
      (Pi.single (0 : Fin 3) 1) (Pi.single (0 : Fin 3) 1) = -(1 / 3 : ℝ) := by
  rw [eshelby_interior_confocal_hessian (fun _ => 1) (fun _ => by norm_num)]
  simp_rw [eshelby_ellipsoid_shape_sphere 1 (by norm_num)]
  norm_num [Fin.sum_univ_three, Pi.single_apply]
