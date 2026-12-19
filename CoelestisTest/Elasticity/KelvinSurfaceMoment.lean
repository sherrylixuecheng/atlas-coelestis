import Coelestis.Elasticity.KelvinSurfaceMoment

set_option autoImplicit false
open Coelestis.Elasticity MeasureTheory Metric

example : (∫ n : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, n.val 0 * n.val 1
    ∂(volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere) = 0 := by
  simpa using kelvin_surface_second_moment 0 1

example : (∫ n : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, n.val 1 * n.val 1
    ∂(volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere) = 4 * Real.pi / 3 := by
  simpa using kelvin_surface_second_moment 1 1
