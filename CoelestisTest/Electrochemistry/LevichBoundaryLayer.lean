import Coelestis.Electrochemistry.LevichBoundaryLayer

/-! # Levich boundary-layer checks
The zero-advection profile is affine. For positive advection a uniform
concentration has zero flux and satisfies the prescribed far-field limit. -/
namespace CoelestisTest.Electrochemistry

open Coelestis.Electrochemistry Real Filter MeasureTheory Set
open scoped Topology

example :
    (fun z : ℝ ↦ 3 * z) 2 = (fun z : ℝ ↦ 3 * z) 0 +
      (fun _ : ℝ ↦ (3 : ℝ)) 0 * ∫ t in (0 : ℝ)..2, exp (-(0 : ℝ) * t ^ 3) := by
  exact (levich_profile_from_equation 0 (C := fun z ↦ 3 * z) (G := fun _ ↦ 3)
    (fun z _ ↦ by simpa using (hasDerivAt_id z).const_mul (3 : ℝ))
    (fun z _ ↦ by simpa using hasDerivAt_const z (3 : ℝ)) 2 (by norm_num)).2

example : (0 : ℝ) = (2 - 2) / (∫ t in Ioi (0 : ℝ), exp (-1 * t ^ 3)) := by
  exact levich_wall_gradient (b := 1) (Cbulk := 2) (C := fun _ ↦ 2) (G := fun _ ↦ 0)
    (by norm_num) (fun z _ ↦ hasDerivAt_const z (2 : ℝ))
    (fun z _ ↦ by simpa using hasDerivAt_const z (0 : ℝ)) tendsto_const_nhds

end CoelestisTest.Electrochemistry
