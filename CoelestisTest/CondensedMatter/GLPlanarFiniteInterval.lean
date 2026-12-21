import Coelestis.CondensedMatter.GLPlanarFiniteInterval
set_option autoImplicit false
namespace CoelestisTest.CondensedMatter
open Coelestis.CondensedMatter

example (κ : ℝ) (hκ : 0 ≤ (κ ^ 2)⁻¹ - 2) :
    0 ≤ ∫ x in (0 : ℝ)..1, glPlanarDensity κ (1 : ℝ) 0 0 0 := by
  apply gl_planar_finite_interval_energy_nonneg κ 0 1
    (fun _ => 1) (fun _ => 0) (fun _ => 0) (fun _ => 0)
    (fun x => hasDerivAt_const x 1) (fun x => hasDerivAt_const x 0)
    continuous_const continuous_const
  · norm_num
  · norm_num
  · intro x hx
    norm_num [Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2)]
  · exact hκ

example (κ : ℝ) :
    (∫ x in (0 : ℝ)..1, glPlanarDensity κ (1 : ℝ) 0 0 0) = 0 := by
  norm_num [glPlanarDensity]

end CoelestisTest.CondensedMatter

namespace CoelestisTest.CondensedMatter
open Coelestis.CondensedMatter

example (κ : ℝ) :
    (∫ x in (0 : ℝ)..1,
      glPlanarDensity κ (0 : ℝ) 0 (x / Real.sqrt 2) (1 / Real.sqrt 2)) = 0 := by
  have hs : Real.sqrt (2 : ℝ) ≠ 0 := by positivity
  have h := gl_planar_finite_interval_firstOrder_energy κ 0 1
    (fun _ => 0) (fun _ => 0) (fun x => x / Real.sqrt 2) (fun _ => 1 / Real.sqrt 2)
    (fun x => hasDerivAt_const x 0) (fun x => by simpa using (hasDerivAt_id x).div_const (Real.sqrt 2))
    continuous_const (continuous_const.div_const _)
    (by simp) (by
      intro x hx
      constructor
      · simp
      · simp)
  simpa [glPlanarDensity, hs] using h

end CoelestisTest.CondensedMatter
