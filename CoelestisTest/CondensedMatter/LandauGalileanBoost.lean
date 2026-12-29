import Coelestis.CondensedMatter.LandauGalileanBoost

/-! CD-97 checks for the back side of the sphere and a nonzero dipole interaction. -/

set_option autoImplicit false
open Filter
open scoped Topology

namespace Coelestis.CondensedMatter

example : HasDerivAt (landauBoostRadius 2 3 (-1)) (-2) 0 := by
  simpa using landau_boost_radius_derivative 2 3 (-1) (by norm_num)

-- With bare mass 1 and F₁ = 3, both energy expansions give effective mass 2.
example : (2 : ℝ) / 1 = 1 + landauF1 (fun x => 3 * x) / 3 := by
  have hIntegral : (∫ x in (-1 : ℝ)..1, 3 * x * x) = 2 := by
    have hRewrite : (fun x : ℝ => 3 * x * x) = fun x => 3 * x ^ 2 := by
      funext x
      ring
    rw [hRewrite, intervalIntegral.integral_const_mul, integral_pow]
    norm_num
  have hShell (u : ℝ) : landauBoostShell 1 (1 / 2) (fun x => 3 * x) u = u / 2 := by
    have hIntegrand : (fun x : ℝ => 3 * x * (1 * u * x)) = fun x => u * (3 * x * x) := by
      funext x
      ring
    unfold landauBoostShell fermiSurfaceAverage
    rw [hIntegrand, intervalIntegral.integral_const_mul, hIntegral]
    ring
  have hDisp : HasDerivAt (fun p : ℝ => p ^ 2 / 4) (1 / 2) 1 := by
    convert ((hasDerivAt_id' (1 : ℝ)).pow 2).div_const 4 using 1 <;> norm_num
  have hResidual : HasDerivAt (fun u : ℝ => u + u ^ 2 / 2 - 0 -
      ((1 + 1 * u) ^ 2 / 4 + landauBoostShell 1 (1 / 2) (fun x => 3 * x) u)) 0 0 := by
    have hFun : (fun u : ℝ => u + u ^ 2 / 2 - 0 -
        ((1 + 1 * u) ^ 2 / 4 + landauBoostShell 1 (1 / 2) (fun x => 3 * x) u)) =
        fun u => u ^ 2 / 4 - 1 / 4 := by
      funext u
      rw [hShell]
      ring
    rw [hFun]
    simpa using (((hasDerivAt_id' (0 : ℝ)).pow 2).div_const 4).sub_const (1 / 4)
  refine (landau_effective_mass_from_boost 1 2 1 0 0 (fun x => 3 * x)
    (fun p => p ^ 2 / 4) (fun _ => 0) (fun u => u + u ^ 2 / 2)
    (by norm_num) (by norm_num) (by norm_num) hDisp ?_ ?_ hResidual).2
  · exact Filter.Eventually.of_forall (fun u => by norm_num)
  · exact Filter.Eventually.of_forall (fun u => by norm_num <;> ring)

end Coelestis.CondensedMatter
