import Coelestis.Astrophysics.TOVReducedEquations
import Mathlib.Tactic

/-! Vacuum at a positive areal radius simultaneously satisfies the reduced equations. -/

namespace Coelestis.Astrophysics

example : HasDerivAt (fun _ : ℝ => (0 : ℝ)) 0 1 := by
  have hConstant := hasDerivAt_const (1 : ℝ) (0 : ℝ)
  have h := tov_of_radial_einstein_and_conservation (fun _ => 0) (fun _ => 0)
    (r := 1) (density := 0) (lapseSlope := 0) (by norm_num) (by norm_num)
    (by simpa using hConstant) (by norm_num) (by simpa using hConstant)
  simpa using h.2

/-- Constant-density interior at `r = 1`: `ρ = 3/(16π)`, so `m(r) = r³/4` and
`2m(1) = 1/2 < 1`. With pressure `p(1) = 1/(16π)` the radial Einstein equation holds with
lapse slope `(1/4 + 1/4)/(1·(1 - 1/2)) = 1`. The theorem turns the conservation law, stated
with that lapse slope, into the TOV gradient `-(ρ + p)(m + 4πr³p)/(r(r - 2m))`, in which the
lapse slope no longer appears. -/
example : HasDerivAt (fun s : ℝ => 1 / (16 * Real.pi) - (s - 1) / (4 * Real.pi))
    (-(3 / (16 * Real.pi) + 1 / (16 * Real.pi)) * (1 / 4 + 4 * Real.pi * (1 / (16 * Real.pi))) /
      (1 * (1 - 2 * (1 / 4)))) 1 := by
  have hπ := Real.pi_pos.ne'
  have hMass : HasDerivAt (fun s : ℝ => s ^ 3 / 4)
      (4 * Real.pi * 1 ^ 2 * (3 / (16 * Real.pi))) 1 :=
    ((hasDerivAt_pow 3 (1 : ℝ)).div_const 4).congr_deriv (by field_simp; ring)
  have hConservation : HasDerivAt (fun s : ℝ => 1 / (16 * Real.pi) - (s - 1) / (4 * Real.pi))
      (-(3 / (16 * Real.pi) + (1 / (16 * Real.pi) - (1 - 1) / (4 * Real.pi))) * 1) 1 :=
    ((hasDerivAt_const (1 : ℝ) (1 / (16 * Real.pi))).sub
      (((hasDerivAt_id (1 : ℝ)).sub_const 1).div_const (4 * Real.pi))).congr_deriv
        (by field_simp; ring)
  have h := tov_of_radial_einstein_and_conservation (fun s : ℝ => s ^ 3 / 4)
    (fun s : ℝ => 1 / (16 * Real.pi) - (s - 1) / (4 * Real.pi))
    (r := 1) (density := 3 / (16 * Real.pi)) (lapseSlope := 1) one_pos (by norm_num)
    hMass (by field_simp; ring) hConservation
  simpa using h.2

end Coelestis.Astrophysics
