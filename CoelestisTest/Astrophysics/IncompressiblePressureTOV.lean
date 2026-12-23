import Coelestis.Astrophysics.IncompressiblePressureTOV

/-! AC-22 tests: the TOV equation for a concrete incompressible Schwarzschild interior. -/

set_option autoImplicit false

namespace Coelestis.Astrophysics

open GeneralRelativity

/-- Curvature radius `Rc = 5`, surface radius `Ra = 3`, density `ρ₀ = 1`. -/
private def regularSphere : IncompressibleSphere :=
  ⟨5, 3, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- Known answer: `cos χ_a = √(1 - 9/25) = 4/5`. -/
private lemma regularSphere_cosChia : regularSphere.cosChia = 4 / 5 := by
  unfold IncompressibleSphere.cosChia
  change Real.sqrt (1 - (3 : ℝ) ^ 2 / 5 ^ 2) = 4 / 5
  rw [show 1 - (3 : ℝ) ^ 2 / 5 ^ 2 = (4 / 5) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

private lemma regularSphere_bound : 1 / 3 < regularSphere.cosChia := by
  rw [regularSphere_cosChia]
  norm_num

private lemma regularSphere_one_lt_Ra : (1 : ℝ) < regularSphere.Ra := by
  show (1 : ℝ) < 3
  norm_num

example : 1 / 3 < regularSphere.cosChia ∧ (0 : ℝ) < 1 ∧ (1 : ℝ) < regularSphere.Ra :=
  ⟨regularSphere_bound, one_pos, regularSphere_one_lt_Ra⟩

example : regularSphere.pressure regularSphere.chia = 0 := regularSphere.pressure_chia

/-- Known answer: the central pressure is `ρ₀ (2·(4/5)/(3·(4/5) - 1) - 1) = 1/7`. -/
example : regularSphere.pressure 0 = 1 / 7 := by
  rw [IncompressibleSphere.pressure, regularSphere_cosChia, Real.cos_zero]
  show (1 : ℝ) * (2 * (4 / 5) / (3 * (4 / 5) - 1)) - 1 = 1 / 7
  norm_num

/-- Non-vacuity witness: every hypothesis of `incompressible_pressure_tov` is discharged at
the interior radius `r = 1` of the concrete sphere. -/
example :
    let P := fun x => regularSphere.pressure (Real.arcsin (x / regularSphere.Rc))
    let m := (1 : ℝ) ^ 3 / (2 * regularSphere.Rc ^ 2)
    HasDerivAt P
      (-(regularSphere.ρ₀ + P 1) *
          (m + (3 / (2 * regularSphere.ρ₀ * regularSphere.Rc ^ 2)) * 1 ^ 3 * P 1) /
        (1 * (1 - 2 * m))) 1 :=
  incompressible_pressure_tov regularSphere regularSphere_bound one_pos regularSphere_one_lt_Ra

end Coelestis.Astrophysics
