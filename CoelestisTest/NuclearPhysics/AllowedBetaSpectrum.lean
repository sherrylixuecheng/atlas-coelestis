import Coelestis.NuclearPhysics.AllowedBetaSpectrum

open Coelestis.NuclearPhysics

-- Interior of the massive spectrum: m = 3, E = 5, p = 4, E₀ = 7.
example :
    allowedBetaMomentumDensity 1 7 3 4 *
        deriv (fun E : ℝ => Real.sqrt (E ^ 2 - 3 ^ 2)) 5 = 80 := by
  have hp : Real.sqrt ((5 : ℝ) ^ 2 - 3 ^ 2) = 4 := by
    norm_num
  have h := allowed_beta_energy_density 1 7 3 5 (by norm_num : (0 : ℝ) ≤ 3)
    (by exact ⟨by norm_num, by norm_num⟩)
  dsimp only at h
  rw [hp] at h
  norm_num at h ⊢
  exact h

-- Known value of the momentum density before the Jacobian, for the same point.
example : allowedBetaMomentumDensity 1 7 3 4 = 64 := by
  norm_num [allowedBetaMomentumDensity]

example : (∫ E in 0..2, allowedBetaMomentumDensity 1 2 0 E) = 16 / 15 := by
  rw [allowed_beta_sargent_rule 1 2 (by norm_num)]
  norm_num

/-!
## Tests: the phase-space derivation of the allowed spectrum

Known answers: the unit ball has volume `4π/3`, and the shell density at radius `2` is `16π`.
Non-vacuity: `m = 3`, `p = 4` gives `E = 5 < E₀ = 7`, so the hypotheses hold, and the derived
product of shell densities reproduces the value `64` of the test above.
-/

namespace Coelestis.NuclearPhysics.Test

open Coelestis.NuclearPhysics
open scoped Real

example : betaMomentumBallVolume 1 = 4 * π / 3 := by
  rw [betaMomentumBallVolume_eq (by norm_num)]; ring

example : betaShellDensity 2 = 16 * π := by
  rw [betaShellDensity_eq (by norm_num)]; ring

example : 1 / (16 * π ^ 2) * betaShellDensity 4 *
    betaShellDensity (7 - Real.sqrt (4 ^ 2 + 3 ^ 2)) = 64 := by
  have hSqrt : Real.sqrt ((4 : ℝ) ^ 2 + 3 ^ 2) = 5 := by
    rw [show (4 : ℝ) ^ 2 + 3 ^ 2 = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [← allowed_beta_density_from_phase_space 1 7 3 4 (by norm_num) (by rw [hSqrt]; norm_num)]
  rw [allowedBetaMomentumDensity, hSqrt]; norm_num

end Coelestis.NuclearPhysics.Test
