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
