import Coelestis.NuclearPhysics.BetheBloch

open Coelestis.NuclearPhysics

-- Synthetic one-oscillator input with a normalized strength and positive energy.
example :
    betheMeanExcitation (fun _ : Unit => 1) (fun _ => 1) = 1 := by
  simp [betheMeanExcitation]

-- The spectrum at the maximum transfer retains the spin-zero suppression factor.
example : betheHardTransfer 2 (1 / 2) 4 4 = 3 / 64 := by
  norm_num [betheHardTransfer]

-- Concrete positive scales and nonempty hard-transfer interval.
example :
    2 * (Real.log 16 - 3 / 8) +
      (∫ T in (2 : ℝ)..4, T * betheHardTransfer 4 (1 / 2) 4 T) =
    2 * Real.log 32 - 1 := by
  have h := bethe_bloch_mass_stopping (fun _ : Unit => 1) (fun _ => 1)
    1 1 1 1 (1 / 2) 8 4 2 (2 * (Real.log 16 - 3 / 8))
    (by simp) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by
      simp [betheMassPrefactor]
      norm_num)
  norm_num [betheMassPrefactor, betheMeanExcitation] at h
  linarith
