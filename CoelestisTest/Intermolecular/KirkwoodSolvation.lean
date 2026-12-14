import Coelestis.Intermolecular.KirkwoodSolvation

/-! # Tests for Kirkwood multipole solvation (IM-08) -/

open Coelestis.Intermolecular

/-- Nonzero quadrupole response for a dielectric of relative permittivity two. -/
example : KirkwoodMatches 2 2 2 1 (-(3 / 8)) (5 / 8) := by
  apply (kirkwood_matching_iff _ _ _ _ (by norm_num) (by norm_num)).2
  norm_num [kirkwoodScreening]

/-- The monopole screening factor recovers the Born factor. -/
example {ε : ℝ} (hε : ε ≠ 0) : kirkwoodScreening 0 ε = 1 - 1 / ε := by
  simp [kirkwoodScreening]
  field_simp

/-- The dipole screening factor recovers the Onsager factor. -/
example (ε : ℝ) : kirkwoodScreening 1 ε = 2 * (ε - 1) / (2 * ε + 1) := by
  norm_num [kirkwoodScreening]

/-- In the normalization `4π ε₀ = 1`, a unit dipole in a cavity of radius two with
`ε = 2` has response amplitude `−1/10` and solvation energy `−1/40`. -/
example : (1 / 2 : ℝ) * (-(1 / 10) / 2) = -(1 / 40) := by
  have hmatch : KirkwoodMatches 1 2 2 (1 / 2 ^ 2) (-(1 / 10)) (3 / 20) := by
    apply (kirkwood_matching_iff _ _ _ _ (by norm_num) (by norm_num)).2
    norm_num [kirkwoodScreening]
  have henergy := kirkwood_energy_eq ({()} : Finset Unit) (fun _ => 1) (fun _ => 1)
    (fun _ => -(1 / 10)) (fun _ => 3 / 20) (by norm_num : (0 : ℝ) < 2)
    (by norm_num : (0 : ℝ) < 2) (fun _ _ => hmatch)
  calc
    (1 / 2 : ℝ) * (-(1 / 10) / 2) =
        -(1 / 2 : ℝ) * (kirkwoodScreening 1 2 * 1 ^ 2 / 2 ^ 3) := by
      simpa only [Finset.sum_singleton, one_mul, pow_one] using henergy
    _ = -(1 / 40) := by norm_num [kirkwoodScreening]
