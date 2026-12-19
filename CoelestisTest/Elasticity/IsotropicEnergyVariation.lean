import Coelestis.Elasticity.IsotropicEnergyVariation

set_option autoImplicit false

namespace Coelestis.Elasticity

open MeasureTheory

example :
    lameDensity 2 3 4 5 (fun _ _ : Fin 1 => 1) (fun _ _ : Fin 1 => 2) = 52 := by
  norm_num [lameDensity, Fin.sum_univ_one]

example (x : ℝ) : lameDensity 2 3 x x (fun _ _ : Fin 0 => 0) (fun _ _ : Fin 0 => 0) = 2 * x ^ 2 := by
  simp [lameDensity, pow_two]

/-- A unit-volume scalar strain variation includes the work term in its derivative. -/
example : HasDerivAt (fun t : ℝ =>
    (2 * (1 + t * 2) ^ 2 + 6 * (1 + t * 2) ^ 2) / 2 - (3 + t * 4)) 12 0 := by
  have h := isotropic_energy_first_variation (Measure.dirac ()) 2 3
    (fun _ => 1) (fun _ => 2) (fun _ => 3) (fun _ => 4)
    (fun _ _ _ => 1 : Unit → Fin 1 → Fin 1 → ℝ)
    (fun _ _ _ => 2 : Unit → Fin 1 → Fin 1 → ℝ)
    (integrable_const _) (integrable_const _) (integrable_const _)
  convert h using 1
  · funext t
    simp only [integral_dirac, lameDensity, Fin.sum_univ_one, pow_two]
    ring
  · norm_num [lameDensity, Fin.sum_univ_one]

end Coelestis.Elasticity
