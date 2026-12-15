import Coelestis.Intermolecular.OrientationAveraging

/-! # Tests for Keesom and Debye orientation energies (IM-12) -/

open Coelestis.Intermolecular

/-- The six directions have the isotropic first and second moments. -/
example (j k : Fin 3) :
    (∑ i : Fin 6, orientationAxis i j) / 6 = 0 ∧
      (∑ i : Fin 6, orientationAxis i j * orientationAxis i k) / 6 =
        if j = k then 1 / 3 else 0 := by
  fin_cases j <;> fin_cases k <;> norm_num [orientationAxis, Fin.sum_univ_succ]

/-- Two parallel axial dipoles have twice the magnitude of an aligned transverse pair,
with the opposite sign. -/
example : orientationPairEnergy 1 (4, 4) = -2 ∧ orientationPairEnergy 1 (0, 0) = 1 := by
  norm_num [orientationPairEnergy, orientationAxis, dotProduct, Fin.sum_univ_three]

/-- A nonzero amplitude with separation two gives the inverse-sixth-power Keesom coefficient. -/
example :
    keesomThermalMean 2 2 3 4 0 = 0 ∧
      HasDerivAt (keesomThermalMean 2 2 3 4) (-(3 / 8)) 0 := by
  convert keesom_thermalMean_highTemperature 2 2 3 4 (by norm_num) (by norm_num) using 1
  norm_num

/-- A polarizable partner with nonzero polarizability has a nonzero mean induction energy. -/
example : debyeOrientationMean 2 2 4 3 = -(3 / 16) := by
  rw [debye_orientationMean_eq 2 2 4 3 (by norm_num) (by norm_num) (by norm_num)]
  norm_num
