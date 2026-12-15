import Coelestis.Inorganic.LatticeEnergy
import Mathlib.Tactic.NormNum

/-!
# Lattice-energy checks (IC-11)

A quadratic repulsion has an equilibrium at r = 2 with negative energy −1/2.
A separate numerical Kapustinskii example uses opposite signed valences and
a positive correction factor.
-/

set_option autoImplicit false

namespace CoelestisTest.Inorganic

open Coelestis.Inorganic

example : bornLandeRadius 2 2 2 = 2 ∧ bornLandePotential 2 2 2 2 = -1 / 2 ∧
    bornLandePotential 2 2 2 2 < bornLandePotential 2 2 2 1 := by
  have hRadius : bornLandeRadius 2 2 2 = 2 := by
    norm_num [bornLandeRadius, Real.rpow_one]
  have hMin := born_lande_unique_minimum 2 2 2 (by norm_num) (by norm_num) (by norm_num)
  dsimp only at hMin
  rw [hRadius] at hMin
  refine ⟨hRadius, ?_, hMin.2.2 1 (by norm_num) (by norm_num)⟩
  norm_num [bornLandePotential, Real.rpow_two]

example : kapustinskiiDissociation 1 (1 / 2) 2 1 (-2) 1 1 = 3 / 2 ∧
    0 < kapustinskiiDissociation (2 * (1 / 2)) (1 / 2) 2 1 (-2) 1 1 := by
  refine ⟨by norm_num [kapustinskiiDissociation], ?_⟩
  exact (kapustinskii_from_rock_salt_scaling 2 (1 / 2) 1 (1 / 2) 2 1 (-2) 1 1
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)).2

end CoelestisTest.Inorganic
