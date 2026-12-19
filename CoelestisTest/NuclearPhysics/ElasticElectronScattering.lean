import Coelestis.NuclearPhysics.ElasticElectronScattering
import Mathlib.Tactic.NormNum

open Coelestis.NuclearPhysics

-- Nonzero recoil: E = 2, M = 2 and θ = π/2 give E′ = 1 and d = 2.
example : (1 : ℝ) = 2 / (1 + 2 * 2 * (1 / 2) / 2) :=
  elastic_electron_recoil 2 2 1 (1 / 2) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

-- The point-charge Born cross section is 1/16 at these inputs and α = 1.
example : elasticBornCrossSection 1 2 2 1 2 (elasticChargeNumerator 2 2 1 2) = 1 / 16 := by
  norm_num [elasticBornCrossSection, elasticChargeNumerator]

-- Backward scattering eliminates the spin-zero contribution, but not the
-- magnetic contribution for G_M = 2.
example :
    elasticBornCrossSection 1 3 3 1 6
      (((1 : ℝ)^2 + (1 / 3) * 2^2) / (1 + 1 / 3) * elasticChargeNumerator 3 3 1 6 +
        8 * 6^2 * 2^2) = 2 / 81 := by
  norm_num [elasticBornCrossSection, elasticChargeNumerator]
