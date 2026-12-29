import Coelestis.Nuclear.SemiEmpiricalMassFormulaParent

/-! Exact model checks for the paired atomic mass and single-beta stability at an endpoint. -/

set_option autoImplicit false

namespace Coelestis.Nuclear.Test

open ChemPaperLib.NuclearAndRadiochemistry.IsotopeAndStability

/-- At `A = 4`, the chosen terms give masses 4 (even-even) and 8 (odd-odd). -/
example : pairedLiquidDropMass 3 0 0 1 4 5 4 2 2 = 4 ∧
    pairedLiquidDropMass 3 0 0 1 4 5 4 1 3 = 8 := by
  have hRoot : Real.sqrt (4 : ℝ) = 2 := by norm_num
  norm_num [pairedLiquidDropMass, bwMass, liquidDropMassPairing, Nat.even_iff, hRoot]

/-- For these parameters the `Z = 0` endpoint of `A = 1` is lighter than its only neighbor. -/
example : pairedLiquidDropMass 3 7 1 1 2 5 4 0 1 ≤ pairedLiquidDropMass 3 7 1 1 2 5 4 1 0 := by
  have h := (paired_liquid_drop_beta_stability_iff 3 7 1 1 2 5 4 one_pos one_pos 0 1
    (by decide)).mpr ?_
  · exact h.1 (by decide)
  · norm_num [betaStableZ, liquidDropMassPairing, Nat.even_iff, Real.one_rpow]

end Coelestis.Nuclear.Test
