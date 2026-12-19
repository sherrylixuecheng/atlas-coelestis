import Coelestis.Nuclear.LiquidDropMassPairing

set_option autoImplicit false

namespace Coelestis.Nuclear

open ChemPaperLib.NuclearAndRadiochemistry.IsotopeAndStability

example : liquidDropMassPairing 2 2 = -1 ∧ liquidDropMassPairing 1 3 = 1 := by
  norm_num [liquidDropMassPairing]

example : liquidDropMassPairing 2 3 = 0 := by norm_num [liquidDropMassPairing]

example (aV aS aC aA aP mH mn : ℝ) :
    pairedLiquidDropMass aV aS aC aA aP mH mn 2 2 -
        pairedLiquidDropMass aV aS aC aA aP mH mn 1 3 =
      bwMass 4 aC aA mH mn 2 - bwMass 4 aC aA mH mn 1 - 2 * (aP / Real.sqrt 4) :=
  liquid_drop_even_even_odd_odd_shift aV aS aC aA aP mH mn 2 2 1 3
    (by decide) (by decide) (by decide) (by decide) (by decide)

end Coelestis.Nuclear
