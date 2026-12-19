import ChemPaperLib.NuclearAndRadiochemistry.IsotopeAndStability
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

/-!
# Isobaric energy shifts in the paired liquid-drop mass model (NR-08)

Extend the imported charge-dependent formula by the volume and surface terms
and the conventional pairing coefficient. The first two cancel along a fixed
isobar. Relative to these smooth contributions, even-even masses are lowered
and odd-odd masses are raised by the same positive pairing scale.
-/

set_option autoImplicit false

namespace Coelestis.Nuclear

open ChemPaperLib.NuclearAndRadiochemistry.IsotopeAndStability

/-- Pairing sign in the atomic mass: −1 for even-even, +1 for odd-odd, zero for odd mass number. -/
def liquidDropMassPairing (Z N : ℕ) : ℝ :=
  if Even Z then (if Even N then -1 else 0) else (if Even N then 0 else 1)

/-- Atomic liquid-drop mass with volume, surface, and parity-dependent pairing terms. -/
noncomputable def pairedLiquidDropMass (aV aS aC aA aP mH mn : ℝ) (Z N : ℕ) : ℝ :=
  let A := ((Z + N : ℕ) : ℝ)
  bwMass A aC aA mH mn Z - aV * A + aS * A ^ (2 / 3 : ℝ) +
    liquidDropMassPairing Z N * (aP / Real.sqrt A)

/-- Along a fixed isobar, the added splitting is exactly the difference of pairing terms. -/
theorem liquid_drop_isobar_mass_difference (aV aS aC aA aP mH mn : ℝ)
    (Z N Z' N' : ℕ) (hA : Z + N = Z' + N') :
    let A := ((Z + N : ℕ) : ℝ)
    pairedLiquidDropMass aV aS aC aA aP mH mn Z N -
        pairedLiquidDropMass aV aS aC aA aP mH mn Z' N' =
      bwMass A aC aA mH mn Z - bwMass A aC aA mH mn Z' +
      (liquidDropMassPairing Z N - liquidDropMassPairing Z' N') * (aP / Real.sqrt A) := by
  dsimp only [pairedLiquidDropMass]
  rw [← hA]
  ring

/-- For even-even versus odd-odd isobars, pairing shifts the mass difference by −2δ. -/
theorem liquid_drop_even_even_odd_odd_shift (aV aS aC aA aP mH mn : ℝ)
    (Z N Z' N' : ℕ) (hA : Z + N = Z' + N')
    (hZ : Even Z) (hN : Even N) (hZ' : Odd Z') (hN' : Odd N') :
    let A := ((Z + N : ℕ) : ℝ)
    pairedLiquidDropMass aV aS aC aA aP mH mn Z N -
        pairedLiquidDropMass aV aS aC aA aP mH mn Z' N' =
      bwMass A aC aA mH mn Z - bwMass A aC aA mH mn Z' - 2 * (aP / Real.sqrt A) := by
  have h := liquid_drop_isobar_mass_difference aV aS aC aA aP mH mn Z N Z' N' hA
  dsimp only at h ⊢
  rw [h]
  simp [liquidDropMassPairing, hZ, hN, Nat.not_even_iff_odd.mpr hZ', Nat.not_even_iff_odd.mpr hN']
  ring

end Coelestis.Nuclear
