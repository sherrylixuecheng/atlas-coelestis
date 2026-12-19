import Stoodfast.Chemistry.Colligative

/-!
# TH-28 · Colligative slopes in solute molality

For an ideal binary solution with undissociated solute at molality m and
solvent molar mass M in kg/mol, counting moles gives solvent mole fraction
1/(1 + M m). Compose the exact transition temperatures from the upstream
constant-enthalpy chemical-potential model with that mole fraction and
differentiate at pure solvent. No activity corrections or dissociation model.
-/

namespace Coelestis.Thermodynamics

open Stoodfast.Chemistry

/-- Solvent mole fraction at solute molality m and solvent molar mass M. -/
noncomputable def solventFractionMolality (M m : ℝ) : ℝ := (1 + M * m)⁻¹

/-- Initial molality slope of the freezing-point depression. -/
theorem freezing_depression_molality_slope {R H T M : ℝ}
    (_hR : 0 < R) (hH : 0 < H) (hT : 0 < T) (_hM : 0 < M) :
    HasDerivAt (fun m => T - freezingPoint R H T (solventFractionMolality M m))
      (R * T ^ 2 * M / H) 0 := by
  sorry

/-- Initial molality slope of the boiling-point elevation. -/
theorem boiling_elevation_molality_slope {R H T M : ℝ}
    (_hR : 0 < R) (hH : 0 < H) (hT : 0 < T) (_hM : 0 < M) :
    HasDerivAt (fun m => boilingPoint R H T (solventFractionMolality M m) - T)
      (R * T ^ 2 * M / H) 0 := by
  sorry

end Coelestis.Thermodynamics
