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

private theorem solventFractionMolality_hasDerivAt (M : ℝ) :
    HasDerivAt (solventFractionMolality M) (-M) 0 := by
  change HasDerivAt ((fun m : ℝ => 1 + M * m)⁻¹) (-M) 0
  simpa using (((hasDerivAt_id (0 : ℝ)).const_mul M).const_add 1).inv (by simp)

/-- Initial molality slope of the freezing-point depression. -/
theorem freezing_depression_molality_slope {R H T M : ℝ}
    (_hR : 0 < R) (hH : 0 < H) (hT : 0 < T) (_hM : 0 < M) :
    HasDerivAt (fun m => T - freezingPoint R H T (solventFractionMolality M m))
      (R * T ^ 2 * M / H) 0 := by
  have hx := solventFractionMolality_hasDerivAt M
  have hx0 : solventFractionMolality M 0 = 1 := by simp [solventFractionMolality]
  have hlog := (Real.hasDerivAt_log (show solventFractionMolality M 0 ≠ 0 by
    rw [hx0]; norm_num)).comp 0 hx
  have hden := ((hlog.const_mul R).div_const H).const_sub (1 / T)
  have hrecip := hden.inv (by simp [hx0, hT.ne'])
  convert hrecip.const_sub T using 1
  · funext m
    simp [freezingPoint, one_div]
  · simp [hx0, one_div]
    field_simp

/-- Initial molality slope of the boiling-point elevation. -/
theorem boiling_elevation_molality_slope {R H T M : ℝ}
    (_hR : 0 < R) (hH : 0 < H) (hT : 0 < T) (_hM : 0 < M) :
    HasDerivAt (fun m => boilingPoint R H T (solventFractionMolality M m) - T)
      (R * T ^ 2 * M / H) 0 := by
  have hx := solventFractionMolality_hasDerivAt M
  have hx0 : solventFractionMolality M 0 = 1 := by simp [solventFractionMolality]
  have hlog := (Real.hasDerivAt_log (show solventFractionMolality M 0 ≠ 0 by
    rw [hx0]; norm_num)).comp 0 hx
  have hden := ((hlog.const_mul R).div_const H).const_add (1 / T)
  have hrecip := hden.inv (by simp [hx0, hT.ne'])
  convert hrecip.sub_const T using 1
  · funext m
    simp [boilingPoint, one_div]
  · simp [hx0, one_div]
    field_simp

end Coelestis.Thermodynamics
