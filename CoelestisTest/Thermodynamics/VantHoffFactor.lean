import Coelestis.Thermodynamics.VantHoffFactor

open Coelestis.Thermodynamics

open Stoodfast.Chemistry

/-! Non-vacuity: NaCl-like complete dissociation (ν = 2, α = 1) satisfies every hypothesis. -/
example : (0 : ℝ) < 3 ∧ (0 : ℝ) < 4 ∧ (0 : ℝ) < 2 ∧ (0 : ℝ) < 5 ∧ (1 : ℝ) ≤ 2 ∧
    (0 : ℝ) ≤ 1 ∧ (1 : ℝ) ≤ 1 := by norm_num

/-! Known answers for the factor: complete NaCl dissociation and half dissociation into 3. -/
example : vantHoffFactor 2 1 = 2 := by norm_num [vantHoffFactor]

example : vantHoffFactor 3 (1 / 2) = 2 := by norm_num [vantHoffFactor]

/-- One mole of solvent with 1/2 mol of fully dissociated NaCl: x = 1/(1 + 1) = 1/2. -/
example : solventFractionMolality 4 (vantHoffFactor 2 1 * ((1 / 2) / (1 * 4))) = 1 / 2 := by
  norm_num [solventFractionMolality, vantHoffFactor]

/-- K_f = 3 · 2² · 5 / 4 = 15, so complete dissociation into two particles gives 30. -/
example : HasDerivAt
    (fun m => 2 - freezingPoint 3 4 2 (solventFractionMolality 5 (vantHoffFactor 2 1 * m)))
    30 0 := by
  convert freezing_depression_vantHoff_slope
    (R := 3) (H := 4) (T := 2) (M := 5) (ν := 2) (α := 1) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) using 1 <;>
    norm_num [vantHoffFactor]

example : HasDerivAt
    (fun m => boilingPoint 3 4 2 (solventFractionMolality 5 (vantHoffFactor 2 1 * m)) - 2)
    30 0 := by
  convert boiling_elevation_vantHoff_slope
    (R := 3) (H := 4) (T := 2) (M := 5) (ν := 2) (α := 1) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) using 1 <;>
    norm_num [vantHoffFactor]

/-- Half dissociation into three particles: i = 2, so dΠ/dc = 2 · 2 · 3 = 12. -/
example : HasDerivAt
    (fun c => osmoticPressure 2 3 5 (solventFractionMolality 5 (vantHoffFactor 3 (1 / 2) * c)))
    12 0 := by
  convert osmotic_vantHoff_slope
    (R := 2) (T := 3) (Vm := 5) (ν := 3) (α := 1 / 2) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) using 1 <;>
    norm_num [vantHoffFactor]

/-- ν = 1 recovers the undissociated TH-28 slope. -/
example : HasDerivAt
    (fun m => 2 - freezingPoint 3 4 2 (solventFractionMolality 5 (vantHoffFactor 1 1 * m)))
    15 0 := by
  convert freezing_depression_vantHoff_slope
    (R := 3) (H := 4) (T := 2) (M := 5) (ν := 1) (α := 1) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) using 1 <;>
    norm_num [vantHoffFactor]
