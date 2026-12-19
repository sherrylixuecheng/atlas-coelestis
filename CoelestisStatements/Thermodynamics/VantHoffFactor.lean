import CoelestisStatements.Thermodynamics.ColligativeMolality

/-!
# TH-34 · van 't Hoff factor in the colligative slopes

**Theory.** A solute that dissociates in solution contributes more particles than formula
units. If each formula unit dissociates into `ν ≥ 1` particles with degree of dissociation
`0 ≤ α ≤ 1`, then `n₂` formula units give `(1 − α) n₂ + α ν n₂ = i n₂` solute particles, with
the van 't Hoff factor `i = 1 + α (ν − 1)`. Complete dissociation (`α = 1`) gives `i = ν`;
no dissociation (`α = 0`) or `ν = 1` gives `i = 1`.

**Setting and assumptions.** Ideal dilute solution with `n₁ > 0` mol of solvent; the
solvent mole fraction counts all solute particles, `x = n₁/(n₁ + i n₂)`. For the freezing
and boiling slopes, `w = M` is the solvent molar mass (kg/mol) and `m = n₂/(n₁ M)` the
molality of formula units, so `x = 1/(1 + M i m)`; the exact transition temperatures are
the imported constant-enthalpy formulas of `Stoodfast.Chemistry.Colligative`, as in TH-28.
For osmosis, `w = V_m` is the solvent molar volume and `c = n₂/(n₁ V_m)` the amount of
formula units per volume of solvent; the solvent activity is the ideal mole fraction
`a_w = x = 1/(1 + V_m i c)` in the imported `Π = −(R T/V_m) ln a_w`.

**Results.** `solventFraction_of_dissociation` (mole counting),
`freezing_depression_vantHoff_slope` and `boiling_elevation_vantHoff_slope`
(`dΔT/dm = i K` at `m = 0`, with `K = R T² M/ΔH` the TH-28 slope), `osmotic_vantHoff_slope`
(`dΠ/dc = i R T` at `c = 0`), `vantHoffFactor_limits` and
`solventFraction_vantHoff_undissociated` (`ν = 1` gives the undissociated TH-28 fraction).

**Proof sketch.** `x(i m)` with solvent mass `M` equals `x(m)` with `i M`, so the
freezing and boiling slopes are TH-28 applied to `i M`. The osmotic pressure equals
`(R T/V_m) ln(1 + V_m i c)`, differentiated by the chain rule.

**Not covered.** Non-ideal activities (activity and osmotic coefficients), ion pairing,
the law of mass action that would determine `α`, the identification of `c` with the
concentration per solution volume beyond first order, temperature-dependent enthalpies.

Catalogue: TH-34, extension of TH-20 (after TH-28).
-/

namespace Coelestis.Thermodynamics

open Stoodfast.Chemistry

/-- van 't Hoff factor `i = 1 + α (ν − 1)` for degree of dissociation `α` into `ν` particles. -/
noncomputable def vantHoffFactor (ν α : ℝ) : ℝ := 1 + α * (ν - 1)

/-- The van 't Hoff factor is positive for `ν ≥ 1` and `α ≥ 0`. -/
theorem vantHoffFactor_pos {ν α : ℝ} (hν : 1 ≤ ν) (hα0 : 0 ≤ α) :
    0 < vantHoffFactor ν α := by
  sorry

/-- Complete dissociation gives `i = ν`; no dissociation, or `ν = 1`, gives `i = 1`. -/
theorem vantHoffFactor_limits (ν α : ℝ) :
    vantHoffFactor ν 1 = ν ∧ vantHoffFactor ν 0 = 1 ∧ vantHoffFactor 1 α = 1 := by
  sorry

/-- Counting particles: `n₁/(n₁ + (1 − α) n₂ + α ν n₂) = 1/(1 + w i n₂/(n₁ w))`. -/
theorem solventFraction_of_dissociation {n₁ n₂ w ν α : ℝ} (hn₁ : 0 < n₁) (hw : 0 < w) :
    n₁ / (n₁ + ((1 - α) * n₂ + α * ν * n₂)) =
      solventFractionMolality w (vantHoffFactor ν α * (n₂ / (n₁ * w))) := by
  sorry

/-- Scaling the solute amount by `i` is scaling the solvent molar quantity by `i`. -/
theorem solventFractionMolality_scale (M i m : ℝ) :
    solventFractionMolality (i * M) m = solventFractionMolality M (i * m) := by
  sorry

/-- With `ν = 1` the dissociated fraction is the undissociated TH-28 fraction. -/
theorem solventFraction_vantHoff_undissociated (M α m : ℝ) :
    solventFractionMolality M (vantHoffFactor 1 α * m) = solventFractionMolality M m := by
  sorry

/-- Freezing-point depression with dissociation: initial molality slope `i K_f`. -/
theorem freezing_depression_vantHoff_slope {R H T M ν α : ℝ}
    (hR : 0 < R) (hH : 0 < H) (hT : 0 < T) (hM : 0 < M)
    (hν : 1 ≤ ν) (hα0 : 0 ≤ α) (_hα1 : α ≤ 1) :
    HasDerivAt
      (fun m => T - freezingPoint R H T (solventFractionMolality M (vantHoffFactor ν α * m)))
      (vantHoffFactor ν α * (R * T ^ 2 * M / H)) 0 := by
  sorry

/-- Boiling-point elevation with dissociation: initial molality slope `i K_b`. -/
theorem boiling_elevation_vantHoff_slope {R H T M ν α : ℝ}
    (hR : 0 < R) (hH : 0 < H) (hT : 0 < T) (hM : 0 < M)
    (hν : 1 ≤ ν) (hα0 : 0 ≤ α) (_hα1 : α ≤ 1) :
    HasDerivAt
      (fun m => boilingPoint R H T (solventFractionMolality M (vantHoffFactor ν α * m)) - T)
      (vantHoffFactor ν α * (R * T ^ 2 * M / H)) 0 := by
  sorry

/-- Osmotic pressure with dissociation: initial concentration slope `i R T`. -/
theorem osmotic_vantHoff_slope {R T Vm ν α : ℝ}
    (_hR : 0 < R) (_hT : 0 < T) (hVm : 0 < Vm)
    (_hν : 1 ≤ ν) (_hα0 : 0 ≤ α) (_hα1 : α ≤ 1) :
    HasDerivAt
      (fun c => osmoticPressure R T Vm (solventFractionMolality Vm (vantHoffFactor ν α * c)))
      (vantHoffFactor ν α * R * T) 0 := by
  sorry

end Coelestis.Thermodynamics
