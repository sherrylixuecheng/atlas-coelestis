import QM.Dispersion.London

/-!
# Hamaker plate–plate energy `−A/(12πD²)` from pairwise London dispersion (IM-03 extension)

**Theory.** Hamaker (1937) obtained the van der Waals energy of two macroscopic bodies by summing
the pairwise London potential `w(r) = −C₆/r⁶` over all molecule pairs. Starting from the IM-03
sheet result (lean_dft, `sheetEnergyPerArea_eq`: a point and a parallel sheet of areal density
`σ` at distance `z` interact with energy `−(π/2) C₆ σ/z⁴`), we stack sheets:

* a molecule at distance `D` from a half-space of number density `ρ` (sheets `ρ dt` at `D + t`,
  `t > 0`) has energy `−(π/6) C₆ ρ/D³`;
* two half-spaces of densities `ρ₁`, `ρ₂` with a gap `D` (molecule layers `ρ₁ ds` at depth `s`)
  have energy per unit area `−A/(12π D²)` with the Hamaker constant `A = π² C₆ ρ₁ ρ₂`.

**Setting and assumptions.** Pairwise additivity of the nonretarded London potential with an
arbitrary real `C₆`, uniform number densities `ρ`, `ρ₁`, `ρ₂` (any reals), gap `0 < D` (`hD`).
The stacking is written as improper integrals over `(0, ∞)` of the IM-03 sheet energies; the
continuum layer decomposition (Fubini over the half-spaces) is the modelling step, taken as the
definition here.

**Version.** Nonretarded, pairwise-additive Hamaker summation for flat parallel half-spaces.

**Not covered.** Retardation (Casimir–Polder), Lifshitz theory and many-body corrections,
finite-thickness films, curved bodies (Derjaguin, PS-109), and the contact divergence at `D → 0`.

**Proof sketch.** Each layer integral is `∫₀^∞ (D + t)^{−(n+1)} dt = 1/(n Dⁿ)` by the improper
fundamental theorem of calculus: `(π/2)/3 = π/6`, then `(π/6)/2 = π/12 = π²/(12π)`.

Catalogue: extension of IM-03. Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

open Real MeasureTheory Set Filter
open scoped Topology

namespace Coelestis.Intermolecular

/-- Energy of one molecule at distance `D` from a half-space of number density `ρ`: the IM-03
point–sheet energies of the layers at `D + t`, `t > 0`, integrated over `t`. -/
noncomputable def moleculeHalfSpaceEnergy (C6 ρ D : ℝ) : ℝ :=
  ∫ t in Ioi (0 : ℝ), QM.Dispersion.sheetEnergyPerArea C6 1 ρ (D + t)

/-- Energy per unit area of two half-spaces with gap `D`: layers of areal density `ρ₁ ds` at depth
`s` in body 1, each interacting with body 2 at distance `D + s`. -/
noncomputable def halfSpaceEnergyPerArea (C6 ρ₁ ρ₂ D : ℝ) : ℝ :=
  ∫ s in Ioi (0 : ℝ), ρ₁ * moleculeHalfSpaceEnergy C6 ρ₂ (D + s)

/-- Hamaker constant `A = π² C₆ ρ₁ ρ₂`. -/
noncomputable def hamakerConstant (C6 ρ₁ ρ₂ : ℝ) : ℝ := π ^ 2 * C6 * ρ₁ * ρ₂

/-- **Molecule–half-space energy.** For `D > 0`, `E = −(π/6) C₆ ρ / D³`. -/
theorem moleculeHalfSpaceEnergy_eq (C6 ρ : ℝ) {D : ℝ} (hD : 0 < D) :
    moleculeHalfSpaceEnergy C6 ρ D = -(π / 6) * C6 * ρ / D ^ 3 := by
  sorry

/-- **Hamaker plate–plate energy.** For `D > 0`, the energy per unit area of two half-spaces is
`−A/(12π D²)` with `A = π² C₆ ρ₁ ρ₂`. -/
theorem halfSpaceEnergyPerArea_eq (C6 ρ₁ ρ₂ : ℝ) {D : ℝ} (hD : 0 < D) :
    halfSpaceEnergyPerArea C6 ρ₁ ρ₂ D = -hamakerConstant C6 ρ₁ ρ₂ / (12 * π * D ^ 2) := by
  sorry

end Coelestis.Intermolecular
