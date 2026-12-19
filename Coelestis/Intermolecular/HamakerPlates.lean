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

private lemma integral_inv_pow_four {D : ℝ} (hD : 0 < D) :
    ∫ t in Ioi (0 : ℝ), ((D + t) ^ 4)⁻¹ = 1 / (3 * D ^ 3) := by
  have hderiv : ∀ x ∈ Ici (0 : ℝ),
      HasDerivAt (fun t => -(1 / 3) * ((D + t) ^ 3)⁻¹) (((D + x) ^ 4)⁻¹) x := by
    intro x hx
    have hpos : 0 < D + x := by simp only [mem_Ici] at hx; linarith
    have h := (((hasDerivAt_id' x).const_add D).fun_pow 3).fun_inv (pow_ne_zero 3 hpos.ne')
    convert h.const_mul (-(1 / 3)) using 1
    field_simp
    ring
  have hlim : Tendsto (fun t => -(1 / 3) * ((D + t) ^ 3)⁻¹) atTop (𝓝 0) := by
    have : Tendsto (fun t => ((D + t) ^ 3)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp
        ((tendsto_pow_atTop (by norm_num)).comp (tendsto_atTop_add_const_left _ D tendsto_id))
    have h := this.const_mul (-(1 / 3))
    rwa [mul_zero] at h
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' hderiv
    (fun x hx => by simp only [mem_Ioi] at hx; positivity) hlim]
  simp only [add_zero]
  field_simp
  ring

private lemma integral_inv_pow_three {D : ℝ} (hD : 0 < D) :
    ∫ t in Ioi (0 : ℝ), ((D + t) ^ 3)⁻¹ = 1 / (2 * D ^ 2) := by
  have hderiv : ∀ x ∈ Ici (0 : ℝ),
      HasDerivAt (fun t => -(1 / 2) * ((D + t) ^ 2)⁻¹) (((D + x) ^ 3)⁻¹) x := by
    intro x hx
    have hpos : 0 < D + x := by simp only [mem_Ici] at hx; linarith
    have h := (((hasDerivAt_id' x).const_add D).fun_pow 2).fun_inv (pow_ne_zero 2 hpos.ne')
    convert h.const_mul (-(1 / 2)) using 1
    field_simp
    ring
  have hlim : Tendsto (fun t => -(1 / 2) * ((D + t) ^ 2)⁻¹) atTop (𝓝 0) := by
    have : Tendsto (fun t => ((D + t) ^ 2)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp
        ((tendsto_pow_atTop (by norm_num)).comp (tendsto_atTop_add_const_left _ D tendsto_id))
    have h := this.const_mul (-(1 / 2))
    rwa [mul_zero] at h
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' hderiv
    (fun x hx => by simp only [mem_Ioi] at hx; positivity) hlim]
  simp only [add_zero]
  field_simp
  ring

/-- **Molecule–half-space energy.** For `D > 0`, `E = −(π/6) C₆ ρ / D³`. -/
theorem moleculeHalfSpaceEnergy_eq (C6 ρ : ℝ) {D : ℝ} (hD : 0 < D) :
    moleculeHalfSpaceEnergy C6 ρ D = -(π / 6) * C6 * ρ / D ^ 3 := by
  unfold moleculeHalfSpaceEnergy
  rw [setIntegral_congr_fun measurableSet_Ioi (g := fun t => (-(π / 2) * C6 * ρ) * ((D + t) ^ 4)⁻¹)
    (fun t ht => by
      simp only [mem_Ioi] at ht
      rw [QM.Dispersion.sheetEnergyPerArea_eq C6 1 ρ (by linarith)]
      ring)]
  rw [integral_const_mul, integral_inv_pow_four hD]
  field_simp
  ring

/-- **Hamaker plate–plate energy.** For `D > 0`, the energy per unit area of two half-spaces is
`−A/(12π D²)` with `A = π² C₆ ρ₁ ρ₂`. -/
theorem halfSpaceEnergyPerArea_eq (C6 ρ₁ ρ₂ : ℝ) {D : ℝ} (hD : 0 < D) :
    halfSpaceEnergyPerArea C6 ρ₁ ρ₂ D = -hamakerConstant C6 ρ₁ ρ₂ / (12 * π * D ^ 2) := by
  unfold halfSpaceEnergyPerArea
  rw [setIntegral_congr_fun measurableSet_Ioi
    (g := fun s => (-(π / 6) * C6 * ρ₁ * ρ₂) * ((D + s) ^ 3)⁻¹)
    (fun s hs => by
      simp only [mem_Ioi] at hs
      rw [moleculeHalfSpaceEnergy_eq C6 ρ₂ (by linarith)]
      ring)]
  rw [integral_const_mul, integral_inv_pow_three hD]
  unfold hamakerConstant
  have hpi : π ≠ 0 := Real.pi_ne_zero
  field_simp
  ring

end Coelestis.Intermolecular
