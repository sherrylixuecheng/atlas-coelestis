import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# GR-59 · Smarr formula and irreducible mass of a Kerr black hole

Theory: for a Kerr black hole of mass `M` and angular momentum `J = aM` (units
`G = c = ħ = k_B = 1`) the horizon quantities satisfy Smarr's mass formula
`M = 2 T_H S + 2 Ω_H J`, and Christodoulou's irreducible mass `M_irr² = A/(16π)` satisfies
`M² = M_irr² + J²/(4 M_irr²)`.

Setting and assumptions: the horizon quantities are given by their standard closed forms, taken as
definitions in terms of `M` and `a`:
* `r_± = M ± √(M² − a²)` (Boyer–Lindquist horizon radii),
* horizon area `A = 4π(r₊² + a²)` and Bekenstein–Hawking entropy `S = A/4`,
* surface gravity `κ = (r₊ − r₋)/(2(r₊² + a²))`, Hawking temperature `T_H = κ/(2π)`,
* horizon angular velocity `Ω_H = a/(r₊² + a²)`,
* angular momentum `J = aM` and irreducible mass `M_irr² = A/(16π)`.
The physical assumptions are explicit hypotheses: positive mass `0 < M` (`hMass`) and a
non-naked (sub-extremal or extremal) black hole `a² ≤ M²` (`hSubextremal`).
Version: vacuum Kerr (no charge), the algebraic identities among the closed-form horizon
quantities. The surface gravity is also shown to agree with the form `√(M² − a²)/(2Mr₊)` used in
Lightlike's `KerrHorizon` notes.
Proof sketch: `r₊` solves `r² − 2Mr + a² = 0`, so `r₊² + a² = 2Mr₊` and `r₊r₋ = a²`; then
`2T_H S = √(M² − a²)` and `2Ω_H J = a²/r₊ = r₋`, whose sum is `M`; likewise
`M_irr² = Mr₊/2`.
Not covered: that these closed forms are the surface gravity, area and angular velocity of the
Kerr metric's Killing horizon; the first law `dM = T dS + Ω dJ`; the Komar-integral derivation of
the Smarr formula; Kerr–Newman.
References: Smarr (1973), doi:10.1103/PhysRevLett.30.71; Christodoulou (1970),
doi:10.1103/PhysRevLett.25.1596.
-/

set_option autoImplicit false

namespace Coelestis.GeneralRelativity

/-- Outer Kerr horizon radius `r₊ = M + √(M² − a²)`. -/
noncomputable def kerrRPlus (M a : ℝ) : ℝ := M + Real.sqrt (M ^ 2 - a ^ 2)

/-- Inner Kerr horizon radius `r₋ = M − √(M² − a²)`. -/
noncomputable def kerrRMinus (M a : ℝ) : ℝ := M - Real.sqrt (M ^ 2 - a ^ 2)

/-- Kerr angular momentum `J = aM`. -/
def kerrAngularMomentum (M a : ℝ) : ℝ := a * M

/-- Horizon area `A = 4π(r₊² + a²)`. -/
noncomputable def kerrArea (M a : ℝ) : ℝ := 4 * Real.pi * (kerrRPlus M a ^ 2 + a ^ 2)

/-- Bekenstein–Hawking entropy `S = A/4`. -/
noncomputable def kerrEntropy (M a : ℝ) : ℝ := kerrArea M a / 4

/-- Surface gravity `κ = (r₊ − r₋)/(2(r₊² + a²))`. -/
noncomputable def kerrSurfaceGravity (M a : ℝ) : ℝ :=
  (kerrRPlus M a - kerrRMinus M a) / (2 * (kerrRPlus M a ^ 2 + a ^ 2))

/-- Hawking temperature `T_H = κ/(2π)`. -/
noncomputable def kerrTemperature (M a : ℝ) : ℝ := kerrSurfaceGravity M a / (2 * Real.pi)

/-- Horizon angular velocity `Ω_H = a/(r₊² + a²)`. -/
noncomputable def kerrAngularVelocity (M a : ℝ) : ℝ := a / (kerrRPlus M a ^ 2 + a ^ 2)

/-- Squared irreducible mass `M_irr² = A/(16π)`. -/
noncomputable def kerrIrreducibleMassSq (M a : ℝ) : ℝ := kerrArea M a / (16 * Real.pi)

private lemma sqrt_sq_eq {M a : ℝ} (hSubextremal : a ^ 2 ≤ M ^ 2) :
    Real.sqrt (M ^ 2 - a ^ 2) ^ 2 = M ^ 2 - a ^ 2 :=
  Real.sq_sqrt (by linarith)

private lemma rPlus_pos {M a : ℝ} (hMass : 0 < M) : 0 < kerrRPlus M a := by
  rw [kerrRPlus]; positivity

/-- The outer horizon satisfies `r₊² + a² = 2Mr₊`. -/
theorem kerr_rPlus_sq_add (M a : ℝ) (hSubextremal : a ^ 2 ≤ M ^ 2) :
    kerrRPlus M a ^ 2 + a ^ 2 = 2 * M * kerrRPlus M a := by
  have h := sqrt_sq_eq hSubextremal
  rw [kerrRPlus]; nlinarith [h]

/-- The surface gravity equals `√(M² − a²)/(2Mr₊)`. -/
theorem kerr_surfaceGravity_eq {M a : ℝ} (hMass : 0 < M) (hSubextremal : a ^ 2 ≤ M ^ 2) :
    kerrSurfaceGravity M a = Real.sqrt (M ^ 2 - a ^ 2) / (2 * M * kerrRPlus M a) := by
  have hr := rPlus_pos (a := a) hMass
  rw [kerrSurfaceGravity, kerr_rPlus_sq_add M a hSubextremal, kerrRPlus, kerrRMinus]
  rw [← kerrRPlus]
  field_simp
  rw [kerrRPlus]; ring

/-- Smarr's mass formula for Kerr: `M = 2 T_H S + 2 Ω_H J`. -/
theorem kerr_smarr {M a : ℝ} (hMass : 0 < M) (hSubextremal : a ^ 2 ≤ M ^ 2) :
    M = 2 * kerrTemperature M a * kerrEntropy M a
      + 2 * kerrAngularVelocity M a * kerrAngularMomentum M a := by
  have hr := rPlus_pos (a := a) hMass
  have hSum := kerr_rPlus_sq_add M a hSubextremal
  have hsq := sqrt_sq_eq hSubextremal
  have hD : kerrRPlus M a ^ 2 + a ^ 2 ≠ 0 := by positivity
  rw [kerrTemperature, kerrEntropy, kerrArea, kerrSurfaceGravity, kerrAngularVelocity,
    kerrAngularMomentum]
  field_simp
  rw [hSum]
  rw [kerrRMinus]
  rw [kerrRPlus] at hr ⊢
  nlinarith [hsq]

/-- Christodoulou's mass formula: `M² = M_irr² + J²/(4 M_irr²)`. -/
theorem kerr_irreducible_mass {M a : ℝ} (hMass : 0 < M) (hSubextremal : a ^ 2 ≤ M ^ 2) :
    M ^ 2 = kerrIrreducibleMassSq M a
      + kerrAngularMomentum M a ^ 2 / (4 * kerrIrreducibleMassSq M a) := by
  have hr := rPlus_pos (a := a) hMass
  have hSum := kerr_rPlus_sq_add M a hSubextremal
  have hIrr : kerrIrreducibleMassSq M a = M * kerrRPlus M a / 2 := by
    rw [kerrIrreducibleMassSq, kerrArea, hSum]; field_simp; ring
  rw [hIrr, kerrAngularMomentum]
  field_simp
  nlinarith [hSum]

end Coelestis.GeneralRelativity
