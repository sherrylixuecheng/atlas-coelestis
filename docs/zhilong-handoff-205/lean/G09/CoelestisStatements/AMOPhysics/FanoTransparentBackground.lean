import CoelestisStatements.AMOPhysics.FanoFlatContinuum

import Mathlib.Tactic

/-!
# AM-53 · The elastic Fano profile and a transparent background

`fano_flat_continuum_profile` divides by `|B − 1|²`, where `B = e^{2iδ}` is the background elastic
`S`-matrix. For unit-modulus `B` and reduced detuning `ε` the unnormalized elastic quantity is
`|B (ε − i)/(ε + i) − 1|² = ((2 − 2 Re B) ε² − 4 Im B ε + 2 + 2 Re B)/(1 + ε²)`.
It has a real zero exactly when `B ≠ 1`. At `B = 1` it is the Lorentzian `4/(1 + ε²)`, which is not
a constant multiple of any Fano profile with finite real parameter. The normalized identity is
false at `B = 1` with Lean's convention `x / 0 = 0`, so `B ≠ 1` cannot be dropped.

Assumptions: one channel, elastic background, energies inside the flat band.
Proof sketch: compare real and imaginary parts and use `|B| = 1`.

Catalogue id: AM-53. Draft author: Claude Opus 5.6. Unbuilt.
-/

set_option autoImplicit false

open Complex

namespace Coelestis.AMOPhysics

/-- Unnormalized elastic profile, valid for every unit-modulus background including `B = 1`. -/
theorem fano_elastic_unnormalized_profile (B : ℂ) (ε : ℝ) (hB : Complex.normSq B = 1) :
    Complex.normSq (B * (((ε : ℂ) - I) / ((ε : ℂ) + I)) - 1) =
      ((2 - 2 * B.re) * ε ^ 2 - 4 * B.im * ε + (2 + 2 * B.re)) / (1 + ε ^ 2) := by
  sorry

/-- A transparent background gives a Lorentzian. -/
theorem fano_transparent_background_lorentzian (ε : ℝ) :
    Complex.normSq (1 * (((ε : ℂ) - I) / ((ε : ℂ) + I)) - 1) = 4 / (1 + ε ^ 2) := by
  sorry

/-- The elastic profile has an exact real zero if and only if the background is not transparent. -/
theorem fano_elastic_zero_iff (B : ℂ) (hB : Complex.normSq B = 1) :
    (∃ ε : ℝ, Complex.normSq (B * (((ε : ℂ) - I) / ((ε : ℂ) + I)) - 1) = 0) ↔ B ≠ 1 := by
  sorry

/-- Counterexample to dropping `B ≠ 1` in the normalized identity. -/
theorem fano_normalized_profile_requires_nontrivial_background :
    ¬ ∀ (B : ℂ) (ε : ℝ), Complex.normSq B = 1 →
      Complex.normSq ((B * (((ε : ℂ) - I) / ((ε : ℂ) + I)) - 1) / (B - 1)) =
        ((fanoElasticResidue B).re + ε) ^ 2 / (1 + ε ^ 2) := by
  sorry

end Coelestis.AMOPhysics
