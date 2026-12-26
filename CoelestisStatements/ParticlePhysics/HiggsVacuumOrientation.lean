import CoelestisStatements.ParticlePhysics.ElectroweakNeutralMass

import Mathlib.Tactic

/-!
# PP-09 · Electroweak masses at an arbitrary Higgs vacuum

`higgs_kinetic_mass_form` evaluates the Higgs kinetic term at the vacuum `(0, v/√2)`. Here the
doublet is arbitrary, `φ = (a + i b, c + i d)`. With `N = |φ|²` and the real vector
`n = φ† σ φ`, `|n| = N`, four times the kinetic form satisfies
`N · 4‖Mφ‖² = g² (N² |W|² − (W·n)²) + (g W·n + g' N B)²`.
So the form has one null direction (the photon) `W = g' n`, `B = −g N`, two charged directions of
mass squared `g² N/2` and one neutral direction of mass squared `(g² + g'²) N/2`. A minimizer of
`−μ² N + λ N²` on `N ≥ 0` with `μ², λ > 0` has `N = μ²/(2λ)`, which fixes the scale.

Assumptions: tree level, constant real gauge fields, hypercharge `1/2`. Not covered: gauge fixing,
derivative terms, quantum corrections.

Proof sketch: direct expansion in real components; completing the square for the potential.

Catalogue id: PP-09. Draft author: Claude Opus 5.6. Unbuilt.
-/

set_option autoImplicit false

namespace Coelestis.ParticlePhysics

open Matrix Complex

/-- Higgs doublet with real components `(a + i b, c + i d)`. -/
noncomputable def higgsRealDoublet (a b c d : ℝ) : Fin 2 → ℂ :=
  ![(a : ℂ) + (b : ℂ) * I, (c : ℂ) + (d : ℂ) * I]

/-- Gauge part of `|D φ|²` at an arbitrary constant doublet. -/
noncomputable def higgsKineticFormAt (φ : Fin 2 → ℂ) (g gp W1 W2 W3 B : ℝ) : ℝ :=
  ∑ k, Complex.normSq ((((-I) • higgsGaugeAction g gp W1 W2 W3 B) *ᵥ φ) k)

/-- Kinetic form at an arbitrary doublet, in terms of `N` and `n = φ† σ φ`. -/
theorem higgs_kinetic_form_at (a b c d g gp W1 W2 W3 B : ℝ) :
    4 * higgsKineticFormAt (higgsRealDoublet a b c d) g gp W1 W2 W3 B =
      (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) * (g ^ 2 * (W1 ^ 2 + W2 ^ 2 + W3 ^ 2) + gp ^ 2 * B ^ 2) +
        2 * g * gp * B * (W1 * (2 * (a * c + b * d)) + W2 * (2 * (a * d - b * c)) +
          W3 * (a ^ 2 + b ^ 2 - c ^ 2 - d ^ 2)) := by
  sorry

/-- The vacuum bilinear `n` has length `N`. -/
theorem higgs_vacuum_bilinear_norm (a b c d : ℝ) :
    (2 * (a * c + b * d)) ^ 2 + (2 * (a * d - b * c)) ^ 2 +
      (a ^ 2 + b ^ 2 - c ^ 2 - d ^ 2) ^ 2 = (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) ^ 2 := by
  sorry

/-- Decomposition into two charged squares and one neutral square for any vacuum direction. -/
theorem higgs_kinetic_form_diagonal (a b c d g gp W1 W2 W3 B N s : ℝ)
    (hNorm : N = a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2)
    (hAlong : s = W1 * (2 * (a * c + b * d)) + W2 * (2 * (a * d - b * c)) +
      W3 * (a ^ 2 + b ^ 2 - c ^ 2 - d ^ 2)) :
    N * (4 * higgsKineticFormAt (higgsRealDoublet a b c d) g gp W1 W2 W3 B) =
      g ^ 2 * (N ^ 2 * (W1 ^ 2 + W2 ^ 2 + W3 ^ 2) - s ^ 2) + (g * s + gp * N * B) ^ 2 := by
  sorry

/-- The photon direction is massless for every vacuum orientation. -/
theorem higgs_photon_massless (a b c d g gp : ℝ) :
    higgsKineticFormAt (higgsRealDoublet a b c d) g gp (gp * (2 * (a * c + b * d)))
      (gp * (2 * (a * d - b * c))) (gp * (a ^ 2 + b ^ 2 - c ^ 2 - d ^ 2))
      (-(g * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2))) = 0 := by
  sorry

/-- A minimizer of the radial potential in `N = |φ|²` has `N = μ²/(2λ)`, so the charged mass
squared `g² N/2` equals `g² μ²/(4λ)` and the neutral one `(g² + g'²) μ²/(4λ)`. -/
theorem higgs_minimum_fixes_masses {musq lam g gp N : ℝ} (hMu : 0 < musq) (hLam : 0 < lam)
    (hMin : ∀ t : ℝ, 0 ≤ t → -musq * N + lam * N ^ 2 ≤ -musq * t + lam * t ^ 2) :
    N = musq / (2 * lam) ∧ g ^ 2 * N / 2 = g ^ 2 * musq / (4 * lam) ∧
      (g ^ 2 + gp ^ 2) * N / 2 = (g ^ 2 + gp ^ 2) * musq / (4 * lam) := by
  sorry

end Coelestis.ParticlePhysics
