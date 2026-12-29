import Coelestis.ParticlePhysics.ElectroweakNeutralMass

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

Catalogue id: PP-09. Proof author: GPT-6.2 Sol medium.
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
  simp [higgsKineticFormAt, higgsRealDoublet, higgsGaugeAction, pp30PauliOne, pp30PauliTwo,
    pp30PauliThree, Fin.sum_univ_two, Matrix.mulVec, dotProduct, Matrix.one_apply,
    Complex.normSq_apply, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
    Complex.neg_re, Complex.neg_im]
  ring

/-- The vacuum bilinear `n` has length `N`. -/
theorem higgs_vacuum_bilinear_norm (a b c d : ℝ) :
    (2 * (a * c + b * d)) ^ 2 + (2 * (a * d - b * c)) ^ 2 +
      (a ^ 2 + b ^ 2 - c ^ 2 - d ^ 2) ^ 2 = (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) ^ 2 := by
  ring

/-- Decomposition into two charged squares and one neutral square for any vacuum direction. -/
theorem higgs_kinetic_form_diagonal (a b c d g gp W1 W2 W3 B N s : ℝ)
    (hNorm : N = a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2)
    (hAlong : s = W1 * (2 * (a * c + b * d)) + W2 * (2 * (a * d - b * c)) +
      W3 * (a ^ 2 + b ^ 2 - c ^ 2 - d ^ 2)) :
    N * (4 * higgsKineticFormAt (higgsRealDoublet a b c d) g gp W1 W2 W3 B) =
      g ^ 2 * (N ^ 2 * (W1 ^ 2 + W2 ^ 2 + W3 ^ 2) - s ^ 2) + (g * s + gp * N * B) ^ 2 := by
  rw [higgs_kinetic_form_at, hNorm, hAlong]
  ring

/-- The photon direction is massless for every vacuum orientation. -/
theorem higgs_photon_massless (a b c d g gp : ℝ) :
    higgsKineticFormAt (higgsRealDoublet a b c d) g gp (gp * (2 * (a * c + b * d)))
      (gp * (2 * (a * d - b * c))) (gp * (a ^ 2 + b ^ 2 - c ^ 2 - d ^ 2))
      (-(g * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2))) = 0 := by
  let u := 2 * (a * c + b * d)
  let v := 2 * (a * d - b * c)
  let w := a ^ 2 + b ^ 2 - c ^ 2 - d ^ 2
  let N := a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2
  have hNorm : u ^ 2 + v ^ 2 + w ^ 2 = N ^ 2 := higgs_vacuum_bilinear_norm a b c d
  have hMass := higgs_kinetic_form_at a b c d g gp (gp * u) (gp * v) (gp * w) (-(g * N))
  change 4 * higgsKineticFormAt (higgsRealDoublet a b c d) g gp (gp * u) (gp * v) (gp * w) (-(g * N))
    = N * (g ^ 2 * ((gp * u) ^ 2 + (gp * v) ^ 2 + (gp * w) ^ 2) + gp ^ 2 * (-(g * N)) ^ 2) +
      2 * g * gp * (-(g * N)) * (gp * u * u + gp * v * v + gp * w * w) at hMass
  change higgsKineticFormAt (higgsRealDoublet a b c d) g gp (gp * u) (gp * v) (gp * w) (-(g * N)) = 0
  linear_combination (hMass - (N * g ^ 2 * gp ^ 2) * hNorm) / 4

/-- A minimizer of the radial potential in `N = |φ|²` has `N = μ²/(2λ)`, so the charged mass
squared `g² N/2` equals `g² μ²/(4λ)` and the neutral one `(g² + g'²) μ²/(4λ)`. -/
theorem higgs_minimum_fixes_masses {musq lam g gp N : ℝ} (hMu : 0 < musq) (hLam : 0 < lam)
    (hMin : ∀ t : ℝ, 0 ≤ t → -musq * N + lam * N ^ 2 ≤ -musq * t + lam * t ^ 2) :
    N = musq / (2 * lam) ∧ g ^ 2 * N / 2 = g ^ 2 * musq / (4 * lam) ∧
      (g ^ 2 + gp ^ 2) * N / 2 = (g ^ 2 + gp ^ 2) * musq / (4 * lam) := by
  let target := musq / (2 * lam)
  have hTarget : 0 < target := by dsimp [target]; positivity
  have hMin' := hMin target hTarget.le
  have hSquare : -musq * N + lam * N ^ 2 - (-musq * target + lam * target ^ 2) =
      lam * (N - target) ^ 2 := by
    unfold target
    field_simp [hLam.ne']
    ring
  have hNonpos : lam * (N - target) ^ 2 ≤ 0 := hSquare ▸ sub_nonpos.mpr hMin'
  have hZero : (N - target) ^ 2 = 0 :=
    le_antisymm (nonpos_of_mul_nonpos_right hNonpos hLam) (sq_nonneg _)
  have hN : N = target := sub_eq_zero.mp (sq_eq_zero_iff.mp hZero)
  rw [hN]
  unfold target
  exact ⟨rfl, by ring, by ring⟩

end Coelestis.ParticlePhysics
