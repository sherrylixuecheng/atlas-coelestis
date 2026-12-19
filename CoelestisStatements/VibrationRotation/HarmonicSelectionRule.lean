import Physlib.QuantumMechanics.HarmonicOscillator.OneDimension.Eigenfunction
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Harmonic vibrational selection rule Δv = ±1 (statements)

One vibrational normal coordinate `x` is modelled by Physlib's one-dimensional quantum harmonic
oscillator `Q` (mass `Q.m > 0`, angular frequency `Q.ω > 0`, Physlib's `ℏ`), with normalized
eigenfunctions `ψ_v = Q.eigenfunction v`, built from the physicists' Hermite polynomials,
and characteristic length `ξ = √(ℏ / (m ω))`.

The coordinate matrix element is `⟨v′|x|v⟩ = ∫ conj (ψ_{v′} x) · x · ψ_v x dx`. The headline
`positionMatrixElement_eq` gives it explicitly:

  `⟨v′|x|v⟩ = ξ (√((v + 1) / 2) δ_{v′, v+1} + √(v / 2) δ_{v′+1, v})`,

with `ξ = √(ℏ / (m ω))` in Physlib's units (Physlib's constant `ℏ`, the oscillator's `m`, `ω`)
and eigenfunctions normalized to one in `L²(ℝ)` with positive leading Hermite coefficient, so all
nonzero elements are positive. This is the Lebesgue-integral form of `x = ξ (a + a†) / √2`.
Hence `⟨v′|x|v⟩ ≠ 0` iff `|v′ − v| = 1` (`positionMatrixElement_ne_zero_iff`). For a dipole component linear in the coordinate,
`μ(x) = μ₀ + μ₁ x` with `μ₁ ≠ 0` (electrical harmonicity), a transition `v → v′ ≠ v` has a
nonzero dipole matrix element exactly when `v′ = v ± 1` (`dipoleMatrixElement_ne_zero_iff`):
the harmonic infrared selection rule.

Version: Schrödinger-representation version on `L²(ℝ)` with Physlib's explicit eigenfunctions;
the proof is expected to use the three-term recurrence `H_{n+1} = 2 X H_n − 2 n H_{n−1}`
(`physHermite_succ'`) and Physlib's orthonormality `eigenfunction_orthonormal`.
The real-valued dipole coefficients `μ₀, μ₁` and the mechanical and electrical harmonic
approximations are explicit inputs.

Not covered: anharmonic potentials (Morse, VR-04) and overtones, nonlinear dipole functions,
several coupled modes, Raman (polarizability) rules, rotational structure (AM-06),
intensities beyond the matrix element, and the abstract ladder-operator version (the
owner chose the eigenfunction version; a ladder-basis lemma may appear only as a proof helper).
-/

set_option autoImplicit false

namespace Coelestis.VibrationRotation

open MeasureTheory

/-- Coordinate matrix element `⟨m|x|n⟩ = ∫ conj (ψ_m x) · x · ψ_n x dx` between oscillator
eigenfunctions. -/
noncomputable def positionMatrixElement
    (Q : QuantumMechanics.OneDimension.HarmonicOscillator) (m n : ℕ) : ℂ :=
  ∫ x : ℝ, starRingEnd ℂ (Q.eigenfunction m x) * ((x : ℂ) * Q.eigenfunction n x)

/-- Matrix element `⟨m|μ₀ + μ₁ x|n⟩` of a dipole component linear in the coordinate. -/
noncomputable def dipoleMatrixElement
    (Q : QuantumMechanics.OneDimension.HarmonicOscillator) (μ₀ μ₁ : ℝ) (m n : ℕ) : ℂ :=
  ∫ x : ℝ, starRingEnd ℂ (Q.eigenfunction m x) *
    (((μ₀ + μ₁ * x : ℝ) : ℂ) * Q.eigenfunction n x)

/-- **Explicit coordinate matrix elements.**
`⟨m|x|n⟩ = ξ (√((n + 1) / 2) δ_{m, n+1} + √(n / 2) δ_{m+1, n})`, `ξ = √(ℏ / (m ω))`. -/
theorem positionMatrixElement_eq (Q : QuantumMechanics.OneDimension.HarmonicOscillator)
    (m n : ℕ) :
    positionMatrixElement Q m n =
      ((Q.ξ * ((if m = n + 1 then √(((n : ℝ) + 1) / 2) else 0) +
        (if m + 1 = n then √((n : ℝ) / 2) else 0)) : ℝ) : ℂ) := by
  sorry

/-- **Selection rule Δv = ±1.** The coordinate couples only adjacent levels. -/
theorem positionMatrixElement_ne_zero_iff
    (Q : QuantumMechanics.OneDimension.HarmonicOscillator) (m n : ℕ) :
    positionMatrixElement Q m n ≠ 0 ↔ m = n + 1 ∨ n = m + 1 := by
  sorry

/-- **Harmonic infrared selection rule.** For a dipole linear in the coordinate with nonzero
slope, a transition between distinct levels is allowed exactly when `Δv = ±1`. -/
theorem dipoleMatrixElement_ne_zero_iff
    (Q : QuantumMechanics.OneDimension.HarmonicOscillator) (μ₀ μ₁ : ℝ) (m n : ℕ)
    (hSlope : μ₁ ≠ 0) (hTransition : m ≠ n) :
    dipoleMatrixElement Q μ₀ μ₁ m n ≠ 0 ↔ m = n + 1 ∨ n = m + 1 := by
  sorry

end Coelestis.VibrationRotation
