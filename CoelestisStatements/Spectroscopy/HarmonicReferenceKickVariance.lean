import CoelestisStatements.Spectroscopy.HarmonicReferenceFiniteMomentumSum
import CoelestisStatements.QuantumDynamics.WignerWeyl

/-!
# SP-06 · Statewise variance of the oscillator's finite-wave-number response

The symmetric native Schwartz oscillator core and the canonical commutator
give the virial identity in each native Hermite state. Conjugation by the
positive phase exp(i q x) then identifies the centered energy-transfer
operator with (ℏq/m) times native momentum. Parseval gives the actual
fixed-reference transition variance ℏ²q² Eₙ/m. The normalized signed first
moment gives the uncentered second moment.

The reference is a single prepared eigenstate. All transition lines of the
one-dimensional continuum oscillator contribute, including signed downward
energy changes before squaring. The nonnegative second-moment series are
absolutely summable. This is a wave number q and momentum transfer ℏq.

Catalogue id: SP-06. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

noncomputable section

open QuantumMechanics QuantumMechanics.OneDimension Constants MeasureTheory SchwartzMap

namespace Coelestis.Spectroscopy

/-- In a prepared native oscillator eigenstate, the exact momentum quadratic
expectation equals mass times the full eigenenergy. -/
theorem harmonic_reference_momentum_virial (Q : HarmonicOscillator) (n : ℕ)
    (ψ : 𝓢(ℝ, ℂ)) (hψ : (ψ : ℝ → ℂ) = Q.eigenfunction n) :
    ‖OneDimension.HilbertSpace.schwartzIncl (momentumOperatorSchwartz ψ)‖ ^ 2 =
      Q.m * Q.eigenValue n := by
  sorry

/-- The centered second moment of the actual native spectral line weights, centered at
their known finite-q recoil mean. -/
theorem harmonic_reference_kick_variance (Q : HarmonicOscillator) (q : ℝ) (n : ℕ) :
    HasSum (fun k => (Q.eigenValue k - Q.eigenValue n - ((ℏ : ℝ) ^ 2 * q ^ 2 / (2 * Q.m))) ^ 2 *
      harmonicReferenceKickProbability Q q n k) ((ℏ : ℝ) ^ 2 * q ^ 2 * Q.eigenValue n / Q.m) := by
  sorry

/-- The actual signed energy transfer has an absolutely summable uncentered second moment. -/
theorem harmonic_reference_kick_second_moment (Q : HarmonicOscillator) (q : ℝ) (n : ℕ) :
    HasSum (fun k => (Q.eigenValue k - Q.eigenValue n) ^ 2 *
      harmonicReferenceKickProbability Q q n k)
        (((ℏ : ℝ) ^ 2 * q ^ 2 / (2 * Q.m)) ^ 2 + (ℏ : ℝ) ^ 2 * q ^ 2 * Q.eigenValue n / Q.m) ∧
      Summable (fun k => |(Q.eigenValue k - Q.eigenValue n) ^ 2 *
        harmonicReferenceKickProbability Q q n k|) := by
  sorry

end Coelestis.Spectroscopy
