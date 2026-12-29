import CoelestisStatements.Spectroscopy.HarmonicFiniteMomentumResponse
import Physlib.Mathematics.InnerProductSpace.Gaussian
import Physlib.QuantumMechanics.Operators.OneDimension.Momentum
import Physlib.QuantumMechanics.Operators.OneDimension.Position
import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# SP-06 · Exact finite-wave-number f-sum in every oscillator eigenstate

Multiplication by exp(i q x) preserves the native Schwartz core and extends
unitarily to the one-dimensional oscillator Hilbert space. On that common
core, the oscillator Hamiltonian is constructed from the native momentum and
position operators. Conjugation by the kick shifts the momentum by ℏq and
therefore adds (ℏq/m)P and the recoil energy ℏ²q²/(2m) to the Hamiltonian.

Every normalized Hermite eigenstate has zero momentum expectation by parity.
The native complete eigenbasis expands the kicked state and its Hamiltonian
image, giving the full signed energy-weighted spectral series from any
reference level. Downward transitions contribute with negative energy gaps.
No explicit formula for all excited-state line weights is used.

Catalogue id: SP-06. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

noncomputable section

open QuantumMechanics QuantumMechanics.OneDimension Constants MeasureTheory SchwartzMap

namespace Coelestis.Spectroscopy

/-- Positive-phase momentum kick on the native Schwartz core. -/
def harmonicReferenceSchwartzKick (q : ℝ) : 𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ) :=
  SchwartzMap.smulLeftCLM ℂ (fun x : ℝ => Complex.exp (Complex.I * ((q * x : ℝ) : ℂ)))

/-- Native harmonic Hamiltonian on the common position and momentum Schwartz core. -/
def harmonicReferenceCoreHamiltonian (Q : HarmonicOscillator) :
    𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ) :=
  (((1 : ℝ) / (2 * Q.m)) : ℂ) • (momentumOperatorSchwartz ∘L momentumOperatorSchwartz) +
    ((Q.m * Q.ω ^ 2 / 2 : ℝ) : ℂ) • (positionOperatorSchwartz ∘L positionOperatorSchwartz)

/-- The actual native position-space matrix element from reference n to target k. -/
def harmonicReferenceKickFormFactor (Q : HarmonicOscillator) (q : ℝ) (n k : ℕ) : ℂ :=
  ∫ x : ℝ, starRingEnd ℂ (Q.eigenfunction k x) *
    (Complex.exp (Complex.I * ((q * x : ℝ) : ℂ)) * Q.eigenfunction n x)

/-- The actual transition weight, including downward and elastic channels. -/
def harmonicReferenceKickProbability (Q : HarmonicOscillator) (q : ℝ) (n k : ℕ) : ℝ :=
  ‖harmonicReferenceKickFormFactor Q q n k‖ ^ 2

/-- The momentum kick has an actual unitary extension with the correct forward
and inverse Schwartz actions. -/
theorem harmonic_reference_kick_unitary (q : ℝ) :
    (∀ (ψ : 𝓢(ℝ, ℂ)) (x : ℝ), harmonicReferenceSchwartzKick q ψ x =
      Complex.exp (Complex.I * ((q * x : ℝ) : ℂ)) * ψ x) ∧
    ∃ U : OneDimension.HilbertSpace ≃ₗᵢ[ℂ] OneDimension.HilbertSpace,
      (∀ ψ, U (OneDimension.HilbertSpace.schwartzIncl ψ) =
        OneDimension.HilbertSpace.schwartzIncl (harmonicReferenceSchwartzKick q ψ)) ∧
      (∀ ψ, U.symm (OneDimension.HilbertSpace.schwartzIncl ψ) =
        OneDimension.HilbertSpace.schwartzIncl (harmonicReferenceSchwartzKick (-q) ψ)) := by
  sorry

/-- The core Hamiltonian realizes the native differential operator, is symmetric, and
contains the actual native oscillator eigenfunctions with their exact eigenvalues. -/
theorem harmonic_reference_core_realization (Q : HarmonicOscillator) :
    (∀ (ψ : 𝓢(ℝ, ℂ)) (x : ℝ),
      harmonicReferenceCoreHamiltonian Q ψ x = Q.schrodingerOperator ψ x) ∧
    (∀ ψ φ : 𝓢(ℝ, ℂ),
      inner ℂ (OneDimension.HilbertSpace.schwartzIncl (harmonicReferenceCoreHamiltonian Q ψ))
        (OneDimension.HilbertSpace.schwartzIncl φ) =
      inner ℂ (OneDimension.HilbertSpace.schwartzIncl ψ)
        (OneDimension.HilbertSpace.schwartzIncl (harmonicReferenceCoreHamiltonian Q φ))) ∧
    ∀ n : ℕ, ∃ ψ : 𝓢(ℝ, ℂ), (ψ : ℝ → ℂ) = Q.eigenfunction n ∧
      OneDimension.HilbertSpace.schwartzIncl ψ = OneDimension.HilbertSpace.mk (Q.eigenfunction_memHS n) ∧
      harmonicReferenceCoreHamiltonian Q ψ = (Q.eigenValue n : ℂ) • ψ := by
  sorry

/-- The actual conjugated Hamiltonian, including the linear momentum term and quadratic recoil. -/
theorem harmonic_reference_kick_conjugation (Q : HarmonicOscillator) (q : ℝ)
    (ψ : 𝓢(ℝ, ℂ)) :
    harmonicReferenceSchwartzKick (-q)
      (harmonicReferenceCoreHamiltonian Q (harmonicReferenceSchwartzKick q ψ)) =
      harmonicReferenceCoreHamiltonian Q ψ +
        (((ℏ : ℝ) * q / Q.m : ℝ) : ℂ) • momentumOperatorSchwartz ψ +
        (((ℏ : ℝ) ^ 2 * q ^ 2 / (2 * Q.m) : ℝ) : ℂ) • ψ := by
  sorry

/-- The native momentum expectation vanishes on every Hermite eigenfunction in the core. -/
theorem harmonic_reference_momentum_expectation (Q : HarmonicOscillator) (n : ℕ)
    (ψ : 𝓢(ℝ, ℂ)) (hψ : (ψ : ℝ → ℂ) = Q.eigenfunction n) :
    inner ℂ (OneDimension.HilbertSpace.schwartzIncl ψ)
      (OneDimension.HilbertSpace.schwartzIncl (momentumOperatorSchwartz ψ)) = 0 := by
  sorry

/-- All native transition lines have total weight one and their signed first energy moment
equals the physical recoil energy for every reference eigenstate. -/
theorem harmonic_reference_kick_spectral_f_sum (Q : HarmonicOscillator) (q : ℝ) (n : ℕ) :
    HasSum (harmonicReferenceKickProbability Q q n) 1 ∧
    HasSum (fun k => (Q.eigenValue k - Q.eigenValue n) *
      harmonicReferenceKickProbability Q q n k) ((ℏ : ℝ) ^ 2 * q ^ 2 / (2 * Q.m)) := by
  sorry

end Coelestis.Spectroscopy
