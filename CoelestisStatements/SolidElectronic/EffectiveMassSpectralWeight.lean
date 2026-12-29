import CoelestisStatements.SolidElectronic.EffectiveMassEnvelope
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# BS-68 · Spectral weight of a finite projected effective-mass quasimode

For a symmetric Hamiltonian, each eigenvector coefficient of the residual
is the coefficient of the trial state times the energy difference. Bessel's
inequality therefore bounds the total squared weight on any finite
orthonormal eigenfamily separated from the trial energy by a positive width.

For the finite one-dimensional momentum model, use the actual quadratic
dispersion and convolution matrix with the conjugate symmetry of a real
potential. Its residual is bounded coordinatewise by the projected-band
equation, the dispersion remainder and the overlap error from BS-21.1.
The argument concerns finite eigenvector weights and does not require
a continuum spectral resolution. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false
open scoped BigOperators InnerProductSpace Matrix

namespace Coelestis.SolidElectronic

/-- Quadratic effective-mass dispersion plus finite Fourier convolution, with unit overlap. -/
noncomputable def effectiveMassGridHamiltonian {K : Type*} [Fintype K] [DecidableEq K]
    (p : K → ℝ) (ε₀ invMass : ℝ) (V : ℝ → ℂ) :
    EuclideanSpace ℂ K →ₗ[ℂ] EuclideanSpace ℂ K :=
  (Matrix.diagonal (fun k => (envelopeDispersion ε₀ invMass (p k) : ℂ)) +
    Matrix.of (fun k q => V (p k - p q))).toEuclideanLin

/-- Outside the energy window, total eigenvector weight is bounded by the squared residual
divided by the squared window width. -/
theorem quasimode_outside_spectral_weight {H ι : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (B : H →ₗ[ℂ] H) (hB : B.IsSymmetric) (f : H) (energy width : ℝ) (hWidth : 0 < width)
    (s : Finset ι) (e : ι → H) (eigenenergy : ι → ℝ) (he : Orthonormal ℂ e)
    (hEigen : ∀ i ∈ s, B (e i) = (eigenenergy i : ℂ) • e i)
    (hOutside : ∀ i ∈ s, width ≤ |eigenenergy i - energy|) :
    (∑ i ∈ s, ‖⟪e i, f⟫_ℂ‖ ^ 2) ≤ ‖B f - (energy : ℂ) • f‖ ^ 2 / width ^ 2 := by
  sorry

/-- For the finite projected Bloch equation, the sum of squared effective-mass residual
bounds controls the total weight on envelope eigenvectors outside the energy window. -/
theorem effective_mass_grid_outside_spectral_weight {K ι : Type*} [Fintype K] [DecidableEq K]
    (p : K → ℝ) (ε : ℝ → ℝ) (V : ℝ → ℂ) (S : K → K → ℂ) (f : EuclideanSpace ℂ K)
    (ε₀ invMass energy L width : ℝ) (R : K → ℝ) (hWidth : 0 < width)
    (hPotential : ∀ k, star (V (-k)) = V k)
    (hProjected : ∀ k, envelopeAction p ε V S (fun q => f q) k = (energy : ℂ) * f k)
    (hTaylor : ∀ k, |envelopeDispersion ε₀ invMass (p k) - ε (p k)| ≤ R k)
    (hOverlap : ∀ k q, ‖1 - S k q‖ ≤ L * |p k - p q|)
    (s : Finset ι) (e : ι → EuclideanSpace ℂ K) (eigenenergy : ι → ℝ) (he : Orthonormal ℂ e)
    (hEigen : ∀ i ∈ s, effectiveMassGridHamiltonian p ε₀ invMass V (e i) = (eigenenergy i : ℂ) • e i)
    (hOutside : ∀ i ∈ s, width ≤ |eigenenergy i - energy|) :
    (∑ i ∈ s, ‖⟪e i, f⟫_ℂ‖ ^ 2) ≤
      (∑ k, (R k * ‖f k‖ + ∑ q, ‖V (p k - p q)‖ * (L * |p k - p q|) * ‖f q‖) ^ 2) /
        width ^ 2 := by
  sorry

end Coelestis.SolidElectronic
