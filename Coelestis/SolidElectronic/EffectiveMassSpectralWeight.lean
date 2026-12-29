import Coelestis.SolidElectronic.EffectiveMassEnvelope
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
  let r := B f - (energy : ℂ) • f
  have hTerm (i : ι) (hi : i ∈ s) :
      width ^ 2 * ‖⟪e i, f⟫_ℂ‖ ^ 2 ≤ ‖⟪e i, r⟫_ℂ‖ ^ 2 := by
    have hCoeff : ⟪e i, r⟫_ℂ = ((eigenenergy i - energy : ℝ) : ℂ) * ⟪e i, f⟫_ℂ := by
      dsimp only [r]
      rw [inner_sub_right, ← hB (e i) f, hEigen i hi, inner_smul_left, inner_smul_right,
        Complex.conj_ofReal, Complex.ofReal_sub, sub_mul]
    rw [hCoeff, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hWidth.le (hOutside i hi) 2) (sq_nonneg _)
  apply (le_div_iff₀ (sq_pos_of_pos hWidth)).2
  rw [mul_comm, Finset.mul_sum]
  exact (Finset.sum_le_sum hTerm).trans (he.sum_inner_products_le r)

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
  let D : Matrix K K ℂ :=
    Matrix.diagonal (fun k => (envelopeDispersion ε₀ invMass (p k) : ℂ))
  let W : Matrix K K ℂ := Matrix.of (fun k q => V (p k - p q))
  let B := effectiveMassGridHamiltonian p ε₀ invMass V
  have hD : D.IsHermitian := Matrix.isHermitian_diagonal_iff.2 (fun k => by
    simp [IsSelfAdjoint])
  have hW : W.IsHermitian := by
    apply Matrix.ext
    intro k q
    change star (V (p q - p k)) = V (p k - p q)
    simpa only [neg_sub] using hPotential (p k - p q)
  have hB : B.IsSymmetric := by
    change (D + W).toEuclideanLin.IsSymmetric
    rw [LinearMap.isSymmetric_iff_isSelfAdjoint, LinearMap.isSelfAdjoint_iff',
      ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, (hD.add hW).eq]
  have hAction (k : K) :
      B f k = envelopeAction p (envelopeDispersion ε₀ invMass) V (fun _ _ => 1) (fun q => f q) k := by
    change (((D + W) *ᵥ fun q => f q) k) = _
    rw [Matrix.add_mulVec]
    simp only [Pi.add_apply, D, Matrix.mulVec_diagonal]
    simp [W, Matrix.mulVec, dotProduct, envelopeAction]
  have hResidual : ‖B f - (energy : ℂ) • f‖ ^ 2 ≤
      ∑ k, (R k * ‖f k‖ + ∑ q, ‖V (p k - p q)‖ * (L * |p k - p q|) * ‖f q‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    apply Finset.sum_le_sum
    intro k _
    have hPoint := norm_effectiveMassEnvelope_residual_le p ε V S (fun q => f q) ε₀ invMass
      energy L R hProjected hTaylor hOverlap k
    rw [← hAction k] at hPoint
    exact pow_le_pow_left₀ (norm_nonneg _) hPoint 2
  exact (quasimode_outside_spectral_weight B hB f energy width hWidth s e eigenenergy he hEigen
    hOutside).trans (div_le_div_of_nonneg_right hResidual (sq_nonneg _))

end Coelestis.SolidElectronic
