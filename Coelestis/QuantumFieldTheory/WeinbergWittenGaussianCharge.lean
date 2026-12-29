import Coelestis.QuantumFieldTheory.WeinbergWittenPacketCharge
import Mathlib.Analysis.Fourier.Inversion

/-!
# Forward packet charge from Gaussian spatial cutoffs (QF-22)

In a finite-dimensional Euclidean momentum space a regular packet kernel is
written in transfer and reference momentum coordinates. Integrating out the
reference momentum gives the reduced transfer kernel. Its Fourier transform
is the spatial current expectation with phase exp(−2πi ⟪x, transfer⟫).
A Gaussian spatial window gives an integrable regularization. Fourier
Fubini turns it into a Gaussian approximate identity in transfer, so the
charge tends to the reference integral at zero transfer. If the regularized
charge is the same for all shrinking probability packets, the continuous
forward component takes that value. The regular kernel and the charge
measurement limit are hypotheses. Construction from physical Poincaré
representations, distributional momentum eigenstates, and the specific
spacelike transfer family of the original theorem are separate.

Catalogue parent: QF-22. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Filter MeasureTheory Complex
open scoped FourierTransform Topology

namespace Coelestis.QuantumFieldTheory

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V]

/-- Spatially Gaussian-cutoff charge of an ordinary packet kernel.
The first kernel argument is momentum transfer. -/
noncomputable def weinbergWittenGaussianCharge (K : V → V → ℂ) (R : ℝ) : ℂ :=
  ∫ x : V, cexp (-(R : ℂ)⁻¹ * ‖x‖ ^ 2) * (𝓕 (fun w : V ↦ ∫ p : V, K w p)) x

private theorem gaussian_charge_fourier_pairing (F G : V → ℂ)
    (hF : Integrable F) (hG : Integrable G) :
    (∫ x : V, G x * (𝓕 F) x) = ∫ w : V, (𝓕 G) w • F w := by
  have hFlip := (VectorFourier.integral_fourierIntegral_smul_eq_flip
    (μ := (volume : Measure V)) (ν := (volume : Measure V)) (L := innerₗ V)
    Real.continuous_fourierChar continuous_inner hG hF).symm
  simp only [Real.fourier_eq, smul_eq_mul]
  simpa only [flip_innerₗ, VectorFourier.fourierIntegral, innerₗ_apply_apply, smul_eq_mul]
    using hFlip

set_option backward.isDefEq.respectTransparency false in
/-- Removing the Gaussian cutoff recovers the integrated zero-transfer kernel. -/
theorem weinberg_witten_gaussian_charge_tendsto_diagonal (K : V → V → ℂ)
    (hK : Integrable (Function.uncurry K) ((volume : Measure V).prod volume))
    (hContinuous : ContinuousAt (fun w : V ↦ ∫ p : V, K w p) 0) :
    Tendsto (weinbergWittenGaussianCharge K) atTop (𝓝 (∫ p : V, K 0 p)) := by
  let F : V → ℂ := fun w ↦ ∫ p : V, K w p
  have hF : Integrable F := hK.integral_prod_left
  have hApprox := Real.tendsto_integral_gaussian_smul' hF hContinuous
  apply hApprox.congr'
  filter_upwards [Ioi_mem_atTop (0 : ℝ)] with R hR
  let G : V → ℂ := fun x ↦ cexp (-(R : ℂ)⁻¹ * ‖x‖ ^ 2)
  have hRInv : 0 < ((R : ℂ)⁻¹).re := by
    rw [← Complex.ofReal_inv, Complex.ofReal_re]
    exact inv_pos.mpr hR
  have hG : Integrable G := by
    simpa [G] using (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add hRInv 0 (0 : V))
  have hGaussian (w : V) : (𝓕 G) w =
      (Real.pi * R : ℂ) ^ (Module.finrank ℝ V / 2 : ℂ) *
        cexp (-Real.pi ^ 2 * R * ‖(0 : V) - w‖ ^ 2) := by
    unfold G
    rw [fourier_gaussian_innerProductSpace hRInv w]
    simp only [zero_sub, norm_neg, div_inv_eq_mul]
    congr 2
    ring
  have hPair := gaussian_charge_fourier_pairing F G hF hG
  simp only [hGaussian] at hPair
  exact hPair.symm

/-- A common limiting Gaussian charge of shrinking packets identifies the
continuous diagonal value and the limit along every supplied approach to it. -/
theorem weinberg_witten_gaussian_packets_recover_forward (K : ℕ → V → V → ℂ)
    (hK : ∀ n, Integrable (Function.uncurry (K n)) ((volume : Measure V).prod volume))
    (hContinuous : ∀ n, ContinuousAt (fun w : V ↦ ∫ p : V, K n w p) 0)
    (μ : ℕ → Measure V) (hμ : ∀ n, IsProbabilityMeasure (μ n))
    (p₀ : V) (ρ : ℕ → ℝ) (hρ : Tendsto ρ atTop (𝓝 0))
    (hSupport : ∀ n, ∀ᵐ p ∂μ n, dist p p₀ < ρ n)
    (J : V → V → ℂ) (hJ : ContinuousAt (Function.uncurry J) (p₀, p₀))
    (hInt : ∀ n, Integrable (fun p ↦ J p p) (μ n))
    (hDiagonal : ∀ n, (∫ p : V, K n 0 p) = ∫ p, J p p ∂μ n)
    (q : ℂ) (hCharge : ∀ n, Tendsto (weinbergWittenGaussianCharge (K n)) atTop (𝓝 q)) :
    J p₀ p₀ = q ∧ ∀ p' : ℕ → V × V, Tendsto p' atTop (𝓝 (p₀, p₀)) →
      Tendsto (Function.uncurry J ∘ p') atTop (𝓝 q) := by
  have hPacket : ∀ n, (∫ p, J p p ∂μ n) = q := by
    intro n
    rw [← hDiagonal n]
    exact tendsto_nhds_unique
      (weinberg_witten_gaussian_charge_tendsto_diagonal (K n) (hK n) (hContinuous n))
      (hCharge n)
  have hDiagonalContinuous : ContinuousAt (fun p : V ↦ J p p) p₀ :=
    ContinuousAt.comp' (f := fun p : V ↦ (p, p)) hJ
      (continuous_id.prodMk continuous_id).continuousAt
  have hForward :=
    forward_value_of_localized_charge_packets μ hμ p₀ ρ hρ hSupport
      (fun p ↦ J p p) hDiagonalContinuous hInt q hPacket
  refine ⟨hForward, fun p' hp' ↦ ?_⟩
  rw [← hForward]
  exact hJ.tendsto.comp hp'

end Coelestis.QuantumFieldTheory
