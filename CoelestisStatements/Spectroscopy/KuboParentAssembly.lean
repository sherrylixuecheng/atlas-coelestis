import CoelestisStatements.Spectroscopy.KuboRelaxationLineShape
import CoelestisStatements.Spectroscopy.KuboFiniteWindowIntegrability
import CoelestisStatements.Spectroscopy.KuboGaussianEnvelopeL1
import CoelestisStatements.Spectroscopy.KuboDipoleCorrelation
import CoelestisStatements.Spectroscopy.OpticalTransitionRate
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic

/-!
# SP-13 · Parent-level Kubo line-shape assembly

This theorem turns explicit finite-window measurability and essential bounds
into the joint integrability hypotheses required by the Kubo/Wiener--Khintchine
limit.  The stationary covariance identity and the kernel integrability remain
explicit physical inputs.  Human route: Kubo linear response and the
Wiener--Khintchine theorem; see
https://faculty.washington.edu/gdrobny/Lecture553_24_11.pdf.
-/

set_option autoImplicit false
open MeasureTheory Set Filter
open ProbabilityTheory
open Complex
open scoped ComplexConjugate Topology FourierTransform
namespace Coelestis.Spectroscopy

theorem kubo_parent_line_shape_of_window_bounds
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → ℝ → ℝ) (ω₀ ν Δ τ : ℝ)
    (hC : Integrable (kuboCovarianceKernel ω₀ Δ τ))
    (hMeas : ∀ n : ℕ, AEStronglyMeasurable
      (fun p : Ω × (ℝ × ℝ) =>
        demodulatedDipole (kuboPhaseDipole X ω₀) ν p.1 p.2.1 *
          conj (demodulatedDipole (kuboPhaseDipole X ω₀) ν p.1 p.2.2))
      (P.prod ((volume.restrict (Icc 0 ((n : ℝ) + 1))).prod
        (volume.restrict (Icc 0 ((n : ℝ) + 1))))))
    (hBound : ∀ n : ℕ, ∃ B : ℝ, ∀ᵐ p ∂(P.prod
      ((volume.restrict (Icc 0 ((n : ℝ) + 1))).prod
        (volume.restrict (Icc 0 ((n : ℝ) + 1))))),
      ‖demodulatedDipole (kuboPhaseDipole X ω₀) ν p.1 p.2.1 *
        conj (demodulatedDipole (kuboPhaseDipole X ω₀) ν p.1 p.2.2)‖ ≤ B)
    (hStationary : ∀ t s, (∫ ω, kuboPhaseDipole X ω₀ ω t *
      conj (kuboPhaseDipole X ω₀ ω s) ∂P) = kuboCovarianceKernel ω₀ Δ τ (t - s)) :
    Tendsto (fun n : ℕ => (((n : ℝ) + 1)⁻¹ : ℝ) •
      (∫ ω, (↑(‖∫ t in Icc 0 ((n : ℝ) + 1),
        demodulatedDipole (kuboPhaseDipole X ω₀) ν ω t‖ ^ 2) : ℂ) ∂P))
      atTop (𝓝 (𝓕 (kuboCovarianceKernel ω₀ Δ τ) ν)) := by
  apply kubo_relaxation_line_shape P X ω₀ ν Δ τ hC ?_ hStationary
  intro n
  obtain ⟨B, hB⟩ := hBound n
  exact demodulated_dipole_kernel_integrable_of_bound
    (P.prod ((volume.restrict (Icc 0 ((n : ℝ) + 1))).prod
      (volume.restrict (Icc 0 ((n : ℝ) + 1)))))
    (kuboPhaseDipole X ω₀) ν B (hMeas n) hB

/-! The explicit Gaussian Kubo covariance supplies the L¹ hypothesis whenever
the fluctuation scale is nonzero and the correlation time is positive. -/
set_option maxHeartbeats 800000 in
theorem kubo_gaussian_covariance_integrable
    (ω₀ Δ τ : ℝ) (hΔ : Δ ≠ 0) (hτ : 0 < τ) :
    Integrable (kuboCovarianceKernel ω₀ Δ τ) := by
  change Integrable (fun u : ℝ =>
    Complex.exp (Complex.I * (↑(ω₀ * u) : ℂ)) *
      (Real.exp (-(Δ ^ 2 * τ ^ 2 *
        (Real.exp (-|u| / τ) + |u| / τ - 1))) : ℂ))
  exact kubo_gaussian_envelope_integrable Δ τ ω₀ hΔ hτ

/-- The explicit Gaussian covariance closes the L¹ premise of the finite-window
Kubo/Wiener--Khintchine line-shape limit. -/
theorem kubo_parent_gaussian_line_shape
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → ℝ → ℝ) (ω₀ ν Δ τ : ℝ)
    (hΔ : Δ ≠ 0) (hτ : 0 < τ)
    (hMeas : ∀ n : ℕ, AEStronglyMeasurable
      (fun p : Ω × (ℝ × ℝ) =>
        demodulatedDipole (kuboPhaseDipole X ω₀) ν p.1 p.2.1 *
          conj (demodulatedDipole (kuboPhaseDipole X ω₀) ν p.1 p.2.2))
      (P.prod ((volume.restrict (Icc 0 ((n : ℝ) + 1))).prod
        (volume.restrict (Icc 0 ((n : ℝ) + 1))))))
    (hBound : ∀ n : ℕ, ∃ B : ℝ, ∀ᵐ p ∂(P.prod
      ((volume.restrict (Icc 0 ((n : ℝ) + 1))).prod
        (volume.restrict (Icc 0 ((n : ℝ) + 1))))),
      ‖demodulatedDipole (kuboPhaseDipole X ω₀) ν p.1 p.2.1 *
        conj (demodulatedDipole (kuboPhaseDipole X ω₀) ν p.1 p.2.2)‖ ≤ B)
    (hStationary : ∀ t s, (∫ ω, kuboPhaseDipole X ω₀ ω t *
      conj (kuboPhaseDipole X ω₀ ω s) ∂P) = kuboCovarianceKernel ω₀ Δ τ (t - s)) :
    Tendsto (fun n : ℕ => (((n : ℝ) + 1)⁻¹ : ℝ) •
      (∫ ω, (↑(‖∫ t in Icc 0 ((n : ℝ) + 1),
        demodulatedDipole (kuboPhaseDipole X ω₀) ν ω t‖ ^ 2) : ℂ) ∂P))
      atTop (𝓝 (𝓕 (kuboCovarianceKernel ω₀ Δ τ) ν)) := by
  exact kubo_parent_line_shape_of_window_bounds P X ω₀ ν Δ τ
    (kubo_gaussian_covariance_integrable ω₀ Δ τ hΔ hτ) hMeas hBound hStationary

/-! The Gaussian process hypotheses can supply the stationary identity directly. -/
theorem kubo_parent_gaussian_line_shape_from_process
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → ℝ → ℝ) (ω₀ ν Δ τ : ℝ)
    (hΔ : Δ ≠ 0) (hτ : 0 < τ)
    (hPath : ∀ ω a b, IntervalIntegrable (X ω) volume a b)
    (hX : IsGaussianProcess (fun u ω => X ω u) P)
    (hQuad : ∀ s ℓ : ℝ, 0 ≤ ℓ →
      ∃ (nodes : ℕ → Finset ℝ) (weights : ℕ → ℝ → ℝ) (M : Ω → ℝ),
        MemLp M 2 P ∧
        (∀ᵐ ω ∂P, ∀ n, ‖∑ u ∈ nodes n, weights n u * X ω (u + s)‖ ≤ ‖M ω‖) ∧
        (∀ᵐ ω ∂P, Tendsto (fun n => ∑ u ∈ nodes n, weights n u * X ω (u + s))
          atTop (𝓝 (kuboRandomPhase (fun ω u => X ω (u + s)) ℓ ω))))
    (hFirst : ∀ s ℓ : ℝ, 0 ≤ ℓ → Integrable (fun p : Ω × ℝ => X p.1 (p.2 + s))
      (P.prod (volume.restrict (Icc 0 ℓ))))
    (hPair : ∀ s ℓ : ℝ, 0 ≤ ℓ →
      Integrable (fun p : Ω × (ℝ × ℝ) => X p.1 (p.2.1 + s) * X p.1 (p.2.2 + s))
        (P.prod ((volume.restrict (Icc 0 ℓ)).prod (volume.restrict (Icc 0 ℓ)))))
    (hCenter : ∀ u, (∫ ω, X ω u ∂P) = 0)
    (hCov : ∀ u v, (∫ ω, X ω u * X ω v ∂P) = Δ ^ 2 * Real.exp (-|v - u| / τ))
    (hMeas : ∀ n : ℕ, AEStronglyMeasurable
      (fun p : Ω × (ℝ × ℝ) =>
        demodulatedDipole (kuboPhaseDipole X ω₀) ν p.1 p.2.1 *
          conj (demodulatedDipole (kuboPhaseDipole X ω₀) ν p.1 p.2.2))
      (P.prod ((volume.restrict (Icc 0 ((n : ℝ) + 1))).prod
        (volume.restrict (Icc 0 ((n : ℝ) + 1))))))
    (hBound : ∀ n : ℕ, ∃ B : ℝ, ∀ᵐ p ∂(P.prod
      ((volume.restrict (Icc 0 ((n : ℝ) + 1))).prod
        (volume.restrict (Icc 0 ((n : ℝ) + 1))))),
      ‖demodulatedDipole (kuboPhaseDipole X ω₀) ν p.1 p.2.1 *
        conj (demodulatedDipole (kuboPhaseDipole X ω₀) ν p.1 p.2.2)‖ ≤ B) :
    Tendsto (fun n : ℕ => (((n : ℝ) + 1)⁻¹ : ℝ) •
      (∫ ω, (↑(‖∫ t in Icc 0 ((n : ℝ) + 1),
        demodulatedDipole (kuboPhaseDipole X ω₀) ν ω t‖ ^ 2) : ℂ) ∂P))
      atTop (𝓝 (𝓕 (kuboCovarianceKernel ω₀ Δ τ) ν)) := by
  apply kubo_parent_gaussian_line_shape P X ω₀ ν Δ τ hΔ hτ hMeas hBound
  exact fun t s => kubo_phase_dipole_correlation P X ω₀ Δ hτ hPath hX hQuad
    hFirst hPair hCenter hCov t s

theorem kubo_parent_gaussian_spectrum_nonnegative_from_process
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → ℝ → ℝ) (ω₀ ν Δ τ : ℝ)
    (hΔ : Δ ≠ 0) (hτ : 0 < τ)
    (hPath : ∀ ω a b, IntervalIntegrable (X ω) volume a b)
    (hX : IsGaussianProcess (fun u ω => X ω u) P)
    (hQuad : ∀ s ℓ : ℝ, 0 ≤ ℓ → ∃ (nodes : ℕ → Finset ℝ) (weights : ℕ → ℝ → ℝ) (M : Ω → ℝ),
      MemLp M 2 P ∧ (∀ᵐ ω ∂P, ∀ n, ‖∑ u ∈ nodes n, weights n u * X ω (u + s)‖ ≤ ‖M ω‖) ∧
      (∀ᵐ ω ∂P, Tendsto (fun n => ∑ u ∈ nodes n, weights n u * X ω (u + s)) atTop
        (𝓝 (kuboRandomPhase (fun ω u => X ω (u + s)) ℓ ω))))
    (hFirst : ∀ s ℓ : ℝ, 0 ≤ ℓ → Integrable (fun p : Ω × ℝ => X p.1 (p.2 + s))
      (P.prod (volume.restrict (Icc 0 ℓ))))
    (hPair : ∀ s ℓ : ℝ, 0 ≤ ℓ → Integrable (fun p : Ω × (ℝ × ℝ) => X p.1 (p.2.1 + s) * X p.1 (p.2.2 + s))
      (P.prod ((volume.restrict (Icc 0 ℓ)).prod (volume.restrict (Icc 0 ℓ)))))
    (hCenter : ∀ u, (∫ ω, X ω u ∂P) = 0)
    (hCov : ∀ u v, (∫ ω, X ω u * X ω v ∂P) = Δ ^ 2 * Real.exp (-|v - u| / τ))
    (hMeas : ∀ n : ℕ, AEStronglyMeasurable (fun p : Ω × (ℝ × ℝ) =>
      demodulatedDipole (kuboPhaseDipole X ω₀) ν p.1 p.2.1 * conj (demodulatedDipole (kuboPhaseDipole X ω₀) ν p.1 p.2.2))
      (P.prod ((volume.restrict (Icc 0 ((n : ℝ) + 1))).prod (volume.restrict (Icc 0 ((n : ℝ) + 1))))))
    (hBound : ∀ n : ℕ, ∃ B : ℝ, ∀ᵐ p ∂(P.prod ((volume.restrict (Icc 0 ((n : ℝ) + 1))).prod
      (volume.restrict (Icc 0 ((n : ℝ) + 1))))), ‖demodulatedDipole (kuboPhaseDipole X ω₀) ν p.1 p.2.1 *
        conj (demodulatedDipole (kuboPhaseDipole X ω₀) ν p.1 p.2.2)‖ ≤ B) :
    (𝓕 (kuboCovarianceKernel ω₀ Δ τ) ν).im = 0 ∧ 0 ≤ (𝓕 (kuboCovarianceKernel ω₀ Δ τ) ν).re := by
  have hJoint : ∀ n : ℕ, Integrable (fun p : Ω × (ℝ × ℝ) =>
      demodulatedDipole (kuboPhaseDipole X ω₀) ν p.1 p.2.1 * conj (demodulatedDipole (kuboPhaseDipole X ω₀) ν p.1 p.2.2))
      (P.prod ((volume.restrict (Icc 0 ((n : ℝ) + 1))).prod (volume.restrict (Icc 0 ((n : ℝ) + 1))))) := by
    intro n
    obtain ⟨B, hB⟩ := hBound n
    exact demodulated_dipole_kernel_integrable_of_bound _ (kuboPhaseDipole X ω₀) ν B (hMeas n) hB
  exact stationary_dipole_spectrum_nonnegative P (kuboPhaseDipole X ω₀)
    (kuboCovarianceKernel ω₀ Δ τ) ν (kubo_gaussian_covariance_integrable ω₀ Δ τ hΔ hτ)
    hJoint (fun t s => kubo_phase_dipole_correlation P X ω₀ Δ hτ hPath hX hQuad hFirst hPair hCenter hCov t s)

theorem kubo_gaussian_covariance_at_zero (ω₀ Δ τ : ℝ) :
    kuboCovarianceKernel ω₀ Δ τ 0 = (1 : ℂ) := by
  simp [kuboCovarianceKernel, kuboRelaxationEnvelope]

/-! The weak-drive amplitude formulation now closes the remaining link from
the stationary Kubo covariance to an observable absorption rate. -/
theorem kubo_parent_weak_drive_absorption_rate
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → ℝ → ℝ) (ω₀ ν Δ τ : ℝ) (D a : Ω → ℝ → ℂ) (g : ℂ)
    (hΔ : Δ ≠ 0) (hτ : 0 < τ)
    (hD : ∀ ω, Continuous (D ω))
    (hInitial : ∀ ω, a ω 0 = 0)
    (hDrive : ∀ ω t, HasDerivAt (a ω) (g * demodulatedDipole D ν ω t) t)
    (hMeas : ∀ n : ℕ, AEStronglyMeasurable
      (fun p : Ω × (ℝ × ℝ) => demodulatedDipole D ν p.1 p.2.1 *
        conj (demodulatedDipole D ν p.1 p.2.2))
      (P.prod ((volume.restrict (Icc 0 ((n : ℝ) + 1))).prod
        (volume.restrict (Icc 0 ((n : ℝ) + 1))))))
    (hBound : ∀ n : ℕ, ∃ B : ℝ, ∀ᵐ p ∂(P.prod
      ((volume.restrict (Icc 0 ((n : ℝ) + 1))).prod
        (volume.restrict (Icc 0 ((n : ℝ) + 1))))),
      ‖demodulatedDipole D ν p.1 p.2.1 *
        conj (demodulatedDipole D ν p.1 p.2.2)‖ ≤ B)
    (hStationary : ∀ t s, (∫ ω, D ω t * conj (D ω s) ∂P) =
      kuboCovarianceKernel ω₀ Δ τ (t - s)) :
    Tendsto (fun n : ℕ => (((n : ℝ) + 1)⁻¹ : ℝ) •
      (∫ ω, (↑(‖a ω ((n : ℝ) + 1)‖ ^ 2) : ℂ) ∂P))
      atTop (𝓝 ((↑(‖g‖ ^ 2) : ℂ) *
        𝓕 (kuboCovarianceKernel ω₀ Δ τ) ν)) := by
  have hJoint : ∀ n : ℕ, Integrable (fun p : Ω × (ℝ × ℝ) =>
      demodulatedDipole D ν p.1 p.2.1 * conj (demodulatedDipole D ν p.1 p.2.2))
      (P.prod ((volume.restrict (Icc 0 ((n : ℝ) + 1))).prod
        (volume.restrict (Icc 0 ((n : ℝ) + 1))))) := by
    intro n
    obtain ⟨B, hB⟩ := hBound n
    exact demodulated_dipole_kernel_integrable_of_bound _ D ν B (hMeas n) hB
  exact weak_drive_absorption_rate P D a (kuboCovarianceKernel ω₀ Δ τ) ν g hD
    (kubo_gaussian_covariance_integrable ω₀ Δ τ hΔ hτ) hInitial hDrive hJoint hStationary

/-! A single parent-level interface packages the Wiener--Khintchine limit with
the positivity conclusion used for an absorption spectrum.  This is the form
of the Kubo route normally quoted after the stationary Gaussian reduction. -/
theorem kubo_parent_gaussian_process_line_shape_and_spectrum
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → ℝ → ℝ) (ω₀ ν Δ τ : ℝ)
    (hΔ : Δ ≠ 0) (hτ : 0 < τ)
    (hPath : ∀ ω a b, IntervalIntegrable (X ω) volume a b)
    (hX : IsGaussianProcess (fun u ω => X ω u) P)
    (hQuad : ∀ s ℓ : ℝ, 0 ≤ ℓ → ∃ (nodes : ℕ → Finset ℝ) (weights : ℕ → ℝ → ℝ) (M : Ω → ℝ),
      MemLp M 2 P ∧ (∀ᵐ ω ∂P, ∀ n, ‖∑ u ∈ nodes n, weights n u * X ω (u + s)‖ ≤ ‖M ω‖) ∧
      (∀ᵐ ω ∂P, Tendsto (fun n => ∑ u ∈ nodes n, weights n u * X ω (u + s)) atTop
        (𝓝 (kuboRandomPhase (fun ω u => X ω (u + s)) ℓ ω))))
    (hFirst : ∀ s ℓ : ℝ, 0 ≤ ℓ → Integrable (fun p : Ω × ℝ => X p.1 (p.2 + s))
      (P.prod (volume.restrict (Icc 0 ℓ))))
    (hPair : ∀ s ℓ : ℝ, 0 ≤ ℓ → Integrable (fun p : Ω × (ℝ × ℝ) => X p.1 (p.2.1 + s) * X p.1 (p.2.2 + s))
      (P.prod ((volume.restrict (Icc 0 ℓ)).prod (volume.restrict (Icc 0 ℓ)))))
    (hCenter : ∀ u, (∫ ω, X ω u ∂P) = 0)
    (hCov : ∀ u v, (∫ ω, X ω u * X ω v ∂P) = Δ ^ 2 * Real.exp (-|v - u| / τ))
    (hMeas : ∀ n : ℕ, AEStronglyMeasurable (fun p : Ω × (ℝ × ℝ) =>
      demodulatedDipole (kuboPhaseDipole X ω₀) ν p.1 p.2.1 * conj (demodulatedDipole (kuboPhaseDipole X ω₀) ν p.1 p.2.2))
      (P.prod ((volume.restrict (Icc 0 ((n : ℝ) + 1))).prod (volume.restrict (Icc 0 ((n : ℝ) + 1))))))
    (hBound : ∀ n : ℕ, ∃ B : ℝ, ∀ᵐ p ∂(P.prod ((volume.restrict (Icc 0 ((n : ℝ) + 1))).prod
      (volume.restrict (Icc 0 ((n : ℝ) + 1))))), ‖demodulatedDipole (kuboPhaseDipole X ω₀) ν p.1 p.2.1 *
        conj (demodulatedDipole (kuboPhaseDipole X ω₀) ν p.1 p.2.2)‖ ≤ B) :
    Tendsto (fun n : ℕ => (((n : ℝ) + 1)⁻¹ : ℝ) •
      (∫ ω, (↑(‖∫ t in Icc 0 ((n : ℝ) + 1),
        demodulatedDipole (kuboPhaseDipole X ω₀) ν ω t‖ ^ 2) : ℂ) ∂P))
      atTop (𝓝 (𝓕 (kuboCovarianceKernel ω₀ Δ τ) ν)) ∧
      (𝓕 (kuboCovarianceKernel ω₀ Δ τ) ν).im = 0 ∧
      0 ≤ (𝓕 (kuboCovarianceKernel ω₀ Δ τ) ν).re := by
  refine ⟨kubo_parent_gaussian_line_shape_from_process P X ω₀ ν Δ τ hΔ hτ hPath hX hQuad
      hFirst hPair hCenter hCov hMeas hBound, ?_⟩
  exact kubo_parent_gaussian_spectrum_nonnegative_from_process P X ω₀ ν Δ τ hΔ hτ hPath hX hQuad
    hFirst hPair hCenter hCov hMeas hBound

end Coelestis.Spectroscopy
