import Coelestis.Spectroscopy.KuboContinuousPathLineShape
import Coelestis.Spectroscopy.KuboFiniteWindowSpectralBridge
import Coelestis.Spectroscopy.KuboModulationLimits

/-!
# Finite-window spectrum and modulation kernels of the Kubo dipole (SP-13)

For a centered Gaussian frequency process with continuous sample paths,
measurable time slices and exponential covariance with positive correlation
time, the phase dipole's expected periodogram at window length `n + 1` is
the triangularly weighted lag integral of its Kubo covariance. The
continuous-path results supply joint integrability and lag stationarity for
the finite-window bridge.

At zero carrier and nonnegative lag, the covariance at the slow and fast
parameter choices is the exponential of the respective modulation phase
with a minus sign. The existing continuous-path line-shape theorem supplies
the long-window Fourier limit for nonzero modulation amplitude. The
modulation-limit theorems apply to the corresponding positive-time
responses in their respective time units. Rescaling the full laboratory
spectrum and the Hamiltonian derivation of the dipole model are outside this
version.

Catalogue id: SP-13. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set

namespace Coelestis.Spectroscopy

/-- Continuous Gaussian frequency paths give the exact finite-window lag
formula for the phase dipole. -/
theorem kubo_finite_window_spectrum_of_continuous_paths
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → ℝ → ℝ) (ω₀ ν Δ : ℝ) {τ : ℝ} (hτ : 0 < τ)
    (hX : IsGaussianProcess (fun u ω => X ω u) P)
    (hCont : ∀ ω, Continuous (X ω)) (hMeasX : ∀ u, Measurable fun ω => X ω u)
    (hCenter : ∀ u, (∫ ω, X ω u ∂P) = 0)
    (hCov : ∀ u v, (∫ ω, X ω u * X ω v ∂P) = Δ ^ 2 * Real.exp (-|v - u| / τ))
    (n : ℕ) :
    (∫ ω, (↑(‖∫ t in Icc 0 ((n : ℝ) + 1),
      demodulatedDipole (kuboPhaseDipole X ω₀) ν ω t‖ ^ 2) : ℂ) ∂P) =
      ∫ u : ℝ, (↑(max ((n : ℝ) + 1 - |u|) 0) : ℂ) *
        (dipolePeriodogramPhase ν u * kuboCovarianceKernel ω₀ Δ τ u) := by
  exact kubo_finite_window_spectral_bridge P X ω₀ ν Δ τ ((n : ℝ) + 1)
    (kubo_phase_dipole_kernel_integrable_of_continuous P X ω₀ ν hCont hMeasX n)
    (kubo_phase_dipole_correlation_of_continuous P X ω₀ Δ hτ hX hCont hCenter hCov)

/-- At the slow-modulation parameter choice, the zero-carrier covariance has
the slow phase envelope on the forward half-line. -/
theorem kubo_covariance_slow_modulation {a t : ℝ} (ht : 0 ≤ t) :
    kuboCovarianceKernel 0 1 a t = (Real.exp (-kuboSlowPhase a t) : ℂ) := by
  simp [kuboCovarianceKernel, kuboRelaxationEnvelope, kuboSlowPhase, abs_of_nonneg ht]

/-- At the fast-modulation parameter choice, the zero-carrier covariance has
the fast phase envelope on the forward half-line. -/
theorem kubo_covariance_fast_modulation {b t : ℝ} (hb : 0 < b) (ht : 0 ≤ t) :
    kuboCovarianceKernel 0 (1 / Real.sqrt b) b t =
      (Real.exp (-kuboFastPhase b t) : ℂ) := by
  have hPhase : (1 / Real.sqrt b) ^ 2 * b ^ 2 *
      (Real.exp (-t / b) + t / b - 1) = kuboFastPhase b t :=
    (exponentialCovariance_phaseHalfVariance (1 / Real.sqrt b) hb ht).symm.trans
      (kuboFastPhase_eq_integral hb ht)
  simp only [kuboCovarianceKernel, kuboRelaxationEnvelope, abs_of_nonneg ht, hPhase,
    zero_mul, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul]

end Coelestis.Spectroscopy
