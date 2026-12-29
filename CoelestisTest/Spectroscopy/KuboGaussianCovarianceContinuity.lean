import Coelestis.Spectroscopy.KuboGaussianCovarianceContinuity
import Coelestis.Spectroscopy.KuboOrnsteinUhlenbeckLineShape

/-!
# SP-13 · Tests for covariance continuity of continuous Gaussian processes

Witnesses: the stationary Ornstein–Uhlenbeck process (`Δ = τ = 1`) satisfies every
hypothesis of SP-13.12–SP-13.14, which no longer take a continuity hypothesis on `C`. Known
answers: `gaussian_stationary_covariance_continuous` recovers continuity of `e^{-|r|}`, and SP-13.12 at `s = 0`, `t = L`
gives the closed-form exponential-covariance dephasing factor `exp(-(e^{-L} + L - 1))`.
-/

set_option autoImplicit false

namespace CoelestisTest.Spectroscopy

open Coelestis.Spectroscopy MeasureTheory ProbabilityTheory Filter Set
open scoped ComplexConjugate Topology FourierTransform NNReal

/-- Witness for `gaussian_stationary_covariance_continuous`: continuity of the OU covariance follows from the process. -/
example : Continuous (fun r : ℝ => 1 ^ 2 * Real.exp (-|r| / 1)) := by
  obtain ⟨hX, hCont, -, hCenter, hCov⟩ := kubo_ou_process_hypotheses 1 one_pos
  exact gaussian_stationary_covariance_continuous gaussianLimit (kuboOUProcess 1 1) hX hCont
    (fun r => 1 ^ 2 * Real.exp (-|r| / 1)) hCenter hCov

/-- Known answer for SP-13.12: the OU dephasing factor over `[0, L]` is
`exp(-(e^{-L} + L - 1))`, obtained with no continuity hypothesis on the covariance. -/
example (L : ℝ) (hL : 0 ≤ L) :
    (∫ ω, Complex.exp (Complex.I * ((∫ u in (0 : ℝ)..L, kuboOUProcess 1 1 ω u : ℝ) : ℂ))
      ∂gaussianLimit) = (Real.exp (-(Real.exp (-L) + L - 1)) : ℂ) := by
  obtain ⟨hX, hCont, -, hCenter, hCov⟩ := kubo_ou_process_hypotheses 1 one_pos
  rw [kubo_gaussian_increment_dephasing_of_paths gaussianLimit (kuboOUProcess 1 1) hX hCont
    (fun r => 1 ^ 2 * Real.exp (-|r| / 1)) hCenter hCov hL, sub_zero,
    kuboGaussianPhaseExponent_exponential 1 one_pos hL]
  simp

/-- Witness for SP-13.13: the OU dipole correlation, with no continuity hypothesis. -/
example (ω₀ t s : ℝ) :
    (∫ ω, kuboPhaseDipole (kuboOUProcess 1 1) ω₀ ω t *
        conj (kuboPhaseDipole (kuboOUProcess 1 1) ω₀ ω s) ∂gaussianLimit) =
      kuboCovarianceKernel ω₀ 1 1 (t - s) := by
  obtain ⟨hX, hCont, -, hCenter, hCov⟩ := kubo_ou_process_hypotheses 1 one_pos
  rw [kubo_gaussian_phase_dipole_correlation_of_paths gaussianLimit (kuboOUProcess 1 1) ω₀
    (fun r => 1 ^ 2 * Real.exp (-|r| / 1)) hX hCont hCenter hCov t s,
    kuboGaussianCovarianceKernel_exponential ω₀ 1 one_pos]

/-- Witness for SP-13.14: the OU process satisfies every hypothesis of the line-shape
theorem without `hC`; the limit is the exponential-covariance Kubo spectrum. -/
example (ω₀ ν : ℝ) :
    Tendsto (fun n : ℕ => (((n : ℝ) + 1)⁻¹ : ℝ) •
      (∫ ω, (↑(‖∫ t in Icc 0 ((n : ℝ) + 1),
        demodulatedDipole (kuboPhaseDipole (kuboOUProcess 1 1) ω₀) ν ω t‖ ^ 2) : ℂ)
          ∂gaussianLimit))
      atTop (𝓝 (𝓕 (kuboCovarianceKernel ω₀ 1 1) ν)) := by
  obtain ⟨hX, hCont, hMeas, hCenter, hCov⟩ := kubo_ou_process_hypotheses 1 one_pos
  have h := (kubo_gaussian_line_shape_and_spectrum_of_paths gaussianLimit (kuboOUProcess 1 1)
    ω₀ ν (fun r => 1 ^ 2 * Real.exp (-|r| / 1))
    (γ := 1 ^ 2 * 1) (b := 1 ^ 2 * 1 ^ 2) (by norm_num)
    (kubo_exponential_phase_exponent_growth 1 one_pos) hX hCont hMeas hCenter hCov).1
  rwa [kuboGaussianCovarianceKernel_exponential ω₀ 1 one_pos] at h

end CoelestisTest.Spectroscopy
