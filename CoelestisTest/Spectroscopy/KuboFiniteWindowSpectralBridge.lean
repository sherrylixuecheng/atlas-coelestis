import Coelestis.Spectroscopy.KuboFiniteWindowSpectralBridge

/-! SP-13 tests for the finite-window Kubo spectral bridge.

Witness: an unmodulated dipole (`X = 0`, `ω₀ = ν = 0`) on a one-point
probability space, with zero modulation amplitude `Δ = 0`, so the Kubo
covariance is the constant `1`. -/

set_option autoImplicit false
open MeasureTheory Set
open scoped ComplexConjugate
namespace Coelestis.Spectroscopy
namespace KuboFiniteWindowSpectralBridgeTest

def X0 (_ : Unit) (_ : ℝ) : ℝ := 0

/-- Known answer: the relaxation envelope is one at zero lag. -/
example (Δ τ : ℝ) : kuboRelaxationEnvelope Δ τ 0 = 1 := by
  simp [kuboRelaxationEnvelope]

/-- Known answer: with zero modulation amplitude the Kubo covariance is one. -/
private theorem kernel_flat (τ u : ℝ) : kuboCovarianceKernel 0 0 τ u = 1 := by
  simp [kuboCovarianceKernel, kuboRelaxationEnvelope]

private theorem phase_one (ω : Unit) (t : ℝ) : kuboPhaseDipole X0 0 ω t = 1 := by
  simp [kuboPhaseDipole, X0]

private theorem stationary (t s : ℝ) :
    (∫ ω, kuboPhaseDipole X0 0 ω t * conj (kuboPhaseDipole X0 0 ω s) ∂Measure.dirac ()) =
      kuboCovarianceKernel 0 0 1 (t - s) := by
  simp [phase_one, kernel_flat]

private theorem joint (T : ℝ) : Integrable (fun p : Unit × (ℝ × ℝ) =>
      demodulatedDipole (kuboPhaseDipole X0 0) 0 p.1 p.2.1 *
        conj (demodulatedDipole (kuboPhaseDipole X0 0) 0 p.1 p.2.2))
      ((Measure.dirac ()).prod
        ((volume.restrict (Icc 0 T)).prod (volume.restrict (Icc 0 T)))) := by
  have hk : (fun p : Unit × (ℝ × ℝ) =>
      demodulatedDipole (kuboPhaseDipole X0 0) 0 p.1 p.2.1 *
        conj (demodulatedDipole (kuboPhaseDipole X0 0) 0 p.1 p.2.2)) = fun _ => 1 := by
    funext p
    simp [demodulatedDipole, dipolePeriodogramPhase, phase_one]
  rw [hk]
  exact integrable_const _

/-- Witness: the bridge applied with both hypotheses discharged. -/
example (T : ℝ) :=
  kubo_finite_window_spectral_bridge (Measure.dirac ()) X0 0 0 0 1 T (joint T) stationary

/-! ### A detuned carrier

Unmodulated carrier `ω₀ = 2` read out at `ν = 3`, `Δ = 0`, `τ = 1`. The phase dipole is
`exp(2 i t)`, its two-time product is `exp(2 i (t - s))`, which is the Kubo kernel with a
nontrivial carrier phase; the bridge applies with both hypotheses discharged. -/

private theorem stationary₂ (t s : ℝ) :
    (∫ ω, kuboPhaseDipole X0 2 ω t * conj (kuboPhaseDipole X0 2 ω s) ∂Measure.dirac ()) =
      kuboCovarianceKernel 2 0 1 (t - s) := by
  have hEnv : kuboRelaxationEnvelope 0 1 (t - s) = 1 := by simp [kuboRelaxationEnvelope]
  simp only [kuboCovarianceKernel, hEnv, mul_one, integral_dirac, kuboPhaseDipole, X0,
    intervalIntegral.integral_zero, add_zero]
  rw [← Complex.exp_conj, ← Complex.exp_add]
  congr 1
  simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
  push_cast
  ring

private theorem joint₂ (T : ℝ) : Integrable (fun p : Unit × (ℝ × ℝ) =>
      demodulatedDipole (kuboPhaseDipole X0 2) 3 p.1 p.2.1 *
        conj (demodulatedDipole (kuboPhaseDipole X0 2) 3 p.1 p.2.2))
      ((Measure.dirac ()).prod
        ((volume.restrict (Icc 0 T)).prod (volume.restrict (Icc 0 T)))) := by
  have hc : Continuous (fun q : ℝ × ℝ =>
      demodulatedDipole (kuboPhaseDipole X0 2) 3 () q.1 *
        conj (demodulatedDipole (kuboPhaseDipole X0 2) 3 () q.2)) := by
    simp only [demodulatedDipole, dipolePeriodogramPhase, kuboPhaseDipole, X0,
      intervalIntegral.integral_zero, add_zero]
    refine Continuous.mul ?_ (Complex.continuous_conj.comp ?_) <;> fun_prop
  refine Integrable.of_bound
    ((hc.stronglyMeasurable.comp_measurable measurable_snd).aestronglyMeasurable) 1
    (Filter.Eventually.of_forall fun p => le_of_eq ?_)
  simp only [demodulatedDipole, dipolePeriodogramPhase, kuboPhaseDipole, norm_mul,
    Complex.norm_conj, Complex.norm_exp_ofReal_mul_I, Complex.norm_exp_I_mul_ofReal, mul_one]

/-- The bridge with a nontrivial carrier and detuning. -/
example (T : ℝ) :=
  kubo_finite_window_spectral_bridge (Measure.dirac ()) X0 2 3 0 1 T (joint₂ T) stationary₂

end KuboFiniteWindowSpectralBridgeTest
end Coelestis.Spectroscopy
