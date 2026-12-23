import Coelestis.Spectroscopy.KuboRelaxationLineShape

/-! SP-13 tests for the explicit Kubo relaxation line-shape assembly.

Partial witness: for the unmodulated dipole (`X = 0`, `ω₀ = ν = 0`, `Δ = 0`)
on a one-point probability space, joint integrability and stationarity hold
together.  The remaining hypothesis `Integrable (kuboCovarianceKernel ω₀ Δ τ)`
fails there (the kernel is the constant `1`); a witness for it needs a
decorrelating random modulation, which is not instantiated here. -/

set_option autoImplicit false
open MeasureTheory Set
open scoped ComplexConjugate
namespace Coelestis.Spectroscopy
namespace KuboRelaxationLineShapeTest

def X0 (_ : Unit) (_ : ℝ) : ℝ := 0

/-- Known answer: with `Δ = 0` the covariance is the bare carrier `exp(i ω₀ u)`. -/
example (ω₀ τ u : ℝ) :
    kuboCovarianceKernel ω₀ 0 τ u = Complex.exp (Complex.I * (↑(ω₀ * u) : ℂ)) := by
  simp [kuboCovarianceKernel, kuboRelaxationEnvelope]

/-- Known property: the relaxation envelope never exceeds one. -/
example (Δ τ u : ℝ) : ‖kuboRelaxationEnvelope Δ τ u‖ ≤ 1 := by
  have hnn : 0 ≤ Real.exp (-|u| / τ) + |u| / τ - 1 := by
    have h := Real.add_one_le_exp (-(|u| / τ))
    rw [neg_div]
    linarith
  have hprod := mul_nonneg (mul_nonneg (sq_nonneg Δ) (sq_nonneg τ)) hnn
  rw [kuboRelaxationEnvelope, Complex.norm_of_nonneg (Real.exp_pos _).le]
  exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr hprod)

private theorem stationary (τ t s : ℝ) :
    (∫ ω, kuboPhaseDipole X0 0 ω t * conj (kuboPhaseDipole X0 0 ω s) ∂Measure.dirac ()) =
      kuboCovarianceKernel 0 0 τ (t - s) := by
  simp [kuboPhaseDipole, X0, kuboCovarianceKernel, kuboRelaxationEnvelope]

private theorem joint (T : ℝ) : Integrable (fun p : Unit × (ℝ × ℝ) =>
      demodulatedDipole (kuboPhaseDipole X0 0) 0 p.1 p.2.1 *
        conj (demodulatedDipole (kuboPhaseDipole X0 0) 0 p.1 p.2.2))
      ((Measure.dirac ()).prod
        ((volume.restrict (Icc 0 T)).prod (volume.restrict (Icc 0 T)))) := by
  have hk : (fun p : Unit × (ℝ × ℝ) =>
      demodulatedDipole (kuboPhaseDipole X0 0) 0 p.1 p.2.1 *
        conj (demodulatedDipole (kuboPhaseDipole X0 0) 0 p.1 p.2.2)) = fun _ => 1 := by
    funext p
    simp [demodulatedDipole, dipolePeriodogramPhase, kuboPhaseDipole, X0]
  rw [hk]
  exact integrable_const _

/-- The theorem with `hJoint` and `hStationary` discharged; only `hC` remains. -/
example (τ : ℝ) (hC : Integrable (kuboCovarianceKernel 0 0 τ)) :=
  kubo_relaxation_line_shape (Measure.dirac ()) X0 0 0 0 τ hC
    (fun n => joint ((n : ℝ) + 1)) (stationary τ)

end KuboRelaxationLineShapeTest
end Coelestis.Spectroscopy
