import Coelestis.Spectroscopy.KuboWienerKhintchineLimit

/-! SP-13 tests for the restricted Kubo / Wiener–Khintchine assembly.

Partial witness: for the unmodulated dipole (`X = 0`, `ω₀ = ν = 0`) on a
one-point probability space, joint integrability and stationarity hold with
`C = 1`.  That `C` is not integrable on `ℝ`; a witness of `hC` together with
stationarity needs a decorrelating random modulation, not instantiated here. -/

set_option autoImplicit false
open MeasureTheory Set
open scoped ComplexConjugate
namespace Coelestis.Spectroscopy
namespace KuboWienerKhintchineLimitTest

def X0 (_ : Unit) (_ : ℝ) : ℝ := 0

/-- Known answer: the demodulation phase at frequency `1/2` and time `1` is `-1`. -/
example : dipolePeriodogramPhase (1 / 2) 1 = -1 := by
  have h : ((-2 * Real.pi * 1 * (1 / 2) : ℝ) : ℂ) * Complex.I = -(Real.pi * Complex.I) := by
    push_cast; ring
  rw [dipolePeriodogramPhase, h, Complex.exp_neg, Complex.exp_pi_mul_I]
  norm_num

private theorem stationary (t s : ℝ) :
    (∫ ω, kuboPhaseDipole X0 0 ω t * conj (kuboPhaseDipole X0 0 ω s) ∂Measure.dirac ()) =
      (fun _ : ℝ => (1 : ℂ)) (t - s) := by
  simp [kuboPhaseDipole, X0]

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
example (hC : Integrable (fun _ : ℝ => (1 : ℂ))) :=
  kubo_wiener_khinchin_limit (Measure.dirac ()) X0 0 0 (fun _ => 1) hC
    (fun n => joint ((n : ℝ) + 1)) stationary

end KuboWienerKhintchineLimitTest
end Coelestis.Spectroscopy
