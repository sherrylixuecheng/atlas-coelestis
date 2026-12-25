import Coelestis.Spectroscopy.KuboGaussianEnvelopeL1

/-! Tests for the explicit Gaussian Kubo envelope L1 theorem (SP-13). -/

set_option autoImplicit false
open MeasureTheory
namespace Coelestis.Spectroscopy

/-- Witness: modulation strength `Δ = 2`, correlation time `τ = 3` and a nonzero
carrier frequency `ω₀ = 5` satisfy both hypotheses, so the modulated envelope is
integrable on the whole lag axis. -/
example :
    Integrable (fun u : ℝ =>
      Complex.exp (Complex.I * (↑((5 : ℝ) * u) : ℂ)) *
        (Real.exp (-((2 : ℝ) ^ 2 * (3 : ℝ) ^ 2 *
          (Real.exp (-|u| / 3) + |u| / 3 - 1))) : ℂ)) :=
  kubo_gaussian_envelope_integrable 2 3 5 (by norm_num) (by norm_num)

/-- Known answer: at zero lag the Kubo envelope is `1` (the line shape is
normalized), for the same parameters `Δ = 2`, `τ = 3`, `ω₀ = 5`. -/
example :
    (fun u : ℝ =>
      Complex.exp (Complex.I * (↑((5 : ℝ) * u) : ℂ)) *
        (Real.exp (-((2 : ℝ) ^ 2 * (3 : ℝ) ^ 2 *
          (Real.exp (-|u| / 3) + |u| / 3 - 1))) : ℂ)) 0 = 1 := by
  simp

end Coelestis.Spectroscopy
