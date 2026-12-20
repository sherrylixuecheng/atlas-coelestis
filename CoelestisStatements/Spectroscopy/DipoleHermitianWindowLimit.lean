import Mathlib

/-! Statement mirror for SP-13 Hermitian lag-window assembly. -/
open MeasureTheory Filter Complex
open scoped Topology FourierTransform
set_option autoImplicit false
namespace Coelestis.Spectroscopy
noncomputable def dipoleLagWindowStatement (n : ℕ) (t : ℝ) : ℝ := max 0 (1 - |t| / ((n : ℝ) + 1))
theorem dipole_hermitian_lag_spectrum_limit_statement {C : ℝ → ℂ}
    (hC : Integrable C) (hHerm : ∀ t, C (-t) = conj (C t)) (ν : ℝ) :
    Tendsto (fun n : ℕ => ∫ t : ℝ, (dipoleLagWindowStatement n t : ℂ) *
      (Complex.exp (↑(-2 * Real.pi * t * ν) * I) * C t)) atTop
      (𝓝 ((2 : ℂ) * ↑(∫ t in Set.Ioi (0 : ℝ),
        Complex.exp (↑(-2 * Real.pi * t * ν) * I) * C t).re)) := by sorry
end Coelestis.Spectroscopy
