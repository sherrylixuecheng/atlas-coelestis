import Coelestis.Spectroscopy.DipoleWindowLimit
import Coelestis.Spectroscopy.DipoleAutocorrelation

/-!
# SP-13 · Hermitian lag-window limit

The rectangular lag-window limit can be identified with the real positive-time
Fourier line shape when the supplied autocorrelation is Hermitian.  This is the
assembly step between the finite-record dominated-convergence result and the
usual two-sided Wiener--Khinchin line-shape formula.  The stochastic reduction
from a driven dipole process to `C` remains outside this module.
-/

open MeasureTheory Filter Complex
open scoped Topology FourierTransform
set_option autoImplicit false

namespace Coelestis.Spectroscopy

/-- Under Hermitian lag symmetry, the finite-record window converges to twice
 the real part of the positive-time Fourier integral. -/
theorem dipole_hermitian_lag_spectrum_limit {C : ℝ → ℂ}
    (hC : Integrable C) (hHerm : ∀ t, C (-t) = conj (C t)) (ν : ℝ) :
    Tendsto (fun n : ℕ => ∫ t : ℝ, (dipoleLagWindow n t : ℂ) *
      (Complex.exp (↑(-2 * Real.pi * t * ν) * I) * C t)) atTop
      (𝓝 ((2 : ℂ) * ↑(∫ t in Set.Ioi (0 : ℝ),
        Complex.exp (↑(-2 * Real.pi * t * ν) * I) * C t).re)) := by
  have hlim := dipole_lag_spectrum_limit hC ν
  have hshape := fourier_hermitianCorrelation hC hHerm ν
  rw [hshape] at hlim
  exact hlim

end Coelestis.Spectroscopy
