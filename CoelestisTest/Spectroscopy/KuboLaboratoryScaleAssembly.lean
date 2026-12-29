import Coelestis.Spectroscopy.KuboLaboratoryScaleAssembly

/-! SP-13 · Frequency conversion and Jacobian for a nonzero carrier and off-center detuning. -/

set_option autoImplicit false
open scoped FourierTransform

namespace CoelestisTest.Spectroscopy

open Coelestis.Spectroscopy

-- Δ = 2 and τ = 1/2 give the fast angular scale 2. With carrier 3 and
-- dimensionless detuning 2, the laboratory Fourier argument is 7/(2π).
example :
    (2 : ℝ) • 𝓕 (kuboCovarianceKernel 3 2 (1 / 2)) (7 / (2 * Real.pi)) =
      (2 : ℂ) * ↑(kuboResponse (kuboFastPhase 1) 2).re := by
  have h := kubo_laboratory_spectrum_fast_scale 3 2
    (Δ := 2) (τ := 1 / 2) (by norm_num) (by norm_num)
  norm_num at h ⊢
  exact h

end CoelestisTest.Spectroscopy
