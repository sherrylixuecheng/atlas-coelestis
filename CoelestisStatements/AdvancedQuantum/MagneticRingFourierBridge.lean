import CoelestisStatements.AdvancedQuantum.MagneticFluxResolvent
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Tactic

/-!
# QA-11 · Angular differential Hamiltonian and its Fourier symbol

Identify the periodic position-space Fourier coefficient with Mathlib's
AddCircle coefficient. Integration by parts gives the derivative symbol
on the smooth periodic domain, hence the squared magnetic momentum has
the same energy multiplier as the existing square-summable resolvent.
This identifies the differential operator on its smooth core.
The self-adjoint closure and planar scattering remain separate.
-/

set_option autoImplicit false

open MeasureTheory Complex

namespace Coelestis.AdvancedQuantum

/-- Fourier coefficient of a lifted position-space wave on the angular circle. -/
noncomputable def abAngularCoeff (f : ℝ → ℂ) (n : ℤ) : ℂ :=
  (1 / (2 * Real.pi) : ℂ) * ∫ x in (0 : ℝ)..(2 * Real.pi), abRingMode (-n) x * f x

/-- This is the genuine Haar-normalized Mathlib circle Fourier coefficient. -/
theorem ab_angular_coeff_eq_circle (f : ℝ → ℂ) (n : ℤ) :
    abAngularCoeff f n =
      AddCircle.fourierCoeffOn (a := 0) (b := 2 * Real.pi) (by positivity) f n := by
  sorry

/-- Smooth periodic differentiation has the Fourier multiplier i n. -/
theorem ab_angular_coeff_derivative (f df : ℝ → ℂ) (n : ℤ)
    (hf : Continuous f) (hdf : Continuous df)
    (hDeriv : ∀ x, HasDerivAt f (df x) x) (hPer : f (2 * Real.pi) = f 0) :
    abAngularCoeff df n = ((n : ℂ) * I) * abAngularCoeff f n := by
  sorry

/-- The kinetic momentum has the shifted multiplier n−flux. -/
theorem ab_angular_coeff_momentum (flux : ℝ) (f df : ℝ → ℂ) (n : ℤ)
    (hf : Continuous f) (hdf : Continuous df)
    (hDeriv : ∀ x, HasDerivAt f (df x) x) (hPer : f (2 * Real.pi) = f 0) :
    abAngularCoeff (abRingMomentum flux f) n = ((n : ℂ) - flux) * abAngularCoeff f n := by
  sorry

/-- On the twice differentiable periodic core, the Hamiltonian formula is
the same multiplier as that of the Fourier resolvent. -/
theorem ab_angular_coeff_hamiltonian (flux : ℝ) (f df ddf : ℝ → ℂ) (n : ℤ)
    (hf : Continuous f) (hdf : Continuous df) (hddf : Continuous ddf)
    (hDeriv : ∀ x, HasDerivAt f (df x) x) (hDeriv2 : ∀ x, HasDerivAt df (ddf x) x)
    (hPer : f (2 * Real.pi) = f 0) (hPerD : df (2 * Real.pi) = df 0) :
    abAngularCoeff (abRingMomentum flux (abRingMomentum flux f)) n =
      abRingEnergy flux n * abAngularCoeff f n := by
  sorry

end Coelestis.AdvancedQuantum
