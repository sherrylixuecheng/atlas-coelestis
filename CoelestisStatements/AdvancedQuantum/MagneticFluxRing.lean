import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Magnetic Aharonov–Bohm phase and ring modes (QA-40)

The input to the holonomy is oriented flux in units of the flux quantum (including the
charge sign). For a parametrized closed loop the input can be supplied as an interval integral
of the pulled-back, normalized potential. Adding the derivative of a single-valued gauge
function changes that integral by its vanishing endpoint difference.

On a ring with dimensionless angular coordinate, the constant normalized potential is
`flux`, and the kinetic momentum is `-i d/dθ - flux`. Its square on the integer Fourier
modes has eigenvalues `(n - flux)^2`, in units of the ring's kinetic energy scale.
An integer flux shift relabels these modes. Stokes' theorem linking circulation to magnetic
field, completeness of the operator spectrum, and planar solenoid scattering are separate.
-/

namespace Coelestis.AdvancedQuantum

open MeasureTheory Set
open scoped Interval

/-- Phase for one positively oriented circuit, with signed normalized magnetic flux. -/
noncomputable def abFluxPhase (flux : ℝ) : ℂ :=
  Complex.exp ((2 * (Real.pi : ℂ) * (flux : ℂ)) * Complex.I)

/-- Flux phases agree precisely when the normalized fluxes differ by an integer. -/
theorem abFluxPhase_eq_iff (flux other : ℝ) :
    abFluxPhase flux = abFluxPhase other ↔ ∃ k : ℤ, flux = other + (k : ℝ) := by
  sorry

/-- A single-valued gauge shift along a closed loop leaves its phase unchanged. -/
theorem abFluxPhase_gauge (potential gauge gaugeDeriv : ℝ → ℝ) (a b : ℝ)
    (hPotential : IntervalIntegrable potential volume a b)
    (hGaugeIntegrable : IntervalIntegrable gaugeDeriv volume a b)
    (hGaugeDeriv : ∀ t ∈ uIcc a b, HasDerivAt gauge (gaugeDeriv t) t)
    (hClosed : gauge b = gauge a) :
    abFluxPhase (∫ t in a..b, potential t + gaugeDeriv t) =
      abFluxPhase (∫ t in a..b, potential t) := by
  sorry

/-- Integer Fourier mode on the angular coordinate. -/
noncomputable def abRingMode (n : ℤ) (angle : ℝ) : ℂ :=
  Complex.exp ((n : ℂ) * (angle : ℂ) * Complex.I)

/-- Each integer mode descends to the circle with angular period `2π`. -/
theorem abRingMode_periodic (n : ℤ) : Function.Periodic (abRingMode n) (2 * Real.pi) := by
  sorry

/-- The ring kinetic momentum in dimensionless units. -/
noncomputable def abRingMomentum (flux : ℝ) (wave : ℝ → ℂ) (angle : ℝ) : ℂ :=
  -Complex.I * deriv wave angle - (flux : ℂ) * wave angle

/-- The squared ring kinetic momentum gives the dimensionless mode energy. -/
theorem abRing_mode_energy (flux : ℝ) (n : ℤ) (angle : ℝ) :
    abRingMomentum flux (abRingMomentum flux (abRingMode n)) angle =
      ((n : ℂ) - (flux : ℂ)) ^ 2 * abRingMode n angle := by
  sorry

/-- Shifting flux by an integer preserves the set of real mode energies. -/
theorem abRing_mode_energies_flux_shift (flux : ℝ) (k : ℤ) :
    Set.range (fun n : ℤ => ((n : ℝ) - (flux + (k : ℝ))) ^ 2) =
      Set.range (fun n : ℤ => ((n : ℝ) - flux) ^ 2) := by
  sorry

end Coelestis.AdvancedQuantum
