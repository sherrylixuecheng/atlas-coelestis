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
  rw [abFluxPhase, abFluxPhase, Complex.exp_eq_exp_iff_exp_sub_eq_one]
  rw [Complex.exp_eq_one_iff]
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    have him := congrArg Complex.im hk
    simp [Complex.mul_im, Complex.mul_re] at him
    have hdiff := (mul_eq_zero.mp
      (show Real.pi * (flux - other - (k : ℝ)) = 0 by linarith)).resolve_left
        Real.pi_pos.ne'
    linarith
  · rintro ⟨k, rfl⟩
    refine ⟨k, ?_⟩
    push_cast
    ring

/-- A single-valued gauge shift along a closed loop leaves its phase unchanged. -/
theorem abFluxPhase_gauge (potential gauge gaugeDeriv : ℝ → ℝ) (a b : ℝ)
    (hPotential : IntervalIntegrable potential volume a b)
    (hGaugeIntegrable : IntervalIntegrable gaugeDeriv volume a b)
    (hGaugeDeriv : ∀ t ∈ uIcc a b, HasDerivAt gauge (gaugeDeriv t) t)
    (hClosed : gauge b = gauge a) :
    abFluxPhase (∫ t in a..b, potential t + gaugeDeriv t) =
      abFluxPhase (∫ t in a..b, potential t) := by
  rw [intervalIntegral.integral_add hPotential hGaugeIntegrable,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hGaugeDeriv hGaugeIntegrable,
    hClosed, sub_self, add_zero]

/-- Integer Fourier mode on the angular coordinate. -/
noncomputable def abRingMode (n : ℤ) (angle : ℝ) : ℂ :=
  Complex.exp ((n : ℂ) * (angle : ℂ) * Complex.I)

/-- Each integer mode descends to the circle with angular period `2π`. -/
theorem abRingMode_periodic (n : ℤ) : Function.Periodic (abRingMode n) (2 * Real.pi) := by
  intro angle
  simp only [abRingMode, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_ofNat]
  rw [show (n : ℂ) * ((angle : ℂ) + 2 * (Real.pi : ℂ)) * Complex.I =
    (n : ℂ) * (angle : ℂ) * Complex.I + (n : ℂ) * (2 * Real.pi * Complex.I) by ring,
    Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- The ring kinetic momentum in dimensionless units. -/
noncomputable def abRingMomentum (flux : ℝ) (wave : ℝ → ℂ) (angle : ℝ) : ℂ :=
  -Complex.I * deriv wave angle - (flux : ℂ) * wave angle

/-- The squared ring kinetic momentum gives the dimensionless mode energy. -/
theorem abRing_mode_energy (flux : ℝ) (n : ℤ) (angle : ℝ) :
    abRingMomentum flux (abRingMomentum flux (abRingMode n)) angle =
      ((n : ℂ) - (flux : ℂ)) ^ 2 * abRingMode n angle := by
  have modeDeriv (t : ℝ) :
      HasDerivAt (abRingMode n) (abRingMode n t * ((n : ℂ) * Complex.I)) t := by
    have hangle := (hasDerivAt_id t).ofReal_comp
    change HasDerivAt (fun x : ℝ => Complex.exp ((n : ℂ) * (x : ℂ) * Complex.I)) _ _
    simpa [abRingMode] using ((hangle.const_mul (n : ℂ)).mul_const Complex.I).cexp
  have modeMomentum : abRingMomentum flux (abRingMode n) =
      fun t => ((n : ℂ) - (flux : ℂ)) * abRingMode n t := by
    funext t
    rw [abRingMomentum, (modeDeriv t).deriv]
    linear_combination -(n : ℂ) * abRingMode n t * Complex.I_sq
  rw [modeMomentum, abRingMomentum,
    ((modeDeriv angle).const_mul ((n : ℂ) - (flux : ℂ))).deriv]
  linear_combination -((n : ℂ) - (flux : ℂ)) * (n : ℂ) *
    abRingMode n angle * Complex.I_sq

/-- Shifting flux by an integer preserves the set of real mode energies. -/
theorem abRing_mode_energies_flux_shift (flux : ℝ) (k : ℤ) :
    Set.range (fun n : ℤ => ((n : ℝ) - (flux + (k : ℝ))) ^ 2) =
      Set.range (fun n : ℤ => ((n : ℝ) - flux) ^ 2) := by
  ext energy
  constructor
  · rintro ⟨n, rfl⟩
    refine ⟨n - k, ?_⟩
    push_cast
    ring
  · rintro ⟨n, rfl⟩
    refine ⟨n + k, ?_⟩
    push_cast
    ring

end Coelestis.AdvancedQuantum
