import CoelestisStatements.QuantumFieldTheory.LSZStrongSpectralReduction
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic

/-!
# QF-07 · Strong spectral amputation with a bounded continuum density

The exact squared norm of the one-leg Hilbert-space error is the integral of
the squared modulus of the shell kernel against the vector spectral measure
restricted off the shell atom. On the real axis that squared modulus is
Lorentzian and its Lebesgue integral is pi times the regulator width. Thus
domination of the off-shell measure by M times Lebesgue measure gives
a squared error at most pi M times the width, without a spectral gap.

This is a spectral estimate for a given projection-valued measure. The
construction of that measure from an interacting time-ordered correlator
and its in/out interpretation remain separate. For the reduction formula
context see Lehmann, Symanzik and Zimmermann (1955), DOI 10.1007/BF02731765.
-/

set_option autoImplicit false
open MeasureTheory Set Hilbert6.Spectral
open scoped InnerProductSpace ENNReal NNReal

namespace Coelestis.QuantumFieldTheory

/-- The squared modulus of the spectral-shell kernel is a positive Lorentzian. -/
theorem lsz_shell_norm_sq_lorentzian (m ε s : ℝ) (hε : 0 < ε) :
    ‖lszShellKernel m ε s‖ ^ 2 = (1 + (ε⁻¹ * (s - m)) ^ 2)⁻¹ := by
  sorry

/-- The Lebesgue integral of the squared shell kernel is exactly pi times its width. -/
theorem lsz_shell_norm_sq_integral (m ε : ℝ) (hε : 0 < ε) :
    Integrable (fun s => ‖lszShellKernel m ε s‖ ^ 2) ∧
      (∫ s, ‖lszShellKernel m ε s‖ ^ 2) = Real.pi * ε := by
  sorry


variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The exact squared error excludes the shell atom, which is reproduced
without error at every positive width. -/
theorem lsz_pvm_shell_error_sq (P : ProjectionValuedMeasure ℝ H) (v : H)
    (m ε : ℝ) (hε : 0 < ε) :
    ‖P.integral (lszShellKernel m ε) v - P {m} v‖ ^ 2 =
      ∫ s in ({m} : Set ℝ)ᶜ, ‖lszShellKernel m ε s‖ ^ 2 ∂(P.assoc v) := by
  sorry

/-- A bounded off-atom vector spectral density gives an explicit strong
spectral-amputation error bound without a spectral gap. -/
theorem lsz_pvm_shell_density_error (P : ProjectionValuedMeasure ℝ H) (v : H)
    (m ε : ℝ) (hε : 0 < ε) (M : ℝ≥0)
    (hDensity : (P.assoc v).restrict ({m} : Set ℝ)ᶜ ≤ (M : ℝ≥0∞) • volume) :
    ‖P.integral (lszShellKernel m ε) v - P {m} v‖ ^ 2 ≤ (M : ℝ) * (Real.pi * ε) := by
  sorry

end Coelestis.QuantumFieldTheory
