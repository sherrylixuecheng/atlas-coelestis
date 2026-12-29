import CoelestisStatements.AMOPhysics.WeisskopfWigner
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# AM-64 · Exponential amplitude from the Markov (pole) amplitude equation

Theory: in the Weisskopf–Wigner treatment the excited-state amplitude obeys
`ċ(t) = -∫₀ᵗ K(t - s) c(s) ds`. In the Markov (pole) approximation the memory kernel is
replaced by a local rate, which gives the amplitude equation
`ċ(t) = -(Γ/2 + iω₀) c(t)` for `t ≥ 0`, with `c(0) = 1`.

Setting and assumptions: `c : ℝ → ℂ` is continuous on `[0, ∞)`, has the right derivative
`-(Γ/2 + iω₀) c(t)` at every `t ≥ 0`, and starts normalized. `Γ` and `ω₀` are real; no sign
condition is needed for the uniqueness step itself.

Version: the result removes the hypothesis `hAmplitude` of AM-07.1–AM-07.6 in favour of the
Markov amplitude equation. The Markov step is still a model input. For a normalized state with
finite energy variance evolving under a time-independent self-adjoint Hamiltonian in units
`ℏ = 1`, survival is `1 - (ΔH)² t² + o(t²)` near zero, excluding exact decay with `Γ > 0`.

Proof sketch: `g(t) = c(t) exp((Γ/2 + iω₀) t)` has right derivative zero on `[0, ∞)`, so it is
constant by `constant_of_has_deriv_right_zero`; `g(0) = 1`. The AM-07 Lorentzian, survival law
and mean lifetime then follow from the existing module.

Not covered: the memory-kernel equation, the flat-continuum (Friedrichs) model or the pole
approximation itself; non-exponential short- and long-time corrections.

Catalogue id: AM-64 (AM-64.1, AM-64.2). Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.AMOPhysics

open Complex MeasureTheory Set

/-- The Markov amplitude equation with normalized initial value fixes the exponential
Weisskopf–Wigner amplitude for all nonnegative times. -/
theorem weisskopfWigner_amplitude_of_markov (c : ℝ → ℂ) (Γ ω₀ : ℝ)
    (hCont : ContinuousOn c (Ici 0))
    (hMarkov : ∀ t : ℝ, 0 ≤ t →
      HasDerivWithinAt c (-((Γ : ℂ) / 2 + (ω₀ : ℂ) * I) * c t) (Ici t) t)
    (hInit : c 0 = 1) :
    ∀ t : ℝ, 0 ≤ t → c t = Complex.exp (-(Γ : ℂ) / 2 * t - (ω₀ : ℂ) * t * I) := by
  sorry

/-- Under the Markov amplitude equation the power spectrum is the Lorentzian of AM-07.3,
with angular-frequency full width `Γ`. -/
theorem weisskopfWignerSpectrum_eq_of_markov (c : ℝ → ℂ) (Γ ω₀ ω : ℝ) (hΓ : 0 < Γ)
    (hCont : ContinuousOn c (Ici 0))
    (hMarkov : ∀ t : ℝ, 0 ≤ t →
      HasDerivWithinAt c (-((Γ : ℂ) / 2 + (ω₀ : ℂ) * I) * c t) (Ici t) t)
    (hInit : c 0 = 1) :
    weisskopfWignerSpectrum c ω = 1 / ((ω - ω₀) ^ 2 + Γ ^ 2 / 4) ∧
      (∫ t in Ioi (0 : ℝ), ‖c t‖ ^ 2) = 1 / Γ := by
  sorry

end Coelestis.AMOPhysics
