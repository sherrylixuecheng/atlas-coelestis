import Mathlib

/-!
# PL-08 · Duhamel formula for the linearized kinetic mode

At a fixed velocity the spatial Fourier mode obeys a forced scalar ODE.
The integrating factor produces the free-streaming propagator and the
time convolution. The mode coupling and Fourier transform of the
equilibrium distribution lie outside this ODE step.
-/

set_option autoImplicit false
open MeasureTheory Set intervalIntegral

namespace Coelestis.Plasma

theorem vlasov_mode_duhamel (a : ℂ) (f S : ℝ → ℂ) (t : ℝ)
    (hODE : ∀ s ∈ uIcc 0 t, HasDerivAt f (S s - a * f s) s)
    (hS : Continuous S) :
    f t = Complex.exp (-a * (t : ℂ)) * f 0 +
      ∫ s in (0 : ℝ)..t, Complex.exp (-a * ((t : ℂ) - s)) * S s := by
  sorry

end Coelestis.Plasma
