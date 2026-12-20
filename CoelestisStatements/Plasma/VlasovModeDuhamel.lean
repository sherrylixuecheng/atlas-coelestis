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
  let W (s : ℝ) := Complex.exp (a * (s : ℂ))
  have hd (s : ℝ) (hs : s ∈ uIcc 0 t) :
      HasDerivAt (fun r => W r * f r) (W s * S s) s := by
    have ha : HasDerivAt (fun r : ℝ => a * (r : ℂ)) a s := by
      simpa using ((hasDerivAt_id s).ofReal_comp.const_mul a)
    apply (ha.cexp.mul (hODE s hs)).congr_deriv
    simp only [W]
    ring
  have hcont : Continuous (fun s => W s * S s) := by
    dsimp [W]
    exact (by fun_prop : Continuous (fun s : ℝ => Complex.exp (a * (s : ℂ)))).mul hS
  have hFTC := integral_eq_sub_of_hasDerivAt hd (hcont.intervalIntegrable 0 t)
  change (∫ s in (0 : ℝ)..t, W s * S s) = W t * f t - W 0 * f 0 at hFTC
  have hW₀ : W 0 = 1 := by simp [W]
  have htrans (s : ℝ) : Complex.exp (-a * ((t : ℂ) - s)) * S s =
      Complex.exp (-a * (t : ℂ)) * (W s * S s) := by
    dsimp only [W]
    rw [← mul_assoc, ← Complex.exp_add]
    congr 2
    ring
  simp_rw [htrans]
  rw [intervalIntegral.integral_const_mul, hFTC, hW₀, one_mul, mul_sub]
  have hinv : Complex.exp (-a * (t : ℂ)) * W t = 1 := by
    dsimp only [W]
    rw [← Complex.exp_add, show -a * (t : ℂ) + a * (t : ℂ) = 0 by ring,
      Complex.exp_zero]
  rw [← mul_assoc, hinv, one_mul]
  ring

end Coelestis.Plasma
