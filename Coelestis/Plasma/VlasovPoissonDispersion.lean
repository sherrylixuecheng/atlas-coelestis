import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

/-!
# PL-08 · Linear electrostatic Vlasov–Poisson dispersion in one velocity dimension

Use normal modes proportional to exp(i(kx − ωt)), with real k ≠ 0 and phase
speed c = ω/k off the real velocity axis. The Fourier-mode Vlasov equation
relates the distribution perturbation to the electric field times the
equilibrium derivative; the Fourier-mode Poisson equation supplies the integral
coupling. In the normalization below, the force and Poisson coupling constants
are absorbed into the coefficient α, allowed to be complex. Eliminating the perturbation gives
the dispersion relation. This ordinary real-axis integral applies for nonreal
phase speed. The Landau contour, analytic continuation and the initial-value
damping theorem are outside the statement.
-/

namespace Coelestis.Plasma

open MeasureTheory

/-- Solving the Fourier-mode Vlasov equation and substituting in Poisson gives
the self-consistent electrostatic dispersion relation. Here `D` is the
equilibrium velocity derivative, and `α` includes the wavenumber factors after
the two equations are normalized. -/
theorem vlasov_poisson_dispersion_of_nonzero_mode (D : ℝ → ℂ) (f : ℝ → ℂ)
    {c E α : ℂ} (hc : c.im ≠ 0) (hE : E ≠ 0)
    (hvlasov : ∀ v : ℝ, ((v : ℂ) - c) * f v = E * D v)
    (hpoisson : E = α * ∫ v, f v) :
    1 = α * ∫ v : ℝ, D v / ((v : ℂ) - c) := by
  have hden (v : ℝ) : (v : ℂ) - c ≠ 0 := by
    intro h
    apply hc
    have hh := congrArg Complex.im (sub_eq_zero.mp h)
    simpa using hh.symm
  have hf (v : ℝ) : f v = E * (D v / ((v : ℂ) - c)) := by
    rw [← mul_div_assoc]
    exact (eq_div_iff (hden v)).2 (by simpa [mul_comm] using hvlasov v)
  have hIntegral : (∫ v, f v) = E * ∫ v : ℝ, D v / ((v : ℂ) - c) :=
    (integral_congr_ae (Filter.Eventually.of_forall hf)).trans (integral_const_mul _ _)
  apply mul_left_cancel₀ hE
  calc
    E * 1 = E := mul_one E
    _ = E * (α * ∫ v : ℝ, D v / ((v : ℂ) - c)) := by
      calc
        E = α * (E * ∫ v : ℝ, D v / ((v : ℂ) - c)) := by rw [← hIntegral, ← hpoisson]
        _ = _ := by ring

end Coelestis.Plasma
