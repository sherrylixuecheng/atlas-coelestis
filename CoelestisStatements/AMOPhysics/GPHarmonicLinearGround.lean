import Mathlib

/-!
# AM-28 · Linear one-dimensional harmonic-trap minimum

Use oscillator units and zero interaction. For real continuously
differentiable amplitudes with square-integrable amplitude, derivative,
and position-weighted amplitude, integration by parts completes the
energy to the square of the annihilation operator plus half the mass.
The explicit normalized positive Gaussian is the unique nonnegative
normalized amplitude attaining the lower bound.
The nonlinear variational existence and regularity problem is separate.
-/

set_option autoImplicit false
open MeasureTheory

namespace Coelestis.AMOPhysics

noncomputable def gpLinearTrapEnergy (f df : ℝ → ℝ) : ℝ :=
  (∫ x : ℝ, (df x) ^ 2 + (x * f x) ^ 2) / 2

noncomputable def gpLinearTrapGaussian (x : ℝ) : ℝ :=
  (Real.sqrt (Real.sqrt Real.pi))⁻¹ * Real.exp (-(x ^ 2) / 2)

theorem gp_linear_trap_square (f df : ℝ → ℝ)
    (hf : ∀ x, HasDerivAt f (df x) x) (hdf : Continuous df)
    (hmass : Integrable (fun x => f x ^ 2))
    (hkin : Integrable (fun x => df x ^ 2))
    (htrap : Integrable (fun x => (x * f x) ^ 2)) :
    gpLinearTrapEnergy f df =
      (∫ x : ℝ, f x ^ 2) / 2 + (∫ x : ℝ, (df x + x * f x) ^ 2) / 2 := by
  sorry

theorem gp_linear_trap_lower_bound (f df : ℝ → ℝ)
    (hf : ∀ x, HasDerivAt f (df x) x) (hdf : Continuous df)
    (hmass : Integrable (fun x => f x ^ 2))
    (hkin : Integrable (fun x => df x ^ 2))
    (htrap : Integrable (fun x => (x * f x) ^ 2))
    (hNorm : (∫ x : ℝ, f x ^ 2) = 1) :
    1 / 2 ≤ gpLinearTrapEnergy f df := by
  sorry

theorem gp_linear_trap_gaussian_minimizer :
    (∀ x, 0 < gpLinearTrapGaussian x) ∧
    (∀ x, HasDerivAt gpLinearTrapGaussian (-x * gpLinearTrapGaussian x) x) ∧
    Continuous (fun x => -x * gpLinearTrapGaussian x) ∧
    Integrable (fun x => gpLinearTrapGaussian x ^ 2) ∧
    Integrable (fun x => (-x * gpLinearTrapGaussian x) ^ 2) ∧
    Integrable (fun x => (x * gpLinearTrapGaussian x) ^ 2) ∧
    (∫ x : ℝ, gpLinearTrapGaussian x ^ 2) = 1 ∧
    gpLinearTrapEnergy gpLinearTrapGaussian (fun x => -x * gpLinearTrapGaussian x) = 1 / 2 := by
  sorry

theorem gp_linear_trap_unique_nonnegative (f df : ℝ → ℝ)
    (hf : ∀ x, HasDerivAt f (df x) x) (hdf : Continuous df)
    (hmass : Integrable (fun x => f x ^ 2))
    (hkin : Integrable (fun x => df x ^ 2))
    (htrap : Integrable (fun x => (x * f x) ^ 2))
    (hNorm : (∫ x : ℝ, f x ^ 2) = 1) (hNonneg : ∀ x, 0 ≤ f x)
    (hMin : gpLinearTrapEnergy f df = 1 / 2) :
    f = gpLinearTrapGaussian := by
  sorry

end Coelestis.AMOPhysics
