import PhyslibAlpha.ClassicalFieldTheory.WaveEquation.Kirchhoff.Propagator
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic

/-!
# Initial velocity of the Kirchhoff propagator (EL-52)

For continuous initial velocity, the spherical average is continuous at
radius zero and equals the initial velocity there. The real time derivative
of the sine propagator at zero is therefore the given initial velocity,
without differentiating the initial datum in space.
-/

set_option autoImplicit false

namespace Coelestis.Electromagnetism

open WaveEquation.Kirchhoff MeasureTheory Sphere3 Filter Set
open scoped Topology

/-- The three-dimensional Kirchhoff operator recovers continuous initial velocity pointwise. -/
theorem kirchhoff_propagator_initial_velocity (c : ℝ) (f : Space 3 → ℂ)
    (hf : Continuous f) (x : Space 3) :
    HasDerivAt (fun t : ℝ => wavePropagator c t f x) (f x) 0 := by
  let A := fun t : ℝ => sphericalMean (c * t) f x
  have hCont : Continuous A := by
    have hC : Continuous (Function.uncurry (fun t (n : Sph) => f (x + (c * t) • n.1))) := by
      fun_prop
    have h := continuous_parametric_integral_of_continuous (μ := sphereMeasure) hC
      (s := univ) isCompact_univ
    simpa only [A, sphericalMean, sphericalIntegral, Pi.mul_def] using
      (continuous_const.mul (by simpa using h) :
        Continuous (fun t : ℝ =>
          ((1 / (4 * Real.pi) : ℝ) : ℂ) * ∫ n : Sph, f (x + (c * t) • n.1) ∂sphereMeasure))
  have h₀ : A 0 = f x := by
    simp only [A, sphericalMean, sphericalIntegral, mul_zero, zero_smul, add_zero, integral_const]
    rw [Measure.real, sphereMeasure_univ, ENNReal.toReal_ofReal (by positivity)]
    have hPi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    simp only [Complex.real_smul]
    push_cast
    field_simp
  have hProp (t : ℝ) : wavePropagator c t f x = (t : ℂ) * A t := by
    unfold wavePropagator A sphericalMean
    push_cast
    ring
  have hLim := (hCont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℝ)))
  rw [h₀] at hLim
  apply hasDerivAt_iff_tendsto_slope_zero.mpr
  refine hLim.congr' ?_
  filter_upwards [self_mem_nhdsWithin (s := ({0}ᶜ : Set ℝ))] with t ht
  have ht' : t ≠ 0 := ht
  rw [zero_add, hProp, hProp, Complex.ofReal_zero, zero_mul, sub_zero, Complex.real_smul,
    Complex.ofReal_inv, ← mul_assoc, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr ht'), one_mul]

end Coelestis.Electromagnetism
