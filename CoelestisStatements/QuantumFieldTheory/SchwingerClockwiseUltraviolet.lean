import CoelestisStatements.QuantumFieldTheory.SchwingerClockwiseContour

/-!
# Removal of the spinor proper-time lower cutoff

The complex exponential Taylor estimates control the subtracted
hyperbolic factor on a disk around zero. Along positive real proper time
this yields a bound linear in proper time, uniform through the clockwise
field boundary. The omitted interval therefore has a quadratic bound in
the lower cutoff. It can be removed together with the field rotation.

Dunne, arXiv:hep-th/0406216, Eqs. (1.18) and (1.23)–(1.25).
Catalogue parent QF-25. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Complex Filter MeasureTheory Set
open scoped Topology Interval

namespace Coelestis.QuantumFieldTheory

/-- The vacuum and charge subtractions leave a quartic remainder
uniformly on a complex disk around zero. -/
theorem schwinger_complex_heat_subtraction_bound (z : ℂ) (hz : ‖z‖ ≤ 1 / 2) (hz0 : z ≠ 0) :
    ‖z * Complex.cosh z / Complex.sinh z - 1 - z ^ 2 / 3‖ ≤
      12 * ‖z‖ ^ 4 := by
  sorry

/-- The discarded interval is quadratic in its width uniformly for
clockwise parameters in `[0,1]`. -/
theorem schwinger_clockwise_lower_interval_bound (b m cutoff ε : ℝ) (hb : 0 < b)
    (hε : 0 ≤ ε) (hε₁ : ε ≤ 1) (hCutoff : 0 ≤ cutoff) (hCutoffa : cutoff ≤ 1 / (2 * (1 + b))) :
    ‖∫ x in 0..cutoff, schwingerMagneticProperTimeKernel
        ((ε : ℂ) - (b : ℂ) * Complex.I) m (x : ℂ)‖ ≤
      (12 * (1 + b) ^ 4 / (8 * Real.pi ^ 2)) * cutoff ^ 2 := by
  sorry

/-- At each positive clockwise parameter the subtracted kernel is
absolutely integrable on the entire positive real axis. -/
theorem schwinger_clockwise_full_real_integrable (b m ε : ℝ) (hm : 0 < m) (hε : 0 < ε) :
    IntegrableOn (fun x : ℝ => schwingerMagneticProperTimeKernel
      ((ε : ℂ) - (b : ℂ) * Complex.I) m (x : ℂ)) (Set.Ioi 0) := by
  sorry

/-- The clockwise boundary of the full positive-real-axis integral
recovers twice the causal imaginary density. -/
theorem schwinger_clockwise_full_decay (b m : ℝ) (hb : 0 < b) (hm : 0 < m) :
    Tendsto (fun ε => 2 * (schwingerClockwiseInfiniteIntegral b m 0 ε).im)
      (𝓝[>] (0 : ℝ)) (𝓝 (schwingerCausalProperTimeDecay b m 0)) := by
  sorry

/-- Small nonnegative lower cutoffs can be removed jointly with the
positive clockwise rotation parameter. -/
theorem schwinger_clockwise_joint_lower_cutoff (b m : ℝ) (hb : 0 < b) (hm : 0 < m) :
    Tendsto (fun v : ℝ × ℝ => 2 * (schwingerClockwiseInfiniteIntegral b m v.2 v.1).im)
      ((𝓝[>] (0 : ℝ)) ×ˢ (𝓝[≥] (0 : ℝ))) (𝓝 (schwingerCausalProperTimeDecay b m 0)) := by
  sorry

end Coelestis.QuantumFieldTheory
