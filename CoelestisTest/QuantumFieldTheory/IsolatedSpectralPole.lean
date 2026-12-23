import Coelestis.QuantumFieldTheory.IsolatedSpectralPole

/-!
# Tests for the isolated spectral pole

Non-vacuity: a unit atom at `m = 0` plus a continuum stand-in `δ₃` (a point mass at
mass-square `3`) has gap `δ = 1`, and `z = 1/2` lies in the punctured half-gap ball, so
`scalarSpectralResolvent_isolated_pole` applies. Known answer: the resolvent of `δ₁` at `2`
is `1`.
-/

set_option autoImplicit false

open MeasureTheory
open scoped ENNReal

namespace Coelestis.QuantumFieldTheory

/-- Known answer: `∫ (2 - s)⁻¹ dδ₁(s) = 1`. -/
example : scalarSpectralResolvent (Measure.dirac 1) 2 = 1 := by
  norm_num [scalarSpectralResolvent]

/-- Non-vacuity: all hypotheses hold for atom `δ₀`, remainder `δ₃`, gap `1`, `z = 1/2`. -/
example :
    ‖(((1 / 2 : ℝ) : ℂ) - ((0 : ℝ) : ℂ)) *
        scalarSpectralResolvent ((1 : ℝ≥0∞) • Measure.dirac (0 : ℝ) + Measure.dirac 3)
          ((1 / 2 : ℝ) : ℂ) - (((1 : ℝ≥0∞).toReal : ℝ) : ℂ)‖ ≤
      ‖((1 / 2 : ℝ) : ℂ) - ((0 : ℝ) : ℂ)‖ * (2 / 1 * (Measure.dirac (3 : ℝ)).real Set.univ) :=
  scalarSpectralResolvent_isolated_pole (Measure.dirac 3) 0 1 1 ENNReal.one_ne_top one_pos
    (by
      rw [ae_dirac_eq]
      exact Filter.eventually_pure.2 (by norm_num [abs_of_pos]))
    ((1 / 2 : ℝ) : ℂ)
    (by
      rw [Ne, Complex.ofReal_inj]
      norm_num)
    (by
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, sub_zero,
        abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] <;>
      norm_num)

end Coelestis.QuantumFieldTheory
