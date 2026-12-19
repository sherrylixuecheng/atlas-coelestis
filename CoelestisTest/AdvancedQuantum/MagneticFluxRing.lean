import Coelestis.AdvancedQuantum.MagneticFluxRing
import Mathlib.Analysis.Calculus.Deriv.Pow

/-! # QA-40 witnesses for magnetic ring holonomy and mode energies -/

namespace CoelestisTest.AdvancedQuantum

open Coelestis.AdvancedQuantum MeasureTheory
open scoped Interval

/-- Half a flux quantum produces the opposite phase to zero flux. -/
example : abFluxPhase (1 / 2) = -1 := by
  rw [abFluxPhase]
  push_cast
  rw [show (2 * (Real.pi : ℂ) * (1 / 2)) * Complex.I = Real.pi * Complex.I by ring,
    Complex.exp_pi_mul_I]

/-- A nonconstant gauge with matching endpoint values satisfies the loop hypotheses. -/
example :
    abFluxPhase (∫ t in (0 : ℝ)..1, 1 / 2 + (2 * t - 1)) =
      abFluxPhase (∫ _t in (0 : ℝ)..1, 1 / 2) := by
  have hconst : Continuous (fun _t : ℝ => (1 / 2 : ℝ)) := continuous_const
  have hlinear : Continuous (fun t : ℝ => 2 * t - 1) := by fun_prop
  refine abFluxPhase_gauge (fun _ => 1 / 2) (fun t => t ^ 2 - t) (fun t => 2 * t - 1) 0 1
    (hconst.intervalIntegrable _ _) (hlinear.intervalIntegrable _ _) ?_ ?_
  · intro t _
    have hId : HasDerivAt (fun x : ℝ => x) 1 t := hasDerivAt_id t
    convert (hId.pow 2).sub hId using 1
    simp
  · norm_num

/-- The zero Fourier mode acquires energy one quarter at half a flux quantum. -/
example : abRingMomentum (1 / 2) (abRingMomentum (1 / 2) (abRingMode 0)) 0 = 1 / 4 := by
  rw [abRing_mode_energy]
  simp [abRingMode]
  norm_num

end CoelestisTest.AdvancedQuantum
