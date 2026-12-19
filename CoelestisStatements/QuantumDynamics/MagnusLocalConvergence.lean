import CoelestisStatements.QuantumDynamics.DysonAbsoluteConvergence
import Mathlib.Analysis.Normed.Algebra.Logarithm

/-!
# Noncommuting local Magnus convergence (QD-11)

At fixed observation time, introduce a complex coupling multiplying the generator.
The coefficients of the logarithm of the Dyson series are defined by composing
the logarithm and Dyson power series. Absolute convergence follows when the
coupling magnitude times the integrated generator norm is below `log 2`.
The factorial Dyson majorant gives a geometric majorant after summing over
all compositions of the coefficient degrees. See Blanes, Casas, Oteo and Ros
(2009), §2.7.2 and §2.7.3, doi:10.1016/j.physrep.2008.11.001.
The larger operator-norm convergence bound π and the time-dependent
differential equation for the summed evolution are outside this module.
-/

namespace Coelestis.QuantumDynamics

set_option autoImplicit false

open scoped ENNReal NNReal Nat
open FormalMultilinearSeries MeasureTheory Filter Topology

variable {B : Type*} [NormedRing B] [NormedAlgebra ℂ B]
  [CompleteSpace B] [NormOneClass B]

/-- The integrated norm of the continuous generator from zero to the observation time. -/
noncomputable def magnusIntegratedNorm (A : ℝ → B) (t : ℝ) : ℝ :=
  ∫ s in 0..t, ‖A s‖

omit [CompleteSpace B] in
/-- The factorial majorant for an ordered Dyson coefficient uses the integral
of the instantaneous norm. -/
theorem dysonOrderedTerm_norm_le_integrated (A : ℝ → B) (hA : Continuous A) (n : ℕ)
    (t : ℝ) (ht : 0 ≤ t) :
    ‖dysonOrderedTerm A n t‖ ≤ magnusIntegratedNorm A t ^ n / (n ! : ℝ) := by
  sorry

/-- The power series of the ordered evolution in a scalar coupling, with its
constant term removed. -/
noncomputable def dysonCouplingIncrement (A : ℝ → B) (t : ℝ) :
    FormalMultilinearSeries ℂ ℂ B := fun n =>
  ContinuousMultilinearMap.mkPiRing ℂ (Fin n) (if n = 0 then 0 else dysonOrderedTerm A n t)

/-- The Magnus expansion as the formal logarithm of the ordered series. -/
noncomputable def magnusCouplingSeries (A : ℝ → B) (t : ℝ) :
    FormalMultilinearSeries ℂ ℂ B :=
  (NormedSpace.logSeries ℂ B).comp (dysonCouplingIncrement A t)

omit [CompleteSpace B] in
/-- The absolute Magnus convergence radius contains every nonnegative coupling
radius whose product with the integrated generator norm is below `log 2`. -/
theorem magnusCouplingSeries_radius_ge (A : ℝ → B) (hA : Continuous A)
    (t : ℝ) (ht : 0 ≤ t) (r : ℝ≥0)
    (hr : (r : ℝ) * magnusIntegratedNorm A t < Real.log 2) :
    (r : ℝ≥0∞) ≤ (magnusCouplingSeries A t).radius := by
  sorry

/-- The formal Magnus series is the Taylor expansion of the logarithm of the
ordered Dyson series in a neighborhood of zero coupling. -/
theorem hasFPowerSeriesAt_magnusCouplingSeries (A : ℝ → B) (hA : Continuous A)
    (t : ℝ) (ht : 0 ≤ t) :
    HasFPowerSeriesAt (fun z => NormedSpace.log (1 + (dysonCouplingIncrement A t).sum z))
      (magnusCouplingSeries A t) 0 := by
  sorry

omit [CompleteSpace B] in
/-- Inside the `log 2` bound, the Magnus coefficients are absolutely summable. -/
theorem summable_norm_magnusCouplingSeries (A : ℝ → B) (hA : Continuous A)
    (t : ℝ) (ht : 0 ≤ t) (z : ℂ)
    (hz : ‖z‖ * magnusIntegratedNorm A t < Real.log 2) :
    Summable fun n => ‖magnusCouplingSeries A t n (fun _ => z)‖ := by
  sorry

/-- The convergent Magnus series sums to the logarithm of the ordered Dyson
series throughout every positive disk satisfying the `log 2` bound. -/
theorem hasFPowerSeriesOnBall_magnusCouplingSeries (A : ℝ → B) (hA : Continuous A)
    (t : ℝ) (ht : 0 ≤ t) (r : ℝ≥0) (hrPos : 0 < r)
    (hr : (r : ℝ) * magnusIntegratedNorm A t < Real.log 2) :
    HasFPowerSeriesOnBall (fun z => NormedSpace.log (1 + (dysonCouplingIncrement A t).sum z))
      (magnusCouplingSeries A t) 0 r := by
  sorry

omit [CompleteSpace B] [NormOneClass B] in
/-- The linear coefficient of the logarithm retains the first ordered integral. -/
theorem magnusCouplingSeries_first (A : ℝ → B) (t : ℝ) (z : ℂ) :
    magnusCouplingSeries A t 1 (fun _ => z) = z • (∫ s in 0..t, A s) := by
  sorry

end Coelestis.QuantumDynamics
