import Coelestis.Plasma.VlasovUnregularizedFieldMoment

/-!
# PL-15 · Velocity regularization limit test

A mass-two measure concentrated at velocity three has second moment eighteen.
The finite regularization adds exactly twice the square of the regularizer.
-/

set_option autoImplicit false

open Filter MeasureTheory
open scoped Topology

namespace Coelestis.Plasma

example (ε : ℝ) :
    (∫ v : ℝ, (Real.sqrt (ε ^ 2 + v ^ 2)) ^ 2 * 2 ∂(Measure.dirac 3)) = 18 + 2 * ε ^ 2 := by
  rw [integral_dirac, Real.sq_sqrt (by positivity)]
  ring

example :
    Tendsto (fun ε : ℝ => ∫ v : ℝ, (Real.sqrt (ε ^ 2 + v ^ 2)) ^ 2 * 2 ∂(Measure.dirac 3))
      (𝓝 0) (𝓝 18) := by
  have hdom : Integrable (fun v : ℝ => (Real.sqrt (1 + v ^ 2)) ^ 2 * 2) (Measure.dirac 3) := by
    have hbase : Integrable (fun _ : ℝ => (Real.sqrt (1 + (3 : ℝ) ^ 2)) ^ 2 * 2)
        (Measure.dirac 3) := integrable_const _
    refine hbase.congr ?_
    filter_upwards [ae_eq_dirac (a := (3 : ℝ)) (fun v : ℝ => v)] with v hv
    change v = 3 at hv
    rw [hv]
  have h := vlasov_regularized_moment_tendsto_zero (Measure.dirac (3 : ℝ))
    (fun v : ℝ => v ^ 2) (fun _ : ℝ => 2) 2 (by fun_prop) measurable_const
    (fun _ => by norm_num) hdom
  have hvalue : (∫ v : ℝ, (Real.sqrt (v ^ 2)) ^ 2 * 2 ∂(Measure.dirac 3)) = 18 := by
    rw [integral_dirac, Real.sq_sqrt (sq_nonneg _)]
    norm_num
  rwa [hvalue] at h

end Coelestis.Plasma
