import Coelestis.Electromagnetism.KirchhoffConcentratedSource

/-! EL-10 test for a unit source concentrated at a single point. -/

namespace Coelestis.Electromagnetism

open Filter MeasureTheory
open scoped Topology

example :
    Tendsto (fun _ : ℕ => ∫ x, ((x : ℝ) : ℂ) ∂Measure.dirac 2) atTop (𝓝 (2 : ℂ)) := by
  have h := kirchhoff_concentrated_source_limit (2 : ℝ) (fun x => (x : ℂ))
    Complex.continuous_ofReal.continuousAt (fun _ => Measure.dirac 2) (fun _ => inferInstance)
    (fun _ => 0) tendsto_const_nhds
    (fun _ => by simp)
    (fun _ => integrable_dirac (by simp))
  simpa using h

/-- Non-degenerate concentration: Dirac sources at the moving points `2 + 1/(n+1)` (radius
`r n = 1/(n+1)` about `x₀ = 2`) and the non-constant field `u x = x²`: the theorem gives that
the averages `(2 + 1/(n+1))²` converge to `u 2 = 4`. -/
example :
    Tendsto (fun n : ℕ => ∫ x, (((x : ℝ) ^ 2 : ℝ) : ℂ) ∂Measure.dirac (2 + 1 / ((n : ℝ) + 1)))
      atTop (𝓝 (4 : ℂ)) := by
  have h := kirchhoff_concentrated_source_limit (2 : ℝ) (fun x => ((x ^ 2 : ℝ) : ℂ))
    (Complex.continuous_ofReal.comp (continuous_pow 2)).continuousAt
    (fun n => Measure.dirac (2 + 1 / ((n : ℝ) + 1))) (fun _ => inferInstance)
    (fun n => 1 / ((n : ℝ) + 1)) tendsto_one_div_add_atTop_nhds_zero_nat
    (fun n => by
      rw [ae_dirac_eq, Filter.eventually_pure, Real.dist_eq, add_sub_cancel_left,
        abs_of_pos (by positivity)])
    (fun _ => integrable_dirac (by simp))
  convert h using 2
  push_cast
  norm_num

end Coelestis.Electromagnetism
