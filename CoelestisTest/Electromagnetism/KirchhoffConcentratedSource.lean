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

end Coelestis.Electromagnetism
