import Coelestis.AdvancedQuantum.ReverseCookGenerator

section

open Coelestis.AdvancedQuantum


open Filter MeasureTheory Set

/-- Free evolution compared with itself has a constant reverse orbit. -/
example (y : ℂ) : Cauchy (Filter.map (fun _ : ℝ => y) atTop) := by
  apply reverseCook_cauchy (fun _ => LinearIsometryEquiv.refl ℂ ℂ) y
    (fun _ => 0) 0 2
  · norm_num
  · exact aestronglyMeasurable_const
  · intro t _
    exact hasDerivAt_const t y
  · simp

end

/-! Known-answer checks for `ReverseCookGenerator`. -/

set_option autoImplicit false

namespace Coelestis.AdvancedQuantum

example (y : ℂ) (t : ℝ) :
    HasDerivAt (fun s => (reverseCookComparison (fun _ => LinearIsometryEquiv.refl ℂ ℂ)
      (fun _ => LinearIsometryEquiv.refl ℂ ℂ) s).symm y) 0 t := by
  simpa using reverseCook_generator_derivative (fun _ => LinearIsometryEquiv.refl ℂ ℂ)
    (fun _ => LinearIsometryEquiv.refl ℂ ℂ) 0 0 y t
    (by simpa using hasDerivAt_const t ((LinearIsometryEquiv.refl ℂ ℂ).toContinuousLinearEquiv.toContinuousLinearMap))
    (by simpa using hasDerivAt_const t y)

end Coelestis.AdvancedQuantum
