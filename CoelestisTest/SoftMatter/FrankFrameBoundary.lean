import Coelestis.SoftMatter.FrankFrameBoundary

/-! PS-15 · Constant director fields have zero flux on a nondegenerate box. -/

set_option autoImplicit false
open MeasureTheory Set

namespace Coelestis.SoftMatter

example :
    (∫ x in Icc (0 : Fin 3 → ℝ) (1 : Fin 3 → ℝ),
      frankSaddleDensity (0 : Matrix (Fin 3) (Fin 3) ℝ)) = 0 := by
  have h := frank_saddleSplay_box_flux
    (0 : Fin 3 → ℝ) 1 (by norm_num) (fun _ => Pi.single 2 1) (fun _ => 0)
    (fun _ _ => 0) (fun _ _ _ => 0)
    (fun _ _ => hasFDerivAt_const _ _)
    (fun _ _ _ => hasFDerivAt_const _ _)
    (by simp) (by simp)
    (by simp [frankSaddleDensity])
  simpa [frankSaddleSplayCurrent, Matrix.zero_apply] using h

end Coelestis.SoftMatter
