import Coelestis.SoftMatter.PhantomRubberModes

set_option autoImplicit false

namespace CoelestisTest.SoftMatter

open Coelestis.SoftMatter

private def loopEnd : Fin 3 → Unit := fun _ => ()

/-- Three loop strands at one junction have three elastic cycle modes. -/
example : (Module.finrank ℝ ((Fin 3 → ℝ) ⧸
    (phantomJunctionDifference loopEnd loopEnd).range) : ℝ) / 3 = 1 := by
  have h := phantomShearModulus_finite loopEnd loopEnd ()
    (fun j => by cases j; exact .refl ()) 6 1 3
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at h ⊢
  exact h

end CoelestisTest.SoftMatter
