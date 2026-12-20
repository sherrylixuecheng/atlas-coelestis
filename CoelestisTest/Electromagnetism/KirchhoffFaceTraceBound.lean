import Coelestis.Electromagnetism.KirchhoffFaceTraceBound

/-!
# EL-10 · Tests for the Kirchhoff face trace bound

A separated face of the unit box with a zero field meets all the face-estimate
hypotheses. The trace bound is zero on that face.
-/

set_option autoImplicit false

namespace Coelestis.Electromagnetism

local notation "E3" => EuclideanSpace ℝ (Fin 3)

example :
    ‖kirchhoffBoxFace 1 (fun _ : E3 => (0 : ℂ)) 0 0 1 2 1‖ ≤
      kirchhoffFaceTraceBound 1 (fun _ : E3 => (0 : ℂ)) 0 0 1 2 1 :=
  norm_kirchhoffBoxFace_le_traceBound 1 _ 0 0 1 2 1 contDiff_const (by norm_num)

example :
    kirchhoffFaceTraceBound 1 (fun _ : E3 => (0 : ℂ)) 0 0 1 2 1 = 0 := by
  simp [kirchhoffFaceTraceBound, kirchhoffPartial3]

end Coelestis.Electromagnetism
