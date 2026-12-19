import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# A finite spatial isotropy test for the FLRW metric block (AC-23)

In an adapted tetrad, two spatial half-turns eliminate mixed and
off-diagonal spatial entries. The cyclic spatial rotation equalizes
the three spatial diagonal entries. The argument uses finite rotations,
not infinitesimal Killing fields.
-/

set_option autoImplicit false

namespace Coelestis.Astrophysics

open Matrix

/-- Two half-turns and a cyclic rotation force the pointwise FLRW metric block shape. -/
theorem finite_rotation_metric_isotropy (g : Matrix (Fin 4) (Fin 4) ℝ)
    (hRx : let D : Matrix (Fin 4) (Fin 4) ℝ := diagonal ![1, 1, -1, -1]; D * g * D = g)
    (hRy : let D : Matrix (Fin 4) (Fin 4) ℝ := diagonal ![1, -1, 1, -1]; D * g * D = g)
    (hCycle : ∀ i j : Fin 4, g (![0, 2, 3, 1] i) (![0, 2, 3, 1] j) = g i j) :
    g = diagonal ![g 0 0, g 1 1, g 1 1, g 1 1] := by
  sorry

end Coelestis.Astrophysics
