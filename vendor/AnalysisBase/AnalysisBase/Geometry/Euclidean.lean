import Mathlib

/-!
# Euclidean coordinate conventions

This module contains the reusable Euclidean-cover coordinate types used by PDE
and transport modules, together with the coordinate unit vectors of `X d`.

`X d = Fin d → ℝ` carries the **sup (Pi) norm**, not the Euclidean norm; the
coordinate direction `coordinateDirection j = Pi.single j 1` therefore has norm
exactly `1` (`norm_coordinateDirection`).
-/

namespace Geometry

abbrev X (d : Nat) := Fin d -> Real

abbrev Phase (d : Nat) := Real × X d × X d

/-- The `j`-th coordinate unit vector of `X d`: the function that is `1` at `j`
and `0` elsewhere. -/
def coordinateDirection {d : ℕ} (j : Fin d) : X d := Pi.single j 1

/-- The coordinate direction is a unit vector for the sup norm of `X d`.

This is `Pi.norm_single` and gives the *equality* `‖e j‖ = 1`; the sources that
motivated this lemma only ever needed `≤ 1`. -/
@[simp]
theorem norm_coordinateDirection {d : ℕ} (j : Fin d) :
    ‖coordinateDirection (d := d) j‖ = 1 := by
  simp [coordinateDirection, Pi.norm_single]

end Geometry
