import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic

/-!
# SS-17 · Primitive twofold screw as a nonsymmorphic obstruction

Take a unit primitive translation lattice in Cartesian coordinates. The
rotation part is a half-turn about the third axis, and the screw translates
by one half of its axial primitive period. Every lattice-translated lift of
this half-turn therefore squares to an odd integral axial translation.
No lift in this coset can have order two, obstructing a splitting over the
half-turn subgroup. This covers one screw coset and does not enumerate or
classify the three-dimensional crystallographic groups.
-/

namespace Coelestis.SolidState

/-- Compose the primitive twofold screw with an integral lattice translation. -/
noncomputable def primitiveTwofoldScrew (u : Fin 3 → ℤ) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![(u 0 : ℝ) - x 0, (u 1 : ℝ) - x 1, x 2 + (u 2 : ℝ) + 1 / 2]

/-- The square of a lift in the screw coset is an odd axial translation. -/
theorem primitive_twofold_screw_square (u : Fin 3 → ℤ) (x : Fin 3 → ℝ) :
    primitiveTwofoldScrew u (primitiveTwofoldScrew u x) =
      ![x 0, x 1, x 2 + ((2 * u 2 + 1 : ℤ) : ℝ)] := by
  ext i
  fin_cases i <;> simp [primitiveTwofoldScrew]
  ring

/-- No lift in the primitive screw coset acts as an involution. -/
theorem primitive_twofold_screw_no_involutive_lift (u : Fin 3 → ℤ) :
    ¬ Function.Involutive (primitiveTwofoldScrew u) := by
  intro h
  have hh := congrFun (h (0 : Fin 3 → ℝ)) (2 : Fin 3)
  rw [primitive_twofold_screw_square] at hh
  have he : ((2 * u 2 + 1 : ℤ) : ℝ) = 0 := by
    push_cast at hh
    simpa using hh
  have hz : 2 * u 2 + 1 = 0 := by exact_mod_cast he
  omega

end Coelestis.SolidState
