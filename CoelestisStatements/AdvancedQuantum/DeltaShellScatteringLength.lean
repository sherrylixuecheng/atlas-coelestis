import Mathlib

/-!
# QA-07 · Zero-energy scattering length of a delta shell

The regular zero-energy radial solution has unit interior slope and is
affine outside the shell. Continuity and the jump determine the exterior
intercept and slope. A finite scattering length exists away from the
threshold and the exterior profile is constant at threshold. This gives the zero-energy
matching datum, without the positive-energy phase or a general Levinson
argument.
-/

set_option autoImplicit false

namespace Coelestis.AdvancedQuantum

/-- Exact matching and the exterior zero in the zero-energy delta-shell problem. -/
theorem delta_shell_scattering_length (a g c d : ℝ)
    (hMatch : c * a + d = a) (hJump : c - 1 = -g * a) :
    c = 1 - g * a ∧ d = g * a ^ 2 ∧
      (c = 0 ↔ g * a = 1) ∧
      (c ≠ 0 → ∃! r : ℝ, c * r + d = 0) ∧
      (c ≠ 0 → c * (-g * a ^ 2 / (1 - g * a)) + d = 0) := by
  sorry

end Coelestis.AdvancedQuantum
