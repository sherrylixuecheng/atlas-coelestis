import CoelestisStatements.ParticlePhysics.SU2FourModePfaffian

/-!
# PP-14 · Kernel of the coupled skew crossing

For the oriented four-mode real skew family with a nonsingular regular
pair, solve the first two rows for the regular coordinates. Substitution
shows that the remaining two kernel constraints are exactly the signed
Schur coefficient times the crossing coordinates. A Pfaffian zero thus
gives a genuine two-parameter kernel even with nonzero coupling. This
finite calculation leaves the reduction of the continuum Dirac family
and its mod-two index open.
-/

set_option autoImplicit false

open Matrix
open scoped Matrix

namespace Coelestis.ParticlePhysics

/-- Solve the regular coordinates of a kernel vector in terms of the crossing pair. -/
theorem su2_coupled_kernel_iff (r a b c d s : ℝ) (hr : r ≠ 0) (v : Fin 4 → ℝ) :
    su2FourModeMatrix r a b c d s *ᵥ v = 0 ↔
      v 0 = (c * v 2 + d * v 3) / r ∧
      v 1 = -(a * v 2 + b * v 3) / r ∧
      (s - (a * d - b * c) / r) * v 2 = 0 ∧
      (s - (a * d - b * c) / r) * v 3 = 0 := by
  sorry

/-- The Pfaffian zero is equivalent to existence of a nonzero zero mode. -/
theorem su2_coupled_pfaffian_zero_iff (r a b c d s : ℝ) (hr : r ≠ 0) :
    su2PfaffianFour (su2FourModeMatrix r a b c d s) = 0 ↔
      ∃ v : Fin 4 → ℝ, v ≠ 0 ∧ su2FourModeMatrix r a b c d s *ᵥ v = 0 := by
  sorry

end Coelestis.ParticlePhysics
