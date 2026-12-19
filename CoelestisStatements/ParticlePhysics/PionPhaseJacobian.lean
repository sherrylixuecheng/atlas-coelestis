import Mathlib

/-!
# PP-18 · Two-body radial shell Jacobian in the pion rest frame

One outgoing particle has mass m and the other is massless.
The radial energy constraint has derivative M/E at the physical root.
Combining its reciprocal with the two radial state weights yields
the factor p/(4M) before angular integration and common constants.
This derives the Jacobian separately from the weak spin sum.
-/

set_option autoImplicit false

namespace Coelestis.ParticlePhysics

noncomputable def pionRadialEnergy (m p : ℝ) : ℝ :=
  Real.sqrt (m ^ 2 + p ^ 2) + p

theorem pion_radial_shell (M m p : ℝ) (hM : 0 < M) (hp : 0 < p)
    (hshell : pionRadialEnergy m p = M) :
    HasDerivAt (pionRadialEnergy m) (M / Real.sqrt (m ^ 2 + p ^ 2)) p ∧
      p ^ 2 / (4 * Real.sqrt (m ^ 2 + p ^ 2) * p) /
        (M / Real.sqrt (m ^ 2 + p ^ 2)) = p / (4 * M) := by
  sorry
theorem pion_radial_shell_root (M m p : ℝ) (hM : 0 < M)
    (hshell : pionRadialEnergy m p = M) : p = (M ^ 2 - m ^ 2) / (2 * M) := by
  sorry
end Coelestis.ParticlePhysics
