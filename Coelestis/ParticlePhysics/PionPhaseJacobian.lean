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
  have hs : 0 < m ^ 2 + p ^ 2 := by positivity
  have hE := Real.sqrt_pos.2 hs
  constructor
  · have hin : HasDerivAt (fun x : ℝ => m ^ 2 + x ^ 2) (2 * p) p := by
      simpa using (hasDerivAt_pow 2 p).const_add (m ^ 2)
    have hd := ((Real.hasDerivAt_sqrt hs.ne').comp p hin).add (hasDerivAt_id p)
    change HasDerivAt (pionRadialEnergy m)
      (1 / (2 * Real.sqrt (m ^ 2 + p ^ 2)) * (2 * p) + 1) p at hd
    apply hd.congr_deriv
    change Real.sqrt (m ^ 2 + p ^ 2) + p = M at hshell
    rw [← hshell]
    field_simp [hE.ne'] <;> ring
  · field_simp [hM.ne', hp.ne', hE.ne'] <;> ring

theorem pion_radial_shell_root (M m p : ℝ) (hM : 0 < M)
    (hshell : pionRadialEnergy m p = M) : p = (M ^ 2 - m ^ 2) / (2 * M) := by
  change Real.sqrt (m ^ 2 + p ^ 2) + p = M at hshell
  have hsq : (M - p) ^ 2 = m ^ 2 + p ^ 2 := by
    rw [show M - p = Real.sqrt (m ^ 2 + p ^ 2) by linarith, Real.sq_sqrt (by positivity)]
  apply (eq_div_iff (by positivity : 2 * M ≠ 0)).2
  nlinarith

end Coelestis.ParticlePhysics
