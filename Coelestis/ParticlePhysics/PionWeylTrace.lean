import Mathlib

/-!
# PP-16 · Helicity suppression from the two-component spin sum

Use the pion rest frame. The charged lepton and the massless neutrino
have opposite three-momenta of magnitude p. For a left-handed time current
the two spin-density blocks are E I + σ·k and p I − σ·k, up to simultaneous
reversal of k. Contracting them with the rest-frame pion momentum gives the
mass-squared suppression. The Weyl spin sums, the common weak coupling and
the two-body phase-space factor are physical inputs. No radiative corrections.
-/

set_option autoImplicit false
namespace Coelestis.ParticlePhysics

noncomputable def pionWeylBlock (e x y z : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(e : ℂ) + z, (x : ℂ) - Complex.I * y;
     (x : ℂ) + Complex.I * y, (e : ℂ) - z]

/-- The contraction M² tr[(E I + σ·k)(p I − σ·k)] is 2 M p m². -/
theorem pion_weyl_helicity (M m E p x y z : ℝ)
    (hrest : E + p = M) (hshell : E ^ 2 = p ^ 2 + m ^ 2)
    (hk : x ^ 2 + y ^ 2 + z ^ 2 = p ^ 2) :
    (M : ℂ) ^ 2 * Matrix.trace (pionWeylBlock E x y z * pionWeylBlock p (-x) (-y) (-z)) =
      ↑((2 * M * p * m ^ 2 : ℝ)) := by
  have hkin : M * (E - p) = m ^ 2 := by rw [← hrest]; nlinarith
  have hkin' : (M : ℂ) * (E - p) = (m : ℂ) ^ 2 := by exact_mod_cast hkin
  have hk' : (x : ℂ) ^ 2 + (y : ℂ) ^ 2 + (z : ℂ) ^ 2 = (p : ℂ) ^ 2 := by exact_mod_cast hk
  simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two, pionWeylBlock]
  push_cast
  linear_combination 2 * (M : ℂ) * p * hkin' - 2 * (M : ℂ) ^ 2 * hk' +
    2 * (M : ℂ) ^ 2 * (y : ℂ) ^ 2 * Complex.I_sq

end Coelestis.ParticlePhysics
