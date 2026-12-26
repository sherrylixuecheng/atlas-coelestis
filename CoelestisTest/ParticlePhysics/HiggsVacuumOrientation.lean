import Coelestis.ParticlePhysics.HiggsVacuumOrientation

/-! PP-09 draft tests. Draft author: Claude Opus 5.6. Unbuilt. -/

set_option autoImplicit false
namespace Coelestis.ParticlePhysics.Test

-- Known answer at the usual orientation (0, 1): the neutral form is (g W³ − g' B)²/4.
example (g gp W3 B : ℝ) :
    4 * higgsKineticFormAt (higgsRealDoublet 0 0 1 0) g gp 0 0 W3 B = (g * W3 - gp * B) ^ 2 := by
  rw [higgs_kinetic_form_at]
  ring

-- The upper-component vacuum (1, 0) flips the relative sign: the photon is a different field.
example (g gp W3 B : ℝ) :
    4 * higgsKineticFormAt (higgsRealDoublet 1 0 0 0) g gp 0 0 W3 B = (g * W3 + gp * B) ^ 2 := by
  rw [higgs_kinetic_form_at]
  ring

-- Non-vacuity: N = 1 minimizes −2N + N².
example : (1 : ℝ) = 2 / (2 * 1) :=
  (higgs_minimum_fixes_masses (musq := 2) (lam := 1) (g := 0) (gp := 0) (N := 1)
    (by norm_num) (by norm_num) (fun t _ => by nlinarith [sq_nonneg (t - 1)])).1

end Coelestis.ParticlePhysics.Test
