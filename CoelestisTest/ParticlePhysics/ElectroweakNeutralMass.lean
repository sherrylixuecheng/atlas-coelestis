import Coelestis.ParticlePhysics.ElectroweakNeutralMass
import Mathlib.Tactic.NormNum

open Coelestis.ParticlePhysics

open Matrix

example : electroweakNeutralMassSq 2 1 1 *ᵥ ![1, 1] = 0 :=
  (electroweak_neutral_modes 2 1 1).1

example : electroweakNeutralMassSq 2 1 1 *ᵥ ![1, -1] =
    (2 : ℝ) • (![1, -1] : Fin 2 → ℝ) := by
  have h := (electroweak_neutral_modes 2 1 1).2
  norm_num at h ⊢
  exact h

/-!
## Tests: the Higgs-kinetic derivation

Known answer: with `v = 2`, `g = 1` and only `W¹ = 1` switched on, the kinetic term is
`(4/8)·1 = 1/2`. Non-vacuity: the photon direction `(W³, B) = (g', g)` is a genuine zero of the
neutral part, while the Z direction `(g, -g') = (1, -1)` at `v = 2`, `g = g' = 1` gives
`(4/8)·(1+1)² = 2`, so the form is not identically zero.
-/

namespace Coelestis.ParticlePhysics.Test

open Coelestis.ParticlePhysics Matrix

example : higgsKineticMassForm 2 1 1 1 0 0 0 = 1 / 2 := by
  rw [higgs_kinetic_mass_form]; norm_num

example : higgsKineticMassForm 246 (65 / 100) (35 / 100) 0 0 (35 / 100) (65 / 100) = 0 := by
  rw [higgs_kinetic_mass_form]; norm_num

example : higgsKineticMassForm 2 1 1 0 0 1 (-1) = 2 := by
  rw [higgs_kinetic_mass_form]; norm_num

example : (∀ W1 W2 W3 B : ℝ, higgsKineticMassForm 2 1 1 W1 W2 W3 B =
      1 / 2 * ((2 : ℝ) ^ 2 * 1 ^ 2 / 4) * (W1 ^ 2 + W2 ^ 2) +
        1 / 2 * (![W3, B] ⬝ᵥ (electroweakNeutralMassSq 2 1 1 *ᵥ ![W3, B]))) :=
  (electroweak_masses_from_higgs_kinetic 2 (gp := 1) one_pos).1

end Coelestis.ParticlePhysics.Test
