import Coelestis.AMOPhysics.HeliumVariationalCharge

/-!
# Tests for the helium variational effective charge

* Known answer: the unscreened trial charge `ζ = Z = 2` gives `4 - 8 + 5/4 = -11/4` Hartree, above
  the optimum `-729/256`.
* Known answer: hydrogen-like `Z = 1` has optimum `ζ = 11/16`, energy `-121/256`.
* Non-vacuity: the variational hypothesis holds for the accurate helium ground-state energy
  `-2.903724` Hartree, so the bound theorem has a satisfiable premise.
-/

set_option autoImplicit false

namespace Coelestis.AMOPhysics

example : heliumTrialEnergy 2 2 = -(11 / 4) := by
  unfold heliumTrialEnergy; norm_num

example : heliumTrialEnergy 2 (27 / 16) < heliumTrialEnergy 2 2 := by
  unfold heliumTrialEnergy; norm_num

example : heliumTrialEnergy 1 (11 / 16) = -(121 / 256) := by
  have h := (helium_variational_charge 1).2.2
  norm_num at h ⊢
  exact h

/-- Non-vacuity witness for `helium_ground_energy_le`. -/
example : ∀ ζ : ℝ, 0 < ζ → (-2.903724 : ℝ) ≤ heliumTrialEnergy 2 ζ := fun ζ _ =>
  le_trans (by norm_num) (helium_effective_charge.2 ζ)

example : (-2.903724 : ℝ) ≤ -(729 / 256) :=
  helium_ground_energy_le fun ζ _ => le_trans (by norm_num) (helium_effective_charge.2 ζ)

end Coelestis.AMOPhysics
