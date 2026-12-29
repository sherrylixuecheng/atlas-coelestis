import CoelestisStatements.Plasma.VlasovChargedEnergyExhaustion

/-! # PL-107 · Vacuum witness and known Coulomb energy values -/

set_option autoImplicit false

open Filter MeasureTheory

namespace Coelestis.Plasma

private theorem vacuumPotential :
    vlasovCoulombPotentialOfDensity (fun _ => 0) = fun _ => 0 := by
  funext x
  simp [vlasovCoulombPotentialOfDensity]

private theorem vacuumField :
    vlasovCoulombFieldOfDensity (fun _ => 0) = fun _ => 0 := by
  funext x
  simp [vlasovCoulombFieldOfDensity]

example :
    Integrable (fun x => ‖vlasovCoulombFieldOfDensity (fun _ => 0) x‖ ^ 2) ∧
      (∫ x, ‖vlasovCoulombFieldOfDensity (fun _ => 0) x‖ ^ 2) = 0 := by
  have h := vlasov_compact_charge_coulomb_energy (fun _ => 0) 1 zero_le_one
    (by simp) (.of_forall fun _ _ => rfl)
    (by rw [vacuumPotential]; exact contDiff_const) (by rw [vacuumField]; exact contDiff_const)
    (by simp [vacuumPotential, vacuumField]) (by simp [vacuumField])
  exact ⟨h.2.1, by simpa using h.2.2⟩

example :
    (∫ x, vlasovCoulombPotentialOfDensity (fun _ => 0) x * (0 : ℝ)) = 0 := by
  simp

end Coelestis.Plasma
