import CoelestisStatements.NuclearPhysics.GamowPeak
import Mathlib
set_option autoImplicit false
namespace Coelestis.NuclearPhysics
theorem gamow_parent_peak_assembly {kT EG E : ℝ} (hTemp : 0 < kT) (hGamow : 0 < EG)
    (hE : 0 < E) (hNe : E ≠ gamowPeakEnergy kT EG) :
    0 < gamowPeakEnergy kT EG ∧
      gamowIntegrand kT EG E < gamowIntegrand kT EG (gamowPeakEnergy kT EG) := by
  exact ⟨gamowPeakEnergy_pos hTemp hGamow,
    gamow_peak_unique_max hTemp hGamow hE hNe⟩
end Coelestis.NuclearPhysics
