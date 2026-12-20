import Coelestis.Electromagnetism.CherenkovScopeClosed

/-! EL-45 · Direct tests for the scope-closed prescribed-track assembly. -/

set_option autoImplicit false
namespace CoelestisTest.Electromagnetism

open Coelestis.Electromagnetism Filter
open scoped Topology

example :
    (∀ T : ℝ, 0 ≤ T →
      Tendsto (fun R => cherenkovGreenSpherePower 1 1 1 (2 / 1) 2 T R /
        (2 * 2 * T)) atTop
        (𝓝 (cherenkovTrackSpectrumPerLength 1 1 1 (2 / 1) 2 T))) ∧
    Tendsto (fun T => cherenkovTrackSpectrumPerLength 1 1 1 (2 / 1) 2 T) atTop
      (𝓝 (if (1 : ℝ) < 2 * 2 then frankTamm 1 1 1 2 1 2 else 0)) := by
  simpa using cherenkov_scope_closed_energy_spectrum 1 1 1 2 1 2
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

end CoelestisTest.Electromagnetism
