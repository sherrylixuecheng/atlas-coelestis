import Coelestis.ChemicalEngineering.GraetzSturmOrthogonality
import Coelestis.ChemicalEngineering.GraetzRayleighTrial

/-! Scope-closed finite radial Graetz mode assembly for CE-10. -/

set_option autoImplicit false

namespace Coelestis.ChemicalEngineering

theorem graetz_finite_radial_scope_closed (R dR J : ℝ → ℝ) (lam : ℝ)
    (hR : Continuous R) (hdR : Continuous dR)
    (hRd : ∀ r ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt R (dR r) r)
    (hJ : ∀ r ∈ Set.uIcc (0 : ℝ) 1, J r = r * dR r)
    (hJd : ∀ r ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt J (-lam * graetzRadialWeight r * R r) r)
    (hJ₀ : J 0 = 0) (hR₁ : R 1 = 0)
    (hRayleigh : lam ^ 2 * (∫ r in (0 : ℝ)..1,
      graetzRadialWeight r * (1 - r ^ 2) ^ 2) ≤
      ∫ r in (0 : ℝ)..1, r * (-2 * r) ^ 2) :
    (∫ r in (0 : ℝ)..1, r * (dR r)^2) =
        lam * (∫ r in (0 : ℝ)..1, graetzRadialWeight r * (R r)^2) ∧
      lam ^ 2 ≤ 8 := by
  constructor
  · exact graetz_radial_energy R dR J lam hR hdR hRd hJ hJd hJ₀ hR₁
  · exact graetz_trial_eigenvalue_upper lam hRayleigh

end Coelestis.ChemicalEngineering
