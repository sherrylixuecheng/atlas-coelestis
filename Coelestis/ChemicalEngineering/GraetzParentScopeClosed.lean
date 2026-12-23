import Coelestis.ChemicalEngineering.GraetzFiniteRadialScopeClosed
import Coelestis.ChemicalEngineering.GraetzSturmOrthogonality

/-! Fixed finite-radial contract for CE-10, re-exported as the parent theorem. -/
set_option autoImplicit false
namespace Coelestis.ChemicalEngineering

theorem graetz_parent_scope_closed (R dR J : ℝ → ℝ) (lam : ℝ)
    (hR : Continuous R) (hdR : Continuous dR)
    (hRd : ∀ r ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt R (dR r) r)
    (hJ : ∀ r ∈ Set.uIcc (0 : ℝ) 1, J r = r * dR r)
    (hJd : ∀ r ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt J (-lam * graetzRadialWeight r * R r) r)
    (hJ₀ : J 0 = 0) (hR₁ : R 1 = 0)
    (hVar : ∀ φ dφ : ℝ → ℝ, Continuous φ → Continuous dφ →
      (∀ r ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt φ (dφ r) r) → φ 1 = 0 →
      lam * (∫ r in (0 : ℝ)..1, graetzRadialWeight r * (φ r) ^ 2) ≤
        ∫ r in (0 : ℝ)..1, r * (dφ r) ^ 2)
    (hPos : ∀ r ∈ Set.Ioo (0 : ℝ) 1, 0 < R r) :
    (∫ r in (0 : ℝ)..1, r * (dR r)^2) =
        lam * (∫ r in (0 : ℝ)..1, graetzRadialWeight r * (R r)^2) ∧
      4 < lam ∧ lam ≤ 8 := by
  exact graetz_finite_radial_scope_closed R dR J lam hR hdR hRd hJ hJd hJ₀ hR₁ hVar hPos

end Coelestis.ChemicalEngineering

namespace Coelestis.ChemicalEngineering

/-- Parent assembly pairing the radial energy identity with weighted orthogonality. -/
theorem graetz_parent_energy_orthogonality
    (R S dR dS J K : ℝ → ℝ) (lam mu : ℝ)
    (hR : Continuous R) (hS : Continuous S)
    (hdR : Continuous dR) (hdS : Continuous dS)
    (hRd : ∀ r ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt R (dR r) r)
    (hSd : ∀ r ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt S (dS r) r)
    (hJ : ∀ r ∈ Set.uIcc (0 : ℝ) 1, J r = r * dR r)
    (hK : ∀ r ∈ Set.uIcc (0 : ℝ) 1, K r = r * dS r)
    (hJd : ∀ r ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt J (-lam * graetzRadialWeight r * R r) r)
    (hKd : ∀ r ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt K (-mu * graetzRadialWeight r * S r) r)
    (hJ₀ : J 0 = 0) (hK₀ : K 0 = 0) (hR₁ : R 1 = 0) (hS₁ : S 1 = 0)
    (hDistinct : lam ≠ mu) :
    ((∫ r in (0 : ℝ)..1, r * (dR r)^2) =
        lam * (∫ r in (0 : ℝ)..1, graetzRadialWeight r * (R r)^2)) ∧
      (∫ r in (0 : ℝ)..1, graetzRadialWeight r * R r * S r) = 0 := by
  exact ⟨graetz_radial_energy R dR J lam hR hdR hRd hJ hJd hJ₀ hR₁,
    graetz_radial_orthogonality R S dR dS J K lam mu hR hS hRd hSd hJ hK hJd hKd
      hJ₀ hK₀ hR₁ hS₁ hDistinct⟩

end Coelestis.ChemicalEngineering
