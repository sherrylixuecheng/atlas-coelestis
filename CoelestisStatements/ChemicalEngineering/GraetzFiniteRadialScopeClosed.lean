import CoelestisStatements.ChemicalEngineering.GraetzSturmOrthogonality

/-!
# CE-10 · Scope-closed finite radial Graetz mode bound

The tube radius is normalized to `1`.  A single radial mode has regular-axis
flux `J(0)=0`, zero wall value `R(1)=0`, and satisfies
`J = r R'`, `J' = -λ r (1-r^2) R` on the closed radial interval.  If the
specified mode obeys the Rayleigh lower bound against the wall-vanishing trial
`1-r^2`, its separation constant satisfies `λ² ≤ 8`.

This is a finite radial statement only.  It assumes the variational inequality
and does not assert spectral completeness, an axial inlet expansion, the full
Graetz/Leveque solution, or a Nusselt limit.
-/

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
  sorry

end Coelestis.ChemicalEngineering
