import Coelestis.Plasma.VlasovPhaseLiouville

set_option autoImplicit false

namespace Coelestis.Plasma

open MeasureTheory

/-! A finite-dimensional bridge for PL-05.  Under one smooth characteristic flow
and the transport equation, mass and the quadratic Casimir are conserved
simultaneously.  The theorem keeps the phase-space and PDE assumptions explicit.
-/

theorem vlasov_mass_and_quadratic_casimir
    (Φ : ℝ → (Fin 2 → ℝ) ≃ᵐ (Fin 2 → ℝ)) (E : ℝ → ℝ → ℝ)
    (hΦ : ContDiff ℝ 2 (fun z : ℝ × (Fin 2 → ℝ) => Φ z.1 z.2))
    (hE : ∀ t, Differentiable ℝ (E t)) (h₀ : ∀ x, Φ 0 x = x)
    (hFlow : ∀ t x, fderiv ℝ (fun z : ℝ × (Fin 2 → ℝ) => Φ z.1 z.2)
      (t, x) (1, 0) = vlasovPhaseVector E t (Φ t x))
    (f : ℝ × (Fin 2 → ℝ) → ℝ) (hf : Differentiable ℝ f)
    (hPDE : ∀ t x, fderiv ℝ f (t, x) (1, vlasovPhaseVector E t x) = 0)
    (t : ℝ) :
    (∫ x, f (t, x)) = ∫ x, f (0, x) ∧
      (∫ x, (f (t, x)) ^ 2) = ∫ x, (f (0, x)) ^ 2 := by
  have hmass := vlasov_electrostatic_casimir_of_smooth_flow Φ E hΦ hE h₀ hFlow
    f hf hPDE (fun y : ℝ => y) t
  have hquad := vlasov_electrostatic_casimir_of_smooth_flow Φ E hΦ hE h₀ hFlow
    f hf hPDE (fun y : ℝ => y ^ 2) t
  constructor
  · simpa using hmass
  · simpa using hquad

end Coelestis.Plasma
