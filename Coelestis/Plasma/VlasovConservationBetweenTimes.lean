import Coelestis.Plasma.VlasovMassCasimirEnergyState

/-!
# PL-05 · conservation state between arbitrary times

The characteristic-flow hypotheses give mass and quadratic Casimir invariance
between any two times, rather than only relative to the initial slice.
-/

set_option autoImplicit false
namespace Coelestis.Plasma
open MeasureTheory

theorem vlasov_mass_casimir_between_times
    (Φ : ℝ → (Fin 2 → ℝ) ≃ᵐ (Fin 2 → ℝ)) (Eflow : ℝ → ℝ → ℝ)
    (hΦ : ContDiff ℝ 2 (fun z : ℝ × (Fin 2 → ℝ) => Φ z.1 z.2))
    (hEflow : ∀ t, Differentiable ℝ (Eflow t)) (h₀ : ∀ x, Φ 0 x = x)
    (hFlow : ∀ t x, fderiv ℝ (fun z : ℝ × (Fin 2 → ℝ) => Φ z.1 z.2)
      (t, x) (1, 0) = vlasovPhaseVector Eflow t (Φ t x))
    (f : ℝ × (Fin 2 → ℝ) → ℝ) (hf : Differentiable ℝ f)
    (hPDE : ∀ t x, fderiv ℝ f (t, x) (1, vlasovPhaseVector Eflow t x) = 0)
    (t s : ℝ) :
    (∫ x, f (t, x)) = ∫ x, f (s, x) ∧
      (∫ x, (f (t, x)) ^ 2) = ∫ x, (f (s, x)) ^ 2 := by
  have ht := vlasov_mass_and_quadratic_casimir Φ Eflow hΦ hEflow h₀ hFlow f hf hPDE t
  have hs := vlasov_mass_and_quadratic_casimir Φ Eflow hΦ hEflow h₀ hFlow f hf hPDE s
  constructor
  · rw [ht.1, hs.1]
  · rw [ht.2, hs.2]

end Coelestis.Plasma
