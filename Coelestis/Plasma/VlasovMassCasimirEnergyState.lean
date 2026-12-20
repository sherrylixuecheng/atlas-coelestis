import Coelestis.Plasma.VlasovFiniteCasimirPair
import Coelestis.Plasma.VlasovPoissonConservation

/-!
# PL-05 · Simultaneous kinetic conservation state

This finite periodic interface combines the characteristic mass/quadratic-Casimir
invariants with the separately verified electrostatic field-energy balance.  The
transport and field identities remain explicit hypotheses, so the result is a
reusable conservation state rather than a hidden construction of a Vlasov-Poisson
solution.
-/

set_option autoImplicit false

namespace Coelestis.Plasma

open MeasureTheory

/-- Mass, quadratic Casimir, and kinetic-plus-field energy at two times. -/
theorem vlasov_mass_casimir_energy_state
    (Φ : ℝ → (Fin 2 → ℝ) ≃ᵐ (Fin 2 → ℝ)) (Eflow : ℝ → ℝ → ℝ)
    (hΦ : ContDiff ℝ 2 (fun z : ℝ × (Fin 2 → ℝ) => Φ z.1 z.2))
    (hEflow : ∀ t, Differentiable ℝ (Eflow t)) (h₀ : ∀ x, Φ 0 x = x)
    (hFlow : ∀ t x, fderiv ℝ (fun z : ℝ × (Fin 2 → ℝ) => Φ z.1 z.2)
      (t, x) (1, 0) = vlasovPhaseVector Eflow t (Φ t x))
    (f : ℝ × (Fin 2 → ℝ) → ℝ) (hf : Differentiable ℝ f)
    (hPDE : ∀ t x, fderiv ℝ f (t, x) (1, vlasovPhaseVector Eflow t x) = 0)
    {K : ℝ → ℝ} {E Et j : ℝ → ℝ → ℝ}
    (hmean : ∀ t, (∫ x in (0 : ℝ)..1, E t x) = 0)
    (het : ∀ t, IntervalIntegrable (fun x ↦ E t x * Et t x) volume 0 1)
    (hj : ∀ t, IntervalIntegrable (fun x ↦ E t x * j t x) volume 0 1)
    (hgauss : ∀ t x, HasDerivAt (Et t) (-deriv (j t) x) x)
    (hcurrent : ∀ t, Differentiable ℝ (j t))
    (hkinetic : ∀ t, HasDerivAt K (∫ x in (0 : ℝ)..1, E t x * j t x) t)
    (hfield : ∀ t, HasDerivAt (fun s ↦ ∫ x in (0 : ℝ)..1, E s x ^ 2 / 2)
      (∫ x in (0 : ℝ)..1, E t x * Et t x) t)
    (t s : ℝ) :
    ((∫ x, f (t, x)) = ∫ x, f (0, x)) ∧
      ((∫ x, (f (t, x)) ^ 2) = ∫ x, (f (0, x)) ^ 2) ∧
      (K t + (∫ x in (0 : ℝ)..1, E t x ^ 2 / 2) =
        K s + (∫ x in (0 : ℝ)..1, E s x ^ 2 / 2)) := by
  have hmc := vlasov_mass_and_quadratic_casimir Φ Eflow hΦ hEflow h₀ hFlow f hf hPDE t
  have henergy := vlasov_poisson_total_energy_conserved hmean het hj hgauss hcurrent hkinetic hfield t s
  exact ⟨hmc.1, hmc.2, henergy⟩

end Coelestis.Plasma
