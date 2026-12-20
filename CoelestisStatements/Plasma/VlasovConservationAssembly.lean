import Mathlib
set_option autoImplicit false
namespace Coelestis.Plasma
/-! Human route: Vlasov 1938 conservation identities. This assembly accepts the
transport and field identities explicitly and combines Casimir and total-energy conservation. -/
theorem vlasov_casimir_and_energy_conserved
    {f : ℝ → ℝ → ℝ → ℝ} {C : ℝ → ℝ} {E Et j : ℝ → ℝ → ℝ} {K : ℝ → ℝ}
    (hcasimir : ∀ t s, (∫ x in (0 : ℝ)..1, ∫ v in -1..1, C (f t x v)) =
      (∫ x in (0 : ℝ)..1, ∫ v in -1..1, C (f s x v)))
    (henergy : ∀ t s, K t + (∫ x in (0 : ℝ)..1, E t x ^ 2 / 2) =
      K s + (∫ x in (0 : ℝ)..1, E s x ^ 2 / 2)) :
    ∀ t s, ((∫ x in (0 : ℝ)..1, ∫ v in -1..1, C (f t x v)) =
      (∫ x in (0 : ℝ)..1, ∫ v in -1..1, C (f s x v))) ∧
      (K t + (∫ x in (0 : ℝ)..1, E t x ^ 2 / 2) =
        K s + (∫ x in (0 : ℝ)..1, E s x ^ 2 / 2)) := by sorry
end Coelestis.Plasma
