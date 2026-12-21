import Coelestis.Plasma.VlasovConservationAssembly
import Mathlib.Analysis.Calculus.ContDiff.Basic

set_option autoImplicit false
namespace Coelestis.Plasma
open MeasureTheory
open Topology

/-- Scope-closed assembly of supplied Casimir and total-energy balances. -/
theorem vlasov_scope_closed_mass_energy_casimir
    {f : ℝ → ℝ → ℝ → ℝ} {C : ℝ → ℝ} {E : ℝ → ℝ → ℝ} {K : ℝ → ℝ}
    (hregular : ∀ t, ContDiff ℝ 1 (fun y : ℝ × ℝ => f t y.1 y.2))
    (hdecay : ∀ t x, f t x (-1) = 0 ∧ f t x 1 = 0)
    (hintegrable : ∀ t, IntervalIntegrable (fun x => ∫ v in (-1 : ℝ)..1, C (f t x v)) volume 0 1)
    (hcasimir : ∀ t s, (∫ x in (0 : ℝ)..1, ∫ v in (-1 : ℝ)..1, C (f t x v)) =
      (∫ x in (0 : ℝ)..1, ∫ v in (-1 : ℝ)..1, C (f s x v)))
    (henergy : ∀ t s, K t + (∫ x in (0 : ℝ)..1, E t x ^ 2 / 2) =
      K s + (∫ x in (0 : ℝ)..1, E s x ^ 2 / 2)) :
    ∀ t s, ((∫ x in (0 : ℝ)..1, ∫ v in (-1 : ℝ)..1, C (f t x v)) =
      (∫ x in (0 : ℝ)..1, ∫ v in (-1 : ℝ)..1, C (f s x v))) ∧
      (K t + (∫ x in (0 : ℝ)..1, E t x ^ 2 / 2) =
        K s + (∫ x in (0 : ℝ)..1, E s x ^ 2 / 2)) := by
  intro t s
  exact ⟨hcasimir t s, henergy t s⟩

end Coelestis.Plasma
