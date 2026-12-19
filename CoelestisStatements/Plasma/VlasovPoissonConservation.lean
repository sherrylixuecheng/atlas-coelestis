import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.LinearCombination

set_option autoImplicit false

/-!
# Conservation balances for periodic one-dimensional Vlasov–Poisson (PL-05)

The space variable has period one and the electrostatic field has zero spatial mean. On a bounded
velocity interval with zero boundary distribution, the Vlasov equation
transports each differentiable function of the distribution. Integrating the
renormalized transport equation and canceling the boundary fluxes yields the
Casimir invariants, including total mass for the identity function.

For the energy balance, in units with unit mass, charge and electric permittivity, the current is the first
velocity moment of the distribution. Differentiated Poisson and continuity give
∂ₓ∂ₜE = -∂ₓj. Thus ∂ₜE + j is spatially constant, and its product with E integrates
to zero. The kinetic-energy moment gains ∫ E j, while differentiating the field
energy gives ∫ E ∂ₜE. Their sum is conserved. Temporal differentiation under the
field-energy integral and the kinetic moment identity are explicit hypotheses.
-/

namespace Coelestis.Plasma

open MeasureTheory intervalIntegral

/-- Casimir conservation for classical periodic electrostatic Vlasov transport.
The velocity interval has zero distribution at both endpoints, and the derivative
of the phase integral is passed under both integrals. Taking `C = id` gives mass. -/
theorem vlasov_periodic_casimir_conserved
    {f ft fx fv : ℝ → ℝ → ℝ → ℝ} {E : ℝ → ℝ → ℝ} {C : ℝ → ℝ} {a b : ℝ}
    (hC : Differentiable ℝ C)
    (hspace : ∀ t x v, HasDerivAt (fun y ↦ f t y v) (fx t x v) x)
    (hvelocity : ∀ t x v, HasDerivAt (f t x) (fv t x v) v)
    (hvlasov : ∀ t x v, ft t x v + v * fx t x v + E t x * fv t x v = 0)
    (hperiodic : ∀ t v, f t 1 v = f t 0 v)
    (hleft : ∀ t x, f t x a = 0) (hright : ∀ t x, f t x b = 0)
    (hspace_int : ∀ t v, IntervalIntegrable (fun x ↦ v * (deriv C (f t x v) * fx t x v))
      volume 0 1)
    (hfirst_int : ∀ t x, IntervalIntegrable (fun v ↦ v * (deriv C (f t x v) * fx t x v))
      volume a b)
    (hvelocity_int : ∀ t x, IntervalIntegrable
      (fun v ↦ E t x * (deriv C (f t x v) * fv t x v)) volume a b)
    (hproduct_int : ∀ t, IntegrableOn
      (fun p : ℝ × ℝ ↦ p.2 * (deriv C (f t p.1 p.2) * fx t p.1 p.2))
      (Set.uIoc 0 1 ×ˢ Set.uIoc a b))
    (htime : ∀ t, HasDerivAt (fun s ↦ ∫ x in (0 : ℝ)..1, ∫ v in a..b, C (f s x v))
      (∫ x in (0 : ℝ)..1, ∫ v in a..b, deriv C (f t x v) * ft t x v) t)
    (t s : ℝ) :
    (∫ x in (0 : ℝ)..1, ∫ v in a..b, C (f t x v)) =
      (∫ x in (0 : ℝ)..1, ∫ v in a..b, C (f s x v)) := by
  sorry

/-- At one time, differentiated Poisson and continuity imply that the electric field
does zero total work against the sum of the current and the temporal field derivative. -/
theorem vlasov_poisson_field_work_cancel {E Et j : ℝ → ℝ}
    (hmean : (∫ x in (0 : ℝ)..1, E x) = 0)
    (het : IntervalIntegrable (fun x ↦ E x * Et x) volume 0 1)
    (hj : IntervalIntegrable (fun x ↦ E x * j x) volume 0 1)
    (hgauss : ∀ x, HasDerivAt Et (-deriv j x) x)
    (hcurrent : Differentiable ℝ j) :
    (∫ x in (0 : ℝ)..1, E x * Et x) + (∫ x in (0 : ℝ)..1, E x * j x) = 0 := by
  sorry

/-- Kinetic plus electrostatic energy is constant when the moment and field
differentiation identities hold throughout time. -/
theorem vlasov_poisson_total_energy_conserved {K : ℝ → ℝ} {E Et j : ℝ → ℝ → ℝ}
    (hmean : ∀ t, (∫ x in (0 : ℝ)..1, E t x) = 0)
    (het : ∀ t, IntervalIntegrable (fun x ↦ E t x * Et t x) volume 0 1)
    (hj : ∀ t, IntervalIntegrable (fun x ↦ E t x * j t x) volume 0 1)
    (hgauss : ∀ t x, HasDerivAt (Et t) (-deriv (j t) x) x)
    (hcurrent : ∀ t, Differentiable ℝ (j t))
    (hkinetic : ∀ t, HasDerivAt K (∫ x in (0 : ℝ)..1, E t x * j t x) t)
    (hfield : ∀ t, HasDerivAt (fun s ↦ ∫ x in (0 : ℝ)..1, E s x ^ 2 / 2)
      (∫ x in (0 : ℝ)..1, E t x * Et t x) t)
    (t s : ℝ) :
    K t + (∫ x in (0 : ℝ)..1, E t x ^ 2 / 2) =
      K s + (∫ x in (0 : ℝ)..1, E s x ^ 2 / 2) := by
  sorry

end Coelestis.Plasma
