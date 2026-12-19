import CoelestisStatements.Nonequilibrium.ParallelWalkUncertainty
import Mathlib.Tactic

/-!
# NE-16 · Stationary network currents with a Poisson corrector

Choose one orientation per bidirectional edge. The two positive stationary
fluxes a,b are occupation probability times jump rate. An antisymmetric
increment has value w forward and -w backward. The stationary current is J.
For the centered Poisson solution φ, the corrected increment w+φ(dst)-φ(src)
has constant local drift J. We write that equation against vertex tests.

We prove that the usual second-cumulant expression from tilted-generator
perturbation equals the traffic of the corrected increments, then apply the
algebraic edge bound. No independence of the physical edge currents is used.
Identifying that expression with a long-time variance rate for a stochastic
process, and existence of the Poisson solution, are outside this module.
-/

set_option autoImplicit false
namespace Coelestis.Nonequilibrium

variable {V E : Type*} [Fintype V] [Fintype E]

/-- Corrected traffic equals the second-order tilted-generator expression.
The flux balance is tested against all potentials, including the square of φ. -/
theorem network_corrector_identity (src dst : E → V) (a b w : E → ℝ) (π φ : V → ℝ)
    (hbal : ∀ f : V → ℝ, ∑ e, (a e - b e) * (f (dst e) - f (src e)) = 0)
    (hcenter : ∑ v, π v * φ v = 0)
    (hpois : ∀ f : V → ℝ, (∑ e, (w e + (φ (dst e) - φ (src e))) *
        (a e * f (src e) - b e * f (dst e))) =
      (∑ e, w e * (a e - b e)) * ∑ v, π v * f v) :
    (∑ e, (w e + (φ (dst e) - φ (src e))) ^ 2 * (a e + b e)) =
      ∑ e, (w e ^ 2 * (a e + b e) +
        2 * w e * (a e * φ (dst e) - b e * φ (src e))) := by
  sorry

/-- The variance-rate TUR for a supplied stationary Poisson representation.
The factor Vrate denotes variance per unit time, not half that quantity. -/
theorem network_current_bound (src dst : E → V) (a b w : E → ℝ) (π φ : V → ℝ)
    (ha : ∀ e, 0 < a e) (hb : ∀ e, 0 < b e)
    (hbal : ∀ f : V → ℝ, ∑ e, (a e - b e) * (f (dst e) - f (src e)) = 0)
    (hcenter : ∑ v, π v * φ v = 0)
    (hpois : ∀ f : V → ℝ, (∑ e, (w e + (φ (dst e) - φ (src e))) *
        (a e * f (src e) - b e * f (dst e))) =
      (∑ e, w e * (a e - b e)) * ∑ v, π v * f v)
    (Vrate : ℝ) (hV : Vrate = ∑ e, (w e ^ 2 * (a e + b e) +
      2 * w e * (a e * φ (dst e) - b e * φ (src e)))) :
    2 * (∑ e, w e * (a e - b e)) ^ 2 ≤
      Vrate * ∑ e, (a e - b e) * Real.log (a e / b e) := by
  sorry

end Coelestis.Nonequilibrium
