import Mathlib

/-!
# AM-27 · Integrated density strictness of the repulsive Gross–Pitaevskii energy

A local density-mixing gap controls the energy loss by the integral of
the squared density difference. On an admissible mixture closed class,
two energy minimizers therefore have equal densities almost everywhere.
The admissible class, pointwise kinetic bound, and integrability are
inputs. This does not give existence or regularity.
-/

set_option autoImplicit false

open MeasureTheory

namespace Coelestis.AMOPhysics

/-- The positive density gap forces two minimizers to agree in density. -/
theorem gp_integrated_minimizer_density {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (u v e : X → ℝ) (g : ℝ) (hg : 0 < g)
    (he : Integrable e μ)
    (hgapInt : Integrable (fun x => g * (u x ^ 2 - v x ^ 2)^2) μ)
    (hgap : ∀ᵐ x ∂μ, g * (u x ^ 2 - v x ^ 2)^2 ≤ e x)
    (hminimal : (∫ x, e x ∂μ) ≤ 0) :
    (fun x => u x ^ 2) =ᵐ[μ] (fun x => v x ^ 2) := by
  sorry

end Coelestis.AMOPhysics
