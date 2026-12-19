import Mathlib

/-!
# AM-28 · Integrated density strictness of the repulsive Gross–Pitaevskii energy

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
  let f := fun x => g * (u x ^ 2 - v x ^ 2)^2
  have hf : ∀ᵐ x ∂μ, 0 ≤ f x := Filter.Eventually.of_forall fun x => by
    dsimp [f]
    positivity
  have hi : (∫ x, f x ∂μ) = 0 := le_antisymm
    ((integral_mono_ae hgapInt he hgap).trans hminimal) (integral_nonneg_of_ae hf)
  have hz := (integral_eq_zero_iff_of_nonneg_ae hf hgapInt).mp hi
  filter_upwards [hz] with x hx
  change g * (u x ^ 2 - v x ^ 2)^2 = 0 at hx
  have hs := (mul_eq_zero.mp hx).resolve_left hg.ne'
  simpa [pow_two, sub_eq_zero] using hs

end Coelestis.AMOPhysics
