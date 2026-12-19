import Mathlib

/-!
# QF-08 · Equality of smeared boundary values

If analytic representatives agree on their common domain, smearing
along an eventually internal approach preserves their equality. When
the two smeared limits exist, the corresponding distributional boundary
values agree on the supplied test space. The construction of the
analytic domains, existence of distributional limits, and free-field
criterion are additional steps.
-/

set_option autoImplicit false

open Filter MeasureTheory
open scoped Topology

namespace Coelestis.QuantumFieldTheory

/-- Pointwise equality along common smeared contours determines the limiting functional. -/
theorem haag_smeared_boundary_unique {X F : Type*} [MeasurableSpace X]
    (μ : Measure X) (ℓ : Filter F) [NeBot ℓ] (U : Set ℂ) (f g : ℂ → ℂ)
    (z : F → X → ℂ) (w : X → ℂ) (a b : ℂ)
    (he : Set.EqOn f g U) (hz : ∀ᶠ t in ℓ, ∀ᵐ x ∂μ, z t x ∈ U)
    (ha : Tendsto (fun t => ∫ x, w x * f (z t x) ∂μ) ℓ (𝓝 a))
    (hb : Tendsto (fun t => ∫ x, w x * g (z t x) ∂μ) ℓ (𝓝 b)) :
    a = b := by
  apply tendsto_nhds_unique (ha.congr' ?_) hb
  filter_upwards [hz] with t ht
  apply integral_congr_ae
  filter_upwards [ht] with x hx
  rw [he hx]

end Coelestis.QuantumFieldTheory
