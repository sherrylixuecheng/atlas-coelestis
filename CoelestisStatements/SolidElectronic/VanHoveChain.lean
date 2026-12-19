import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# BS-06 · Van Hove singularities of a nearest-neighbour chain

Use the angular wavevector `θ = ka` on `(-π, π]` and normalized Lebesgue measure. This
absorbs the positive lattice spacing into the variable. The dispersion is `-2t cos θ`
with positive hopping `t`. The angular sublevel set is symmetric up to the missing
zone endpoint. Its width gives the integrated density. Differentiating its arccosine
formula yields the density, and the positive denominator tends to zero at each edge.
The fundamental theorem of calculus gives one state per site. Higher-dimensional
critical points and additional bands are outside this model.
-/

set_option autoImplicit false

namespace Coelestis.SolidElectronic

open Set MeasureTheory Filter
open scoped Topology

/-- Integrated states per site in a single spinless nearest-neighbour band. -/
noncomputable def chainIntegratedDOS (t E : ℝ) : ℝ :=
  (volume {θ ∈ Ioc (-Real.pi) Real.pi | -2 * t * Real.cos θ ≤ E}).toReal / (2 * Real.pi)

/-- Density on the interior of the chain band. Endpoint values are irrelevant to integration. -/
noncomputable def chainDOS (t E : ℝ) : ℝ :=
  1 / (Real.pi * Real.sqrt (4 * t ^ 2 - E ^ 2))

/-- The normalized sublevel measure is the inverse cosine of the scaled energy. -/
theorem chainIntegratedDOS_eq {t E : ℝ} (ht : 0 < t)
    (hlo : -2 * t ≤ E) (hhi : E ≤ 2 * t) :
    chainIntegratedDOS t E = Real.arccos (-E / (2 * t)) / Real.pi := by
  sorry

/-- The inverse-square-root density is the derivative of the integrated states. -/
theorem hasDerivAt_chainIntegratedDOS {t E : ℝ} (ht : 0 < t)
    (hlo : -2 * t < E) (hhi : E < 2 * t) :
    HasDerivAt (chainIntegratedDOS t) (chainDOS t E) E := by
  sorry

/-- The continuous integrated count increases from zero to one, normalizing the density. -/
theorem integral_chainDOS {t : ℝ} (ht : 0 < t) :
    ∫ E in (-2 * t)..(2 * t), chainDOS t E = 1 := by
  sorry

/-- The density diverges along the band interior at either of its two edges. -/
theorem tendsto_chainDOS_at_edge {t edge : ℝ} (_ht : 0 < t)
    (hedge : edge = -2 * t ∨ edge = 2 * t) :
    Tendsto (chainDOS t) (𝓝[Ioo (-2 * t) (2 * t)] edge) atTop := by
  sorry

end Coelestis.SolidElectronic
