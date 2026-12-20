import Mathlib.Analysis.Analytic.Constructions
import Mathlib.MeasureTheory.Constructions.UnitInterval
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.ContinuousMap.Units

/-!
# QD-11 · Analyticity of the resolvent integral

The affine segment from the identity to an endpoint in a complex Banach algebra
defines an element of the Banach algebra of continuous maps on the unit interval.
If the segment is pointwise invertible, it is invertible in that algebra.
Analytic inversion followed by bounded linear integration gives analytic
dependence of the resolvent integral on the endpoint, with no small-norm
assumption. Identifying the integral with the local logarithm germ is separate.
-/

set_option autoImplicit false

open MeasureTheory
open scoped unitInterval

namespace Coelestis.QuantumDynamics

variable {B : Type*} [NormedRing B] [NormedAlgebra ℂ B] [CompleteSpace B]

/-- The affine segment from the unit to the endpoint. -/
noncomputable def magnusResolventPath (U : B) : C(I, B) :=
  ⟨fun s => 1 + ((s : ℝ) : ℂ) • (U - 1), by fun_prop⟩

/-- Resolvent integral of the endpoint, defined by inverse in the path algebra. -/
noncomputable def magnusResolventIntegral (U : B) : B :=
  ∫ s : I, Ring.inverse (magnusResolventPath U) s * (U - 1)

/-- Pointwise invertibility makes the path-algebra integral the usual
integral of the individual resolvents. -/
theorem magnusResolventIntegral_eq (U : B)
    (hUnit : ∀ s : I, IsUnit (1 + ((s : ℝ) : ℂ) • (U - 1))) :
    magnusResolventIntegral U =
      ∫ s : I, Ring.inverse (1 + ((s : ℝ) : ℂ) • (U - 1)) * (U - 1) := by
  sorry

/-- Pointwise invertibility on the closed segment guarantees analyticity
of the resolvent integral in the endpoint operator. -/
theorem analyticAt_magnusResolventIntegral (U : B)
    (hUnit : ∀ s : I, IsUnit (1 + ((s : ℝ) : ℂ) • (U - 1))) :
    AnalyticAt ℂ magnusResolventIntegral U := by
  sorry

end Coelestis.QuantumDynamics
